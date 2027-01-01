/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core

/-!
# Definitions for Salted Random-Oracle DRBG Forward Security

This module defines the iterated salted random-oracle Deterministic Random Bit Generator (DRBG),
its monadic oracle program, its forward-secure `L`-block pseudorandomness experiments and `AI-ROM`
games (exposing `(a, st_L, outs)` to model state compromise after step `L`), and the state-hidden
PRG variants obtained by discarding `st_L`.

## Main definitions

* `Cslib.Crypto.AIROM.saltedDrbgStep`, `Cslib.Crypto.AIROM.saltedDrbg`,
  `Cslib.Crypto.AIROM.saltedDrbgM`: single-step transition, `L`-block iteration, and its monadic
  oracle program.
* `Cslib.Crypto.AIROM.saltedDrbgRealExp`, `Cslib.Crypto.AIROM.saltedDrbgIdealExp`,
  `Cslib.Crypto.AIROM.saltedDrbgRealGame`, `Cslib.Crypto.AIROM.saltedDrbgIdealGame`: forward-secure
  `L`-block pseudorandomness experiments and their `AI-ROM` games.
* `Cslib.Crypto.AIROM.saltedDrbgPrgRealExp`, `Cslib.Crypto.AIROM.saltedDrbgPrgIdealExp`:
  state-hidden `L`-block PRG experiments obtained by discarding `st_L`.

## Main results

* `Cslib.Crypto.AIROM.isQueryBounded_saltedDrbgM`, `Cslib.Crypto.AIROM.run_saltedDrbgM`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedDrbgRealExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedDrbgIdealExp`: query bounds and deterministic-oracle
  semantics of the DRBG experiments.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Salted Random-Oracle DRBG and Forward-Security Games -/

/-- Single state-refreshing step of the salted random-oracle DRBG: returns `(st', out)`. -/
@[expose] public def saltedDrbgStep {K S Out : Type}
    (H : K × S → S × Out) (a : K) (st : S) : S × Out :=
  H (a, st)

/-- Iterate `saltedDrbgStep` for `L` blocks from state `st`, returning `(st_L, outs)`. -/
@[expose] public noncomputable def saltedDrbg {K S Out : Type}
    (H : K × S → S × Out) (a : K) : (L : ℕ) → S → S × (Fin L → Out)
  | 0, st => (st, Fin.elim0)
  | L + 1, st =>
    let p := saltedDrbgStep H a st
    let rest := saltedDrbg H a L p.1
    (rest.1, Fin.cons p.2 rest.2)

/-- Monadic `L`-block salted random-oracle DRBG making `L` oracle queries. -/
@[expose] public noncomputable def saltedDrbgM {K S Out : Type}
    (a : K) : (L : ℕ) → S → ProbOracleComp (fun _ : K × S => S × Out) (S × (Fin L → Out))
  | 0, st => pure (st, Fin.elim0)
  | L + 1, st => do
    let p ← ProbOracleComp.query (a, st)
    let rest ← saltedDrbgM a L p.1
    return (rest.1, Fin.cons p.2 rest.2)

/-- `saltedDrbgM a L st` makes at most `L` random-oracle queries on every path. -/
public theorem isQueryBounded_saltedDrbgM {K S Out : Type} (a : K) (L : ℕ) (st : S) :
    (saltedDrbgM (Out := Out) a L st).IsQueryBounded L := by
  induction L generalizing st with
  | zero => exact .pure _ 0
  | succ L ih =>
    unfold saltedDrbgM
    exact ((IsQueryBounded.query (a, st)).bind fun p =>
      (ih p.1).bind (m := 0) fun rest => .pure _ 0).mono (by rw [add_zero, add_comm])

/-- Running `saltedDrbgM` against a deterministic oracle `H` returns `saltedDrbg H a L st`. -/
@[simp] public theorem run_saltedDrbgM {K S Out : Type}
    (H : K × S → S × Out) (a : K) (L : ℕ) (st : S) :
    (saltedDrbgM a L st).run (fun x => pure (H x)) = pure (saltedDrbg H a L st) := by
  induction L generalizing st with
  | zero => rfl
  | succ L ih =>
    simp only [saltedDrbgM, saltedDrbg, saltedDrbgStep, run_bind, run_query, run_pure, pure_bind,
      ih]

/-- Forward-secure `L`-block DRBG real experiment: samples uniform salt `a` and initial seed
`st_0`, runs `saltedDrbgM a L st_0`, and exposes `(a, st_L, outs)` to `B`. -/
@[expose] public noncomputable def saltedDrbgRealExp {K S Out : Type}
    [Fintype K] [Nonempty K] [Fintype S] [Nonempty S] (L : ℕ)
    (B : K × S × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool) :
    ProbOracleComp (fun _ : K × S => S × Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ K)
  let st₀ ← ProbOracleComp.sample ($ᵗ S)
  let res ← saltedDrbgM a L st₀
  B (a, res.1, res.2)

/-- Forward-secure `L`-block DRBG ideal experiment: samples uniform salt `a`, independent uniform
final state `st_L`, and independent uniform outputs `outs`, and exposes `(a, st_L, outs)`. -/
@[expose] public noncomputable def saltedDrbgIdealExp {K S Out : Type}
    [Fintype K] [Nonempty K] [Fintype S] [Nonempty S] [Fintype Out] [Nonempty Out] (L : ℕ)
    (B : K × S × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool) :
    ProbOracleComp (fun _ : K × S => S × Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ K)
  let stL ← ProbOracleComp.sample ($ᵗ S)
  let outs ← ProbOracleComp.sample ($ᵗ (Fin L → Out))
  B (a, stL, outs)

/-- The `AI-ROM` real game for forward-secure `L`-block salted DRBG pseudorandomness. -/
@[expose] public noncomputable def saltedDrbgRealGame {K S Out : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype Out] [Nonempty Out] {S_adv : ℕ} (L : ℕ)
    (A : AIROMAdversary (K × S) (S × Out) S_adv (K × S × (Fin L → Out)) Bool) : Game :=
  airomGame (saltedDrbgRealExp L) A

/-- The `AI-ROM` ideal game for forward-secure `L`-block salted DRBG pseudorandomness. -/
@[expose] public noncomputable def saltedDrbgIdealGame {K S Out : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype Out] [Nonempty Out] {S_adv : ℕ} (L : ℕ)
    (A : AIROMAdversary (K × S) (S × Out) S_adv (K × S × (Fin L → Out)) Bool) : Game :=
  airomGame (saltedDrbgIdealExp L) A

/-- `saltedDrbgRealExp L` lifts a `T`-query adversary to an `(L + T)`-query experiment. -/
public theorem isQueryBounded_saltedDrbgRealExp {K S Out : Type}
    [Fintype K] [Nonempty K] [Fintype S] [Nonempty S] {L T : ℕ}
    {B : K × S × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDrbgRealExp L B).IsQueryBounded (L + T) := by
  unfold saltedDrbgRealExp
  exact ((IsQueryBounded.sample ($ᵗ K)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ S)).bind fun st₀ =>
      (isQueryBounded_saltedDrbgM a L st₀).bind fun res => hB (a, res.1, res.2)).mono (by omega)

/-- `saltedDrbgIdealExp L` makes no oracle queries itself, preserving a `T`-query bound on `B`. -/
public theorem isQueryBounded_saltedDrbgIdealExp {K S Out : Type}
    [Fintype K] [Nonempty K] [Fintype S] [Nonempty S] [Fintype Out] [Nonempty Out] {L T : ℕ}
    {B : K × S × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDrbgIdealExp L B).IsQueryBounded T := by
  unfold saltedDrbgIdealExp
  exact ((IsQueryBounded.sample ($ᵗ K)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ S)).bind fun stL =>
      (IsQueryBounded.sample ($ᵗ (Fin L → Out))).bind fun outs =>
        hB (a, stL, outs)).mono (by omega)

/-- State-hidden `L`-block PRG real experiment: discards the final state `st_L`. -/
@[expose] public noncomputable def saltedDrbgPrgRealExp {K S Out : Type}
    [Fintype K] [Nonempty K] [Fintype S] [Nonempty S] (L : ℕ)
    (B : K × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool) :
    ProbOracleComp (fun _ : K × S => S × Out) Bool :=
  saltedDrbgRealExp L fun (a, _, outs) => B (a, outs)

/-- State-hidden `L`-block PRG ideal experiment: discards the independent uniform final state. -/
@[expose] public noncomputable def saltedDrbgPrgIdealExp {K S Out : Type}
    [Fintype K] [Nonempty K] [Fintype S] [Nonempty S] [Fintype Out] [Nonempty Out] (L : ℕ)
    (B : K × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool) :
    ProbOracleComp (fun _ : K × S => S × Out) Bool :=
  saltedDrbgIdealExp L fun (a, _, outs) => B (a, outs)

end Cslib.Crypto.AIROM
