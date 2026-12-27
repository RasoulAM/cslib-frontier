/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState

/-!
# Shallow stateful oracle packages

Library infrastructure (no cited result) packaging stateful oracle handlers over
`Cslib.ProbOracleComp` with an explicit state type `ρ : Type` and no bundled initializer, building
directly on `Cslib.ProbOracleComp.simulateState`, `Cslib.ProbOracleComp.fuseStateHandler`, and
`Cslib.OracleSpec.empty`.

Unlike `Cslib.Crypto.Protocols.UC.Machine` (and the state-separating-proof layer in
`CslibFrontier/Crypto/Protocols/SSP/Basic.lean`, which reuses `UC.Machine` in `Type 1` with a
bundled `State` and `init`), `OraclePkg` lives in `Languages/Probabilistic/` with no `Crypto`
imports, stays in `Type` with an explicit state parameter `ρ`, and omits initialization so callers
can run and link packages from arbitrary initial states. Equations are stated in `StateT.run` form
so callers do not need to unfold `StateT.run` in `simp`. All `grind` rules are scoped to
`Cslib.OraclePkg`.

## Notation

Enable with `open scoped Cslib.OraclePkg`: `P ∘ₚ Q` (`infixr:80`, `OraclePkg.link`).

## Main definitions

* `Cslib.OraclePkg`, `Cslib.ClosedPkg`: stateful oracle package (with field `OraclePkg.handle`) and
  closed package over `OracleSpec.empty`.
* `Cslib.OraclePkg.ofState`: lift a closed stateful `ProbComp` handler into a `ClosedPkg`.
* `Cslib.OraclePkg.simulate`, `Cslib.OraclePkg.attach`, `Cslib.OraclePkg.toOracle`: run a program
  through a package, attach a closed stateful oracle, and lower a `ClosedPkg`.
* `Cslib.OraclePkg.link`: vertical linking (`P ∘ₚ Q`) via `ProbOracleComp.fuseStateHandler`.

## Main results

* `Cslib.OraclePkg.run_attach`, `Cslib.OraclePkg.toOracle_ofState`,
  `Cslib.OraclePkg.toOracle_link`: `StateT.run` and package-lowering equations, tagged
  `@[simp, scoped grind =]`.
* `Cslib.OraclePkg.runState_simulate`: running `P.simulate A s₀` against a stateful oracle `O`
  collapses to `A.runState (P.attach O)` over `ρ × σ`.

## References

* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]: background context for package-based vertical
  oracle composition (no specific theorem from the paper is claimed here).
-/

public section

namespace Cslib

/-- A shallow stateful oracle package answering outer queries of `specOut` using private state `ρ`,
private randomness, and inner oracle calls to `specIn`. -/
structure OraclePkg {QIn QOut : Type}
    (specIn : QIn → Type) (specOut : QOut → Type) (ρ : Type) : Type where
  /-- Answer an outer query `q`, updating `ρ` and optionally querying `specIn`. -/
  handle : (q : QOut) → StateT ρ (ProbOracleComp specIn) (specOut q)

/-- A closed oracle package making no external oracle calls. -/
abbrev ClosedPkg {QOut : Type} (specOut : QOut → Type) (ρ : Type) : Type :=
  OraclePkg OracleSpec.empty specOut ρ

namespace OraclePkg

variable {QIn QMid QOut ρ ρ₁ ρ₂ σ α : Type}
  {specIn : QIn → Type} {specMid : QMid → Type} {specOut : QOut → Type}

/-- Lift a closed stateful `ProbComp` handler into a `ClosedPkg`. -/
@[expose] def ofState (o : (q : QOut) → StateT ρ ProbComp (specOut q)) : ClosedPkg specOut ρ where
  handle q s := ProbOracleComp.sample ((o q).run s)

/-- Run a program `A` through package `P` starting from initial state `s₀`. -/
@[expose] def simulate (P : OraclePkg specIn specOut ρ) (A : ProbOracleComp specOut α) (s₀ : ρ) :
    ProbOracleComp specIn (α × ρ) :=
  (ProbOracleComp.simulateState P.handle A).run s₀

/-- Interpret `P`'s inner queries with a closed stateful oracle `O` over the joint state `ρ × σ`. -/
@[expose] def attach (P : OraclePkg specIn specOut ρ)
    (O : (q : QIn) → StateT σ ProbComp (specIn q)) (q : QOut) :
    StateT (ρ × σ) ProbComp (specOut q) :=
  fun (r, s) => (fun ((a, r'), s') => (a, (r', s'))) <$> (((P.handle q).run r).runState O).run s

/-- Lower a closed package to a `StateT ρ ProbComp` oracle handler. -/
@[expose] def toOracle (P : ClosedPkg specOut ρ) (q : QOut) : StateT ρ ProbComp (specOut q) :=
  fun s => ((P.handle q).run s).run fun e => e.elim

/-- Vertical linking: `P ∘ₚ Q` answers `P`'s inner calls using `Q` over `ρ₁ × ρ₂`. -/
@[expose] def link (P : OraclePkg specMid specOut ρ₁) (Q : OraclePkg specIn specMid ρ₂) :
    OraclePkg specIn specOut (ρ₁ × ρ₂) where
  handle := ProbOracleComp.fuseStateHandler P.handle Q.handle

@[inherit_doc] scoped infixr:80 " ∘ₚ " => OraclePkg.link

/-- Running `attach` runs `P`'s handler against `O` and reassociates the resulting state pair. -/
@[simp, scoped grind =]
theorem run_attach (P : OraclePkg specIn specOut ρ)
    (O : (q : QIn) → StateT σ ProbComp (specIn q)) (q : QOut) (st : ρ × σ) :
    (P.attach O q).run st =
      (fun ((a, r'), s') => (a, (r', s'))) <$> (((P.handle q).run st.1).runState O).run st.2 := by
  cases st
  rfl

/-- Lowering `ofState` recovers the original `StateT ρ ProbComp` handler. -/
@[simp, scoped grind =]
theorem toOracle_ofState (o : (q : QOut) → StateT ρ ProbComp (specOut q)) (q : QOut) :
    (ofState o).toOracle q = o q :=
  funext fun s => ProbOracleComp.run_sample ((o q).run s) (fun e : Empty => e.elim)

/-- Running `P.simulate A s₀` against a stateful oracle `O` collapses to `A.runState (P.attach O)`
over `ρ × σ`. -/
theorem runState_simulate (P : OraclePkg specIn specOut ρ) (A : ProbOracleComp specOut α) (s₀ : ρ)
    (O : (q : QIn) → StateT σ ProbComp (specIn q)) (t₀ : σ) :
    ((P.simulate A s₀).runState O).run t₀ =
      (fun (a, (r, t)) => ((a, r), t)) <$> (A.runState (P.attach O)).run (s₀, t₀) :=
  ProbOracleComp.runState_simulateState P.handle A s₀ O t₀

/-- Lowering a closed linked package `P ∘ₚ Q` matches `P.attach Q.toOracle`. -/
@[simp, scoped grind =]
theorem toOracle_link (P : OraclePkg specMid specOut ρ₁) (Q : ClosedPkg specMid ρ₂) (q : QOut) :
    (P ∘ₚ Q).toOracle q = P.attach Q.toOracle q := by
  funext ⟨r, s⟩
  change ((fun ((a, r'), s') => (a, (r', s'))) <$>
      (ProbOracleComp.simulateState Q.handle ((P.handle q).run r)).run s).run
        (fun e => e.elim) = _
  rw [ProbOracleComp.run_map, ProbOracleComp.run_simulateState]
  rfl

end OraclePkg

end Cslib
