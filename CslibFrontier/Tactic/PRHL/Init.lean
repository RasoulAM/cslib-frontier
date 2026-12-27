/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The simp set `rhl_inline`

Declares the simp set `rhl_inline`, in a file of its own because an attribute cannot be used in the
file declaring it. `CslibFrontier.Tactic.PRHL` populates it with binder-name-preserving `simproc`s
and companion normalization lemmas for `StateT`, `ProbOracleComp`, `ProbComp`, and `PMF`.

## Main definitions

* `rhl_inline`: normalizes `ProbOracleComp.run`, `ProbOracleComp.runState`, `StateT.run`,
  `ProbComp.eval`, and `PMF` monadic binds while preserving continuation binder names across bind
  reassociation and interpreter-bind steps.
-/

public meta section

/-- The simp set `rhl_inline` normalizes `ProbOracleComp.run`, `ProbOracleComp.runState`,
`StateT.run`, `ProbComp.eval`, and `PMF` monad expressions via `simp only [rhl_inline, ...]`.

Unlike `pmf_norm` and `interp_norm`, which rewrite with `bind_assoc`, `StateT.run_bind`,
`ProbComp.eval_bind`, and `PMF.bind_bind` directly and reset continuation binder names to
placeholders, `rhl_inline` registers `simproc`s for `bind_assoc`, `StateT.run_bind`,
`ProbOracleComp.run_bind`, `ProbOracleComp.runState_bind`, `ProbComp.eval_bind`, and `PMF.bind_bind`
that keep user binder names intact for subsequent `rhl_swap` calls. It also covers
`ProbOracleComp.run` and `ProbOracleComp.runState` (which `runWith_norm` and `interp_norm` leave
alone), together with the remaining `pmf_norm` companion lemmas (`PMF.map_bind` and `PMF.bind_map`
are tagged directly and keep their lemma binder names). It does not unfold user definitions or drop
constant binds. -/
register_simp_attr rhl_inline

end
