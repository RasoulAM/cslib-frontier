/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Linking

/-!
# Monadic stepping combinators for UC interactive machines

Library infrastructure (no cited result): collects recurring multi-step monadic stepping, closed
evaluation, `liftRightProgram` transport, and sample-pulling corollaries of
`CslibFrontier.Crypto.Protocols.UC.Machine` and `CslibFrontier.Crypto.Protocols.UC.Linking`.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.runFrom_sample_bind`,
  `Cslib.Crypto.Protocols.UC.Machine.runFrom_query_bind_of_pure`,
  `Cslib.Crypto.Protocols.UC.Machine.runFrom_liftRightProgram_sample_bind`,
  `Cslib.Crypto.Protocols.UC.Machine.runFrom_coin_bind`,
  `Cslib.Crypto.Protocols.UC.Machine.runFrom_call_bind`: `runFrom` stepping
  across embedded samples, coin flips, external calls, deterministic activations, and
  `liftRightProgram`.
* `Cslib.Crypto.Protocols.UC.Machine.closeEval_runFrom_map`,
  `Cslib.Crypto.Protocols.UC.Machine.closeEval_runFrom_sample`,
  `Cslib.Crypto.Protocols.UC.Machine.closeEval_runFrom_bind`,
  `Cslib.Crypto.Protocols.UC.Machine.closeEval_runFrom_sample_bind`,
  `Cslib.Crypto.Protocols.UC.Machine.closeEval_runFrom_query_bind`,
  `Cslib.Crypto.Protocols.UC.Machine.closeEval_runFrom_liftRightProgram_bind`,
  `Cslib.Crypto.Protocols.UC.Machine.closeEval_runFrom_liftRightProgram_sample_bind`: closed
  evaluation stepping under `closeEval (M.runFrom _)`.
* `Cslib.Crypto.Protocols.UC.Machine.eval_run_of_init_pure`,
  `Cslib.Crypto.Protocols.UC.Machine.eval_run_sample_bind`: closed `Machine.run` evaluation under
  deterministic initialization and leading private samples.
* `Cslib.Crypto.Protocols.UC.Machine.count_le_of_mem_support_closeEval_runFrom`: a counter that
  each activation raises by at most `1` grows by at most the call budget of the program.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Machine

variable {ιI ιE ιL ιR : Type} {I : ιI → Type} {E : ιE → Type} {α β : Type}

/-- Pulling an embedded `ProbComp` sample out of `M.runFrom`. -/
theorem runFrom_sample_bind (M : Machine I E) (p : ProbComp α)
    (k : α → ProbOracleComp E β) (s : M.State) :
    M.runFrom (ProbOracleComp.sample p >>= k) s =
      ProbOracleComp.sample p >>= fun a => M.runFrom (k a) s := by
  rw [runFrom_bind, runFrom_sample, bind_map_left]

/-- Stepping a pure activation `(M.handle q).run s = pure v` inside `M.runFrom`. -/
theorem runFrom_query_bind_of_pure (M : Machine I E) {q : ιE} {s : M.State} {v : E q × M.State}
    (h : (M.handle q).run s = pure v) (k : E q → ProbOracleComp E β) :
    M.runFrom (ProbOracleComp.query q >>= k) s = M.runFrom (k v.1) v.2 := by
  rw [runFrom_bind, runFrom_query, h, pure_bind]

/-- Pulling an embedded `ProbComp` sample lifted through `liftRightProgram L` out of `M.runFrom`. -/
theorem runFrom_liftRightProgram_sample_bind (L : ιL → Type) {R : ιR → Type}
    (M : Machine I (L ⊕ₒ R)) (p : ProbComp α) (k : α → ProbOracleComp R β) (s : M.State) :
    M.runFrom (liftRightProgram L (ProbOracleComp.sample p >>= k)) s =
      ProbOracleComp.sample p >>= fun a => M.runFrom (liftRightProgram L (k a)) s := by
  rw [liftRightProgram_bind, liftRightProgram_sample, runFrom_sample_bind]

/-- Sequencing a coin flip query inside `M.runFrom` samples uniformly without changing `s`. -/
theorem runFrom_coin_bind (M : Machine I E) (k : ℕ)
    (cont : Fin (k + 1) → ProbOracleComp E α) (s : M.State) :
    M.runFrom (OracleComp.query (spec := probOracleSpec E) (.inl k) >>= cont) s =
      ProbOracleComp.sample (ProbComp.unifFin k) >>= fun a => M.runFrom (cont a) s := by
  rw [runFrom_bind, runFrom_query_inl, bind_map_left]

/-- Sequencing an external call inside `M.runFrom` invokes `M.handle q` before continuing. -/
theorem runFrom_call_bind (M : Machine I E) (q : ιE) (cont : E q → ProbOracleComp E α)
    (s : M.State) :
    M.runFrom (ProbOracleComp.query q >>= cont) s =
      (M.handle q).run s >>= fun y => M.runFrom (cont y.1) y.2 := by
  rw [runFrom_bind, runFrom_query]

/-- Postprocessing a program inside `closeEval (M.runFrom _ s)` maps the outcome while preserving
the final machine state. -/
theorem closeEval_runFrom_map (M : Machine OracleSpec.empty E) (f : α → β)
    (program : ProbOracleComp E α) (s : M.State) :
    closeEval (M.runFrom (f <$> program) s) =
      (closeEval (M.runFrom program s)).map fun y => (f y.1, y.2) := by
  rw [runFrom_map, closeEval_map]
  rfl

/-- Closed evaluation of an embedded `ProbComp` sample inside `M.runFrom` leaves `s` unchanged. -/
theorem closeEval_runFrom_sample (M : Machine OracleSpec.empty E) (p : ProbComp α) (s : M.State) :
    closeEval (M.runFrom (ProbOracleComp.sample p) s) = p.eval.map fun a => (a, s) := by
  rw [runFrom_sample, closeEval_map, closeEval_sample]

/-- Sequencing a bind inside `closeEval (M.runFrom _ s)`. -/
theorem closeEval_runFrom_bind (M : Machine OracleSpec.empty E) (p : ProbOracleComp E α)
    (k : α → ProbOracleComp E β) (s : M.State) :
    closeEval (M.runFrom (p >>= k) s) =
      (closeEval (M.runFrom p s)).bind fun x => closeEval (M.runFrom (k x.1) x.2) := by
  rw [runFrom_bind, closeEval_bind]

/-- Pulling an embedded `ProbComp` sample out of `closeEval (M.runFrom _ s)`. -/
theorem closeEval_runFrom_sample_bind (M : Machine OracleSpec.empty E) (p : ProbComp α)
    (k : α → ProbOracleComp E β) (s : M.State) :
    closeEval (M.runFrom (ProbOracleComp.sample p >>= k) s) =
      p.eval.bind fun a => closeEval (M.runFrom (k a) s) := by
  rw [runFrom_sample_bind, closeEval_bind, closeEval_sample]

/-- Stepping a probabilistic machine query inside `closeEval (M.runFrom _ s)`. -/
theorem closeEval_runFrom_query_bind (M : Machine OracleSpec.empty E) (q : ιE)
    (k : E q → ProbOracleComp E β) (s : M.State) :
    closeEval (M.runFrom (ProbOracleComp.query q >>= k) s) =
      (closeEval ((M.handle q).run s)).bind fun x => closeEval (M.runFrom (k x.1) x.2) := by
  rw [runFrom_bind, runFrom_query, closeEval_bind]

/-- Sequencing a bind lifted through `liftRightProgram L` inside `closeEval (M.runFrom _ s)`. -/
theorem closeEval_runFrom_liftRightProgram_bind (L : ιL → Type) {R : ιR → Type}
    (M : Machine OracleSpec.empty (L ⊕ₒ R)) (p : ProbOracleComp R α)
    (k : α → ProbOracleComp R β) (s : M.State) :
    closeEval (M.runFrom (liftRightProgram L (p >>= k)) s) =
      (closeEval (M.runFrom (liftRightProgram L p) s)).bind fun x =>
        closeEval (M.runFrom (liftRightProgram L (k x.1)) x.2) := by
  rw [liftRightProgram_bind, closeEval_runFrom_bind]

/-- Pulling a `liftRightProgram L`-lifted `ProbComp` sample out of `closeEval (M.runFrom _ s)`. -/
theorem closeEval_runFrom_liftRightProgram_sample_bind (L : ιL → Type) {R : ιR → Type}
    (M : Machine OracleSpec.empty (L ⊕ₒ R)) (p : ProbComp α) (k : α → ProbOracleComp R β)
    (s : M.State) :
    closeEval (M.runFrom (liftRightProgram L (ProbOracleComp.sample p >>= k)) s) =
      p.eval.bind fun a => closeEval (M.runFrom (liftRightProgram L (k a)) s) := by
  rw [runFrom_liftRightProgram_sample_bind, closeEval_bind, closeEval_sample]

/-- Evaluating `M.run program` when `M.init.eval` is a point mass at `s₀`. -/
theorem eval_run_of_init_pure (M : Machine OracleSpec.empty E) (program : ProbOracleComp E α)
    {s₀ : M.State} (hinit : M.init.eval = PMF.pure s₀) :
    (M.run program).eval = (closeEval (M.runFrom program s₀)).map Prod.fst := by
  rw [eval_run_eq_bind_closeEval, hinit, PMF.pure_bind]

/-- Pulling an embedded `ProbComp` sample past `M.init` in `(M.run _).eval`. -/
theorem eval_run_sample_bind (M : Machine OracleSpec.empty E) (p : ProbComp α)
    (k : α → ProbOracleComp E β) :
    (M.run (ProbOracleComp.sample p >>= k)).eval =
      p.eval.bind fun a => (M.run (k a)).eval := by
  simp only [eval_run_eq_bind_closeEval, closeEval_runFrom_sample_bind, PMF.map_bind]
  exact PMF.bind_comm _ _ _

/-! ### A counter bounded by the call budget -/

/-- If every activation of `M` raises `count` by at most `1`, then running a program of call
budget `b` from `s` raises it by at most `b`: every reachable final state `s'` satisfies
`count s' ≤ count s + b`. -/
theorem count_le_of_mem_support_closeEval_runFrom (M : Machine OracleSpec.empty E)
    (count : M.State → ℕ)
    (hstep : ∀ q s r s',
      (r, s') ∈ (closeEval ((M.handle q).run s)).support → count s' ≤ count s + 1)
    (prog : ProbOracleComp E α) {b : ℕ} (hb : OracleComp.IsQueryBounded prog b)
    (s : M.State) {a : α} {s' : M.State}
    (hx : (a, s') ∈ (closeEval (M.runFrom prog s)).support) :
    count s' ≤ count s + b := by
  induction prog using OracleComp.induction generalizing s b with
  | pure x =>
    rcases mem_support_closeEval_pure.mp hx with ⟨rfl, rfl⟩
    exact Nat.le_add_right _ _
  | query_bind q _ ih =>
    simp only [PFunctor.FreeM.bind_eq_bind] at hb hx
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hb
    rcases q with k | q
    · erw [runFrom_bind, runFrom_query_inl, bind_map_left] at hx
      obtain ⟨y, _, hx'⟩ := mem_support_closeEval_bind.mp hx
      exact (ih y (hcont y) s hx').trans (by omega)
    · erw [runFrom_bind, runFrom_query] at hx
      obtain ⟨⟨r, s₁⟩, hs₁, hs₂⟩ := mem_support_closeEval_bind.mp hx
      have h1 := hstep q s r s₁ hs₁
      exact (ih r (hcont r) s₁ hs₂).trans (by omega)

end Cslib.Crypto.Protocols.UC.Machine
