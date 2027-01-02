/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Linking
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Two independent sessions driven by one program

A program over `E1 + E2` talks to two closed machines `M1` (exporting `E1`) and `M2` (exporting
`E2`) that share no state and no coins. This module gives the joint law of such a run and shows that
it does not matter which of the two machines the caller runs internally.

This is the machine-level form of the "simulate one side in your head" step that plain-model
impossibility proofs use: a distinguisher facing `M1` may run `M2` internally
(`absorbRight`), and a distinguisher facing `M2` may run `M1` internally (`absorbLeft`), and both
see the same joint law `splitEval`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Machine.absorbRight`,
  `Cslib.Crypto.Protocols.UC.Machine.absorbLeft`: run one closed machine internally and forward the
  other interface.
* `Cslib.Crypto.Protocols.UC.Machine.splitEval`, `Cslib.Crypto.Protocols.UC.Machine.splitRun`: joint
  law of a program against two independent closed machines, from fixed and from fresh states.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.splitEval_bind`,
  `Cslib.Crypto.Protocols.UC.Machine.splitEval_query_inl_bind`,
  `Cslib.Crypto.Protocols.UC.Machine.splitEval_query_inr_bind`: sequencing, and a query as one
  activation of the machine that exports it.
* `Cslib.Crypto.Protocols.UC.Machine.eval_run_link_absorbRight`,
  `Cslib.Crypto.Protocols.UC.Machine.eval_run_link_absorbLeft`: both placements have law `splitRun`.
* `Cslib.Crypto.Protocols.UC.Machine.isQueryBounded_link_absorbRight`,
  `Cslib.Crypto.Protocols.UC.Machine.isQueryBounded_link_absorbLeft`: call budgets of the caller
  after it has absorbed one of the machines.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Machine

open Cslib.Probability

variable {ι₁ ι₂ α β : Type} {E₁ : ι₁ → Type} {E₂ : ι₂ → Type}

/-- Forward every query of the left interface `E1` and answer the right interface `E2` by the
closed machine `M`, run internally with private coins. -/
abbrev absorbRight (E₁ : ι₁ → Type) (M : Machine OracleSpec.empty E₂) :
    Machine E₁ (E₁ ⊕ₒ E₂) where
  State := M.State
  init := M.init
  handle
    | .inl q => StateT.lift (ProbOracleComp.query q)
    | .inr q => fun s => ProbOracleComp.sample (closeProgram ((M.handle q).run s))

/-- Forward every query of the right interface `E2` and answer the left interface `E1` by the
closed machine `M`, run internally with private coins. -/
abbrev absorbLeft (E₂ : ι₂ → Type) (M : Machine OracleSpec.empty E₁) :
    Machine E₂ (E₁ ⊕ₒ E₂) where
  State := M.State
  init := M.init
  handle
    | .inl q => fun s => ProbOracleComp.sample (closeProgram ((M.handle q).run s))
    | .inr q => StateT.lift (ProbOracleComp.query q)

/-- One activation of two closed machines run side by side: a query to one interface updates only
the state of the machine exporting it. -/
@[expose] noncomputable def splitStep (M₁ : Machine OracleSpec.empty E₁)
    (M₂ : Machine OracleSpec.empty E₂) :
    (q : ι₁ ⊕ ι₂) → StateT (M₁.State × M₂.State) PMF ((E₁ ⊕ₒ E₂) q)
  | .inl q => fun s => (closeEval ((M₁.handle q).run s.1)).map fun x => (x.1, (x.2, s.2))
  | .inr q => fun s => (closeEval ((M₂.handle q).run s.2)).map fun x => (x.1, (s.1, x.2))

/-- Joint law of the result and both final states of a program run against two independent closed
machines from fixed initial states. -/
@[expose] noncomputable def splitEval (M₁ : Machine OracleSpec.empty E₁)
    (M₂ : Machine OracleSpec.empty E₂) (program : ProbOracleComp (E₁ ⊕ₒ E₂) α)
    (s : M₁.State × M₂.State) : PMF (α × (M₁.State × M₂.State)) :=
  ProbOracleComp.runWith (splitStep M₁ M₂) program s

/-- Law of the result of a program run against two independent closed machines with independently
sampled initial states. -/
@[expose] noncomputable def splitRun (M₁ : Machine OracleSpec.empty E₁)
    (M₂ : Machine OracleSpec.empty E₂) (program : ProbOracleComp (E₁ ⊕ₒ E₂) α) : PMF α :=
  M₁.init.eval.bind fun s₁ => M₂.init.eval.bind fun s₂ =>
    (splitEval M₁ M₂ program (s₁, s₂)).map Prod.fst

/-- A query to the left interface is one activation of the left machine. -/
theorem splitEval_query_inl_bind (M₁ : Machine OracleSpec.empty E₁)
    (M₂ : Machine OracleSpec.empty E₂) (q : ι₁) (next : E₁ q → ProbOracleComp (E₁ ⊕ₒ E₂) α)
    (s₁ : M₁.State) (s₂ : M₂.State) :
    splitEval M₁ M₂ (ProbOracleComp.query (spec := E₁ ⊕ₒ E₂) (.inl q) >>= next) (s₁, s₂) =
      (closeEval ((M₁.handle q).run s₁)).bind fun x => splitEval M₁ M₂ (next x.1) (x.2, s₂) := by
  rw [splitEval, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, splitStep, PMF.bind_map]
  rfl

/-- A query to the right interface is one activation of the right machine. -/
theorem splitEval_query_inr_bind (M₁ : Machine OracleSpec.empty E₁)
    (M₂ : Machine OracleSpec.empty E₂) (q : ι₂) (next : E₂ q → ProbOracleComp (E₁ ⊕ₒ E₂) α)
    (s₁ : M₁.State) (s₂ : M₂.State) :
    splitEval M₁ M₂ (ProbOracleComp.query (spec := E₁ ⊕ₒ E₂) (.inr q) >>= next) (s₁, s₂) =
      (closeEval ((M₂.handle q).run s₂)).bind fun x => splitEval M₁ M₂ (next x.1) (s₁, x.2) := by
  rw [splitEval, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, splitStep, PMF.bind_map]
  rfl

/-- Sequencing runs the continuation from the two states that the first program reached. -/
theorem splitEval_bind (M₁ : Machine OracleSpec.empty E₁) (M₂ : Machine OracleSpec.empty E₂)
    (program : ProbOracleComp (E₁ ⊕ₒ E₂) α) (next : α → ProbOracleComp (E₁ ⊕ₒ E₂) β)
    (s : M₁.State × M₂.State) :
    splitEval M₁ M₂ (program >>= next) s =
      (splitEval M₁ M₂ program s).bind fun x => splitEval M₁ M₂ (next x.1) x.2 :=
  ProbOracleComp.runWith_bind _ _ _ _

/-- Running `M2` internally and then facing `M1` has the joint law `splitEval`. -/
theorem closeEval_runFrom_absorbRight (M₁ : Machine OracleSpec.empty E₁)
    (M₂ : Machine OracleSpec.empty E₂) (program : ProbOracleComp (E₁ ⊕ₒ E₂) α)
    (s₁ : M₁.State) (s₂ : M₂.State) :
    closeEval (M₁.runFrom ((absorbRight E₁ M₂).runFrom program s₂) s₁) =
      (splitEval M₁ M₂ program (s₁, s₂)).map fun (a, t₁, t₂) => ((a, t₂), t₁) := by
  unfold splitEval
  induction program using OracleComp.induction generalizing s₁ s₂ with
  | pure a =>
    simp only [runFrom_pure, closeEval_pure, ProbOracleComp.runWith_pure, PMF.pure_map]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    rcases q with k | q | q
    · change closeEval (M₁.runFrom ((absorbRight E₁ M₂).runFrom
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) s₂) s₁) =
        (ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) _).map _
      rw [runFrom_sample_bind, closeEval_runFrom_sample_bind, ProbOracleComp.runWith_sample_bind,
        PMF.map_bind]
      exact congrArg _ (funext fun a => ih a s₁ s₂)
    · change closeEval (M₁.runFrom ((absorbRight E₁ M₂).runFrom
        (ProbOracleComp.query (spec := E₁ ⊕ₒ E₂) (.inl q) >>= cont) s₂) s₁) =
        (ProbOracleComp.runWith _ (ProbOracleComp.query (spec := E₁ ⊕ₒ E₂) (.inl q) >>= cont)
          _).map _
      rw [runFrom_bind, runFrom_query, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      simp only [absorbRight, StateT.run_lift, splitStep, PMF.map_bind, PMF.bind_map]
      uc_norm
      exact congrArg _ (funext fun x => ih x.1 x.2 s₂)
    · change closeEval (M₁.runFrom ((absorbRight E₁ M₂).runFrom
        (ProbOracleComp.query (spec := E₁ ⊕ₒ E₂) (.inr q) >>= cont) s₂) s₁) =
        (ProbOracleComp.runWith _ (ProbOracleComp.query (spec := E₁ ⊕ₒ E₂) (.inr q) >>= cont)
          _).map _
      rw [runFrom_bind, runFrom_query, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      simp only [splitStep, PMF.map_bind, PMF.bind_map]
      erw [closeEval_runFrom_sample_bind]
      exact congrArg _ (funext fun x => ih x.1 s₁ x.2)

/-- Running `M1` internally and then facing `M2` has the joint law `splitEval`. -/
theorem closeEval_runFrom_absorbLeft (M₁ : Machine OracleSpec.empty E₁)
    (M₂ : Machine OracleSpec.empty E₂) (program : ProbOracleComp (E₁ ⊕ₒ E₂) α)
    (s₁ : M₁.State) (s₂ : M₂.State) :
    closeEval (M₂.runFrom ((absorbLeft E₂ M₁).runFrom program s₁) s₂) =
      (splitEval M₁ M₂ program (s₁, s₂)).map (Equiv.prodAssoc _ _ _).symm := by
  unfold splitEval
  induction program using OracleComp.induction generalizing s₁ s₂ with
  | pure a =>
    simp only [runFrom_pure, closeEval_pure, ProbOracleComp.runWith_pure, PMF.pure_map,
      Equiv.prodAssoc_symm_apply]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    rcases q with k | q | q
    · change closeEval (M₂.runFrom ((absorbLeft E₂ M₁).runFrom
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) s₁) s₂) =
        (ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) _).map _
      rw [runFrom_sample_bind, closeEval_runFrom_sample_bind, ProbOracleComp.runWith_sample_bind,
        PMF.map_bind]
      exact congrArg _ (funext fun a => ih a s₁ s₂)
    · change closeEval (M₂.runFrom ((absorbLeft E₂ M₁).runFrom
        (ProbOracleComp.query (spec := E₁ ⊕ₒ E₂) (.inl q) >>= cont) s₁) s₂) =
        (ProbOracleComp.runWith _ (ProbOracleComp.query (spec := E₁ ⊕ₒ E₂) (.inl q) >>= cont)
          _).map _
      rw [runFrom_bind, runFrom_query, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      simp only [splitStep, PMF.map_bind, PMF.bind_map]
      erw [closeEval_runFrom_sample_bind]
      exact congrArg _ (funext fun x => ih x.1 x.2 s₂)
    · change closeEval (M₂.runFrom ((absorbLeft E₂ M₁).runFrom
        (ProbOracleComp.query (spec := E₁ ⊕ₒ E₂) (.inr q) >>= cont) s₁) s₂) =
        (ProbOracleComp.runWith _ (ProbOracleComp.query (spec := E₁ ⊕ₒ E₂) (.inr q) >>= cont)
          _).map _
      rw [runFrom_bind, runFrom_query, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      simp only [absorbLeft, StateT.run_lift, splitStep, PMF.map_bind, PMF.bind_map]
      uc_norm
      exact congrArg _ (funext fun x => ih x.1 s₁ x.2)

/-- A caller that faces `M1` and runs `M2` internally outputs with law `splitRun M1 M2`. -/
theorem eval_run_link_absorbRight (M₁ : Machine OracleSpec.empty E₁)
    (M₂ : Machine OracleSpec.empty E₂) (program : ProbOracleComp (E₁ ⊕ₒ E₂) α) :
    (M₁.run ((absorbRight E₁ M₂).link program)).eval = splitRun M₁ M₂ program := by
  rw [eval_run_eq_bind_closeEval]
  refine congrArg _ (funext fun s₁ => ?_)
  rw [link, closeEval_runFrom_sample_bind, PMF.map_bind]
  refine congrArg _ (funext fun s₂ => ?_)
  rw [runFrom_map, closeEval_map, closeEval_runFrom_absorbRight, PMF.map_comp, PMF.map_comp]
  rfl

/-- A caller that faces `M2` and runs `M1` internally outputs with law `splitRun M1 M2`. -/
theorem eval_run_link_absorbLeft (M₁ : Machine OracleSpec.empty E₁)
    (M₂ : Machine OracleSpec.empty E₂) (program : ProbOracleComp (E₁ ⊕ₒ E₂) α) :
    (M₂.run ((absorbLeft E₂ M₁).link program)).eval = splitRun M₁ M₂ program := by
  rw [eval_run_eq_bind_closeEval, splitRun, PMF.bind_comm]
  refine congrArg _ (funext fun s₂ => ?_)
  rw [link, closeEval_runFrom_sample_bind, PMF.map_bind]
  refine congrArg _ (funext fun s₁ => ?_)
  rw [runFrom_map, closeEval_map, closeEval_runFrom_absorbLeft, PMF.map_comp, PMF.map_comp]
  rfl

/-! ### Exchanging and staging the absorbed machine -/

/-- Exchange the two interfaces of a program. -/
@[expose] def swapProgram (program : ProbOracleComp (E₁ ⊕ₒ E₂) α) :
    ProbOracleComp (E₂ ⊕ₒ E₁) α :=
  ProbOracleComp.simulate (fun
    | .inl q => ProbOracleComp.query (spec := E₂ ⊕ₒ E₁) (.inr q)
    | .inr q => ProbOracleComp.query (spec := E₂ ⊕ₒ E₁) (.inl q)) program

/-- Absorbing the left machine is absorbing it on the right after exchanging the interfaces. -/
private theorem runFrom_absorbLeft_eq_swap (M : Machine OracleSpec.empty E₁)
    (program : ProbOracleComp (E₁ ⊕ₒ E₂) α) (s : M.State) :
    (absorbLeft E₂ M).runFrom program s = (absorbRight E₂ M).runFrom (swapProgram program) s := by
  unfold swapProgram
  induction program using OracleComp.induction generalizing s with
  | pure a =>
    exact (congrArg ((absorbRight E₂ M).runFrom · s) (ProbOracleComp.simulate_pure _ a)).symm
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.simulate_bind, runFrom_bind, runFrom_bind]
    rcases q with k | q | q
    · change (absorbLeft E₂ M).runFrom (ProbOracleComp.sample (ProbComp.unifFin k)) s >>= _ =
        (absorbRight E₂ M).runFrom (ProbOracleComp.simulate _
          (ProbOracleComp.sample (ProbComp.unifFin k))) s >>= _
      rw [ProbOracleComp.simulate_sample, runFrom_sample, runFrom_sample, bind_map_left,
        bind_map_left]
      exact bind_congr fun a => ih a s
    · change (absorbLeft E₂ M).runFrom (ProbOracleComp.query (spec := E₁ ⊕ₒ E₂) (.inl q)) s >>= _ =
        (absorbRight E₂ M).runFrom (ProbOracleComp.simulate _
          (ProbOracleComp.query (spec := E₁ ⊕ₒ E₂) (.inl q))) s >>= _
      rw [ProbOracleComp.simulate_query, runFrom_query, runFrom_query]
      exact bind_congr fun x => ih x.1 x.2
    · change (absorbLeft E₂ M).runFrom (ProbOracleComp.query (spec := E₁ ⊕ₒ E₂) (.inr q)) s >>= _ =
        (absorbRight E₂ M).runFrom (ProbOracleComp.simulate _
          (ProbOracleComp.query (spec := E₁ ⊕ₒ E₂) (.inr q))) s >>= _
      rw [ProbOracleComp.simulate_query, runFrom_query, runFrom_query]
      exact bind_congr fun x => ih x.1 x.2

/-- Absorbing the left machine is absorbing it on the right after exchanging the interfaces. -/
theorem link_absorbLeft_eq_swap (M : Machine OracleSpec.empty E₁)
    (program : ProbOracleComp (E₁ ⊕ₒ E₂) α) :
    (absorbLeft E₂ M).link program = (absorbRight E₂ M).link (swapProgram program) := by
  simp only [link, runFrom_absorbLeft_eq_swap]

/-- Running a right-port program against an absorbed machine is running it privately. -/
private theorem runFrom_absorbRight_liftRightProgram (M : Machine OracleSpec.empty E₂)
    (program : ProbOracleComp E₂ α) (s : M.State) :
    (absorbRight E₁ M).runFrom (liftRightProgram E₁ program) s =
      ProbOracleComp.sample (closeProgram (M.runFrom program s)) := by
  induction program using OracleComp.induction generalizing s with
  | pure a => rfl
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, liftRightProgram_bind, runFrom_bind, runFrom_bind,
      closeProgram_bind, ProbOracleComp.sample_bind]
    rcases q with k | q
    · change (absorbRight E₁ M).runFrom (liftRightProgram E₁
          (ProbOracleComp.sample (ProbComp.unifFin k))) s >>= _ =
        ProbOracleComp.sample (closeProgram (M.runFrom
          (ProbOracleComp.sample (ProbComp.unifFin k)) s)) >>= _
      rw [liftRightProgram_sample, runFrom_sample, runFrom_sample, closeProgram_map,
        closeProgram_sample, ProbOracleComp.sample_map, bind_map_left, bind_map_left]
      exact bind_congr fun a => ih a s
    · change (absorbRight E₁ M).runFrom (liftRightProgram E₁
          (ProbOracleComp.query (spec := E₂) q)) s >>= _ =
        ProbOracleComp.sample (closeProgram (M.runFrom
          (ProbOracleComp.query (spec := E₂) q) s)) >>= _
      rw [liftRightProgram_query, runFrom_query, runFrom_query]
      exact bind_congr fun x => ih x.1 x.2

/-- Absorbing a composition can be staged: first run the outer machine internally, then absorb the
inner one. -/
theorem link_absorbRight_comp {ιJ : Type} {J : ιJ → Type} (A : Machine J E₂)
    (P : Machine OracleSpec.empty J) (program : ProbOracleComp (E₁ ⊕ₒ E₂) α) :
    (absorbRight E₁ (A.comp P)).link program =
      (absorbRight E₁ P).link ((liftRight E₁ A).link program) := by
  rw [← link_comp]
  congr 1
  simp only [absorbRight, liftRight, Machine.comp]
  congr 1 with q s : 2
  rcases q with q | q
  · dsimp only
    simp only [StateT.lift, StateT.run, bind_pure_comp]
    erw [Machine.runFrom_map, Machine.runFrom_query]
    simp only [StateT.lift, StateT.run, bind_pure_comp, Functor.map_map]
    rfl
  · change ProbOracleComp.sample (closeProgram
        (Equiv.prodAssoc _ _ _ <$> P.runFrom ((A.handle q).run s.1) s.2)) =
      Equiv.prodAssoc _ _ _ <$> (absorbRight E₁ P).runFrom
        (liftRightProgram E₁ ((A.handle q).run s.1)) s.2
    rw [runFrom_absorbRight_liftRightProgram, closeProgram_map, ProbOracleComp.sample_map]

/-- Forwarding costs one call and an internal activation of `M` costs its own private samples. -/
theorem isQueryBounded_link_absorbRight {M : Machine OracleSpec.empty E₂} {t m : ℕ}
    (hM : M.IsBounded t) {program : ProbOracleComp (E₁ ⊕ₒ E₂) α}
    (h : OracleComp.IsQueryBounded program m) :
    OracleComp.IsQueryBounded ((absorbRight E₁ M).link program) (t + m * max t 1) := by
  refine (isQueryBounded_sample hM.1).bind fun s => (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
  have hstep (q) (s) : OracleComp.IsQueryBounded (((absorbRight E₁ M).handle q).run s)
      (max t 1) := by
    rcases q with q | q
    · change OracleComp.IsQueryBounded ((fun a => (a, s)) <$> ProbOracleComp.query q) _
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.IsCostBounded.query _).mono (le_max_right _ _))
    · exact (isQueryBounded_sample (isQueryBounded_closeProgram (hM.2 q s))).mono (le_max_left _ _)
  simpa using isQueryBounded_runFrom_max hstep h s

/-- Forwarding costs one call and an internal activation of `M` costs its own private samples. -/
theorem isQueryBounded_link_absorbLeft {M : Machine OracleSpec.empty E₁} {t m : ℕ}
    (hM : M.IsBounded t) {program : ProbOracleComp (E₁ ⊕ₒ E₂) α}
    (h : OracleComp.IsQueryBounded program m) :
    OracleComp.IsQueryBounded ((absorbLeft E₂ M).link program) (t + m * max t 1) := by
  refine (isQueryBounded_sample hM.1).bind fun s => (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
  have hstep (q) (s) : OracleComp.IsQueryBounded (((absorbLeft E₂ M).handle q).run s)
      (max t 1) := by
    rcases q with q | q
    · exact (isQueryBounded_sample (isQueryBounded_closeProgram (hM.2 q s))).mono (le_max_left _ _)
    · change OracleComp.IsQueryBounded ((fun a => (a, s)) <$> ProbOracleComp.query q) _
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.IsCostBounded.query _).mono (le_max_right _ _))
  simpa using isQueryBounded_runFrom_max hstep h s

end Cslib.Crypto.Protocols.UC.Machine
