/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Defs
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Ring

/-!
# Clean-Salt Slice Reprogramming and Lazy/Overwrite Bridge for Salted Fiat-Shamir NIZK

Internal oracle-plumbing bridge rewriting `nizkZkRealLoop` and `nizkZkSimLoop` on any unfixed
salt `a` (where `(a, y)` is not in `O.fixed` for all `y`) into two-channel lazy vs.
overwrite handler executions of the shared interactive driver `nizkZkInteract`.
-/

namespace Cslib.Crypto.AIROM.SaltedNIZK

open Cslib.Crypto.Protocols Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

variable {Wit Stmt Com Chal Resp Salt State : Type}

private def plantSalt [DecidableEq Salt] (a : Salt) (H₀ : Salt × (Stmt × Com) → Chal)
    (f : Stmt × Com → Chal) : Salt × (Stmt × Com) → Chal :=
  fun (a', y) => if a' = a then f y else H₀ (a', y)

private theorem plantSalt_eq_extend [DecidableEq Salt] (a : Salt)
    (H₀ : Salt × (Stmt × Com) → Chal) (f : Stmt × Com → Chal) :
    Function.extend (fun y : Stmt × Com => (a, y)) f H₀ = plantSalt a H₀ f := by
  classical
  funext ⟨a', y'⟩
  by_cases h : a' = a
  · subst h
    have hinj : Function.Injective (fun y : Stmt × Com => (a', y)) := fun _ _ hy => by
      simpa using hy
    simp [plantSalt, hinj.extend_apply]
  · have hnot : ¬ ∃ y : Stmt × Com, (a, y) = (a', y') :=
      fun ⟨_, hy⟩ => h (congrArg Prod.fst hy).symm
    simp [plantSalt, h, Function.extend_apply' _ _ _ hnot]

private theorem toPMF_bind_plantSalt [Fintype Salt] [DecidableEq Salt] [Fintype Stmt]
    [DecidableEq Stmt] [Fintype Com] [DecidableEq Com] [Fintype Chal] [Nonempty Chal] {P : ℕ}
    (O : BitFixingOracle (Salt × (Stmt × Com)) Chal P) (a : Salt)
    (hfree : ∀ y : Stmt × Com, (a, y) ∉ O.fixed) {ε : Type}
    (g : (Salt × (Stmt × Com) → Chal) → PMF ε) :
    (O.toPMF.bind fun H₀ => (uniformOracle (Stmt × Com) Chal).bind fun f =>
      g (plantSalt a H₀ f)) = O.toPMF.bind g := by
  simpa only [plantSalt_eq_extend] using
    O.toPMF_bind_bind_extend (e := fun y : Stmt × Com => (a, y))
      (fun _ _ h => by simpa using h) hfree g

private noncomputable def translateSliceQuery [DecidableEq Salt] (a : Salt)
    (H₀ : Salt × (Stmt × Com) → Chal) :
    (q : Salt × (Stmt × Com)) →
      ProbOracleComp ((fun _ : Wit × Stmt => Option (Com × Resp)) ⊕ₒ
        fun _ : Stmt × Com => Chal) Chal
  | (a', y) =>
    if a' = a then ProbOracleComp.query (Sum.inr y)
    else pure (H₀ (a', y))

/-- Shared two-channel interactive driver for the clean-salt ZK bridge: forwards `a`-slice RO
queries to `.inr` and proof requests to `.inl`. -/
public noncomputable def nizkZkInteract [DecidableEq Salt] (a : Salt)
    (H₀ : Salt × (Stmt × Com) → Chal) (B : NizkZkOnline Salt Wit Stmt Com Chal Resp State) :
    ℕ → Option (State × Option (Com × Resp)) →
      ProbOracleComp ((fun _ : Wit × Stmt => Option (Com × Resp)) ⊕ₒ
        fun _ : Stmt × Com => Chal) Bool
  | 0, st => do
    match ← ProbOracleComp.simulate (translateSliceQuery a H₀) (B (a, st)) with
    | .done b => pure b
    | .prove _ _ _ => pure false
  | r' + 1, st => do
    match ← ProbOracleComp.simulate (translateSliceQuery a H₀) (B (a, st)) with
    | .done b => pure b
    | .prove w x st' => do
      let prf ← ProbOracleComp.query (Sum.inl (w, x))
      nizkZkInteract a H₀ B r' (some (st', prf))

private theorem isCostBounded_simulate_translate [DecidableEq Salt] (a : Salt)
    (H₀ : Salt × (Stmt × Com) → Chal) (cost' : (Wit × Stmt) ⊕ (Stmt × Com) → ℕ) (k : ℕ)
    (hcost : ∀ y : Stmt × Com, cost' (Sum.inr y) ≤ k) {α : Type}
    {p : ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal) α} {T : ℕ}
    (hp : p.IsQueryBounded T) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost')
      (ProbOracleComp.simulate (translateSliceQuery a H₀ (Wit := Wit) (Resp := Resp)) p)
      (k * T) := by
  induction hp with
  | pure v n => exact .pure v (k * n)
  | liftBind q cont n _ ih =>
    cases q with
    | inl m =>
      simp only [Sum.elim_inl, add_zero]
      change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost')
        (ProbOracleComp.simulate (translateSliceQuery a H₀)
          (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont)) (k * n)
      rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      simpa only [zero_add] using
        (ProbOracleComp.isCostBounded_sample cost' (ProbComp.unifFin m)).bind ih
    | inr q =>
      rcases q with ⟨a', y⟩
      simp only [Sum.elim_inr]
      change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost')
        (ProbOracleComp.simulate (translateSliceQuery a H₀)
          (ProbOracleComp.query (a', y) >>= cont)) (k * (n + 1))
      rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, translateSliceQuery]
      by_cases ha : a' = a
      · simp only [ha, ↓reduceIte]
        exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inr y))).bind ih).mono (by
          have := hcost y
          simp only [Sum.elim_inr] at *
          rw [Nat.mul_add, Nat.mul_one]
          omega)
      · simp only [ha, ↓reduceIte, pure_bind]
        exact (ih (H₀ (a', y))).mono (Nat.mul_le_mul_left k n.le_succ)

/-- `nizkZkInteract` makes at most `r` proof-channel (`.inl`) queries. -/
public theorem isCostBounded_inl_nizkZkInteract [DecidableEq Salt] (a : Salt)
    (H₀ : Salt × (Stmt × Com) → Chal)
    {B : NizkZkOnline Salt Wit Stmt Com Chal Resp State} {T : ℕ}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ r st, OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
        (nizkZkInteract a H₀ B r st) r
  | 0, st => by
    unfold nizkZkInteract
    have hs := isCostBounded_simulate_translate a H₀ (Wit := Wit) (Resp := Resp)
      (Sum.elim (fun _ => 1) (fun _ => 0)) 0 (fun _ => le_rfl) (hB (a, st))
    exact ((Nat.zero_mul T ▸ hs).bind fun act =>
      match act with | .done b => .pure b 0 | .prove _ _ _ => .pure false 0).mono
      (Nat.add_zero 0).le
  | r' + 1, st => by
    unfold nizkZkInteract
    have hs := isCostBounded_simulate_translate a H₀ (Wit := Wit) (Resp := Resp)
      (Sum.elim (fun _ => 1) (fun _ => 0)) 0 (fun _ => le_rfl) (hB (a, st))
    refine ((Nat.zero_mul T ▸ hs).bind fun act => ?_).mono (Nat.zero_add _).le
    cases act with
    | done b => exact .pure b (r' + 1)
    | prove w x st' =>
      change OracleComp.IsCostBounded _ (OracleComp.query (Sum.inr (Sum.inl (w, x))) >>= _) _
      simpa only [Sum.elim_inr, Sum.elim_inl, Nat.add_comm 1 r'] using
        (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1)
          (fun _ => 0))) (Sum.inr (Sum.inl (w, x)))).bind fun prf =>
            isCostBounded_inl_nizkZkInteract a H₀ hB r' (some (st', prf))

/-- `nizkZkInteract` makes at most `(r + 1) * T` random-oracle-channel (`.inr`) queries. -/
public theorem isCostBounded_inr_nizkZkInteract [DecidableEq Salt] (a : Salt)
    (H₀ : Salt × (Stmt × Com) → Chal)
    {B : NizkZkOnline Salt Wit Stmt Com Chal Resp State} {T : ℕ}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ r st, OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
        (nizkZkInteract a H₀ B r st) ((r + 1) * T)
  | 0, st => by
    unfold nizkZkInteract
    have hs := isCostBounded_simulate_translate a H₀ (Wit := Wit) (Resp := Resp)
      (Sum.elim (fun _ => 0) (fun _ => 1)) 1 (fun _ => le_rfl) (hB (a, st))
    refine ((Nat.one_mul T ▸ hs).bind (m := 0) fun act =>
      match act with | .done b => .pure b 0 | .prove _ _ _ => .pure false 0).mono (by simp)
  | r' + 1, st => by
    unfold nizkZkInteract
    have hs := isCostBounded_simulate_translate a H₀ (Wit := Wit) (Resp := Resp)
      (Sum.elim (fun _ => 0) (fun _ => 1)) 1 (fun _ => le_rfl) (hB (a, st))
    refine ((Nat.one_mul T ▸ hs).bind (m := (r' + 1) * T) fun act => ?_).mono (by
      have h : (r' + 1 + 1) * T = T + (r' + 1) * T := by ring
      omega)
    cases act with
    | done b => exact .pure b ((r' + 1) * T)
    | prove w x st' =>
      change OracleComp.IsCostBounded _ (OracleComp.query (Sum.inr (Sum.inl (w, x))) >>= _) _
      simpa only [Sum.elim_inr, Sum.elim_inl, zero_add] using
        (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
          (fun _ => 1))) (Sum.inr (Sum.inl (w, x)))).bind fun prf =>
            isCostBounded_inr_nizkZkInteract a H₀ hB r' (some (st', prf))

private noncomputable def sliceRealQuery [DecidableEq Salt] (a : Salt)
    (H₀ : Salt × (Stmt × Com) → Chal) :
    (Salt × (Stmt × Com)) → ProbOracleComp (fun _ : Stmt × Com => Chal) Chal
  | (a', y) => if a' = a then ProbOracleComp.query y else pure (H₀ (a', y))

private noncomputable def nizkZkRealSingle [DecidableEq Salt]
    (sp : SigmaProtocol Wit Stmt Com Chal Resp)
    (sampleCommit : Wit → Stmt → ProbComp (Com × sp.State))
    (valid : Wit → Stmt → Bool) (a : Salt) (H₀ : Salt × (Stmt × Com) → Chal)
    (B : NizkZkOnline Salt Wit Stmt Com Chal Resp State) :
    ℕ → Option (State × Option (Com × Resp)) → ProbOracleComp (fun _ : Stmt × Com => Chal) Bool
  | 0, st => do
    match ← ProbOracleComp.simulate (sliceRealQuery a H₀) (B (a, st)) with
    | .done b => pure b
    | .prove _ _ _ => pure false
  | r' + 1, st => do
    match ← ProbOracleComp.simulate (sliceRealQuery a H₀) (B (a, st)) with
    | .done b => pure b
    | .prove w x st' =>
      if valid w x then do
        let ts ← ProbOracleComp.sample (sampleCommit w x)
        let c ← ProbOracleComp.query (x, ts.1)
        nizkZkRealSingle sp sampleCommit valid a H₀ B r'
          (some (st', some (ts.1, sp.respond w x ts.2 c)))
      else
        nizkZkRealSingle sp sampleCommit valid a H₀ B r' (some (st', none))

private theorem run_sliceRealQuery_eq [DecidableEq Salt] (a : Salt)
    (H₀ : Salt × (Stmt × Com) → Chal) (f : Stmt × Com → Chal) :
    (fun q => (sliceRealQuery a H₀ q).run fun y => pure (f y)) =
      fun q => pure (plantSalt a H₀ f q) := funext fun ⟨a', y⟩ => by
  by_cases ha : a' = a
  · simp [sliceRealQuery, plantSalt, ha]
  · simp [sliceRealQuery, plantSalt, ha]

private theorem nizkZkRealLoop_run_plantSalt [DecidableEq Salt]
    (sp : SigmaProtocol Wit Stmt Com Chal Resp)
    (sampleCommit : Wit → Stmt → ProbComp (Com × sp.State))
    (valid : Wit → Stmt → Bool) (a : Salt) (H₀ : Salt × (Stmt × Com) → Chal)
    (f : Stmt × Com → Chal) (B : NizkZkOnline Salt Wit Stmt Com Chal Resp State) :
    ∀ r st,
      (nizkZkRealLoop sp sampleCommit valid a B r st).run (fun q => pure (plantSalt a H₀ f q)) =
        (nizkZkRealSingle sp sampleCommit valid a H₀ B r st).run (fun y => pure (f y))
  | 0, st => by
    unfold nizkZkRealLoop nizkZkRealSingle
    simp only [run_bind, run_simulate, run_sliceRealQuery_eq]
    exact congrArg (_ >>= ·) (funext fun act =>
      match act with | .done _ => rfl | .prove _ _ _ => rfl)
  | r' + 1, st => by
    unfold nizkZkRealLoop nizkZkRealSingle
    simp only [run_bind, run_simulate, run_sliceRealQuery_eq]
    refine congrArg (_ >>= ·) (funext fun act => ?_)
    cases act with
    | done b => rfl
    | prove w x st' =>
      by_cases hv : valid w x = true
      · simp only [hv, ↓reduceIte, run_bind, run_sample, run_query]
        refine congrArg (_ >>= ·) (funext fun ts => ?_)
        have hp : plantSalt a H₀ f (a, (x, ts.1)) = f (x, ts.1) := by
          simp [plantSalt]
        rw [hp, pure_bind]
        exact nizkZkRealLoop_run_plantSalt sp sampleCommit valid a H₀ f B r' _
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        exact nizkZkRealLoop_run_plantSalt sp sampleCommit valid a H₀ f B r' _

/-- Lazy-programming handler implementing the real NIZK prover on the `.inl` channel and a lazy RO
on `.inr`. -/
@[expose] public noncomputable def realLazyHandler [DecidableEq Stmt] [DecidableEq Com]
    [Fintype Chal] [Nonempty Chal]
    (sp : SigmaProtocol Wit Stmt Com Chal Resp) (valid : Wit → Stmt → Bool) :=
  RandomOracle.lazyProgramHandler (Reply := fun _ : Wit × Stmt => Option (Com × Resp))
    (PMF.uniformOfFintype Chal) (fun p => valid p.1 p.2)
    (fun _ _ _ => PMF.pure (none, ())) (fun p => sp.commit p.1 p.2)
    (fun p ts => (p.2, ts.1))
    (fun p ts c _ => (some (ts.1, sp.respond p.1 p.2 ts.2 c), ()))

private theorem runWith_sliceReal_eq [DecidableEq Salt] [DecidableEq Stmt] [DecidableEq Com]
    [Fintype Chal] [Nonempty Chal]
    (sp : SigmaProtocol Wit Stmt Com Chal Resp) (valid : Wit → Stmt → Bool)
    (a : Salt) (H₀ : Salt × (Stmt × Com) → Chal)
    (p : ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal)
      (NizkZkAction Wit Stmt State))
    (cache : List ((Stmt × Com) × Chal)) :
    ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype Chal)
        (ProbOracleComp.simulate (sliceRealQuery a H₀) p) cache =
      (ProbOracleComp.runWith (realLazyHandler sp valid)
          (ProbOracleComp.simulate (translateSliceQuery a H₀) p) (cache, ())).map
        (fun (act, c, _) => (act, c)) := by
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate]
  refine (ProbOracleComp.runWith_map_state _ _ (fun st : _ × Unit => st.1) (fun q st => ?_) p
    (cache, ())).symm
  rcases st with ⟨c, _⟩
  rcases q with ⟨a', y⟩
  by_cases ha : a' = a
  · simp only [translateSliceQuery, sliceRealQuery, ha, ↓reduceIte, ProbOracleComp.runWith_query,
      realLazyHandler, RandomOracle.lazyProgramHandler, PMF.map_comp, Function.comp_def]
    exact PMF.map_id _
  · simp [translateSliceQuery, sliceRealQuery, ha]

private theorem runWith_memoize_realSingle_eq [DecidableEq Salt] [DecidableEq Stmt]
    [DecidableEq Com] [Fintype Chal] [Nonempty Chal]
    (sp : SigmaProtocol Wit Stmt Com Chal Resp)
    {sampleCommit : Wit → Stmt → ProbComp (Com × sp.State)}
    (hcommit : sp.CommitRealizedBy sampleCommit) (valid : Wit → Stmt → Bool)
    (a : Salt) (H₀ : Salt × (Stmt × Com) → Chal)
    (B : NizkZkOnline Salt Wit Stmt Com Chal Resp State) :
    ∀ r st cache,
      ProbOracleComp.runWith (memoize fun _ : Stmt × Com => PMF.uniformOfFintype Chal)
          (nizkZkRealSingle sp sampleCommit valid a H₀ B r st) cache =
        (ProbOracleComp.runWith (realLazyHandler sp valid) (nizkZkInteract a H₀ B r st)
            (cache, ())).map
          (fun (b, c, _) => (b, c))
  | 0, st, cache => by
    unfold nizkZkRealSingle nizkZkInteract
    simp only [ProbOracleComp.runWith_bind, runWith_sliceReal_eq sp valid, PMF.bind_map,
      Function.comp_def, PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun p =>
      match p with
      | (.done _, _, _) => by simp [PMF.map]
      | (.prove _ _ _, _, _) => by simp [PMF.map])
  | r' + 1, st, cache => by
    unfold nizkZkRealSingle nizkZkInteract
    simp only [ProbOracleComp.runWith_bind, runWith_sliceReal_eq sp valid, PMF.bind_map,
      Function.comp_def, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun p => ?_)
    rcases p with ⟨act, c, u⟩
    cases act with
    | done b => simp [PMF.map]
    | prove w x st' =>
      simp only [ProbOracleComp.runWith_bind]
      by_cases hv : valid w x = true
      · simp only [hv, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          ProbOracleComp.runWith_query, PMF.bind_map, Function.comp_def, realLazyHandler,
          RandomOracle.lazyProgramHandler, ↓reduceDIte, PMF.monad_bind_eq_bind,
          PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, hcommit w x]
        refine congrArg (PMF.bind _) (funext fun ts => congrArg (PMF.bind _) (funext fun res => ?_))
        exact runWith_memoize_realSingle_eq sp hcommit valid a H₀ B r' _ res.2
      · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_query,
          realLazyHandler, RandomOracle.lazyProgramHandler, ↓reduceDIte, PMF.map, PMF.pure_bind,
          Function.comp_def]
        exact runWith_memoize_realSingle_eq sp hcommit valid a H₀ B r' _ c

private noncomputable def sliceSimQuery [DecidableEq Salt] [DecidableEq Stmt] [DecidableEq Com]
    (a : Salt) (H₀ : Salt × (Stmt × Com) → Chal) (tbl : List ((Stmt × Com) × Chal)) :
    (Salt × (Stmt × Com)) → ProbOracleComp (fun _ : Stmt × Com => Chal) Chal
  | (a', y) =>
    if a' = a then
      match tbl.lookup y with
      | some c => pure c
      | none => ProbOracleComp.query y
    else pure (H₀ (a', y))

private noncomputable def nizkZkSimSingle [DecidableEq Salt] [DecidableEq Stmt] [DecidableEq Com]
    [Fintype Chal] [Nonempty Chal]
    (valid : Wit → Stmt → Bool) (sim : Stmt → Chal → ProbComp (Com × Resp))
    (a : Salt) (H₀ : Salt × (Stmt × Com) → Chal)
    (B : NizkZkOnline Salt Wit Stmt Com Chal Resp State) :
    ℕ → Option (State × Option (Com × Resp)) → List ((Stmt × Com) × Chal) →
      ProbOracleComp (fun _ : Stmt × Com => Chal) Bool
  | 0, st, tbl => do
    match ← ProbOracleComp.simulate (sliceSimQuery a H₀ tbl) (B (a, st)) with
    | .done b => pure b
    | .prove _ _ _ => pure false
  | r' + 1, st, tbl => do
    match ← ProbOracleComp.simulate (sliceSimQuery a H₀ tbl) (B (a, st)) with
    | .done b => pure b
    | .prove w x st' =>
      if valid w x then do
        let c ← ProbOracleComp.sample ($ᵗ Chal)
        let prf ← ProbOracleComp.sample (sim x c)
        nizkZkSimSingle valid sim a H₀ B r' (some (st', some prf)) (((x, prf.1), c) :: tbl)
      else
        nizkZkSimSingle valid sim a H₀ B r' (some (st', none)) tbl

private theorem run_simulateState_progHandler_plantSalt [DecidableEq Salt] [DecidableEq Stmt]
    [DecidableEq Com] (a : Salt) (H₀ : Salt × (Stmt × Com) → Chal) (f : Stmt × Com → Chal)
    (p : ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal)
      (NizkZkAction Wit Stmt State))
    (tbl : List ((Stmt × Com) × Chal)) :
    ((simulateState (nizkZkProgHandler a) p).run tbl).run (fun q => pure (plantSalt a H₀ f q)) =
      (·, tbl) <$> (ProbOracleComp.simulate (sliceSimQuery a H₀ tbl) p).run
        (fun y => pure (f y)) := by
  induction p using ProbOracleComp.induction with
  | pure act => simp
  | sample_bind m cont ih =>
    simp only [simulateState_bind, simulateState_sample, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_sample, StateT.run_bind, StateT.run_lift, run_bind, run_sample,
      bind_assoc, pure_bind]
    exact congrArg (_ >>= ·) (funext fun i => by simpa [Functor.map_map] using ih i)
  | query_bind q cont ih =>
    rcases q with ⟨a', y⟩
    simp only [simulateState_bind, simulateState_query, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, StateT.run_bind, run_bind]
    by_cases ha : a' = a
    · cases hlu : tbl.lookup y with
      | some c =>
        dsimp only [StateT.run, nizkZkProgHandler, sliceSimQuery]
        simp only [ha, ↓reduceIte, hlu, run_pure, pure_bind]
        exact ih c
      | none =>
        have hp : plantSalt a H₀ f (a, y) = f y := by simp [plantSalt]
        dsimp only [StateT.run, nizkZkProgHandler, sliceSimQuery]
        simp only [ha, ↓reduceIte, hlu, run_bind, run_query, run_pure, pure_bind, hp]
        exact ih (f y)
    · have hp : plantSalt a H₀ f (a', y) = H₀ (a', y) := by simp [plantSalt, ha]
      dsimp only [StateT.run, nizkZkProgHandler, sliceSimQuery]
      simp only [ha, ↓reduceIte, run_bind, run_query, run_pure, pure_bind, hp]
      exact ih (H₀ (a', y))

private theorem nizkZkSimLoop_run_plantSalt [DecidableEq Salt] [DecidableEq Stmt] [DecidableEq Com]
    [Fintype Chal] [Nonempty Chal]
    (valid : Wit → Stmt → Bool) (sim : Stmt → Chal → ProbComp (Com × Resp))
    (a : Salt) (H₀ : Salt × (Stmt × Com) → Chal) (f : Stmt × Com → Chal)
    (B : NizkZkOnline Salt Wit Stmt Com Chal Resp State) :
    ∀ r st tbl,
      (nizkZkSimLoop valid sim a B r st tbl).run (fun q => pure (plantSalt a H₀ f q)) =
        (nizkZkSimSingle valid sim a H₀ B r st tbl).run (fun y => pure (f y))
  | 0, st, tbl => by
    unfold nizkZkSimLoop nizkZkSimSingle
    simp only [run_bind, run_simulateState_progHandler_plantSalt, bind_map_left]
    exact congrArg (_ >>= ·) (funext fun act =>
      match act with | .done _ => rfl | .prove _ _ _ => rfl)
  | r' + 1, st, tbl => by
    unfold nizkZkSimLoop nizkZkSimSingle
    simp only [run_bind, run_simulateState_progHandler_plantSalt, bind_map_left]
    refine congrArg (_ >>= ·) (funext fun act => ?_)
    cases act with
    | done b => rfl
    | prove w x st' =>
      by_cases hv : valid w x = true
      · simp only [hv, ↓reduceIte, run_bind, run_sample,
          nizkZkSimLoop_run_plantSalt valid sim a H₀ f B r']
      · simp only [hv, Bool.false_eq_true, ↓reduceIte,
          nizkZkSimLoop_run_plantSalt valid sim a H₀ f B r']

private def tblCache [DecidableEq Stmt] [DecidableEq Com]
    (tbl cache_ro : List ((Stmt × Com) × Chal)) :
    RandomOracle.Cache (fun _ : Stmt × Com => Chal) :=
  fun y => tbl.lookup y <|> cache_ro.lookup y

private theorem tblCache_cons [DecidableEq Stmt] [DecidableEq Com]
    (tbl cache_ro : List ((Stmt × Com) × Chal)) (y : Stmt × Com) (c : Chal) :
    tblCache ((y, c) :: tbl) cache_ro = Function.update (tblCache tbl cache_ro) y (some c) := by
  funext y'
  by_cases hy : y' = y
  · subst hy
    simp [tblCache, List.lookup]
  · have hbeq : (y' == y) = false := beq_false_of_ne hy
    simp [tblCache, List.lookup, hbeq, Function.update_of_ne hy]

private noncomputable def cacheSimHandler [DecidableEq Stmt] [DecidableEq Com]
    [Fintype Chal] [Nonempty Chal]
    (valid : Wit → Stmt → Bool) (sim : Stmt → Chal → ProbComp (Com × Resp)) :
    (q : (Wit × Stmt) ⊕ (Stmt × Com)) →
      StateT (RandomOracle.Cache (fun _ : Stmt × Com => Chal)) PMF
        (((fun _ : Wit × Stmt => Option (Com × Resp)) ⊕ₒ fun _ : Stmt × Com => Chal) q)
  | .inl (w, x) => fun cache =>
    if valid w x then do
      let c ← PMF.uniformOfFintype Chal
      let prf ← ProbComp.eval (sim x c)
      return (some prf, Function.update cache (x, prf.1) (some c))
    else PMF.pure (none, cache)
  | .inr y => RandomOracle.answer (fun _ => PMF.uniformOfFintype Chal) y

private theorem runWith_sliceSim_eq [DecidableEq Salt] [DecidableEq Stmt] [DecidableEq Com]
    [Fintype Chal] [Nonempty Chal]
    (valid : Wit → Stmt → Bool) (sim : Stmt → Chal → ProbComp (Com × Resp))
    (a : Salt) (H₀ : Salt × (Stmt × Com) → Chal)
    (p : ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal)
      (NizkZkAction Wit Stmt State))
    (tbl cache_ro : List ((Stmt × Com) × Chal)) :
    (ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype Chal)
        (ProbOracleComp.simulate (sliceSimQuery a H₀ tbl) p) cache_ro).map
        (fun (act, c) => (act, tblCache tbl c)) =
      ProbOracleComp.runWith (cacheSimHandler valid sim)
        (ProbOracleComp.simulate (translateSliceQuery a H₀) p) (tblCache tbl cache_ro) := by
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate]
  refine ProbOracleComp.runWith_map_state _ _ (tblCache tbl) (fun q c => ?_) p cache_ro
  rcases q with ⟨a', y⟩
  by_cases ha : a' = a
  · simp only [translateSliceQuery, sliceSimQuery, ha, ↓reduceIte]
    cases hlu : tbl.lookup y with
    | some v =>
      have htc : tblCache tbl c y = some v := by simp [tblCache, hlu]
      simp [ProbOracleComp.runWith_pure, ProbOracleComp.runWith_query, cacheSimHandler,
        RandomOracle.answer_of_some _ _ _ _ htc]
    | none =>
      simp only [ProbOracleComp.runWith_query, cacheSimHandler]
      cases hcl : c.lookup y with
      | some v =>
        have htc : tblCache tbl c y = some v := by simp [tblCache, hlu, hcl]
        simp [memoize, hcl, RandomOracle.answer_of_some _ _ _ _ htc, PMF.monad_pure_eq_pure]
      | none =>
        have htc : tblCache tbl c y = none := by simp [tblCache, hlu, hcl]
        simp only [memoize, hcl, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
          PMF.pure_bind, RandomOracle.answer_of_none _ _ _ htc, PMF.map, Function.comp_def]
        refine congrArg (PMF.bind _) (funext fun v => congrArg PMF.pure ?_)
        refine Prod.ext rfl (funext fun y' => ?_)
        by_cases hy : y' = y
        · subst hy
          simp [tblCache, hlu, List.lookup]
        · have hbeq : (y' == y) = false := beq_false_of_ne hy
          simp [tblCache, List.lookup, hbeq, Function.update_of_ne hy]
  · simp [translateSliceQuery, sliceSimQuery, ha]

private theorem runWith_memoize_simSingle_eq [DecidableEq Salt] [DecidableEq Stmt]
    [DecidableEq Com] [Fintype Chal] [Nonempty Chal]
    (valid : Wit → Stmt → Bool) (sim : Stmt → Chal → ProbComp (Com × Resp))
    (a : Salt) (H₀ : Salt × (Stmt × Com) → Chal)
    (B : NizkZkOnline Salt Wit Stmt Com Chal Resp State) :
    ∀ r st tbl cache_ro,
      (ProbOracleComp.runWith (memoize fun _ : Stmt × Com => PMF.uniformOfFintype Chal)
          (nizkZkSimSingle valid sim a H₀ B r st tbl) cache_ro).map Prod.fst =
        (ProbOracleComp.runWith (cacheSimHandler valid sim) (nizkZkInteract a H₀ B r st)
            (tblCache tbl cache_ro)).map Prod.fst
  | 0, st, tbl, cache_ro => by
    unfold nizkZkSimSingle nizkZkInteract
    simp only [ProbOracleComp.runWith_bind, PMF.map_bind]
    rw [← runWith_sliceSim_eq valid sim a H₀ (B (a, st)) tbl cache_ro]
    simp only [PMF.bind_map, Function.comp_def]
    exact congrArg (PMF.bind _) (funext fun p =>
      match p with
      | (.done _, _) => by simp [PMF.map]
      | (.prove _ _ _, _) => by simp [PMF.map])
  | r' + 1, st, tbl, cache_ro => by
    unfold nizkZkSimSingle nizkZkInteract
    simp only [ProbOracleComp.runWith_bind, PMF.map_bind]
    rw [← runWith_sliceSim_eq valid sim a H₀ (B (a, st)) tbl cache_ro]
    simp only [PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun p => ?_)
    rcases p with ⟨act, c⟩
    cases act with
    | done b => simp [PMF.map]
    | prove w x st' =>
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, cacheSimHandler]
      by_cases hv : valid w x = true
      · simp only [hv, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          PMF.bind_map, Function.comp_def, ProbComp.eval_uniform, PMF.monad_bind_eq_bind,
          PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun ch => congrArg (PMF.bind _) (funext fun prf => ?_))
        rw [← tblCache_cons tbl c (x, prf.1) ch]
        exact runWith_memoize_simSingle_eq valid sim a H₀ B r' _ (((x, prf.1), ch) :: tbl) c
      · simp only [hv, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
        exact runWith_memoize_simSingle_eq valid sim a H₀ B r' _ tbl c

/-- Overwrite-programming handler implementing the witness-reparameterized simulator on the `.inl`
channel and a lazy RO on `.inr`. -/
@[expose] public noncomputable def simOverwriteHandler [DecidableEq Stmt] [DecidableEq Com]
    [Fintype Chal] [Nonempty Chal]
    (sp : SigmaProtocol Wit Stmt Com Chal Resp) (valid : Wit → Stmt → Bool) :=
  RandomOracle.overwriteProgramHandler (Reply := fun _ : Wit × Stmt => Option (Com × Resp))
    (PMF.uniformOfFintype Chal) (fun p => valid p.1 p.2)
    (fun _ _ _ => PMF.pure (none, ())) (fun p => sp.commit p.1 p.2)
    (fun p ts => (p.2, ts.1))
    (fun p ts c _ => (some (ts.1, sp.respond p.1 p.2 ts.2 c), ()))

private theorem runWith_overwrite_eq_cacheSim [DecidableEq Salt] [DecidableEq Stmt]
    [DecidableEq Com] [Fintype Chal] [Nonempty Chal]
    {sp : SigmaProtocol Wit Stmt Com Chal Resp} {R : Wit → Stmt → Prop}
    {valid : Wit → Stmt → Bool} (hvalid : ∀ w x, valid w x = true → R w x)
    {simulate : Stmt → Chal → PMF (Com × Resp)} (hHVZK : sp.SpecialHVZK R simulate)
    {sim : Stmt → Chal → ProbComp (Com × Resp)}
    (hsim : ∀ x c, ProbComp.eval (sim x c) = simulate x c)
    (a : Salt) (H₀ : Salt × (Stmt × Com) → Chal)
    (B : NizkZkOnline Salt Wit Stmt Com Chal Resp State) (r : ℕ) :
    (ProbOracleComp.runWith (simOverwriteHandler sp valid) (nizkZkInteract a H₀ B r none)
        ([], ())).map (fun (b, st) => (b, RandomOracle.ofList st.1)) =
      ProbOracleComp.runWith (cacheSimHandler valid sim) (nizkZkInteract a H₀ B r none)
        (fun _ => none) := by
  refine ProbOracleComp.runWith_map_state _ _
    (fun st : List ((Stmt × Com) × Chal) × Unit => RandomOracle.ofList st.1)
    (fun q st => ?_) (nizkZkInteract a H₀ B r none) ([], ())
  rcases st with ⟨cache, _⟩
  rcases q with ⟨w, x⟩ | y
  · by_cases hv : valid w x = true
    · simp only [simOverwriteHandler, RandomOracle.overwriteProgramHandler, cacheSimHandler, hv,
        ↓reduceDIte, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map,
        PMF.bind_bind, PMF.pure_bind, Function.comp_def, hsim]
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun c => ?_)
      have htr := hHVZK.transcript_eq w x (hvalid w x hv) c
      have hmap := congrArg (PMF.bind · fun prf =>
        PMF.pure (some prf, Function.update (RandomOracle.ofList cache) (x, prf.1) (some c))) htr
      rw [SigmaProtocol.transcript, PMF.bind_map, Function.comp_def] at hmap
      rw [hmap]
      refine congrArg (PMF.bind _) (funext fun ts => congrArg PMF.pure ?_)
      refine Prod.ext rfl (funext fun y' => ?_)
      by_cases hy : y' = (x, ts.1)
      · subst hy
        simp [RandomOracle.ofList, List.lookup]
      · have hbeq : (y' == (x, ts.1)) = false := beq_false_of_ne hy
        simp [RandomOracle.ofList, List.lookup, hbeq, Function.update_of_ne hy]
    · simp [simOverwriteHandler, RandomOracle.overwriteProgramHandler, cacheSimHandler, hv]
  · simp only [simOverwriteHandler, RandomOracle.overwriteProgramHandler, cacheSimHandler]
    cases hcl : cache.lookup y with
    | some c =>
      have ho : RandomOracle.ofList cache y = some c := by simp [RandomOracle.ofList, hcl]
      simp [memoize, hcl, RandomOracle.answer_of_some _ _ _ _ ho, PMF.monad_pure_eq_pure]
    | none =>
      have ho : RandomOracle.ofList cache y = none := by simp [RandomOracle.ofList, hcl]
      simp only [memoize, hcl, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
        PMF.pure_bind, RandomOracle.answer_of_none _ _ _ ho, PMF.map, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun c => congrArg PMF.pure ?_)
      refine Prod.ext rfl (funext fun y' => ?_)
      by_cases hy : y' = y
      · subst hy
        simp [RandomOracle.ofList, List.lookup]
      · have hbeq : (y' == y) = false := beq_false_of_ne hy
        simp [RandomOracle.ofList, List.lookup, hbeq, Function.update_of_ne hy]

/-- Clean-salt rewrite of `nizkZkRealLoop` into `realLazyHandler` running on `nizkZkInteract`. -/
public theorem evalAgainstOracle_realLoop_eq [Fintype Salt] [DecidableEq Salt] [Fintype Stmt]
    [DecidableEq Stmt] [Fintype Com] [DecidableEq Com] [Fintype Chal] [Nonempty Chal] {P q : ℕ}
    (sp : SigmaProtocol Wit Stmt Com Chal Resp)
    {sampleCommit : Wit → Stmt → ProbComp (Com × sp.State)}
    (hcommit : sp.CommitRealizedBy sampleCommit) (valid : Wit → Stmt → Bool)
    (O : BitFixingOracle (Salt × (Stmt × Com)) Chal P)
    (B : NizkZkOnline Salt Wit Stmt Com Chal Resp State) (a : Salt)
    (hfree : ∀ y : Stmt × Com, (a, y) ∉ O.fixed) :
    evalAgainstOracle O.toPMF (nizkZkRealLoop sp sampleCommit valid a B q none) =
      O.toPMF.bind fun H₀ =>
        (ProbOracleComp.runWith (realLazyHandler sp valid) (nizkZkInteract a H₀ B q none)
          ([], ())).map Prod.fst := by
  rw [evalAgainstOracle, ← toPMF_bind_plantSalt O a hfree]
  refine congrArg (PMF.bind O.toPMF) (funext fun H₀ => ?_)
  simp_rw [nizkZkRealLoop_run_plantSalt sp sampleCommit valid a H₀ _ B q none]
  have hm := RandomOracle.interpret_prob_eq_memoize
    (fun _ : Stmt × Com => PMF.uniformOfFintype Chal)
    (nizkZkRealSingle sp sampleCommit valid a H₀ B q none)
  simp only [PMF.pi_uniformOfFintype, ProbOracleComp.interpret_pure_eq_eval_run,
    PMF.monad_bind_eq_bind] at hm
  rw [uniformOracle, hm, runWith_memoize_realSingle_eq sp hcommit valid a H₀ B q none [],
    PMF.map_comp]
  rfl

/-- Clean-salt rewrite of `nizkZkSimLoop` into `simOverwriteHandler` running on `nizkZkInteract`. -/
public theorem evalAgainstOracle_simLoop_eq [Fintype Salt] [DecidableEq Salt] [Fintype Stmt]
    [DecidableEq Stmt] [Fintype Com] [DecidableEq Com] [Fintype Chal] [Nonempty Chal] {P q : ℕ}
    {sp : SigmaProtocol Wit Stmt Com Chal Resp} {R : Wit → Stmt → Prop}
    {valid : Wit → Stmt → Bool} (hvalid : ∀ w x, valid w x = true → R w x)
    {simulate : Stmt → Chal → PMF (Com × Resp)} (hHVZK : sp.SpecialHVZK R simulate)
    {sim : Stmt → Chal → ProbComp (Com × Resp)}
    (hsim : ∀ x c, ProbComp.eval (sim x c) = simulate x c)
    (O : BitFixingOracle (Salt × (Stmt × Com)) Chal P)
    (B : NizkZkOnline Salt Wit Stmt Com Chal Resp State) (a : Salt)
    (hfree : ∀ y : Stmt × Com, (a, y) ∉ O.fixed) :
    evalAgainstOracle O.toPMF (nizkZkSimLoop valid sim a B q none []) =
      O.toPMF.bind fun H₀ =>
        (ProbOracleComp.runWith (simOverwriteHandler sp valid) (nizkZkInteract a H₀ B q none)
          ([], ())).map Prod.fst := by
  rw [evalAgainstOracle, ← toPMF_bind_plantSalt O a hfree]
  refine congrArg (PMF.bind O.toPMF) (funext fun H₀ => ?_)
  simp_rw [nizkZkSimLoop_run_plantSalt valid sim a H₀ _ B q none []]
  have hm := RandomOracle.interpret_prob_eq_memoize
    (fun _ : Stmt × Com => PMF.uniformOfFintype Chal) (nizkZkSimSingle valid sim a H₀ B q none [])
  simp only [PMF.pi_uniformOfFintype, ProbOracleComp.interpret_pure_eq_eval_run,
    PMF.monad_bind_eq_bind] at hm
  rw [uniformOracle, hm]
  have hsim1 := runWith_memoize_simSingle_eq valid sim a H₀ B q none [] []
  have hsim2 := congrArg (PMF.map Prod.fst)
    (runWith_overwrite_eq_cacheSim hvalid hHVZK hsim a H₀ B q)
  simp only [PMF.map_comp, Function.comp_def] at hsim2
  have htc : tblCache ([] : List ((Stmt × Com) × Chal)) [] = fun _ => none := funext fun _ => rfl
  exact ((htc ▸ hsim1).trans hsim2.symm)

end Cslib.Crypto.AIROM.SaltedNIZK
