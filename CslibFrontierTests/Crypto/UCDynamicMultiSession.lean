/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann, Jonathan Katz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann, Jonathan Katz
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfDolevStrongExecCut
import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSession
import CslibFrontier.Crypto.Protocols.UC.HetMultiSessionConcrete
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Set.Finite.List

/-!
# UC dynamic and heterogeneous multi-session tests
-/

set_option linter.privateModule false

/-!
## Tests for Dynamic-SID Multi-Session UC Composition

Concrete witnesses over an infinite session identifier type `SID = ℕ` exercising
`Cslib.Crypto.Protocols.SSP.ParFinLazy` and `Cslib.Crypto.Protocols.UC.DynamicMultiSession`:
* **Lazy first-touch isolation, membership & budget bound**: querying arbitrarily large `sid : ℕ`
  (`42`, `999`) leaves untouched sessions `none`; `SSP.mem_touchedSessions` witnesses positive
  membership (`42`, `999`) and non-membership (`7`) on a supported transcript;
  `SSP.touchedSessions_transcript_card_le`, `SSP.mem_support_parFinLazy_init_touched_card_le`, and
  `SSP.isQueryBounded_link_allocMachine` bound touched/initialized sessions and reindexed query
  counts; and `SSP.eval_run_parFinLazy_eq_parFin_alloc` matches eager `SSP.parFin`.
* **Dynamic-SID UC composition**: `dynChooseOuter : DynHybridProtocol ℕ 2 (ℕ × Bool) Bool ...`
  adaptively picks session identifiers `2 * baseSid` and `2 * baseSid + 1 + c.val` at runtime
  (unreachable by any fixed `Fin m` family over `ℕ`), satisfying `advantage_composeDyn_le_sum`
  with external `dynSessionHopEnv_polyBounded` certificates, `EmulatesDummyWithin.composeDyn`,
  `EmulatesWithin.composeDyn`, `Emulates.composeDyn`, and `Realizes.composeDyn`, paired with a
  non-vacuity separation witness at `κ = 0`, `baseSid = 500`, `C = ∅` and `C = {0}`.
-/
namespace CslibFrontierTests.Crypto.UCDynamicMultiSession

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open OracleComp (IsCostBounded)
open scoped NNReal

/-! ### Self-contained relay protocol and dynamic-SID outer hybrid -/

private structure LatchState : Type where
  last : Option Bool := none
  deriving DecidableEq

private def latchStep (b : Bool) (s : LatchState) : Option Bool × LatchState :=
  if b then (some true, { last := some true }) else (s.last, s)

private def idealLatch : IdealFunctionality 2 Bool Bool Unit Unit where
  State := LatchState
  init := fun _ _ => pure { last := none }
  onInput := fun _ b s => pure (latchStep b s)
  onBackdoor := fun () s => pure ((), s)

private def faultyLatch : Protocol 2 Bool Bool Unit Unit := fun κ _ =>
  { State := LatchState
    init := pure { last := none }
    handle
      | .inl (_, b) => fun s =>
          ProbOracleComp.sample (ProbComp.unifFin (2 ^ (κ + 1) - 1)) >>= fun r =>
            pure (latchStep (if r.val = 0 then !b else b) s)
      | .inr () => fun s => pure ((), s) }

/-- Outer hybrid protocol indexed by `SID = ℕ`: on input `(p, (baseSid, b))`, samples a private
coin `c` and adaptively queries dynamic sessions `2 * baseSid` and `2 * baseSid + 1 + c.val`. -/
private def dynChooseOuter : DynHybridProtocol ℕ 2 (ℕ × Bool) Bool Unit Unit Bool Bool :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl (p, (baseSid, b)) => fun s => do
            let c ← ProbOracleComp.sample (ProbComp.unifFin 1)
            let x₀ ← ProbOracleComp.query
              (⟨2 * baseSid, p, b⟩ : DynSessionCall ℕ 2 Bool)
            let x₁ ← ProbOracleComp.query
              (⟨2 * baseSid + 1 + c.val, p, b⟩ : DynSessionCall ℕ 2 Bool)
            pure (some (x₀.getD false && x₁.getD false), s)
        | .inr () => fun s => pure ((), s) }

private def zDyn (p : Fin 2) (baseSid : ℕ) : Environment 2 (ℕ × Bool) Bool
    (RoutedNetQ 2 (ℕ × Bool) (DynNetQ ℕ Unit (RoutedNetQ 2 Bool Unit)))
    (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)) := fun _ _ =>
  ProbOracleComp.query (Sum.inl (p, (baseSid, true))) >>= fun res => pure (!(res.getD false))

private theorem idealLatch_polyBounded : idealLatch.toProtocol.PolyBounded 1 := fun _ _ =>
  ⟨(IsCostBounded.pure _ 0).mono (by simp),
    fun q _ => by cases q <;> exact (IsCostBounded.pure _ 0).mono (by simp)⟩

private theorem faultyLatch_polyBounded : faultyLatch.PolyBounded 1 := fun κ _ =>
  ⟨(IsCostBounded.pure _ 0).mono (by simp), fun q _ => by cases q with
    | inl _ =>
      exact ((Machine.isQueryBounded_sample (IsCostBounded.query (2 ^ (κ + 1) - 1))).bind
        fun _ => IsCostBounded.pure _ 0).mono (by simp)
    | inr _ => exact (IsCostBounded.pure _ 0).mono (by simp)⟩

private theorem dynChooseOuter_polyBounded : dynChooseOuter.PolyBounded 3 := fun _ _ =>
  ⟨(IsCostBounded.pure _ 0).mono (by simp), fun q _ => by cases q with
    | inl pb =>
      exact ((Machine.isQueryBounded_sample (IsCostBounded.query 1)).bind fun c =>
        (IsCostBounded.query (Sum.inr (⟨2 * pb.2.1, pb.1, pb.2.2⟩ : DynSessionCall ℕ 2 Bool))).bind
          fun _ =>
        (IsCostBounded.query
          (Sum.inr (⟨2 * pb.2.1 + 1 + c.val, pb.1, pb.2.2⟩ : DynSessionCall ℕ 2 Bool))).bind
          fun _ => IsCostBounded.pure _ 0).mono (by simp)
    | inr _ => exact (IsCostBounded.pure _ 0).mono (by simp)⟩

private theorem zDyn_polyBounded (p : Fin 2) (baseSid : ℕ) : (zDyn p baseSid).PolyBounded 1 :=
  fun _ _ =>
    ((IsCostBounded.query (Sum.inr (Sum.inl (p, (baseSid, true))))).bind fun _ =>
      IsCostBounded.pure _ 0).mono (by simp)

/-! ### Lazy first-touch isolation, touched-session cardinality, and reindexing witness -/

private def dynTouchProg :
    ProbOracleComp
      (SSP.dynSessionSpec ℕ (protocolSpec 2 Bool Bool (RoutedNetQ 2 Bool Unit)
        (RoutedNetR Bool Unit)))
      (Option Bool × Option Bool) := do
  let _ ← ProbOracleComp.query (42, Sum.inl ((0 : Fin 2), true))
  let r₁ ← ProbOracleComp.query (999, Sum.inl ((0 : Fin 2), false))
  let r₀ ← ProbOracleComp.query (42, Sum.inl ((0 : Fin 2), false))
  pure (r₁, r₀)

private theorem dynTouchProg_bounded : OracleComp.IsQueryBounded dynTouchProg 3 :=
  ((IsCostBounded.query (Sum.inr (42, Sum.inl ((0 : Fin 2), true)))).bind fun _ =>
    (IsCostBounded.query (Sum.inr (999, Sum.inl ((0 : Fin 2), false)))).bind fun _ =>
      (IsCostBounded.query (Sum.inr (42, Sum.inl ((0 : Fin 2), false)))).bind fun _ =>
        IsCostBounded.pure _ 0).mono (by simp)

/-- Lazy isolation over `SID = ℕ`: writing `true` in session `42` leaves session `999` at `none`. -/
example :
    ((dynSessionRouter (SID := ℕ) (∅ : Finset (Fin 2)) (idealLatch.toProtocol 0 ∅)).run
      dynTouchProg).eval = PMF.pure (none, some true) := by
  simp only [Machine.run, Machine.link, dynTouchProg, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure]
  dsimp only [dynSessionRouter, SSP.parFinLazy, corruptRouter, idealLatch,
    IdealFunctionality.toProtocol, latchStep, StateT.run]
  simp only [Finset.notMem_empty, ↓reduceIte, Bool.false_eq_true, ProbOracleComp.sample_pure,
    pure_bind, Function.update_self,
    Function.update_of_ne (by decide : (42 : ℕ) ≠ 999),
    Function.update_of_ne (by decide : (999 : ℕ) ≠ 42),
    Machine.closeProgram_pure, ProbComp.eval_pure, map_pure]

/-- Any supported execution of `dynTouchProg` against `dynSessionRouter` initializes at most
`3` sessions in `ℕ`, preserves query bound `3` under `SSP.allocMachine`, and matches eager
`SSP.parFin (Fin 4)`. -/
theorem dynTouchProg_touched_and_bridge :
    (∀ res s', (res, s') ∈ (Machine.closeEval
      ((dynSessionRouter (SID := ℕ) ∅ (idealLatch.toProtocol 0 ∅)).runFrom
        dynTouchProg (fun _ => none))).support →
      ∃ S : Finset ℕ, S.card ≤ 3 ∧ ∀ sid, (s' sid).isSome → sid ∈ S) ∧
    OracleComp.IsQueryBounded ((SSP.allocMachine ℕ 3 _).link dynTouchProg) 3 ∧
    ((dynSessionRouter (SID := ℕ) ∅ (idealLatch.toProtocol 0 ∅)).run dynTouchProg).eval =
      ((SSP.parFin fun _ : Fin 4 => corruptRouter ∅ (idealLatch.toProtocol 0 ∅)).run
        ((SSP.allocMachine ℕ 3 _).link dynTouchProg)).eval :=
  ⟨fun _ _ hmem => SSP.mem_support_parFinLazy_init_touched_card_le _
      (dynTouchProg_bounded.of_le fun q => by cases q <;> simp) hmem,
   SSP.isQueryBounded_link_allocMachine 3 _ dynTouchProg_bounded,
   SSP.eval_run_parFinLazy_eq_parFin_alloc _ 3 dynTouchProg_bounded⟩

/-- Transcript-level bound witness: any supported transcript of `dynTouchProg` against an
arbitrary stateful oracle touches a `Finset ℕ` of cardinality at most `3`. -/
theorem dynTouchProg_transcript_card_le {State : Type}
    (oracle : (q : ℕ ⊕ (ℕ × ((Fin 2 × Bool) ⊕ RoutedNetQ 2 Bool Unit))) →
      StateT State PMF _)
    {s s' : State} {res : Option Bool × Option Bool}
    {t : OracleComp.Transcript (probOracleSpec (SSP.dynSessionSpec ℕ
      (protocolSpec 2 Bool Bool (RoutedNetQ 2 Bool Unit) (RoutedNetR Bool Unit))))}
    (hmem : (res, s', t) ∈
      ((OracleComp.interpret (OracleComp.withTranscript oracle)
        dynTouchProg).run (s, [])).support) :
    (SSP.touchedSessions t).card ≤ 3 :=
  SSP.touchedSessions_transcript_card_le
    (dynTouchProg_bounded.of_le fun q => by cases q <;> simp) oracle hmem

/-- Positive and negative membership witness for `SSP.touchedSessions` via
`SSP.mem_touchedSessions`: on a concrete supported transcript of `dynTouchProg`, sessions `42` and
`999` belong to `SSP.touchedSessions t`, session `7` does not, and
`(SSP.touchedSessions t).card ≤ 3`. -/
theorem dynTouchProg_touchedSessions_mem_witness :
    let oracle :
        (q : ℕ ⊕ (ℕ × ((Fin 2 × Bool) ⊕ RoutedNetQ 2 Bool Unit))) →
          StateT Unit PMF
            (probOracleSpec (SSP.dynSessionSpec ℕ
              (protocolSpec 2 Bool Bool (RoutedNetQ 2 Bool Unit) (RoutedNetR Bool Unit))) q)
      | .inl k, () => (ProbComp.unifFin k).eval.map (·, ())
      | .inr (_, .inl _), () => PMF.pure (none, ())
      | .inr (_, .inr (.inl _)), () => PMF.pure (.inl none, ())
      | .inr (_, .inr (.inr _)), () => PMF.pure (.inr (), ())
    ∃ res t,
      (res, (), t) ∈
        ((OracleComp.interpret (OracleComp.withTranscript oracle)
          dynTouchProg).run ((), [])).support ∧
      42 ∈ SSP.touchedSessions t ∧
      999 ∈ SSP.touchedSessions t ∧
      7 ∉ SSP.touchedSessions t ∧
      (SSP.touchedSessions t).card ≤ 3 := by
  intro oracle
  let t : OracleComp.Transcript (probOracleSpec (SSP.dynSessionSpec ℕ
      (protocolSpec 2 Bool Bool (RoutedNetQ 2 Bool Unit) (RoutedNetR Bool Unit)))) :=
    [⟨Sum.inr (42, Sum.inl ((0 : Fin 2), false)), none⟩,
     ⟨Sum.inr (999, Sum.inl ((0 : Fin 2), false)), none⟩,
     ⟨Sum.inr (42, Sum.inl ((0 : Fin 2), true)), none⟩]
  have hmem : ((none, none), (), t) ∈
      ((OracleComp.interpret (OracleComp.withTranscript oracle)
        dynTouchProg).run ((), [])).support := by
    simp only [dynTouchProg, ProbOracleComp.query, OracleComp.interpret_bind,
      OracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure]
    simp only [StateT.run, OracleComp.withTranscript, oracle, PMF.pure_map, t]
    erw [pure_bind, pure_bind, pure_bind, PMF.support_pure]
    rfl
  refine ⟨(none, none), t, hmem, ?_, ?_, ?_,
    SSP.touchedSessions_transcript_card_le
      (dynTouchProg_bounded.of_le fun q => by cases q <;> simp) oracle hmem⟩
  · rw [SSP.mem_touchedSessions]
    exact ⟨Sum.inl ((0 : Fin 2), false), none, by simp [t]⟩
  · rw [SSP.mem_touchedSessions]
    exact ⟨Sum.inl ((0 : Fin 2), false), none, by simp [t]⟩
  · rw [SSP.mem_touchedSessions]
    rintro ⟨q, r, hq⟩
    simp [t] at hq

-- `SSP.touchedSessions` reduces transparently across `module` boundaries (plain `import`):
example : SSP.touchedSessions (SID := ℕ) (E := fun _ : Unit => Unit) [] = ∅ := rfl

example :
    SSP.touchedSessions (SID := ℕ) (E := fun _ : Unit => Unit)
      [⟨Sum.inl 2, ⟨0, by decide⟩⟩, ⟨Sum.inr (42, ()), ()⟩] = {42} := by
  decide

/-- Coin-only `0`-external-query witness: `ProbOracleComp.sample (ProbComp.unifFin 2)` fails
`OracleComp.IsQueryBounded _ 0` (it flips a coin), yet satisfies both
`SSP.touchedSessions_transcript_card_le` and `SSP.mem_support_parFinLazy_init_touched_card_le`
at `b = 0`. -/
theorem coinOnlyProg_zero_touched_witness :
    let prog : ProbOracleComp (SSP.dynSessionSpec ℕ (fun _ : Unit => Unit)) (Fin 3) :=
      ProbOracleComp.sample (ProbComp.unifFin 2)
    let oracle :
        (q : ℕ ⊕ (ℕ × Unit)) →
          StateT Unit PMF (probOracleSpec (SSP.dynSessionSpec ℕ (fun _ : Unit => Unit)) q)
      | .inl k, () => (ProbComp.unifFin k).eval.map (·, ())
      | .inr _, () => PMF.pure ((), ())
    (¬ OracleComp.IsQueryBounded prog 0) ∧
    (∀ res t,
      (res, (), t) ∈
        ((OracleComp.interpret (OracleComp.withTranscript oracle) prog).run ((), [])).support →
      (SSP.touchedSessions t).card ≤ 0) ∧
    (∀ (M : ℕ → Machine OracleSpec.empty (fun _ : Unit => Unit)) res s',
      (res, s') ∈ (Machine.closeEval ((SSP.parFinLazy M).runFrom prog (fun _ => none))).support →
      ∃ S : Finset ℕ, S.card ≤ 0 ∧ ∀ sid, (s' sid).isSome → sid ∈ S) := by
  intro prog oracle
  have hcost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog 0 := by
    change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
      (ProbOracleComp.sample (ProbComp.unifFin 2)) 0
    rw [ProbOracleComp.sample_unifFin]
    exact IsCostBounded.query (Sum.inl 2)
  refine ⟨?_, fun _ _ hmem => SSP.touchedSessions_transcript_card_le hcost oracle hmem,
    fun M _ _ hmem => SSP.mem_support_parFinLazy_init_touched_card_le M hcost hmem⟩
  intro hqb
  have hmem :
      ((⟨0, by decide⟩ : Fin 3), (), [⟨Sum.inl 2, (⟨0, by decide⟩ : Fin 3)⟩]) ∈
        ((OracleComp.interpret (OracleComp.withTranscript oracle) prog).run ((), [])).support := by
    change ((⟨0, by decide⟩ : Fin 3), (), [⟨Sum.inl 2, (⟨0, by decide⟩ : Fin 3)⟩]) ∈
      ((OracleComp.interpret (OracleComp.withTranscript oracle)
        (OracleComp.query (Sum.inl 2))).run ((), [])).support
    simp only [OracleComp.interpret_query, StateT.run, OracleComp.withTranscript, oracle,
      PMF.map_comp, Function.comp_def, PMF.mem_support_map_iff]
    exact ⟨⟨0, by decide⟩, by simp [ProbComp.eval_unifFin], rfl⟩
  have hlen := hqb.length_transcript_le oracle hmem
  simp at hlen

/-! ### Single-session realization and dynamic-SID UC composition witness -/

private abbrev faultyR (C : Finset (Fin 2)) (κ : ℕ) := corruptRouter C (faultyLatch κ C)
private abbrev idealR (C : Finset (Fin 2)) (κ : ℕ) := corruptRouter C (idealLatch.toProtocol κ C)

private theorem advantage_corruptRouter_faulty_ideal_le (C : Finset (Fin 2)) (κ q : ℕ)
    (prog : ProbOracleComp (protocolSpec 2 Bool Bool (RoutedNetQ 2 Bool Unit)
      (RoutedNetR Bool Unit)) Bool) (hq : OracleComp.IsQueryBounded prog q) (s : LatchState) :
    Game.advantage (Prod.fst <$> Machine.closeProgram ((faultyR C κ).runFrom prog s)).eval
        (Prod.fst <$> Machine.closeProgram ((idealR C κ).runFrom prog s)).eval ≤
      (q : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ (κ + 1)) := by
  induction hq generalizing s with
  | pure a _ =>
    simp only [faultyR, idealR, corruptRouter, faultyLatch, idealLatch,
      IdealFunctionality.toProtocol, Machine.runFrom_pure, Machine.closeProgram_pure,
      Game.advantage_self]
    exact zero_le
  | liftBind e cont n _ ih =>
    change Game.advantage (Prod.fst <$> Machine.closeProgram ((faultyR C κ).runFrom
      (OracleComp.query e >>= cont) s)).eval (Prod.fst <$> Machine.closeProgram
      ((idealR C κ).runFrom (OracleComp.query e >>= cont) s)).eval ≤ _
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      show (faultyR C κ).runFrom (OracleComp.query e >>= cont) s = (faultyR C κ).runFrom
        (OracleComp.query e) s >>= fun x => (faultyR C κ).runFrom (cont x.1) x.2 by
        dsimp only [faultyR, corruptRouter, faultyLatch]; rw [Machine.runFrom_bind],
      show (idealR C κ).runFrom (OracleComp.query e >>= cont) s = (idealR C κ).runFrom
        (OracleComp.query e) s >>= fun x => (idealR C κ).runFrom (cont x.1) x.2 by
        dsimp only [idealR, corruptRouter, idealLatch, IdealFunctionality.toProtocol]
        rw [Machine.runFrom_bind]]
    have hstep : ∀ {α : Type} (out : Option Bool → α) (pb : Fin 2 × Bool) (k : α × LatchState →
        ProbOracleComp _ Bool), (∀ x, Game.advantage (Prod.fst <$> Machine.closeProgram
          ((faultyR C κ).runFrom (k x) x.2)).eval (Prod.fst <$> Machine.closeProgram
          ((idealR C κ).runFrom (k x) x.2)).eval ≤ (n : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ (κ + 1))) →
        Game.advantage (Prod.fst <$> Machine.closeProgram (ProbOracleComp.sample (ProbComp.unifFin
          (2 ^ (κ + 1) - 1)) >>= fun r => let x := (out (latchStep (if r.val = 0 then !pb.2
            else pb.2) s).1, (latchStep (if r.val = 0 then !pb.2 else pb.2) s).2)
          (faultyR C κ).runFrom (k x) x.2)).eval (Prod.fst <$> Machine.closeProgram
          ((idealR C κ).runFrom (k (out (latchStep pb.2 s).1, (latchStep pb.2 s).2))
          (latchStep pb.2 s).2)).eval ≤
          (n : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ (κ + 1)) + (1 : ℝ≥0) / 2 ^ (κ + 1) := by
      intro α out pb k hk
      let mid : Game := (Prod.fst <$> Machine.closeProgram ((faultyR C κ).runFrom
        (k (out (latchStep pb.2 s).1, (latchStep pb.2 s).2)) (latchStep pb.2 s).2)).eval
      refine (Game.advantage_triangle _ mid _).trans ?_
      rw [add_comm ((n : ℝ≥0) * _)]
      refine add_le_add ?_ (hk (out (latchStep pb.2 s).1, (latchStep pb.2 s).2))
      simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_map,
        map_bind, ProbComp.eval_bind, ProbComp.eval_unifFin]
      refine (Game.advantage_bind_uniformOfFintype_of_ne_le 0 _ mid fun r hr => ?_).trans_eq ?_
      · have hne : r.val ≠ 0 := by simpa using Fin.val_ne_of_ne hr
        dsimp only [mid]
        simp only [hne, ↓reduceIte, ProbComp.eval_map]
      · simp [Fintype.card_fin, Nat.sub_add_cancel (Nat.one_le_pow (κ + 1) 2 (by decide)),
          one_div]
    cases e with
    | inl k =>
      rw [show ((faultyR C κ).runFrom (OracleComp.query (.inl k)) s >>= fun x =>
          (faultyR C κ).runFrom (cont x.1) x.2) = ProbOracleComp.sample (ProbComp.unifFin k) >>=
          fun a => (faultyR C κ).runFrom (cont a) s by
          dsimp only [faultyR, corruptRouter, faultyLatch]
          rw [Machine.runFrom_call]
          simp [Machine.handler, StateT.run_lift, bind_pure_comp, bind_map_left],
        show ((idealR C κ).runFrom (OracleComp.query (.inl k)) s >>= fun x =>
          (idealR C κ).runFrom (cont x.1) x.2) = ProbOracleComp.sample (ProbComp.unifFin k) >>=
          fun a => (idealR C κ).runFrom (cont a) s by
          dsimp only [idealR, corruptRouter, idealLatch, IdealFunctionality.toProtocol]
          rw [Machine.runFrom_call]
          simp [Machine.handler, StateT.run_lift, bind_pure_comp, bind_map_left]]
      simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_map,
        map_bind, ProbComp.eval_bind]
      refine Game.advantage_bind_le_nnreal _ _ _ fun a => ?_
      simpa [ProbComp.eval_map] using
        (ih a s).trans (le_add_of_nonneg_right (by positivity : (0 : ℝ≥0) ≤ 1 / 2 ^ (κ + 1)))
    | inr eq =>
      change Game.advantage (Prod.fst <$> Machine.closeProgram ((faultyR C κ).runFrom
        (ProbOracleComp.query eq) s >>= fun x => (faultyR C κ).runFrom (cont x.1) x.2)).eval
        (Prod.fst <$> Machine.closeProgram ((idealR C κ).runFrom (ProbOracleComp.query eq) s >>=
        fun x => (idealR C κ).runFrom (cont x.1) x.2)).eval ≤ _
      rcases eq with pb | (pb | u)
      · by_cases hC : pb.1 ∈ C
        · simp only [faultyR, idealR, corruptRouter, faultyLatch, idealLatch,
            IdealFunctionality.toProtocol, Machine.runFrom_query, hC, ↓reduceIte, StateT.run]
          exact (ih none s).trans (le_add_of_nonneg_right (by positivity))
        · simp only [faultyR, idealR, corruptRouter, faultyLatch, idealLatch,
            IdealFunctionality.toProtocol, Machine.runFrom_query, hC, ↓reduceIte, StateT.run,
            bind_pure_comp, bind_map_left, ProbOracleComp.sample_pure, pure_bind]
          exact hstep id pb (fun x => cont x.1) fun x => ih x.1 x.2
      · by_cases hC : pb.1 ∈ C
        · simp only [faultyR, idealR, corruptRouter, routeNet, faultyLatch, idealLatch,
            IdealFunctionality.toProtocol, Machine.runFrom_query, hC, ↓reduceIte, StateT.run,
            bind_pure_comp, ProbOracleComp.sample_pure]
          exact hstep Sum.inl pb (fun x => cont x.1) fun x => ih x.1 x.2
        · simp only [faultyR, idealR, corruptRouter, routeNet, faultyLatch, idealLatch,
            IdealFunctionality.toProtocol, Machine.runFrom_query, hC, ↓reduceIte, StateT.run]
          exact (ih (.inl none) s).trans (le_add_of_nonneg_right (by positivity))
      · simp only [faultyR, idealR, corruptRouter, routeNet, faultyLatch, idealLatch,
          IdealFunctionality.toProtocol, Machine.runFrom_query, StateT.run,
          ProbOracleComp.sample_pure]
        exact (ih (.inr ()) s).trans (le_add_of_nonneg_right (by positivity))

private theorem faultyLatch_emulatesDummyWithin :
    EmulatesDummyWithin faultyLatch idealLatch.toProtocol 1
      (fun pZ κ => ((pZ.eval κ : ℕ) : ℝ≥0) / 2 ^ (κ + 1)) := by
  refine ⟨dummyAdversary 2 _ _, dummyAdversary_polyBounded 2 _ _, fun C Z pZ hZ κ z => ?_⟩
  simp only [advantage, exec_dummyAdversary, Machine.run, Machine.link, corruptRouter, faultyLatch,
    idealLatch, IdealFunctionality.toProtocol, ProbOracleComp.sample_pure, pure_bind,
    Machine.closeProgram_map]
  exact (advantage_corruptRouter_faulty_ideal_le C κ (pZ.eval κ) (Z κ z) (hZ κ z)
    { last := none }).trans (le_of_eq (by simp [div_eq_mul_inv]))

private theorem faultyLatch_realizes : Realizes faultyLatch idealLatch := by
  refine faultyLatch_emulatesDummyWithin.emulatesWithin.emulates fun pA pZ => ?_
  have hneg : Negligible fun κ => (((absorbPoly pZ pA).eval κ : ℕ) : ℝ≥0) * ((2⁻¹ : ℝ≥0) ^ κ) := by
    negligible
  intro k
  simpa [div_eq_mul_inv, pow_succ, mul_inv, mul_left_comm, mul_comm, mul_assoc] using
    (hneg k).const_mul (2⁻¹ : ℝ≥0)

/-- Asymptotic dynamic-SID UC composition over `SID = ℕ`. -/
theorem composeDyn_dynChooseOuter_realizes :
    Emulates (composeDyn dynChooseOuter faultyLatch)
      (composeDyn dynChooseOuter idealLatch.toProtocol) :=
  Realizes.composeDyn dynChooseOuter_polyBounded faultyLatch_polyBounded idealLatch_polyBounded
    faultyLatch_realizes

/-- Concrete dynamic-SID composition via `EmulatesDummyWithin.composeDyn`. -/
theorem composeDyn_dynChooseOuter_emulatesDummyWithin :
    EmulatesDummyWithin (composeDyn dynChooseOuter faultyLatch)
      (composeDyn dynChooseOuter idealLatch.toProtocol) (2 * 1 + 1)
      (fun pZ κ => ((absorbPoly pZ 3).eval κ + 1) •
        ((((dynSessionHopPoly pZ 3 1 1 1).eval κ : ℕ) : ℝ≥0) / 2 ^ (κ + 1))) :=
  EmulatesDummyWithin.composeDyn dynChooseOuter_polyBounded faultyLatch_polyBounded
    idealLatch_polyBounded faultyLatch_emulatesDummyWithin

/-- External caller witness for `advantage_composeDyn_le_sum` paired with
`dynSessionHopEnv_polyBounded`: every single-hop reduction environment in the RHS is certified
`PolyBounded` by `dynSessionHopPoly` from outside `DynamicMultiSession`. -/
theorem composeDyn_hopEnv_caller_witness (C : Finset (Fin 2)) (p : Fin 2) (baseSid κ : ℕ)
    (z : List Bool) :
    let b := (absorbPoly (1 : Polynomial ℕ) 3).eval κ
    advantage (composeDyn dynChooseOuter faultyLatch)
        (composeDyn dynChooseOuter idealLatch.toProtocol)
        (dummyAdversary 2 _ _) (dynHybridSim (SID := ℕ) (dummyAdversary 2 _ _))
        C (zDyn p baseSid) κ z ≤
      ∑ j : Fin (b + 1),
        advantage faultyLatch idealLatch.toProtocol
          (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) C
          (dynSessionHopEnv C dynChooseOuter faultyLatch idealLatch.toProtocol
            (dummyAdversary 2 _ _) (zDyn p baseSid) κ z b j) κ z ∧
    ∀ j : Fin (b + 1),
      (dynSessionHopEnv C dynChooseOuter faultyLatch idealLatch.toProtocol
        (dummyAdversary 2 _ _) (zDyn p baseSid) κ z b j).PolyBounded
        (dynSessionHopPoly 1 3 1 1 1) :=
  ⟨advantage_composeDyn_le_sum dynChooseOuter faultyLatch idealLatch.toProtocol
      (dummyAdversary 2 _ _) C (zDyn p baseSid) κ z
      (absorbDynHybrid_polyBounded C dynChooseOuter_polyBounded (zDyn_polyBounded p baseSid) κ z),
   fun j => dynSessionHopEnv_polyBounded C dynChooseOuter_polyBounded faultyLatch_polyBounded
      idealLatch_polyBounded (dummyAdversary_polyBounded 2 _ _) (zDyn_polyBounded p baseSid) κ z j⟩

/-- Non-vacuity witness at `κ = 0`, `baseSid = 500`, `C = ∅` and `C = {0}`:
dynamically chosen sessions `1000` and `1001 + c.val` yield distinguishing advantage `3 / 4 > 0`. -/
theorem composeDyn_nonvacuity (C : Finset (Fin 2)) (p : Fin 2) (hp : p ∉ C) (baseSid : ℕ) :
    let adv := advantage (composeDyn dynChooseOuter faultyLatch)
      (composeDyn dynChooseOuter idealLatch.toProtocol)
      (dummyAdversary 2 _ _) (dynHybridSim (SID := ℕ) (dummyAdversary 2 _ _))
      C (zDyn p baseSid) 0 []
    adv = 3 / 4 ∧ (1 / 2 : ℝ≥0) < adv := by
  have hne : ∀ c : Fin 2, 2 * baseSid + 1 + c.val ≠ 2 * baseSid := fun c => by omega
  have habs : absorbDynHybrid C dynChooseOuter (zDyn p baseSid) 0 [] =
      ProbOracleComp.sample (ProbComp.unifFin 1) >>= fun c =>
        ProbOracleComp.query (2 * baseSid, Sum.inl (p, true)) >>= fun x₀ =>
          ProbOracleComp.query (2 * baseSid + 1 + c.val, Sum.inl (p, true)) >>= fun x₁ =>
            pure (!(x₀.getD false && x₁.getD false)) := by
    dsimp only [absorbDynHybrid, zDyn, dynChooseOuter, Machine.link, routeCorrupt, dynHybridWrap]
    rw [ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query]
    dsimp only [StateT.run]
    simp only [hp, ↓reduceIte, Machine.runFrom_pure, map_bind, map_pure]
    rw [liftDynParty]
    erw [OracleComp.interpret_bind, ProbOracleComp.interpret_sample]
    rw [bind_assoc]
    refine congrArg (Bind.bind (ProbOracleComp.sample (ProbComp.unifFin 1))) (funext fun c => ?_)
    erw [OracleComp.interpret_bind, OracleComp.interpret_query]
    change (ProbOracleComp.query (2 * baseSid, Sum.inl (p, true)) >>= _) = _
    refine congrArg (Bind.bind (ProbOracleComp.query (2 * baseSid, Sum.inl (p, true))))
      (funext fun x₀ => ?_)
    change (ProbOracleComp.query (2 * baseSid + 1 + c.val, Sum.inl (p, true)) >>= _) = _
    refine congrArg
      (Bind.bind (ProbOracleComp.query (2 * baseSid + 1 + c.val, Sum.inl (p, true))))
      (funext fun x₁ => ?_)
    simp only [Option.getD_some]
  have hexec_ideal :
      (exec (composeDyn dynChooseOuter idealLatch.toProtocol)
        (dynHybridSim (SID := ℕ) (dummyAdversary 2 _ _)) C (zDyn p baseSid) 0 []).eval =
        PMF.pure false := by
    have habs_bd := absorbDynHybrid_polyBounded C dynChooseOuter_polyBounded
      (zDyn_polyBounded p baseSid) 0 []
    rw [eval_exec_composeDyn_dynHybridSim_eq_parFin _ _ _ _ _ _ _ habs_bd,
      ← SSP.eval_run_parFinLazy_eq_parFin_alloc _ _ habs_bd, habs]
    dsimp only [Machine.run, Machine.link, SSP.parFinLazy, execMachine, dummyAdversary,
      liftAdversary]
    rw [Machine.liftRight_id]
    simp only [Machine.comp, Machine.id, corruptRouter, idealLatch,
      IdealFunctionality.toProtocol, latchStep,
      Machine.runFrom_bind, Machine.runFrom_sample, Machine.runFrom_query,
      Machine.runFrom_map, ProbOracleComp.sample_pure, pure_bind, StateT.run, StateT.run_lift,
      bind_pure_comp, hp, ↓reduceIte, map_bind, map_pure, Equiv.prodAssoc_apply,
      Machine.closeProgram_bind, Machine.closeProgram_map, Machine.closeProgram_sample,
      Machine.closeProgram_pure, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      ProbComp.eval_unifFin, PMF.bind_map, PMF.pure_bind, Function.comp_def]
    refine Eq.trans (congrArg (Probability.PMF.uniformOfFintype (Fin 2)).bind (funext fun c => by
      simp only [Function.update_of_ne (hne c), Machine.closeProgram_pure, ProbComp.eval_pure,
        PMF.pure_map, Prod.map_apply, Option.getD_some, Bool.and_self, Bool.not_true]))
      (PMF.bind_const _ _)
  have hexec_real :
      (exec (composeDyn dynChooseOuter faultyLatch)
        (dummyAdversary 2 _ _) C (zDyn p baseSid) 0 []).eval =
        (Probability.PMF.uniformOfFintype (Fin 2)).bind fun _ =>
        (Probability.PMF.uniformOfFintype (Fin 2)).bind fun r₀ =>
        (Probability.PMF.uniformOfFintype (Fin 2)).bind fun r₁ =>
          PMF.pure (!(decide (r₀.val ≠ 0) && decide (r₁.val ≠ 0))) := by
    rw [exec_composeDyn_dummy, habs]
    simp only [Machine.run, Machine.link, dynSessionRouter, SSP.parFinLazy, corruptRouter,
      faultyLatch, latchStep,
      Machine.runFrom_bind, Machine.runFrom_sample, Machine.runFrom_query, Machine.runFrom_pure,
      ProbOracleComp.sample_pure, pure_bind, StateT.run, hp, ↓reduceIte,
      map_bind, map_pure, Machine.closeProgram_bind, Machine.closeProgram_map,
      Machine.closeProgram_sample, Machine.closeProgram_pure, ProbComp.eval_bind,
      ProbComp.eval_map, ProbComp.eval_pure, ProbComp.eval_unifFin, PMF.bind_map,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine congrArg (Probability.PMF.uniformOfFintype (Fin 2)).bind (funext fun c => ?_)
    refine congrArg (Probability.PMF.uniformOfFintype (Fin 2)).bind (funext fun r₀ => ?_)
    simp only [Function.update_of_ne (hne c), Machine.closeProgram_bind,
      Machine.closeProgram_sample, Machine.closeProgram_pure, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbComp.eval_unifFin, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (Probability.PMF.uniformOfFintype (Fin 2)).bind (funext fun r₁ => ?_)
    cases r₀ using Fin.cases with
    | zero =>
      cases r₁ using Fin.cases with
      | zero => rfl
      | succ j₁ => fin_cases j₁; rfl
    | succ j₀ =>
      fin_cases j₀
      cases r₁ using Fin.cases with
      | zero => rfl
      | succ j₁ => fin_cases j₁; rfl
  have hid : (exec (composeDyn dynChooseOuter idealLatch.toProtocol)
      (dynHybridSim (SID := ℕ) (dummyAdversary 2 _ _)) C (zDyn p baseSid) 0 []).eval true = 0 := by
    rw [hexec_ideal]
    simp [PMF.pure_apply]
  have hreal : (exec (composeDyn dynChooseOuter faultyLatch)
      (dummyAdversary 2 _ _) C (zDyn p baseSid) 0 []).eval true = 3 / 4 := by
    rw [hexec_real]
    simp only [PMF.bind_apply, PMF.bind_const, Probability.PMF.uniformOfFintype_apply,
      Fintype.card_fin, Nat.cast_ofNat, tsum_fintype]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, ne_eq, not_true_eq_false, decide_false,
      one_ne_zero, not_false_eq_true, decide_true, Bool.false_and, Bool.not_false, Bool.true_and,
      Bool.not_true, PMF.pure_apply, ↓reduceIte, Bool.true_eq_false, mul_one, mul_zero, add_zero]
    rw [ENNReal.inv_two_add_inv_two, mul_one]
    simpa [ENNReal.coe_div] using congrArg ((↑) : ℝ≥0 → ENNReal)
      (by norm_num : (2⁻¹ + 2⁻¹ * 2⁻¹ : ℝ≥0) = 3 / 4)
  have hadv : advantage (composeDyn dynChooseOuter faultyLatch)
      (composeDyn dynChooseOuter idealLatch.toProtocol)
      (dummyAdversary 2 _ _) (dynHybridSim (SID := ℕ) (dummyAdversary 2 _ _))
      C (zDyn p baseSid) 0 [] = 3 / 4 := by
    simp only [advantage, Game.advantage, Game.succProbability, hid, hreal, ENNReal.toNNReal_div,
      ENNReal.toNNReal_ofNat]
    norm_num
  exact ⟨hadv, by rw [hadv]; norm_num⟩

example : advantage (composeDyn dynChooseOuter faultyLatch)
    (composeDyn dynChooseOuter idealLatch.toProtocol)
    (dummyAdversary 2 _ _) (dynHybridSim (SID := ℕ) (dummyAdversary 2 _ _))
    ∅ (zDyn 0 500) 0 [] = 3 / 4 :=
  (composeDyn_nonvacuity ∅ 0 (by simp) 500).1

example : advantage (composeDyn dynChooseOuter faultyLatch)
    (composeDyn dynChooseOuter idealLatch.toProtocol)
    (dummyAdversary 2 _ _) (dynHybridSim (SID := ℕ) (dummyAdversary 2 _ _))
    {0} (zDyn 1 500) 0 [] = 3 / 4 :=
  (composeDyn_nonvacuity {0} 1 (by simp) 500).1

end CslibFrontierTests.Crypto.UCDynamicMultiSession

/-! ## Heterogeneous multi-session UC composition tests -/

section

namespace CslibFrontierTests.Crypto.UCHetMultiSession

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open OracleComp (IsCostBounded)

/-- Select `α` for session `0` and `β` for session `1`. -/
abbrev boolOrNat (α β : Type) : Fin 2 → Type
  | ⟨0, _⟩ => α
  | ⟨1, _⟩ => β

/-- Party input types differ across sessions: session `0` takes `Bool`, session `1` takes `ℕ`. -/
abbrev HetSubIn : Fin 2 → Type := boolOrNat Bool ℕ

/-- Party output types differ across sessions: session `0` returns `Bool`,
session `1` returns `ℕ`. -/
abbrev HetSubOut : Fin 2 → Type := boolOrNat Bool ℕ

/-- Network backdoor query types (`Unit` on both sessions). -/
abbrev HetBackQ : Fin 2 → Type := fun _ => Unit

/-- Network backdoor reply types differ across sessions (`Option Bool` vs `Option ℕ`). -/
abbrev HetBackR : Fin 2 → Type := boolOrNat (Option Bool) (Option ℕ)

/-- Latch state for a typed relay functionality. -/
structure TypedLatchState (α : Type) : Type where
  /-- Current latched value, if any. -/
  val : Option α := none
  deriving DecidableEq

/-- Two-party typed latch functionality: `some x` writes `x`, `none` reads the stored value. -/
def latchFunc {α : Type} : IdealFunctionality 2 (Option α) α Unit (Option α) where
  State := TypedLatchState α
  init _ _ := pure { val := none }
  onInput _
    | some x => fun _ => pure (some x, { val := some x })
    | none => fun s => pure (s.val, s)
  onBackdoor _ s := pure (s.val, s)

/-- Heterogeneous ideal subroutine family: session `0` latches `Bool`, session `1` latches `ℕ`. -/
def hetFuncs :
    (j : Fin 2) → IdealFunctionality 2 (Option (HetSubIn j)) (HetSubOut j) (HetBackQ j)
      (HetBackR j)
  | ⟨0, _⟩ => latchFunc (α := Bool)
  | ⟨1, _⟩ => latchFunc (α := ℕ)

/-- Combine two optional values into an optional pair. -/
abbrev pairOpt {α β : Type} : Option α → Option β → Option (α × β)
  | some a, some b => some (a, b)
  | _, _ => none

/-- Heterogeneous hybrid protocol (`m = 2, n = 2`) querying both `Option Bool` (session `0`) and
`Option ℕ` (session `1`) subroutines and returning their pair. -/
def hetPairOuter :
    HetMultiHybridProtocol 2 2 (Option (Bool × ℕ)) (Bool × ℕ) Unit Unit
      (fun j => Option (HetSubIn j)) HetSubOut :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl (p, some (b, k)) => fun s => do
            let b' ← ProbOracleComp.query
              (⟨0, p, (some b : Option (HetSubIn 0))⟩ :
                HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))
            let k' ← ProbOracleComp.query
              (⟨1, p, (some k : Option (HetSubIn 1))⟩ :
                HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))
            pure (pairOpt b' k', s)
        | .inl (p, none) => fun s => do
            let b' ← ProbOracleComp.query
              (⟨0, p, (none : Option (HetSubIn 0))⟩ :
                HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))
            let k' ← ProbOracleComp.query
              (⟨1, p, (none : Option (HetSubIn 1))⟩ :
                HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))
            pure (pairOpt b' k', s)
        | .inr () => fun s => pure ((), s) }

theorem hetFuncs_polyBounded : ∀ j, (hetFuncs j).toProtocol.PolyBounded 1
  | ⟨0, _⟩ => fun _ _ =>
    ⟨(IsCostBounded.pure _ 0).mono (by simp), fun q _ => by
      rcases q with ⟨_, _ | _⟩ | _ <;> exact (IsCostBounded.pure _ 0).mono (by simp)⟩
  | ⟨1, _⟩ => fun _ _ =>
    ⟨(IsCostBounded.pure _ 0).mono (by simp), fun q _ => by
      rcases q with ⟨_, _ | _⟩ | _ <;> exact (IsCostBounded.pure _ 0).mono (by simp)⟩

theorem hetPairOuter_polyBounded : hetPairOuter.PolyBounded (Polynomial.C 2) := fun _ _ =>
  ⟨(IsCostBounded.pure _ 0).mono (by simp), fun q _ => by
    rcases q with ⟨p, x⟩ | _
    · rcases x with _ | ⟨b, k⟩
      · exact ((IsCostBounded.query (Sum.inr (⟨0, p, (none : Option (HetSubIn 0))⟩ :
            HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))))
          |>.bind fun _ =>
            (IsCostBounded.query (Sum.inr (⟨1, p, (none : Option (HetSubIn 1))⟩ :
              HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))))
          |>.bind fun _ => IsCostBounded.pure _ 0).mono (by simp)
      · exact ((IsCostBounded.query (Sum.inr (⟨0, p, (some b : Option (HetSubIn 0))⟩ :
            HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))))
          |>.bind fun _ =>
            (IsCostBounded.query (Sum.inr (⟨1, p, (some k : Option (HetSubIn 1))⟩ :
              HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))))
          |>.bind fun _ => IsCostBounded.pure _ 0).mono (by simp)
    · exact (IsCostBounded.pure _ 0).mono (by simp)⟩

private abbrev hetTestSpec :=
  hetSessionSpec 2 (fun j => Option (HetSubIn j)) HetSubOut
    (fun j => RoutedNetQ 2 (Option (HetSubIn j)) (HetBackQ j))
    (fun j => RoutedNetR (HetSubOut j) (HetBackR j))

/-- State-isolation test across heterogeneous sessions: writing `true` to session `0` leaves
session `1` at `none`, and writing `42` to session `1` leaves session `0` at `some true`. -/
example :
    ((hetSessionRouter (∅ : Finset (Fin 2)) (fun j => (hetFuncs j).toProtocol 0 ∅)).run do
      let _ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(0 : Fin 2), Sum.inl (0, some true)⟩
      let r₁ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(1 : Fin 2), Sum.inl (0, none)⟩
      let _ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(1 : Fin 2), Sum.inl (1, some 42)⟩
      let r₀ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(0 : Fin 2), Sum.inl (1, none)⟩
      let b₁ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(1 : Fin 2), Sum.inr (Sum.inr ())⟩
      pure (r₁, r₀, b₁)).eval =
        PMF.pure (none, some true, Sum.inr (some 42)) := by
  have hback :
      StateT.run
        ((Sum.inr : Option ℕ → RoutedNetR ℕ (Option ℕ)) <$>
          (fun s => pure (s.val, s) :
            StateT (TypedLatchState ℕ) (ProbOracleComp OracleSpec.empty) (Option ℕ)))
        ({ val := some 42 } : TypedLatchState ℕ) =
        pure ((Sum.inr (some 42) : RoutedNetR ℕ (Option ℕ)),
          ({ val := some 42 } : TypedLatchState ℕ)) := by
    rw [StateT.run_map]
    simp [StateT.run]
  dsimp only [StateT.run] at hback
  simp only [Machine.run, Machine.link, hetSessionRouter, corruptRouter, hetFuncs, latchFunc,
    IdealFunctionality.toProtocol, SSP.parFinDep, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_map, Machine.closeProgram_bind, OracleComp.pi_succ, OracleComp.pi_zero,
    pure_bind, ProbComp.eval_map, ProbComp.eval_bind]
  simp [StateT.run, ProbOracleComp.sample_pure, Machine.runFrom_pure, Machine.closeProgram_pure,
    ProbComp.eval_pure, Fin.cons_zero, Function.update_self, hback]

/-- End-to-end execution of `composeHetFamily hetPairOuter (fun j => (hetFuncs j).toProtocol)`:
writing `(true, 17)` via party `0` and reading via party `1` yields `some (true, 17)`. -/
example :
    (exec (composeHetFamily hetPairOuter fun j => (hetFuncs j).toProtocol)
      (dummyAdversary 2 _ _) ∅
      (fun _ _ => do
        let r₀ ← ProbOracleComp.query (Sum.inl (0, some (true, 17)))
        let r₁ ← ProbOracleComp.query (Sum.inl (1, none))
        pure (r₀ == some (true, 17) && r₁ == some (true, 17))) 0 []).eval =
        PMF.pure true := by
  have habs :
      absorbHetMultiHybrid (NQ := fun j => HetBackQ j) (NR := fun j => HetBackR j) ∅ hetPairOuter
        (fun _ _ => do
          let r₀ ← ProbOracleComp.query (Sum.inl (0, some (true, 17)))
          let r₁ ← ProbOracleComp.query (Sum.inl (1, none))
          pure (r₀ == some (true, 17) && r₁ == some (true, 17))) 0 [] =
        (do
          let b₀ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(0 : Fin 2), Sum.inl (0, some true)⟩
          let k₀ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(1 : Fin 2), Sum.inl (0, some 17)⟩
          let b₁ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(0 : Fin 2), Sum.inl (1, none)⟩
          let k₁ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(1 : Fin 2), Sum.inl (1, none)⟩
          let r₀ := pairOpt b₀ k₀
          let r₁ := pairOpt b₁ k₁
          pure (r₀ == some (true, 17) && r₁ == some (true, 17))) := by
    dsimp only [absorbHetMultiHybrid, pkgAbsorbHetMultiHybrid, Machine.link, routeCorrupt, routeNet,
      pkgMultiHybridWrap, hetPairOuter, liftHetMultiParty]
    rw [ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query]
    dsimp only [StateT.run]; simp only [Finset.notMem_empty, ↓reduceIte, map_bind]
    erw [OracleComp.interpret_bind, OracleComp.interpret_query]; dsimp only [OracleComp.sumHandler]
    erw [bind_assoc]
  rw [exec_composeHetFamily_dummy, habs]
  simp only [Machine.run, Machine.link, hetSessionRouter, corruptRouter, hetFuncs, latchFunc,
    IdealFunctionality.toProtocol, SSP.parFinDep, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_map, Machine.closeProgram_bind, OracleComp.pi_succ, OracleComp.pi_zero,
    pure_bind, ProbComp.eval_map, ProbComp.eval_bind]
  simp [StateT.run, ProbOracleComp.sample_pure, Machine.runFrom_pure, Machine.closeProgram_pure,
    ProbComp.eval_pure]

/-- Typed latch protocol storing `enc x` internally so its backdoor leaks `enc x` rather than `x`,
requiring a simulator to re-encode ideal backdoor answers. -/
def encodedLatch {α : Type} (enc dec : α → α) : Protocol 2 (Option α) α Unit (Option α) :=
  fun _ _ =>
    { State := { val : Option α // ∀ y ∈ val, ∃ x, y = enc x }
      init := pure ⟨none, fun _ h => nomatch h⟩
      handle
        | .inl (_, some x) => fun _ =>
            pure (some x, ⟨some (enc x), fun _y hy => ⟨x, (Option.some.inj hy).symm⟩⟩)
        | .inl (_, none) => fun s => pure (s.val.map dec, s)
        | .inr () => fun s => pure (s.val, s) }

/-- Simulator translating `latchFunc` backdoor replies via `Option.map enc` while forwarding
corrupted party inputs unchanged. -/
def encodedLatchSim {α : Type} (enc : α → α) :
    Adversary 2 (RoutedNetQ 2 (Option α) Unit) (RoutedNetR α (Option α))
      (RoutedNetQ 2 (Option α) Unit) (RoutedNetR α (Option α)) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl p => StateT.lift (ProbOracleComp.query (.inl p))
        | .inr () => StateT.lift (do
            let r ← ProbOracleComp.query (spec := netSpec (RoutedNetQ 2 (Option α) Unit)
              (RoutedNetR α (Option α))) (.inr ())
            match r with
            | .inl o => pure (.inl o)
            | .inr v => pure (.inr (v.map enc))) }

private theorem encodedLatch_polyBounded {α : Type} (enc dec : α → α) :
    (encodedLatch enc dec).PolyBounded 1 := fun _ _ =>
  ⟨(IsCostBounded.pure _ 0).mono (by simp), fun q _ => by
    rcases q with ⟨_, _ | _⟩ | _ <;> exact (IsCostBounded.pure _ 0).mono (by simp)⟩

private theorem encodedLatchSim_polyBounded {α : Type} (enc : α → α) :
    (encodedLatchSim enc).PolyBounded 1 := fun _ _ =>
  ⟨(IsCostBounded.pure _ 0).mono (by simp), fun q _ => by
    dsimp only [encodedLatchSim]
    rcases q with p | _
    · change OracleComp.IsQueryBounded
        ((StateT.lift (ProbOracleComp.query (spec := netSpec (RoutedNetQ 2 (Option α) Unit)
          (RoutedNetR α (Option α))) (.inl p))).run ()) _
      rw [StateT.run_lift]
      exact ((IsCostBounded.query _).bind fun _ => IsCostBounded.pure _ 0).mono (by simp)
    · change OracleComp.IsQueryBounded
        ((StateT.lift (σ := Unit) _).run ()) _
      rw [StateT.run_lift, bind_assoc]
      exact ((IsCostBounded.query _).bind fun r => match r with
        | .inl _ => (IsCostBounded.pure _ 0).bind fun _ => IsCostBounded.pure _ 0
        | .inr _ => (IsCostBounded.pure _ 0).bind fun _ => IsCostBounded.pure _ 0).mono
        (by simp)⟩

private theorem encodedLatch_realizes {α : Type} (enc dec : α → α)
    (hdec : ∀ x, dec (enc x) = x) :
    Realizes (encodedLatch enc dec) (latchFunc (α := α)) := by
  have hD : EmulatesDummyWithin (encodedLatch enc dec) (latchFunc (α := α)).toProtocol 1
      (fun _ _ => 0) := by
    refine ⟨encodedLatchSim enc, encodedLatchSim_polyBounded enc, fun C Z pZ _ κ z => ?_⟩
    have h :
        (((Machine.id _).comp (corruptRouter C (encodedLatch enc dec κ C))).run (Z κ z)).eval =
          ((execMachine (latchFunc (α := α)).toProtocol (encodedLatchSim enc) κ C).run
            (Z κ z)).eval := by
      refine SSP.eval_run_eq_of_represent
        ((Machine.id _).comp (corruptRouter C (encodedLatch enc dec κ C)))
        (execMachine (latchFunc (α := α)).toProtocol (encodedLatchSim enc) κ C)
        (fun s => ((), { val := s.2.val.map dec }))
        (by simp [Machine.comp, Machine.id, corruptRouter, encodedLatch, execMachine,
          encodedLatchSim, liftAdversary, Machine.liftRight, latchFunc,
          IdealFunctionality.toProtocol])
        (fun q s => ?_) (Z κ z)
      rcases s with ⟨⟨⟩, ⟨v, hv⟩⟩
      have hv_rt : (v.map dec).map enc = v := by
        cases v with
        | none => rfl
        | some y =>
          obtain ⟨x, rfl⟩ := hv y rfl
          simp [hdec]
      rcases q with ⟨p, x⟩ | ⟨i, x⟩ | ⟨⟩
      · by_cases hp : p ∈ C
        · simp [Machine.comp, Machine.id, execMachine, liftAdversary, Machine.liftRight, execSpec,
            protocolSpec, corruptRouter, hp, encodedLatchSim, StateT.run_lift, Machine.runFrom_map,
            Machine.runFrom_query]
          simp [StateT.run]
          rfl
        · rcases x with _ | a <;>
            · simp [Machine.comp, Machine.id, execMachine, liftAdversary, Machine.liftRight,
                execSpec, protocolSpec, corruptRouter, hp, encodedLatchSim, encodedLatch,
                latchFunc, IdealFunctionality.toProtocol, StateT.run_lift, Machine.runFrom_map,
                Machine.runFrom_query]
              simp [StateT.run, hdec]
              rfl
      · by_cases hi : i ∈ C
        · rcases x with _ | a <;>
            · simp [Machine.comp, Machine.id, execMachine, liftAdversary, Machine.liftRight,
                execSpec, protocolSpec, corruptRouter, routeNet, hi, encodedLatchSim,
                encodedLatch, latchFunc, IdealFunctionality.toProtocol, StateT.run_lift,
                Machine.runFrom_map, Machine.runFrom_query]
              simp only [StateT.run]
              simp [Machine.runFrom_map, Machine.runFrom_query, hi]
              simp [StateT.run, hdec]
              rfl
        · simp [Machine.comp, Machine.id, execMachine, liftAdversary, Machine.liftRight, execSpec,
            protocolSpec, corruptRouter, routeNet, hi, encodedLatchSim,
            encodedLatch, latchFunc, IdealFunctionality.toProtocol, StateT.run_lift,
            Machine.runFrom_map, Machine.runFrom_query]
          simp only [StateT.run]
          simp [Machine.runFrom_map, Machine.runFrom_query, hi]
          rfl
      · simp [Machine.comp, Machine.id, execMachine, liftAdversary, Machine.liftRight, execSpec,
          protocolSpec, corruptRouter, routeNet, encodedLatchSim, encodedLatch,
          latchFunc, IdealFunctionality.toProtocol, StateT.run_lift, Machine.runFrom_map,
          Machine.runFrom_query]
        simp only [StateT.run]
        simp [Machine.runFrom_map, Machine.runFrom_query]
        simp [StateT.run, hv_rt]
        rfl
    simp only [advantage, exec, execMachine, dummyAdversary, liftAdversary, Machine.liftRight_id,
      h, Game.advantage_self, le_refl]
  exact hD.emulatesWithin.emulates fun _ _ => negligible_zero

/-- Heterogeneous real subroutine family: session `0` stores negated `Bool` values (`!b`) and
session `1` stores shifted `ℕ` values (`k + 1`), distinguished from `hetFuncs` under the dummy
adversary with advantage `1` via session `1`'s backdoor yet realizing `hetFuncs` via
`encodedLatchSim`. -/
def encodedHetFuncs :
    (j : Fin 2) → Protocol 2 (Option (HetSubIn j)) (HetSubOut j) (HetBackQ j) (HetBackR j)
  | ⟨0, _⟩ => encodedLatch (!·) (!·)
  | ⟨1, _⟩ => encodedLatch (· + 1) (· - 1)

theorem encodedHetFuncs_polyBounded : ∀ j, (encodedHetFuncs j).PolyBounded 1
  | ⟨0, _⟩ => encodedLatch_polyBounded (!·) (!·)
  | ⟨1, _⟩ => encodedLatch_polyBounded (· + 1) (· - 1)

theorem encodedHetFuncs_realizes : ∀ j, Realizes (encodedHetFuncs j) (hetFuncs j)
  | ⟨0, _⟩ => encodedLatch_realizes (!·) (!·) Bool.not_not
  | ⟨1, _⟩ => encodedLatch_realizes (· + 1) (· - 1) Nat.succ_sub_one

/-- Non-degenerate heterogeneous `Realizes.composeHetFamily`: replacing both `hetFuncs`
sessions with `encodedHetFuncs` (different types and non-dummy simulators per session) preserves
emulation. -/
theorem composeHetFamily_encodedHetFuncs_emulates :
    Emulates (composeHetFamily hetPairOuter encodedHetFuncs)
      (composeHetFamily hetPairOuter fun j => (hetFuncs j).toProtocol) :=
  Realizes.composeHetFamily hetPairOuter_polyBounded encodedHetFuncs_polyBounded
    hetFuncs_polyBounded encodedHetFuncs_realizes

private def checkSess1Back18 :
    Unit ⊕ (j : Fin 2) × RoutedNetR (HetSubOut j) (HetBackR j) → Bool
  | .inr ⟨j, r⟩ => match j, r with
    | ⟨1, _⟩, .inr (some v) => v == 18
    | _, _ => false
  | _ => false

/-- The dummy adversary distinguishes `composeHetFamily hetPairOuter encodedHetFuncs` from
`composeHetFamily hetPairOuter (fun j => (hetFuncs j).toProtocol)` with advantage `1`, confirming
that `encodedHetFuncs` is genuinely non-identical to `hetFuncs`. -/
example :
    advantage (composeHetFamily hetPairOuter encodedHetFuncs)
      (composeHetFamily hetPairOuter fun j => (hetFuncs j).toProtocol)
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) ∅
      (fun _ _ => do
        let _ ← ProbOracleComp.query (Sum.inl (0, some (true, 17)))
        let r ← ProbOracleComp.query (Sum.inr (Sum.inr (HetMultiNetQ.sub 1 (.inr ()))))
        pure (match r with
          | .inr rnet => checkSess1Back18 rnet
          | _ => false)) 0 [] = 1 := by
  have habs :
      absorbHetMultiHybrid ∅ hetPairOuter
        (fun _ _ => do
          let _ ← ProbOracleComp.query (Sum.inl (0, some (true, 17)))
          let r ← ProbOracleComp.query (Sum.inr (Sum.inr (HetMultiNetQ.sub 1 (.inr ()))))
          pure (match r with
            | .inr rnet => checkSess1Back18 rnet
            | _ => false)) 0 [] =
        (do
          let _ ← ProbOracleComp.query (spec := SSP.depSessionSpec
            fun j => protocolSpec 2 (Option (HetSubIn j)) (HetSubOut j)
              (RoutedNetQ 2 (Option (HetSubIn j)) (HetBackQ j))
              (RoutedNetR (HetSubOut j) (HetBackR j))) ⟨0, .inl (0, some true)⟩
          let _ ← ProbOracleComp.query ⟨1, .inl (0, some 17)⟩
          let r ← ProbOracleComp.query ⟨1, .inr (.inr ())⟩
          pure (checkSess1Back18 (.inr ⟨1, r⟩)) : ProbOracleComp
            (SSP.depSessionSpec fun j => protocolSpec 2 (Option (HetSubIn j)) (HetSubOut j)
              (RoutedNetQ 2 (Option (HetSubIn j)) (HetBackQ j))
              (RoutedNetR (HetSubOut j) (HetBackR j))) Bool) := by
    have hinterp :
        liftHetMultiParty
            (NQ := fun i => RoutedNetQ 2 (Option (HetSubIn i)) (HetBackQ i))
            (NR := fun i => RoutedNetR (HetSubOut i) (HetBackR i))
            ((hetPairOuter 0 ∅).handle (.inl (0, some (true, 17))) ()) =
          (do
            let b' ← ProbOracleComp.query ⟨0, .inl (0, some true)⟩
            let k' ← ProbOracleComp.query ⟨1, .inl (0, some 17)⟩
            pure (pairOpt b' k', (() : (hetPairOuter 0 ∅).State))) := by
      dsimp only [hetPairOuter, liftHetMultiParty]
      erw [OracleComp.interpret_bind, OracleComp.interpret_query]
      dsimp only [OracleComp.sumHandler]
      refine congrArg (_ >>= ·) (funext fun b' => ?_)
      erw [OracleComp.interpret_bind, OracleComp.interpret_query]
      dsimp only [OracleComp.sumHandler]
      refine congrArg (_ >>= ·) (funext fun k' => ?_)
      erw [OracleComp.interpret_pure]
    dsimp only [absorbHetMultiHybrid, pkgAbsorbHetMultiHybrid, Machine.link, routeCorrupt, routeNet,
      pkgMultiHybridWrap, hetPairOuter]
    rw [ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query]
    simp only [StateT.run, Finset.notMem_empty, ↓reduceIte, map_bind]
    erw [hinterp]
    simp only [bind_pure_comp]
    rfl
  have hreal :
      (exec (composeHetFamily hetPairOuter encodedHetFuncs) (dummyAdversary 2 _ _) ∅
        (fun _ _ => do
          let _ ← ProbOracleComp.query (Sum.inl (0, some (true, 17)))
          let r ← ProbOracleComp.query (Sum.inr (Sum.inr (HetMultiNetQ.sub 1 (.inr ()))))
          pure (match r with
            | .inr rnet => checkSess1Back18 rnet
            | _ => false)) 0 []).eval = PMF.pure true := by
    rw [exec_composeHetFamily_dummy, habs]
    simp only [Machine.run, Machine.link, hetSessionRouter, corruptRouter, routeNet, SSP.parFinDep,
      encodedHetFuncs, StateT.run_map, Machine.runFrom_bind, Machine.runFrom_query,
      Machine.closeProgram_map, Machine.closeProgram_bind, OracleComp.pi_succ, OracleComp.pi_zero,
      ProbComp.eval_map, ProbComp.eval_bind]
    simp [StateT.run, encodedLatch, Machine.runFrom_pure, Machine.closeProgram_pure,
      ProbComp.eval_pure, checkSess1Back18]
    rfl
  have hid :
      (exec (composeHetFamily hetPairOuter fun j => (hetFuncs j).toProtocol)
        (dummyAdversary 2 _ _) ∅
        (fun _ _ => do
          let _ ← ProbOracleComp.query (Sum.inl (0, some (true, 17)))
          let r ← ProbOracleComp.query (Sum.inr (Sum.inr (HetMultiNetQ.sub 1 (.inr ()))))
          pure (match r with
            | .inr rnet => checkSess1Back18 rnet
            | _ => false)) 0 []).eval = PMF.pure false := by
    rw [exec_composeHetFamily_dummy, habs]
    simp only [Machine.run, Machine.link, hetSessionRouter, corruptRouter, routeNet, SSP.parFinDep,
      hetFuncs, latchFunc, IdealFunctionality.toProtocol, StateT.run_map, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.closeProgram_map, Machine.closeProgram_bind,
      OracleComp.pi_succ, OracleComp.pi_zero, pure_bind, ProbComp.eval_map, ProbComp.eval_bind]
    simp [StateT.run, ProbOracleComp.sample_pure, Machine.runFrom_pure, Machine.closeProgram_pure,
      ProbComp.eval_pure, checkSess1Back18]
    rfl
  rw [advantage, hreal, hid, Game.advantage_pure_false]
  simp [Game.succProbability]

/-! ### Composed upper bounds and OR-hybrid sharpness witnesses -/

open scoped NNReal in
private theorem bernoulliRat_eval_true_toNNReal {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (r : ℝ≥0) (hr : (r : ℝ) = p) : ((ProbComp.bernoulliRat p).eval true).toNNReal = r := by
  apply NNReal.eq
  rw [hr]
  exact ProbComp.toReal_eval_bernoulliRat_true_of_mem_Icc hp0 hp1

open scoped NNReal in
/-- `composeFamily_coinOutput_emulatesDummyWithin` composes nontrivial per-session rational coins
`1 / 10` and `3 / 10` into the `EmulatesDummyWithin` upper bound `1 / 10 + 3 / 10`. -/
example :
    EmulatesDummyWithin
      (composeFamily (orMultiHybrid 2) fun j : Fin 2 =>
        coinOutputProto (In := Unit) (NQ := Unit)
          (ProbComp.bernoulliRat (if j = 0 then 1 / 10 else 3 / 10)))
      (composeFamily (orMultiHybrid 2) fun _ => falseInitProto (In := Unit) (NQ := Unit))
      (Polynomial.C 2 + 1)
      (fun _ _ => (1 / 10 : ℝ≥0) + 3 / 10) := by
  have h1_10 := bernoulliRat_eval_true_toNNReal
    (by norm_num : (0 : ℚ) ≤ 1 / 10) (by norm_num) (1 / 10) (by norm_num)
  have h3_10 := bernoulliRat_eval_true_toNNReal
    (by norm_num : (0 : ℚ) ≤ 3 / 10) (by norm_num) (3 / 10) (by norm_num)
  have h := composeFamily_coinOutput_emulatesDummyWithin
    (fun j : Fin 2 => ProbComp.bernoulliRat (if j = 0 then 1 / 10 else 3 / 10))
    (fun _ => ProbComp.isQueryBounded_bernoulliRat _)
  simp only [Fin.sum_univ_two, Fin.isValue, ite_true, Fin.reduceEq, ite_false, h1_10, h3_10] at h
  exact h

open scoped NNReal in
private theorem advantage_c1_orMulti_eq
    (S : ExecAdversary 1 Unit Bool
      (MultiNetQ 3 Unit (RoutedNetQ 1 Unit Unit))
      (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (MultiNetQ 3 Unit (RoutedNetQ 1 Unit Unit)))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))) :
    let c1 : Fin 3 → ProbComp Bool := ![
      ProbComp.bernoulliRat (1 / 5), ProbComp.bernoulliRat (2 / 5), ProbComp.bernoulliRat 0]
    Game.advantage
        (ucDummyGame (composeFamily (orMultiHybrid 3) fun j => coinOutputProto (NQ := Unit) (c1 j))
          ⟨∅, askOnceEnv, []⟩ 0)
        (ucGame (composeFamily (orMultiHybrid 3) fun _ => falseInitProto) S
          ⟨∅, askOnceEnv, []⟩ 0) = 13 / 25 := by
  intro c1
  have h1_5 := bernoulliRat_eval_true_toNNReal
    (by norm_num : (0 : ℚ) ≤ 1 / 5) (by norm_num) (1 / 5) (by norm_num)
  have h2_5 := bernoulliRat_eval_true_toNNReal
    (by norm_num : (0 : ℚ) ≤ 2 / 5) (by norm_num) (2 / 5) (by norm_num)
  have h0 := bernoulliRat_eval_true_toNNReal
    (by norm_num : (0 : ℚ) ≤ 0) (by norm_num) 0 (by norm_num)
  have hs1 : (1 : ℝ≥0) - 1 / 5 = 4 / 5 := by
    apply NNReal.eq
    rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
    norm_num
  have hs2 : (1 : ℝ≥0) - 2 / 5 = 3 / 5 := by
    apply NNReal.eq
    rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
    norm_num
  rw [advantage_composeFamily_coinOutput_eq c1 S 0]
  simp only [c1, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [h1_5, h2_5, h0, hs1, hs2, tsub_zero]
  apply NNReal.eq
  rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
  norm_num

open scoped NNReal in
/-- `m = 3` OR sharpness (`![1 / 5, 2 / 5, 0]`), Bonferroni bracketing (`![1 / 5, 2 / 5, 1 / 5]`),
and zero-overlap exactness (`![0, 2 / 5, 0]`). -/
example
    (S : ExecAdversary 1 Unit Bool
      (MultiNetQ 3 Unit (RoutedNetQ 1 Unit Unit))
      (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (MultiNetQ 3 Unit (RoutedNetQ 1 Unit Unit)))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))) :
    let c1 : Fin 3 → ProbComp Bool := ![
      ProbComp.bernoulliRat (1 / 5), ProbComp.bernoulliRat (2 / 5), ProbComp.bernoulliRat 0]
    let c2 : Fin 3 → ProbComp Bool := ![
      ProbComp.bernoulliRat (1 / 5), ProbComp.bernoulliRat (2 / 5), ProbComp.bernoulliRat (1 / 5)]
    let c3 : Fin 3 → ProbComp Bool := ![
      ProbComp.bernoulliRat 0, ProbComp.bernoulliRat (2 / 5), ProbComp.bernoulliRat 0]
    Game.advantage
        (ucDummyGame (composeFamily (orMultiHybrid 3) fun j => coinOutputProto (NQ := Unit) (c1 j))
          ⟨∅, askOnceEnv, []⟩ 0)
        (ucGame (composeFamily (orMultiHybrid 3) fun _ => falseInitProto) S
          ⟨∅, askOnceEnv, []⟩ 0) = 13 / 25 ∧
      (3 / 5 : ℝ) ≤
        (Game.advantage
          (ucDummyGame (composeFamily (orMultiHybrid 3) fun j =>
              coinOutputProto (NQ := Unit) (c2 j))
            ⟨∅, askOnceEnv, []⟩ 0)
          (ucGame (composeFamily (orMultiHybrid 3) fun _ => falseInitProto) S
            ⟨∅, askOnceEnv, []⟩ 0) : ℝ) ∧
      (Game.advantage
          (ucDummyGame (composeFamily (orMultiHybrid 3) fun j =>
              coinOutputProto (NQ := Unit) (c2 j))
            ⟨∅, askOnceEnv, []⟩ 0)
          (ucGame (composeFamily (orMultiHybrid 3) fun _ => falseInitProto) S
            ⟨∅, askOnceEnv, []⟩ 0) : ℝ) ≤ 4 / 5 ∧
      Game.advantage
        (ucDummyGame (composeFamily (orMultiHybrid 3) fun j => coinOutputProto (NQ := Unit) (c3 j))
          ⟨∅, askOnceEnv, []⟩ 0)
        (ucGame (composeFamily (orMultiHybrid 3) fun _ => falseInitProto) S
          ⟨∅, askOnceEnv, []⟩ 0) = 2 / 5 := by
  let c2 : Fin 3 → ProbComp Bool := ![
    ProbComp.bernoulliRat (1 / 5), ProbComp.bernoulliRat (2 / 5), ProbComp.bernoulliRat (1 / 5)]
  let c3 : Fin 3 → ProbComp Bool := ![
    ProbComp.bernoulliRat 0, ProbComp.bernoulliRat (2 / 5), ProbComp.bernoulliRat 0]
  have h1_5 := bernoulliRat_eval_true_toNNReal
    (by norm_num : (0 : ℚ) ≤ 1 / 5) (by norm_num) (1 / 5) (by norm_num)
  have h2_5 := bernoulliRat_eval_true_toNNReal
    (by norm_num : (0 : ℚ) ≤ 2 / 5) (by norm_num) (2 / 5) (by norm_num)
  have h0 := bernoulliRat_eval_true_toNNReal
    (by norm_num : (0 : ℚ) ≤ 0) (by norm_num) 0 (by norm_num)
  have hs2 : (1 : ℝ≥0) - 2 / 5 = 3 / 5 := by
    apply NNReal.eq
    rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
    norm_num
  refine ⟨advantage_c1_orMulti_eq S, ?_, ?_, ?_⟩
  · have hb := (bonferroni_le_advantage_coinOutput c2 S 0).1
    have hioi : ∀ i : Fin 3,
        ∑ j ∈ Finset.Ioi i,
          (((c2 i).eval true).toNNReal : ℝ) * (((c2 j).eval true).toNNReal : ℝ) =
        ∑ j : Fin 3, if i < j then
          (((c2 i).eval true).toNNReal : ℝ) * (((c2 j).eval true).toNNReal : ℝ) else 0 :=
      fun i => by rw [← Finset.sum_filter]; congr 1; ext j; simp
    simp_rw [hioi] at hb
    simp only [c2, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at hb
    rw [h1_5, h2_5] at hb
    norm_num [Fin.lt_def] at hb
    exact hb
  · have hb := (bonferroni_le_advantage_coinOutput c2 S 0).2
    simp only [c2, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hb
    rw [h1_5, h2_5] at hb
    norm_num at hb
    exact hb
  · rw [advantage_composeFamily_coinOutput_eq c3 S 0]
    simp only [c3, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [h2_5, h0, hs2, tsub_zero]
    apply NNReal.eq
    rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
    norm_num

open scoped NNReal in
/-- Direct `Game.IndistinguishableWithin.not_of_lt`, `EmulatesDummyWithin`, and `EmulatesWithin`
refutations (`13 / 25 > 1 / 2`) plus heterogeneous sum-factor sharpness (`c = 1 / 2 < 1` on
`![1, 2, 0]`) via `not_composeFamily_sum_factor_lt`. -/
example
    (S : ExecAdversary 1 Unit Bool
      (MultiNetQ 3 Unit (RoutedNetQ 1 Unit Unit))
      (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (MultiNetQ 3 Unit (RoutedNetQ 1 Unit Unit)))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))) :
    let c1 : Fin 3 → ProbComp Bool := ![
      ProbComp.bernoulliRat (1 / 5), ProbComp.bernoulliRat (2 / 5), ProbComp.bernoulliRat 0]
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (composeFamily (orMultiHybrid 3) fun j => coinOutputProto (NQ := Unit) (c1 j)))
        (ucGame (composeFamily (orMultiHybrid 3) fun _ => falseInitProto) S)
        ucWithinCalls (fun _ _ => 1 / 2) ∧
      ¬ EmulatesDummyWithin
        (composeFamily (orMultiHybrid 3) fun j =>
          coinOutputProto (In := Unit) (NQ := Unit) (c1 j))
        (composeFamily (orMultiHybrid 3) fun _ => falseInitProto (In := Unit) (NQ := Unit))
        1 (fun _ _ => 1 / 2) ∧
      ¬ EmulatesWithin
        (composeFamily (orMultiHybrid 3) fun j =>
          coinOutputProto (In := Unit) (NQ := Unit) (c1 j))
        (composeFamily (orMultiHybrid 3) fun _ => falseInitProto (In := Unit) (NQ := Unit))
        1 (fun _ _ _ => 1 / 2) ∧
      ∃ N : ℕ, 0 < N ∧ (∀ j : Fin 3, (![1, 2, 0] : Fin 3 → ℚ) j / N ≤ 1) ∧
        let coin : Fin 3 → ProbComp Bool :=
          fun j => ProbComp.bernoulliRat ((![1, 2, 0] : Fin 3 → ℚ) j / N)
        let ε : Fin 3 → ℝ≥0 := fun j => ((coin j).eval true).toNNReal
        EmulatesDummyWithin
          (composeFamily (orMultiHybrid 3) fun j =>
            coinOutputProto (In := Unit) (NQ := Unit) (coin j))
          (composeFamily (orMultiHybrid 3) fun _ => falseInitProto (In := Unit) (NQ := Unit))
          (Polynomial.C 3 + 1) (fun _ _ => ∑ j : Fin 3, ε j) ∧
        ∀ S', ¬ Game.IndistinguishableWithin
          (ucDummyGame (composeFamily (orMultiHybrid 3) fun j =>
            coinOutputProto (In := Unit) (NQ := Unit) (coin j)))
          (ucGame (composeFamily (orMultiHybrid 3) fun _ =>
              falseInitProto (In := Unit) (NQ := Unit)) S')
          ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0) * ∑ j : Fin 3, ε j) := by
  have hlt1 : (1 / 2 : ℝ≥0) < 13 / 25 := by
    rw [← NNReal.coe_lt_coe]
    norm_num
  have hsharp := not_composeFamily_sum_factor_lt (m := 3) ![1, 2, 0]
    (fun j => by fin_cases j <;> norm_num) ⟨(0 : Fin 3), by norm_num⟩
    (c := 1 / 2) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Game.IndistinguishableWithin.not_of_lt 0 1 ⟨∅, askOnceEnv, []⟩
      (askOnceEnv_withinCalls 0) ?_
    rw [advantage_c1_orMulti_eq S]
    exact hlt1
  · rintro ⟨S', _, hadv⟩
    have hle :
        Game.advantage
          (ucDummyGame (composeFamily (orMultiHybrid 3) fun j =>
              coinOutputProto (In := Unit) (NQ := Unit)
                ((![ProbComp.bernoulliRat (1 / 5), ProbComp.bernoulliRat (2 / 5),
                  ProbComp.bernoulliRat 0] : Fin 3 → ProbComp Bool) j))
            ⟨∅, askOnceEnv, []⟩ 0)
          (ucGame (composeFamily (orMultiHybrid 3) fun _ =>
              falseInitProto (In := Unit) (NQ := Unit)) S'
            ⟨∅, askOnceEnv, []⟩ 0) ≤ 1 / 2 :=
      hadv ∅ askOnceEnv 1 (fun κ _ => (askOnceEnv_withinCalls κ).mono (by simp)) 0 []
    rw [advantage_c1_orMulti_eq S'] at hle
    exact not_le_of_gt hlt1 hle
  · intro h
    obtain ⟨S', _, _, _, hadv⟩ := h _ _ (dummyAdversary 1 _ _) 1 (dummyAdversary_polyBounded 1 _ _)
    have hle :
        Game.advantage
          (ucDummyGame (composeFamily (orMultiHybrid 3) fun j =>
              coinOutputProto (In := Unit) (NQ := Unit)
                ((![ProbComp.bernoulliRat (1 / 5), ProbComp.bernoulliRat (2 / 5),
                  ProbComp.bernoulliRat 0] : Fin 3 → ProbComp Bool) j))
            ⟨∅, askOnceEnv, []⟩ 0)
          (ucGame (composeFamily (orMultiHybrid 3) fun _ =>
              falseInitProto (In := Unit) (NQ := Unit)) S'
            ⟨∅, askOnceEnv, []⟩ 0) ≤ 1 / 2 :=
      hadv ∅ askOnceEnv 1 (fun κ _ => (askOnceEnv_withinCalls κ).mono (by simp)) 0 []
    rw [advantage_c1_orMulti_eq S'] at hle
    exact not_le_of_gt hlt1 hle
  · obtain ⟨N, hN, hw_le, _, hE, hnot⟩ := hsharp
    exact ⟨N, hN, hw_le, hE, hnot⟩

end CslibFrontierTests.Crypto.UCHetMultiSession

end

/-! ## Multi-session, multi-sender bounded-payload broadcast and Dolev–Strong tests -/

section

namespace CslibFrontierTests.Crypto.UCMultiBCDSWordState

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.DolevStrong
open Turing.MultiTapeTM

private def testCap (κ : ℕ) : ℕ := κ + 1

private def testMsgCap (_ : ℕ) : ℕ := 8

-- Computability witnesses (non-`noncomputable` bindings across the `module` boundary):
private def bc3 := fMultiBCWord 3 testCap testMsgCap
private def ss3 := fMultiSyncSigWord 3 3 testCap testMsgCap
private def ds3 := multiDSWordProtocol 3 2 testCap testMsgCap
private def bcNet3 := multiBCNetPort 3
private def dsNet3 := multiDSRoutedNetPort 3

private theorem testCap_poly : ComputableInPolyTime testCap encUnary encNat :=
  ComputableInPolyTime.binary_add' ComputableInPolyTime.unary_to_binary (.const 1)

private theorem testMsgCap_poly : ComputableInPolyTime testMsgCap encUnary encNat :=
  .const 8

private theorem testMsgCap_bounded : PolynomiallyBounded testMsgCap :=
  polynomiallyBounded_iff_le.mpr ⟨8, 0, fun _ => by simp [testMsgCap]⟩

/-- Concrete `n = 3, t = 2, cap κ = κ + 1, msgCap _ = 8` strict-PPT, `StepPolyBounded`,
call-budget, reachable reply-cap, negative `Machine.IsReplyBounded`, and port round-trip
witnesses. -/
theorem multiBCDS_ppt_and_reply_witnesses (C : Finset (Fin 3))
    (Z : ℕ → List Bool → ProbOracleComp (protocolSpec 3 (MultiBCInput 3)
      (BroadcastOutput (List Bool)) (MultiBCBackQ 3) (BroadcastBackR 3 (List Bool))) Bool) :
    bc3.IsPPT (multiBCPartyPort 3) (multiBCBackPort 3) ∧
      (∃ (c : ℕ) (cert : PPTCertificate bc3.toProtocol WordInterface.empty
          (WordInterface.protocol (multiBCPartyPort 3) (multiBCBackPort 3))),
        StepPolyBounded cert c 1) ∧
      bc3.toProtocol.PolyBounded 0 ∧
      Computational.ReplyCapOn bc3.toProtocol WordInterface.empty
        (WordInterface.protocol (multiBCPartyPort 3) (multiBCBackPort 3)) C Z ∧
      ¬ Machine.IsReplyBounded bc3.toProtocol WordInterface.empty
        (WordInterface.protocol (multiBCPartyPort 3) (multiBCBackPort 3)) ∧
      ss3.IsPPT (multiSyncSigPartyPort 3) (multiSyncSigBackPort 3) ∧
      ds3.IsPPT (multiBCPartyPort 3) (multiDSFullNetPort 3) ∧
      (∃ (c : ℕ) (cert : PPTCertificate ds3 WordInterface.empty
          (WordInterface.protocol (multiBCPartyPort 3) (multiDSFullNetPort 3))),
        StepPolyBounded cert c 1) ∧
      ds3.PolyBounded 0 ∧
      bcNet3.queryDecoder.decode (bcNet3.query (.inr (⟨1, 2⟩, .poll))) = .inr (⟨1, 2⟩, .poll) ∧
      dsNet3.queryDecoder.decode (dsNet3.query (.inr (.inl (⟨0, 1⟩, .stepParty 2)))) =
        .inr (.inl (⟨0, 1⟩, .stepParty 2)) :=
  ⟨fMultiBCWord_isPPT 3 testCap_poly testMsgCap_poly,
    fMultiBCWord_exists_stepPolyBounded 3 testCap_poly testMsgCap_poly,
    fMultiBCWord_polyBounded 3 testCap testMsgCap,
    fMultiBCWord_replyCapOn 3 testCap testMsgCap_bounded C Z,
    not_isReplyBounded_fMultiBCWord 3 testCap testMsgCap,
    fMultiSyncSigWord_isPPT 3 3 testCap_poly testMsgCap_poly,
    multiDSWordProtocol_isPPT 3 2 testCap_poly testMsgCap_poly,
    multiDSWordProtocol_exists_stepPolyBounded 3 2 testCap_poly testMsgCap_poly,
    multiDSWordProtocol_polyBounded 3 2 testCap testMsgCap,
    bcNet3.queryDecoder.decode_enc _,
    dsNet3.queryDecoder.decode_enc _⟩

/-- Exact `exec` equivalence witness and explicit `RepliesFitOn` cap (`4 * 8 + 3 * 3 + 9 = 50` bits)
at `n = 3, t = 2, κ = 1`. -/
theorem multiBCDS_repliesFitOn_and_compose_witness (C : Finset (Fin 3))
    (oracle : WordInterface.empty.Channel × List Bool → StateT Unit PMF (List Bool))
    (prog : ProbOracleComp (protocolSpec 3 (MultiBCInput 3) (BroadcastOutput (List Bool))
      (MultiBCBackQ 3) (BroadcastBackR 3 (List Bool))) Bool)
    (Z : Environment 3 (MultiBCInput 3) (BroadcastOutput (List Bool))
      (RoutedNetQ 3 (MultiBCInput 3) (MultiDSFullNetQ 3))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR 3 (List Bool)))) :
    RepliesFitOn (bc3.toProtocol 1 C) WordInterface.empty
      (WordInterface.protocol (multiBCPartyPort 3) (multiBCBackPort 3)) 0 50 oracle prog
      (MultiBCState.init 2 8 C) () ∧
    exec ds3 (dummyAdversary 3 _ _) C Z 1 [] =
      exec (compose (multiDSHybrid 3 2 testCap testMsgCap) ss3.toProtocol)
        (dummyAdversary 3 _ _) C Z 1 [] :=
  ⟨fMultiBCWord_repliesFitOn 3 testCap testMsgCap 1 0 8 C oracle prog _
      ⟨le_rfl, fun _ h => by simp [MultiBCState.init] at h⟩ (),
    exec_multiDSWordProtocol_eq_compose 2 testCap testMsgCap _ C Z 1 []⟩

/-- Non-vacuous multi-session separation on `fMultiBCWord` (`n = 3, κ = 1`, `cap = 2, msgCap = 8`):
sessions `(0, 0)` and `(1, 1)` deliver distinct bitstrings `[true]` and `[false, true]` to party `2`
without cross-session interference, while untouched `(0, 1)` returns `none` and the table stays
well-formed with at most `2 * 3` entries. -/
theorem multiBC_session_separation :
    let k₀ : MultiBCSid 3 := ⟨0, 0⟩
    let k₁ : MultiBCSid 3 := ⟨1, 1⟩
    let s₀ : MultiBCState 3 := MultiBCState.init 2 8 ∅
    let s₁ := (s₀.onInput 0 (k₀, .broadcast [true])).2
    let s₂ := (s₁.onInput 1 (k₁, .broadcast [false, true])).2
    let s₃ := (s₂.onBackdoor (k₀, .finalize)).2
    let s₄ := (s₃.onBackdoor (k₁, .finalize)).2
    let s₅ := (s₄.onBackdoor (k₀, .deliver 2)).2
    let s₆ := (s₅.onBackdoor (k₁, .deliver 2)).2
    (s₆.onInput 2 (k₀, .poll)).1 = some (.delivered (some [true])) ∧
      (s₆.onInput 2 (k₁, .poll)).1 = some (.delivered (some [false, true])) ∧
      (s₆.onInput 2 (⟨0, 1⟩, .poll)).1 = none ∧
      (s₆.onInput 0 (k₁, .poll)).1 = none ∧
      s₆.sessions.length = 2 ∧
      s₆.sessions.length ≤ 2 * 3 := by
  decide

private def stepAll3 (k : MultiBCSid 3) (tbl : MultiDSWordState 3) : MultiDSWordState 3 :=
  let t0 := (multiDSWordStep 2 2 8 ∅ (.inr (.inl (k, .stepParty 0))) tbl).2
  let t1 := (multiDSWordStep 2 2 8 ∅ (.inr (.inl (k, .stepParty 1))) t0).2
  (multiDSWordStep 2 2 8 ∅ (.inr (.inl (k, .stepParty 2))) t1).2

private def runRound3 (k : MultiBCSid 3) (tbl : MultiDSWordState 3) : MultiDSWordState 3 :=
  (multiDSWordStep 2 2 8 ∅ (.inr (.inr (.inr (k, .advanceRound)))) (stepAll3 k tbl)).2

/-- Non-vacuous multi-session separation on `multiDSWordProtocol` (`n = 3, t = 2, cap = 2,
msgCap = 8, C = ∅`): interleaved 3-round executions of `(0, 0)` and `(1, 1)` deliver `[true]` and
`[false, true]` independently to party `2`, leaving untouched `(0, 1)` at `none`. -/
theorem multiDS_session_separation :
    let k₀ : MultiBCSid 3 := ⟨0, 0⟩
    let k₁ : MultiBCSid 3 := ⟨1, 1⟩
    let t0 : MultiDSWordState 3 := []
    let t1 := (multiDSWordStep 2 2 8 ∅ (.inl (0, (k₀, .broadcast [true]))) t0).2
    let t2 := (multiDSWordStep 2 2 8 ∅ (.inl (1, (k₁, .broadcast [false, true]))) t1).2
    let t3 := runRound3 k₁ (runRound3 k₀ t2)
    let t4 := runRound3 k₀ (runRound3 k₁ t3)
    let t5 := runRound3 k₁ (runRound3 k₀ t4)
    let t6 := stepAll3 k₁ (stepAll3 k₀ t5)
    (multiDSWordStep 2 2 8 ∅ (.inl (2, (k₀, .poll))) t6).1 = some (.delivered (some [true])) ∧
      (multiDSWordStep 2 2 8 ∅ (.inl (2, (k₁, .poll))) t6).1 =
        some (.delivered (some [false, true])) ∧
      (multiDSWordStep 2 2 8 ∅ (.inl (2, (⟨0, 1⟩, .poll))) t6).1 = none ∧
      t6.length = 2 := by
  decide

/-- Negative and exact boundary checks at `n = 3, cap = 2, msgCap = 8`: oversized `9`-bit payloads
and out-of-range `sid = 2` are rejected across `fMultiBCWord`, `fMultiSyncSigWord`, and
`multiDSWordProtocol` without mutating or growing state (including corrupt-sender backdoor calls),
while `sid = 1` with an `8`-bit payload is accepted. -/
theorem multiBCDS_boundary_rejections :
    let big := List.replicate 9 true
    let exact8 := List.replicate 8 true
    let bigCh : SyncSigChain 3 (List Bool) := ⟨big, [0]⟩
    let sBC : MultiBCState 3 := MultiBCState.init 2 8 {0}
    let sSS : MultiSyncSigWordState 3 := MultiSyncSigWordState.init 2 8 {0}
    let sDS : MultiDSWordState 3 := []
    (sBC.onInput 1 (⟨0, 1⟩, .broadcast big)).1 = none ∧
      (sBC.onInput 1 (⟨0, 1⟩, .broadcast big)).2.sessions.length = 0 ∧
      (sBC.onBackdoor (⟨0, 0⟩, .corruptBroadcast (some big))).1 = .ack ∧
      (sBC.onBackdoor (⟨0, 0⟩, .corruptBroadcast (some big))).2.sessions.length = 0 ∧
      (sBC.onInput 1 (⟨2, 1⟩, .broadcast [true])).1 = none ∧
      (sBC.onInput 1 (⟨2, 1⟩, .broadcast [true])).2.sessions.length = 0 ∧
      (sBC.onBackdoor (⟨2, 0⟩, .poll)).1 = .ack ∧
      (sBC.onBackdoor (⟨2, 0⟩, .poll)).2.sessions.length = 0 ∧
      (sBC.onInput 1 (⟨1, 1⟩, .broadcast exact8)).2.sessions.length = 1 ∧
      (sSS.onInput 3 1 (⟨0, 1⟩, .sendRound 0 {bigCh})).1 = none ∧
      (sSS.onInput 3 1 (⟨0, 1⟩, .sendRound 0 {bigCh})).2.sessions.length = 0 ∧
      (sSS.onBackdoor 3 (⟨0, 0⟩, .inject 1 bigCh)).1 = .injected false ∧
      (sSS.onBackdoor 3 (⟨0, 0⟩, .inject 1 bigCh)).2.sessions.length = 0 ∧
      (sSS.onInput 3 1 (⟨2, 1⟩, .readInbox)).1 = none ∧
      (sSS.onBackdoor 3 (⟨2, 0⟩, .advanceRound)).1 = .advanced false ∧
      (sSS.onBackdoor 3 (⟨2, 0⟩, .advanceRound)).2.sessions.length = 0 ∧
      (multiDSWordStep 2 2 8 {0} (.inl (1, (⟨0, 1⟩, .broadcast big))) sDS).2.length = 0 ∧
      (multiDSWordStep 2 2 8 {0}
        (.inr (.inr (.inl (0, (⟨0, 0⟩, .sendRound 0 {bigCh}))))) sDS).2.length = 0 ∧
      (multiDSWordStep 2 2 8 {0} (.inr (.inr (.inr (⟨0, 0⟩, .inject 1 bigCh)))) sDS).2.length = 0 ∧
      (multiDSWordStep 2 2 8 {0} (.inl (1, (⟨2, 1⟩, .broadcast [true]))) sDS).2.length = 0 ∧
      (multiDSWordStep 2 2 8 {0} (.inr (.inl (⟨2, 1⟩, .stepParty 1))) sDS).2.length = 0 ∧
      (multiDSWordStep 2 2 8 {0} (.inr (.inr (.inr (⟨2, 0⟩, .advanceRound)))) sDS).2.length = 0 ∧
      (multiDSWordStep 2 2 8 {0} (.inl (1, (⟨1, 1⟩, .broadcast exact8))) sDS).2.length = 1 := by
  decide

/-! ### Multi-session Dolev–Strong simulator and strict-PPT UC emulation tests -/

open Cslib.Crypto Cslib.Probability

private abbrev TestRealQ3 : Type := RoutedNetQ 3 (MultiBCInput 3) (MultiDSFullNetQ 3)
private abbrev TestRealR3 : Type :=
  RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR 3 (List Bool))

-- Computability witnesses for `multiDSWordSim` and `multiDSWordProtocol` across `module` boundary:
private def sim3_2 := multiDSWordSim 3 2 testCap testMsgCap
private def dummy3 := dummyAdversary 3 TestRealQ3 TestRealR3

/-- Concrete `n = 3` strict-PPT, `SteadyAdversaryAdmissible`, `compSim`, step-bound,
threshold-`2`, and dishonest-majority `t = 2` (including scaling `msgCap = testCap`) emulation
witnesses, plus `multiDSClampReply` boundary behavior. -/
theorem multiDSWordRealize_ppt_and_emulation_witnesses {Q R : Type} (control : WordPort Q R) :
    sim3_2.IsPPT (multiBCNetPort 3) (multiDSRoutedNetPort 3) ∧
      sim3_2.PolyBounded 2 ∧
      SteadyAdversaryAdmissible (multiBCNetPort 3) (multiDSRoutedNetPort 3) sim3_2 ∧
      (compSim sim3_2 dummy3).IsPPT (multiBCNetPort 3) (multiDSRoutedNetPort 3) ∧
      (∃ (cR cS : ℕ) (cert : PPTCertificate sim3_2
          (WordInterface.net (multiBCNetPort 3)) (WordInterface.net (multiDSRoutedNetPort 3))),
        ∀ (p : PPTParam 3) (q : TestRealQ3) (s : MultiDSWordSimState 3)
          (y : TestRealR3 × MultiDSWordSimState 3),
          y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (multiBCNetPort 3))
            p.replyBound (((sim3_2 p.secParam p.corrupted).handle q).run s)) →
          ((multiDSRoutedNetPort 3).reply y.1).length ≤
              ((cert.codec p.secParam p.corrupted).enc s).length +
                cR * (((multiDSRoutedNetPort 3).query q).length + 1) ∧
            ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
              ((cert.codec p.secParam p.corrupted).enc s).length +
                cS * (((multiDSRoutedNetPort 3).query q).length +
                  min (testMsgCap p.secParam) p.replyBound + 1)) ∧
      Computational.ConcreteEmulates
        (multiDSWordThresholdRuntimeSource 3 2 control) (multiDSWordRuntimeTarget 3 control)
        ds3 bc3.toProtocol (fun _ b => b) (fun _ _ => 0) ∧
      Computational.EmulatesOn (multiBCPartyPort 3) control
        (multiDSWordThresholdSource 3 2 control) (multiDSWordTarget 3 Q R)
        ds3 bc3.toProtocol ∧
      Computational.ConcreteEmulates
        (multiDSWordRuntimeSource 3 control) (multiDSWordRuntimeTarget 3 control)
        ds3 bc3.toProtocol (fun _ b => b) (fun _ _ => 0) ∧
      Computational.EmulatesOn (multiBCPartyPort 3) control
        (multiDSWordSource 3 control) (multiDSWordTarget 3 Q R)
        ds3 bc3.toProtocol ∧
      Computational.EmulatesOn (multiBCPartyPort 3) control
        (multiDSWordSource 3 control) (multiDSWordTarget 3 Q R)
        (multiDSWordProtocol 3 2 testCap testCap) (fMultiBCWord 3 testCap testCap).toProtocol ∧
      multiDSClampReply (n := 3) 8 (.inr (.status (some (List.replicate 8 true)) none {0})) =
        .inr (.status (some (List.replicate 8 true)) none ∅) ∧
      multiDSClampReply (n := 3) 8 (.inr (.status (some (List.replicate 9 true)) none ∅)) =
        .inr .ack ∧
      ((sim3_2 1 {0}).handle (.inr (.inl (⟨2, 1⟩, .stepParty 1)))).run [] =
        pure (.inr (.inl .ack), []) ∧
      ((sim3_2 1 {0}).handle
        (.inr (.inr (.inr (⟨0, 0⟩, .inject 1 ⟨List.replicate 9 true, [0]⟩))))).run [] =
        pure (.inr (.inr (.inr (.injected false))), []) :=
  ⟨multiDSWordSim_isPPT 3 2 testCap_poly testMsgCap_poly,
    multiDSWordSim_polyBounded 3 2 testCap testMsgCap,
    steadyAdversaryAdmissible_multiDSWordSim 3 2 testCap_poly testMsgCap_poly testMsgCap_bounded,
    isPPT_compSim_multiDSWordSim 3 2 testCap_poly testMsgCap_poly
      (multiDSWordSource_eligible_dummy 3).2,
    multiDSWordSim_exists_stepBound 3 2 testCap_poly testMsgCap_poly,
    multiDSWord_concreteEmulates_of_card_le 3 2 testCap_poly testMsgCap_poly control,
    multiDSWord_emulatesOn_admissible_of_card_le 3 2 testCap_poly testMsgCap_poly control,
    multiDSWord_concreteEmulates 3 testCap_poly testMsgCap_poly control,
    multiDSWord_emulatesOn_admissible 3 testCap_poly testMsgCap_poly control,
    multiDSWord_emulatesOn_admissible 3 testCap_poly testCap_poly control,
    by decide,
    by decide,
    by
      dsimp only [sim3_2, multiDSWordSim, StateT.run]
      rw [ite_eq_right (by decide)]
      rfl,
    by
      dsimp only [sim3_2, multiDSWordSim, StateT.run]
      rw [ite_eq_right (by decide)]
      rfl⟩

private def runMultiNet3 :
    List (MultiDSFullNetQ 3) →
      ProbOracleComp (execSpec 3 (MultiBCInput 3) (BroadcastOutput (List Bool))
        TestRealQ3 TestRealR3) Unit
  | [] => pure ()
  | a :: rest => queryAdv (.inr a) >>= fun _ => runMultiNet3 rest

private def kHon3 : MultiBCSid 3 := ⟨0, 1⟩
private def kCor3 : MultiBCSid 3 := ⟨1, 0⟩

private def roundHon12 (k : MultiBCSid 3) : List (MultiDSFullNetQ 3) :=
  [.inl (k, .stepParty 1), .inl (k, .stepParty 2), .inr (.inr (k, .advanceRound))]

/-- Interleaved `n = 3, t = 2, C = {0}` schedule: honest sender `1` on `⟨0, 1⟩` and equivocating
corrupt sender `0` on `⟨1, 0⟩` (injecting `[true]` to party `1` and `[false]` to party `2`). -/
private def mixedActs3 : List (MultiDSFullNetQ 3) :=
  [.inl (kCor3, .stepParty 1), .inl (kCor3, .stepParty 2),
    .inr (.inr (kCor3, .inject 1 ⟨[true], [0]⟩)),
    .inr (.inr (kCor3, .inject 2 ⟨[false], [0]⟩)),
    .inr (.inr (kCor3, .advanceRound))] ++
  roundHon12 kHon3 ++ roundHon12 kCor3 ++ roundHon12 kHon3 ++
  roundHon12 kCor3 ++ roundHon12 kHon3 ++
  [.inl (kHon3, .stepParty 1), .inl (kHon3, .stepParty 2),
    .inl (kCor3, .stepParty 1), .inl (kCor3, .stepParty 2)]

/-- Active scaling-payload environment broadcasting `z` on honest session `⟨0, 1⟩`, driving `acts`
across both sessions, and checking party `2`'s outputs on `⟨0, 1⟩` (`some z`) and `⟨1, 0⟩`
(`none`). -/
private def activeMultiDSEnv (acts : List (MultiDSFullNetQ 3)) :
    Environment 3 (MultiBCInput 3) (BroadcastOutput (List Bool)) TestRealQ3 TestRealR3 :=
  fun _ z => do
    let _ ← queryParty 1 (kHon3, .broadcast z)
    runMultiNet3 acts
    let o₁ ← queryParty 2 (kHon3, .poll)
    let o₂ ← queryParty 2 (kCor3, .poll)
    pure (decide (o₁ = some (.delivered (some z))) && decide (o₂ = some (.delivered none)))

private def activeMultiDSPoll (e : EnvParam) :
    ProbOracleComp (execSpec 3 (MultiBCInput 3) (BroadcastOutput (List Bool))
      TestRealQ3 TestRealR3) Bool :=
  queryParty 2 (kHon3, .poll) >>= fun o₁ =>
    queryParty 2 (kCor3, .poll) >>= fun o₂ =>
      pure (decide (o₁ = some (.delivered (some e.aux))) &&
        decide (o₂ = some (.delivered none)))

private theorem computable_activeMultiDS_bc :
    ComputableInPolyTime
      (fun e : EnvParam => (multiBCPartyPort 3).query (1, (kHon3, .broadcast e.aux)))
      encEnvParam encBits :=
  (show ComputableInPolyTime (fun e : EnvParam => ((1 : Fin 3), (kHon3, some e.aux)))
    encEnvParam (encProd (encFinEnum (Fin 3))
      (encProd (encMultiBCSid 3) (encSilentOption encBits))) by realize_ppt).encoding_comp

private theorem computable_activeMultiDS_check :
    ComputableInPolyTime
      (fun q : (EnvParam × List Bool) × List Bool =>
        decide (q.1.2 = (multiBCPartyPort 3).reply (some (.delivered (some q.1.1.aux)))) &&
          decide (q.2 = (multiBCPartyPort 3).reply (some (.delivered none))))
      (encProd (encProd encEnvParam encBits) encBits) encBool := by
  let E₂ := encProd (encProd encEnvParam encBits) encBits
  have hexp : ComputableInPolyTime
      (fun q : (EnvParam × List Bool) × List Bool =>
        (multiBCPartyPort 3).reply (some (.delivered (some q.1.1.aux)))) E₂ encBits :=
    (show ComputableInPolyTime
      (fun q : (EnvParam × List Bool) × List Bool => some (some q.1.1.aux))
      E₂ (encSilentOption (encSilentOption encBits)) by realize_ppt).encoding_comp
  have _ := hexp
  realize_ppt

private theorem activeMultiDSPoll_isPPT :
    IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith (WordInterface.exec (multiBCPartyPort 3) (multiDSRoutedNetPort 3))
        e.replyBound (activeMultiDSPoll e) := by
  let iface := WordInterface.exec (multiBCPartyPort 3) (multiDSRoutedNetPort 3)
  let pp := multiBCPartyPort 3
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by realize_ppt
  have hpoll2 : IsOraclePPTOn (encProd encEnvParam encBits) encBool fun p =>
      ProbOracleComp.lowerWith iface p.1.replyBound
        (ProbOracleComp.query (Sum.inl (2, (kCor3, BroadcastInput.poll))) >>= fun o₂ =>
          pure (decide (p.2 = pp.reply (some (.delivered (some p.1.aux)))) &&
            decide (pp.reply o₂ = pp.reply (some (.delivered none))))) :=
    iface.isOraclePPTOn_lowerWith_queryBind
      (q := fun _ => Sum.inl (2, (kCor3, .poll)))
      (k := fun p w₂ => pure (decide (p.2 = pp.reply (some (.delivered (some p.1.aux)))) &&
        decide (w₂ = pp.reply (some (.delivered none)))))
      (.const _) (.const _) (hlim.comp (.fst _ _))
      (iface.isOraclePPTOn_lowerWith_pure computable_activeMultiDS_check)
  refine (iface.isOraclePPTOn_lowerWith_queryBind
    (q := fun _ => Sum.inl (2, (kHon3, .poll)))
    (k := fun e w₁ => ProbOracleComp.query (Sum.inl (2, (kCor3, BroadcastInput.poll))) >>=
      fun o₂ => pure (decide (w₁ = pp.reply (some (.delivered (some e.aux)))) &&
        decide (pp.reply o₂ = pp.reply (some (.delivered none)))))
    (.const _) (.const _) hlim hpoll2).of_eq fun e =>
      congrArg (ProbOracleComp.lowerWith iface e.replyBound) <| bind_congr fun o₁ =>
        bind_congr fun o₂ => congrArg pure ?_
  change (decide (pp.reply o₁ = pp.reply (some (.delivered (some e.aux)))) &&
      decide (pp.reply o₂ = pp.reply (some (.delivered none)))) = _
  rw [decide_eq_decide.mpr pp.reply.injective.eq_iff,
    decide_eq_decide.mpr pp.reply.injective.eq_iff]

private theorem activeMultiDSEnv_isPPT (acts : List (MultiDSFullNetQ 3)) :
    (activeMultiDSEnv acts).IsPPT (multiBCPartyPort 3) (multiDSRoutedNetPort 3) := by
  let iface := WordInterface.exec (multiBCPartyPort 3) (multiDSRoutedNetPort 3)
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by realize_ppt
  have htail : ∀ l : List (MultiDSFullNetQ 3),
      IsOraclePPTOn encEnvParam encBool fun e =>
        ProbOracleComp.lowerWith iface e.replyBound
          (runMultiNet3 l >>= fun _ => activeMultiDSPoll e) := by
    intro l
    induction l with
    | nil =>
      exact activeMultiDSPoll_isPPT.of_eq fun _ => by simp only [runMultiNet3, pure_bind, iface]
    | cons a _ ih =>
      exact (iface.isOraclePPTOn_lowerWith_queryIgnore (fun _ => .inr (.inr a))
        (.const _) (.const _) hlim ih).of_eq fun _ => by
          simp only [runMultiNet3, queryAdv, bind_assoc]
  let q0 (e : EnvParam) :
      (Fin 3 × MultiBCInput 3) ⊕ TestRealQ3 := .inl (1, (kHon3, .broadcast e.aux))
  have hch : ComputableInPolyTime (fun e => iface.channel (q0 e))
      encEnvParam (encFinite iface.Channel) :=
    (ComputableInPolyTime.const (encIn := encEnvParam) (encOut := encFinite iface.Channel)
      (Sum.inl ())).of_enc_eq fun _ => rfl
  have hreq : ComputableInPolyTime (fun e => iface.request (q0 e)) encEnvParam encBits :=
    computable_activeMultiDS_bc.of_enc_eq fun _ => rfl
  have h0 := iface.isOraclePPTOn_lowerWith_queryIgnore q0 hch hreq hlim (htail acts)
  dsimp only [Environment.IsPPT]
  exact h0.of_eq fun e =>
    congrArg (ProbOracleComp.lowerWith
      (WordInterface.exec (multiBCPartyPort 3) (multiDSRoutedNetPort 3)) e.replyBound) rfl

private theorem closeEval_runMultiNet3 (t κ : ℕ) (C : Finset (Fin 3))
    (acts : List (MultiDSFullNetQ 3)) (tbl : MultiDSWordState 3) :
    Machine.closeEval ((corruptRouter C (multiDSWordProtocol 3 t testCap testMsgCap κ C)).runFrom
        (runMultiNet3 acts) tbl) =
      PMF.pure ((), acts.foldl
        (fun s a => (multiDSWordStep t (testCap κ) (testMsgCap κ) C (.inr a) s).2) tbl) := by
  let M := corruptRouter C (multiDSWordProtocol 3 t testCap testMsgCap κ C)
  induction acts generalizing tbl with
  | nil =>
    exact (congrArg Machine.closeEval (Machine.runFrom_pure M () tbl)).trans
      (Machine.closeEval_pure _)
  | cons a _ ih =>
    have hs : Machine.closeEval ((M.handle (.inr (.inr a))).run tbl) =
        PMF.pure (.inr (multiDSWordStep t (testCap κ) (testMsgCap κ) C (.inr a) tbl).1,
          (multiDSWordStep t (testCap κ) (testMsgCap κ) C (.inr a) tbl).2) := by
      have hm : ((M.handle (.inr (.inr a))).run tbl) =
          pure (.inr (multiDSWordStep t (testCap κ) (testMsgCap κ) C (.inr a) tbl).1,
            (multiDSWordStep t (testCap κ) (testMsgCap κ) C (.inr a) tbl).2) :=
        (congrFun (congrArg StateT.run
          (corruptRouter_handle_inr_inr C (multiDSWordProtocol 3 t testCap testMsgCap κ C) a))
          tbl).trans ((StateT.run_map Sum.inr _ tbl).trans rfl)
      exact (congrArg Machine.closeEval hm).trans (Machine.closeEval_pure _)
    exact (Machine.closeEval_runFrom_query_pure M (.inr (.inr a)) tbl _ _ _ hs).trans (ih _)

private theorem mixedActs3_outcomes :
    let C : Finset (Fin 3) := {0}
    let m : List Bool := [true, false]
    let t1 := (multiDSWordStep 2 2 8 C (.inl (1, (kHon3, .broadcast m))) []).2
    let t2 := mixedActs3.foldl (fun s a => (multiDSWordStep 2 2 8 C (.inr a) s).2) t1
    let p1 := multiDSWordStep 2 2 8 C (.inl (2, (kHon3, .poll))) t2
    let p2 := multiDSWordStep 2 2 8 C (.inl (2, (kCor3, .poll))) p1.2
    p1.1 = some (.delivered (some m)) ∧ p2.1 = some (.delivered none) := by
  decide

private theorem activeMultiDSEnv_real_of (acts : List (MultiDSFullNetQ 3)) (m : List Bool)
    (ho :
      let C : Finset (Fin 3) := {0}
      let t1 := (multiDSWordStep 2 2 8 C (.inl (1, (kHon3, .broadcast m))) []).2
      let t2 := acts.foldl (fun s a => (multiDSWordStep 2 2 8 C (.inr a) s).2) t1
      let p1 := multiDSWordStep 2 2 8 C (.inl (2, (kHon3, .poll))) t2
      let p2 := multiDSWordStep 2 2 8 C (.inl (2, (kCor3, .poll))) p1.2
      p1.1 = some (.delivered (some m)) ∧ p2.1 = some (.delivered none)) :
    (exec ds3 dummy3 ({0} : Finset (Fin 3)) (activeMultiDSEnv acts) 1 m).eval = PMF.pure true := by
  let C : Finset (Fin 3) := {0}
  let P := multiDSWordProtocol 3 2 testCap testMsgCap 1 C
  let M := corruptRouter C P
  let mk (s : MultiDSWordState 3) : M.State := s
  let t1 := (multiDSWordStep 2 2 8 C (.inl (1, (kHon3, .broadcast m))) []).2
  let t2 := acts.foldl (fun s a => (multiDSWordStep 2 2 8 C (.inr a) s).2) t1
  let p1 := multiDSWordStep 2 2 8 C (.inl (2, (kHon3, .poll))) t2
  let p2 := multiDSWordStep 2 2 8 C (.inl (2, (kCor3, .poll))) p1.2
  have hp : ∀ (i : Fin 3) (_ : i ∉ C) (q : MultiBCInput 3) (s : MultiDSWordState 3),
      Machine.closeEval ((M.handle (.inl (i, q))).run (mk s)) =
        PMF.pure ((multiDSWordStep 2 2 8 C (.inl (i, q)) s).1,
          mk (multiDSWordStep 2 2 8 C (.inl (i, q)) s).2) := fun i hi q s =>
    (congrArg Machine.closeEval
      (congrFun (congrArg StateT.run (corruptRouter_handle_inl_of_notMem C P hi q)) s)).trans
      (Machine.closeEval_pure _)
  obtain ⟨ho1, ho2⟩ := ho
  change (exec (multiDSWordProtocol 3 2 testCap testMsgCap) dummy3 C
    (activeMultiDSEnv acts) 1 m).eval = PMF.pure true
  rw [dummy3, exec_dummyAdversary]
  change (M.run (activeMultiDSEnv acts 1 m)).eval = PMF.pure true
  have hinit : M.init.eval = PMF.pure (mk []) := ProbComp.eval_pure _
  have hmid : Machine.closeEval (M.runFrom (runMultiNet3 acts) (mk t1)) =
      PMF.pure ((), mk t2) := closeEval_runMultiNet3 2 1 C acts t1
  have hrun : Machine.closeEval (M.runFrom (activeMultiDSEnv acts 1 m) (mk [])) =
      PMF.pure (true, mk p2.2) := by
    refine (Machine.closeEval_runFrom_query_pure M (.inl (1, (kHon3, .broadcast m))) (mk []) _ _ _
      (hp 1 (by decide) _ [])).trans ?_
    rw [Machine.runFrom_bind, Machine.closeEval_bind, hmid, PMF.pure_bind]
    refine (Machine.closeEval_runFrom_query_pure M (.inl (2, (kHon3, .poll))) (mk t2) _ _ _
      (hp 2 (by decide) _ t2)).trans ?_
    refine (Machine.closeEval_runFrom_query_pure M (.inl (2, (kCor3, .poll))) (mk p1.2) _ _ _
      (hp 2 (by decide) _ p1.2)).trans ?_
    rw [Machine.runFrom_pure, Machine.closeEval_pure]
    have hb : (decide (p1.1 = some (.delivered (some m))) &&
        decide (p2.1 = some (.delivered none))) = true := by
      rw [show p1.1 = some (.delivered (some m)) from ho1,
        show p2.1 = some (.delivered none) from ho2,
        decide_eq_true rfl, decide_eq_true rfl, Bool.and_self]
    exact congrArg (fun b => PMF.pure (b, mk p2.2)) hb
  rw [Machine.eval_run_eq_bind_closeEval, hinit, PMF.pure_bind, hrun, PMF.pure_map]

/-- Broken protocol delivering `some [true]` on every honest poll without any broadcast. -/
private def forgeMultiDS3 :
    Protocol 3 (MultiBCInput 3) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ 3) (DSFullNetR 3 (List Bool)) := fun _ _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl _ => fun () => pure (some (.delivered (some [true])), ())
      | .inr nq => fun () => pure (multiDSNetReject nq, ()) }

/-- Non-vacuous `n = 3` multi-session (honest `⟨0, 1⟩` + equivocating corrupt `⟨1, 0⟩`) real/ideal
and `compose` agreement, `RuntimeBudget` positive polynomial schedule (with scaling sampler
`encUnary κ`) and zero-state rejection, threshold-`1` acceptance/rejection, and both threshold-`2`
and dishonest-majority `t = 2` dummy/general witnesses. -/
theorem multiDSWordRealize_nonvacuity (C : Finset (Fin 3)) (tapes steps : ℕ) :
    let Z := activeMultiDSEnv mixedActs3
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (exec ds3 dummy3 {0} Z 1 [true, false]).eval = PMF.pure true ∧
      (exec bc3.toProtocol sim3_2 {0} Z 1 [true, false]).eval = PMF.pure true ∧
      (exec (compose (multiDSHybrid 3 2 testCap testMsgCap) ss3.toProtocol)
        dummy3 {0} Z 1 [true, false]).eval = PMF.pure true ∧
      (exec ds3 dummy3 C Z 1 [true, false]).eval =
        (exec bc3.toProtocol sim3_2 C Z 1 [true, false]).eval ∧
      (exec ds3 dummy3 C Z 1 [true, false]).eval =
        (exec bc3.toProtocol (compSim sim3_2 dummy3) C Z 1 [true, false]).eval ∧
      Computational.Close (exec ds3 dummy3 {0, 1} Z) (exec bc3.toProtocol sim3_2 {0, 1} Z) ∧
      Computational.Close (exec ds3 dummy3 {0, 1} Z)
        (exec bc3.toProtocol (compSim sim3_2 dummy3) {0, 1} Z) ∧
      Computational.Close (exec ds3 dummy3 C Z) (exec bc3.toProtocol sim3_2 C Z) ∧
      Computational.Close (exec ds3 dummy3 C Z)
        (exec bc3.toProtocol (compSim sim3_2 dummy3) C Z) ∧
      (∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ κ, (multiDSWordRuntimeSource 3 (multiDSRoutedNetPort 3)).tester κ (budget κ)
            dummy3 C Z draw ∧
          Game.advantage (Computational.sampled (exec ds3 dummy3 C Z) draw κ)
            (Computational.sampled (exec bc3.toProtocol (compSim sim3_2 dummy3) C Z) draw κ) = 0 ∧
          (multiDSWordThresholdRuntimeSource 3 1 (multiDSRoutedNetPort 3)).tester κ (budget κ)
            dummy3 {0} Z draw ∧
          Game.advantage (Computational.sampled (exec ds3 dummy3 {0} Z) draw κ)
            (Computational.sampled (exec bc3.toProtocol (compSim sim3_2 dummy3) {0} Z) draw κ) = 0 ∧
          (multiDSWordThresholdRuntimeSource 3 1 (multiDSRoutedNetPort 3)).tester κ (budget κ)
            dummy3 Finset.univ Z draw ∧
          ¬ (multiDSWordThresholdRuntimeSource 3 1 (multiDSRoutedNetPort 3)).tester κ (budget κ)
            dummy3 {0, 1} Z draw) ∧
      ¬ (multiDSWordRuntimeSource 3 (multiDSRoutedNetPort 3)).tester 0
        ⟨⟨tapes, 0, steps⟩, ⟨1, 1, 1⟩, 0, 0⟩ dummy3 C Z draw ∧
      ¬ (multiDSWordRuntimeSource 3 (multiDSRoutedNetPort 3)).tester 0
        ⟨⟨1, 1, 1⟩, ⟨tapes, 0, steps⟩, 0, 0⟩ dummy3 C Z draw := by
  intro Z draw
  have hZ := activeMultiDSEnv_isPPT mixedActs3
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  obtain ⟨b, hb, -, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  have hreal := activeMultiDSEnv_real_of mixedActs3 [true, false] mixedActs3_outcomes
  have hD := multiDSWordSource_eligible_dummy 3
  have wC := multiDSWord_concreteWitness 3 testCap_poly testMsgCap_poly (multiDSRoutedNetPort 3) hD
  have wC2 := multiDSWord_concreteWitness_of_card_le 3 2 testCap_poly testMsgCap_poly
    (multiDSRoutedNetPort 3) hD
  refine ⟨hreal,
    (eval_exec_multiDSWordProtocol_eq_ideal 2 testCap testMsgCap {0}
      (Or.inl (by decide)) Z 1 [true, false]).symm.trans hreal,
    (congrArg ProbComp.eval (exec_multiDSWordProtocol_eq_compose 2 testCap testMsgCap
      dummy3 {0} Z 1 [true, false])).symm.trans hreal,
    eval_exec_multiDSWordProtocol_eq_ideal_all testCap testMsgCap C Z 1 [true, false],
    eval_exec_multiDSWordProtocol_eq_ideal_adv_all testCap testMsgCap dummy3 C Z 1 [true, false],
    (multiDSWordDummyWitness_of_card_le 3 2 testCap_poly testMsgCap_poly).close
      {0, 1} Z ⟨hZ, Or.inl (by decide)⟩,
    (multiDSWordWitness_of_card_le 3 2 testCap_poly testMsgCap_poly (multiDSRoutedNetPort 3)
      hD).close {0, 1} Z ⟨hZ, Or.inl (by decide)⟩,
    (multiDSWordDummyWitness 3 testCap_poly testMsgCap_poly).close C Z ⟨hZ, trivial⟩,
    (multiDSWordWitness 3 testCap_poly testMsgCap_poly (multiDSRoutedNetPort 3) hD).close
      C Z ⟨hZ, trivial⟩,
    ⟨b, hb, fun κ =>
      let ht := ⟨trivial, Nat.zero_le _, hrun κ⟩
      ⟨ht, le_antisymm (wC.bound κ (b κ) C Z draw ht) zero_le,
        ⟨Or.inl (by decide), Nat.zero_le _, hrun κ⟩,
        le_antisymm (wC2.bound κ (b κ) {0} Z draw
          ⟨Or.inl (by decide), Nat.zero_le _, hrun κ⟩) zero_le,
        ⟨Or.inr rfl, Nat.zero_le _, hrun κ⟩,
        fun ⟨hC, _⟩ => (by decide : ¬ (({0, 1} : Finset (Fin 3)).card ≤ 1 ∨
          ({0, 1} : Finset (Fin 3)) = Finset.univ)) hC⟩⟩,
    fun ⟨_, _, hr, _⟩ => Computational.not_withinEnvControlTime_zero_states hr,
    fun ⟨_, _, _, hs, _⟩ => Computational.not_withinSamplerControlTime_zero_states hs⟩

/-- Both `multiDSWordSource` and `multiDSWordThresholdSource 3 1` admit a concrete strict-PPT
inhabitant (with `dummyAdversary`) distinguishing `forgeMultiDS3` from `fMultiBCWord` with
advantage `1` against every simulator `S`. -/
theorem multiDSWordRealize_broken_protocol_separated
    (S : ExecAdversary 3 (MultiBCInput 3) (BroadcastOutput (List Bool))
      (MultiBCBackQ 3) (BroadcastBackR 3 (List Bool)) TestRealQ3 TestRealR3) :
    let Zf : Environment 3 (MultiBCInput 3) (BroadcastOutput (List Bool)) TestRealQ3 TestRealR3 :=
      fun _ _ => queryParty 1 (kHon3, .poll) >>= fun o =>
        pure (decide (o = some (.delivered (some [true]))))
    (multiDSWordSource 3 (multiDSRoutedNetPort 3)).Tests
        (multiBCPartyPort 3) (multiDSRoutedNetPort 3) dummy3 {0} Zf ∧
      (multiDSWordThresholdSource 3 1 (multiDSRoutedNetPort 3)).Tests
        (multiBCPartyPort 3) (multiDSRoutedNetPort 3) dummy3 {0} Zf ∧
      advantage forgeMultiDS3 bc3.toProtocol dummy3 S {0} Zf 1 [] = 1 := by
  intro Zf
  have hZf : Zf.IsPPT (multiBCPartyPort 3) (multiDSRoutedNetPort 3) := by
    let iface := WordInterface.exec (multiBCPartyPort 3) (multiDSRoutedNetPort 3)
    refine (iface.isOraclePPTOn_lowerWith_queryBind (q := fun _ => Sum.inl (1, (kHon3, .poll)))
      (k := fun _ w => pure (decide (w =
        (multiBCPartyPort 3).reply (some (.delivered (some [true]))))))
      (.const _) (.const _) (by realize_ppt)
      (iface.isOraclePPTOn_lowerWith_pure (by realize_ppt))).of_eq fun e =>
        congrArg (ProbOracleComp.lowerWith iface e.replyBound) <| bind_congr fun r =>
          congrArg pure (decide_eq_decide.mpr (multiBCPartyPort 3).reply.injective.eq_iff)
  have h1 : (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
  have hforge : (exec forgeMultiDS3 dummy3 {0} Zf 1 []).eval = PMF.pure true := by
    let MF := corruptRouter ({0} : Finset (Fin 3)) (forgeMultiDS3 1 {0})
    let u₀ : MF.State := ()
    have hinit : MF.init.eval = PMF.pure u₀ := ProbComp.eval_pure _
    have hs : (MF.handle (.inl (1, (kHon3, .poll)))).run u₀ =
        pure (some (.delivered (some [true])), u₀) :=
      congrFun (congrArg StateT.run
        (corruptRouter_handle_inl_of_notMem {0} (forgeMultiDS3 1 {0}) h1 (kHon3, .poll))) ()
    rw [dummy3, exec_dummyAdversary]
    change (MF.run (Zf 1 [])).eval = PMF.pure true
    rw [Machine.eval_run_eq_bind_closeEval, hinit, PMF.pure_bind]
    dsimp only [Zf, queryParty]
    rw [Machine.runFrom_bind, Machine.runFrom_query, hs, pure_bind, Machine.runFrom_pure,
      Machine.closeEval_pure, PMF.pure_map, decide_eq_true rfl]
  have hideal : (exec bc3.toProtocol S {0} Zf 1 []).eval = PMF.pure false := by
    let MI := execMachine bc3.toProtocol S 1 {0}
    let s₀ : MultiBCState 3 := MultiBCState.init 2 8 {0}
    let mk (sA : (S 1 {0}).State) : MI.State := (sA, s₀)
    have hinit : MI.init.eval = (S 1 {0}).init.eval.map mk := by
      change (pure s₀ >>= fun sP => (S 1 {0}).init >>= fun sA => pure (sA, sP)).eval = _
      rw [pure_bind, ProbComp.eval_bind]
      simp only [ProbComp.eval_pure]
      rfl
    change (MI.run (Zf 1 [])).eval = PMF.pure false
    rw [Machine.eval_run_eq_bind_closeEval, hinit, PMF.bind_map]
    refine Eq.trans (congrArg (PMF.bind (S 1 {0}).init.eval) (funext fun sA => ?_))
      (PMF.bind_const _ _)
    let s' : MI.State := (sA, (s₀.onInput 1 (kHon3, .poll)).2)
    have hs : (MI.handle (.inl (1, (kHon3, .poll)))).run (mk sA) =
        pure ((s₀.onInput 1 (kHon3, .poll)).1, s') := by
      refine (execMachine_handle_inl_of_notMem bc3.toProtocol S 1 {0} h1
        (kHon3, .poll) (mk sA)).trans ?_
      change (fun p : Option (BroadcastOutput (List Bool)) × MultiBCState 3 => (p.1, (sA, p.2))) <$>
        ProbOracleComp.sample (pure (s₀.onInput 1 (kHon3, .poll))) = _
      rw [ProbOracleComp.sample_pure, map_pure]
      rfl
    have hnone : (s₀.onInput 1 (kHon3, .poll)).1 = none := by decide
    dsimp only [Function.comp_apply, Zf, queryParty]
    rw [Machine.runFrom_bind, Machine.runFrom_query, hs, pure_bind, Machine.runFrom_pure,
      Machine.closeEval_pure, PMF.pure_map, hnone]
    rfl
  exact ⟨⟨hZf, trivial⟩, ⟨hZf, Or.inl (by decide)⟩,
    by simp [advantage, hforge, hideal, Game.advantage, Game.succProbability]⟩

/-! ### `Profile.execCut` tests for multi-session Dolev–Strong (`#1212` / `#10521`) -/

private def scalingMsgCap : ℕ → ℕ := fun κ => κ + 1

private theorem computable_scalingMsgCap :
    ComputableInPolyTime scalingMsgCap encUnary encNat :=
  ComputableInPolyTime.binary_add' ComputableInPolyTime.unary_to_binary
    (ComputableInPolyTime.const 1)

private theorem polyBounded_scalingMsgCap : PolynomiallyBounded scalingMsgCap :=
  ⟨2, Filter.eventually_atTop.mpr ⟨2, fun κ hκ => by dsimp only [scalingMsgCap]; nlinarith⟩⟩

private theorem computable_expMsgCap :
    ComputableInPolyTime (fun κ => 2 ^ κ) encUnary encNat := by
  realize_ppt

private def seqPartyEnv {Q R : Type} :
    List (Fin 3 × MultiBCInput 3) → Fin 3 × MultiBCInput 3 →
      Environment 3 (MultiBCInput 3) (BroadcastOutput (List Bool)) Q R
  | [], final => fun _ _ => do
    let r ← ProbOracleComp.query (spec := execSpec 3 (MultiBCInput 3)
      (BroadcastOutput (List Bool)) Q R) (Sum.inl final)
    pure r.isSome
  | a :: rest, final => fun κ z => do
    let _ ← ProbOracleComp.query (spec := execSpec 3 (MultiBCInput 3)
      (BroadcastOutput (List Bool)) Q R) (Sum.inl a)
    seqPartyEnv rest final κ z

private theorem seqPartyEnv_isPPT {Q R : Type} (control : WordPort Q R)
    (acts : List (Fin 3 × MultiBCInput 3)) (final : Fin 3 × MultiBCInput 3) :
    (seqPartyEnv acts final : Environment 3 (MultiBCInput 3) (BroadcastOutput (List Bool))
      Q R).IsPPT (multiBCPartyPort 3) control := by
  let iface := WordInterface.exec (multiBCPartyPort 3) control
  have hch : ∀ q : Fin 3 × MultiBCInput 3,
      ComputableInPolyTime (fun _ : EnvParam => iface.channel (Sum.inl q))
        encEnvParam (encFinite iface.Channel) := fun _ => by
    change ComputableInPolyTime (fun _ : EnvParam => (Sum.inl () : iface.Channel))
      encEnvParam (encFinite iface.Channel)
    realize_ppt
  have hreq : ∀ q : Fin 3 × MultiBCInput 3,
      ComputableInPolyTime (fun _ : EnvParam => iface.request (Sum.inl q))
        encEnvParam encBits := fun _ => ComputableInPolyTime.const _
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    realize_ppt
  induction acts with
  | nil =>
    have _ := (multiBCPartyPort 3).replyDecoder.computableInPolyTime
    refine (iface.isOraclePPTOn_lowerWith_queryBind
      (q := fun _ : EnvParam => (Sum.inl final : (Fin 3 × MultiBCInput 3) ⊕ Q))
      (k := fun _ w => pure ((multiBCPartyPort 3).replyDecoder.decode w).isSome)
      (hch final) (hreq final) hlim
      (iface.isOraclePPTOn_lowerWith_pure (by realize_ppt))).of_eq fun e =>
        congrArg (ProbOracleComp.lowerWith iface e.replyBound) <| bind_congr fun r =>
          congrArg pure <| congrArg Option.isSome
            ((multiBCPartyPort 3).replyDecoder.decode_enc r)
  | cons a rest ih =>
    exact iface.isOraclePPTOn_lowerWith_queryIgnore
      (fun _ : EnvParam => (Sum.inl a : (Fin 3 × MultiBCInput 3) ⊕ Q))
      (hch a) (hreq a) hlim ih

private theorem seqPartyEnv_hasPolyRequestCost {Q R : Type} (control : WordPort Q R)
    (acts : List (Fin 3 × MultiBCInput 3)) (final : Fin 3 × MultiBCInput 3) :
    HasPolyRequestCost (multiBCPartyPort 3) control (seqPartyEnv acts final) := by
  let cost := (WordInterface.exec (multiBCPartyPort 3) control).requestCost
  have hacts : ∀ xs : List (Fin 3 × MultiBCInput 3), ∃ c : ℕ, ∀ κ z,
      OracleComp.IsCostBounded cost (seqPartyEnv (Q := Q) (R := R) xs final κ z) c := by
    intro xs
    induction xs with
    | nil =>
      refine ⟨cost (Sum.inr (Sum.inl final)), fun κ z => ?_⟩
      dsimp only [seqPartyEnv, ProbOracleComp.query]
      exact ((OracleComp.IsCostBounded.liftBind (Sum.inr (Sum.inl final)) pure 0
        (fun _ => OracleComp.IsCostBounded.pure _ 0)).bind
        (fun _ => OracleComp.IsCostBounded.pure _ 0)).mono (by omega)
    | cons a rest ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c + cost (Sum.inr (Sum.inl a)), fun κ z => ?_⟩
      dsimp only [seqPartyEnv, ProbOracleComp.query]
      exact ((OracleComp.IsCostBounded.liftBind (Sum.inr (Sum.inl a)) pure 0
        (fun _ => OracleComp.IsCostBounded.pure _ 0)).bind
        (fun _ => hc κ z)).mono (by omega)
  obtain ⟨c, hc⟩ := hacts acts
  exact ⟨fun _ => c, ComputableInPolyTime.const c, hc⟩

private noncomputable def doubleAdvMachine {U V : Type} :
    Adversary 3 (List Bool) (List Bool) U V :=
  fun _ _ =>
    { State := PUnit
      init := pure ()
      handle := fun w => pure (w ++ w) }

private noncomputable def bitsCtrl : WordPort (List Bool) (List Bool) :=
  WordPort.ofDecoder Decoder.bits Decoder.bits

private theorem steadyAdversaryAdmissible_doubleAdvMachine {U V : Type}
    (net : WordPort U V) :
    SteadyAdversaryAdmissible net bitsCtrl (doubleAdvMachine (U := U) (V := V)) := by
  let codec : StateCodec (doubleAdvMachine (U := U) (V := V)) := fun _ _ => punitWordCodec
  have hhandleComp : ComputableInPolyTime
      (fun x : PPTParam 3 × ((WordInterface.net bitsCtrl).Channel × List Bool) × List Bool =>
        (x.2.1.2 ++ x.2.1.2, ([] : List Bool)))
      (encHandlerCall (encPPTParam 3) (encFinite (WordInterface.net bitsCtrl).Channel) encBits)
      (encProd encBits encBits) := by
    realize_ppt
  have hhandle : IsOraclePPTOn
      (encHandlerCall (encPPTParam 3) (encFinite (WordInterface.net bitsCtrl).Channel) encBits)
      (encProd encBits encBits) fun x =>
      wordHandle (doubleAdvMachine (U := U) (V := V)) (WordInterface.net net)
        (WordInterface.net bitsCtrl) codec x.1 x.2.1 x.2.2 := by
    have heq : (fun x : PPTParam 3 × ((WordInterface.net bitsCtrl).Channel × List Bool) ×
          List Bool =>
        wordHandle (doubleAdvMachine (U := U) (V := V)) (WordInterface.net net)
          (WordInterface.net bitsCtrl) codec x.1 x.2.1 x.2.2) =
        fun x => pure (x.2.1.2 ++ x.2.1.2, ([] : List Bool)) := by
      funext x
      dsimp only [wordHandle, doubleAdvMachine, codec]
      rw [StateT.run_pure, ProbOracleComp.lowerWith_pure, map_pure]
      change pure (Turing.MultiTapeTM.encBits (x.2.1.2 ++ x.2.1.2), ([] : List Bool)) = _
      rw [Turing.MultiTapeTM.encBits_apply]
    rw [heq]
    exact hhandleComp.isOraclePPTOn
  refine ⟨⟨{
    codec := codec
    init := by
      rw [show (fun _ : PPTParam 3 =>
          ⇑(codec _ _).enc <$> (doubleAdvMachine (U := U) (V := V) _ _).init) =
          fun _ => pure ([] : List Bool) from funext fun _ => rfl]
      exact (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := hhandle
    normalize := by
      rw [show (fun x : PPTParam 3 × List Bool =>
          (codec x.1.secParam x.1.corrupted).enc
            ((codec x.1.secParam x.1.corrupted).decode x.2)) =
          fun _ => ([] : List Bool) from funext fun _ => rfl]
      exact ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := ⟨fun _ => 0, ⟨0, Filter.eventually_atTop.mpr ⟨1, fun _ _ => Nat.zero_le _⟩⟩,
      fun _ => Nat.zero_le _⟩
    preserve := fun p req s res hres => by
      have hnil : res.2 = [] := by
        have h := hres
        dsimp only [wordHandle, doubleAdvMachine, codec] at h
        rw [StateT.run_pure, ProbOracleComp.lowerWith_pure, map_pure] at h
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure h
        rfl
      simp [hnil] }, fun _ _ _ => le_rfl⟩,
    ⟨fun _ _ => 0, ComputableInPolyTime.const 0, fun p req s =>
      OracleComp.IsCostBounded.pure _ 0⟩⟩

private theorem isPPT_doubleAdvMachine {U V : Type} (net : WordPort U V) :
    Adversary.IsPPT (doubleAdvMachine (U := U) (V := V)) net bitsCtrl :=
  let ⟨cert, _⟩ := (steadyAdversaryAdmissible_doubleAdvMachine net).steady
  ⟨cert⟩

private def oneControlEnv {Q R : Type} (q₀ : Q) :
    Environment 3 (MultiBCInput 3) (BroadcastOutput (List Bool)) Q R :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (.inr q₀)
    pure true

private theorem isPPT_oneControlEnv {Q R : Type} (control : WordPort Q R) (q₀ : Q) :
    (oneControlEnv q₀ : Environment 3 (MultiBCInput 3) (BroadcastOutput (List Bool)) Q R).IsPPT
      (multiBCPartyPort 3) control := by
  let iface := WordInterface.exec (multiBCPartyPort 3) control
  have hq := iface.isOraclePPTOn_lowerWith_query
    (query := fun _ => Sum.inr q₀) (limit := fun e : EnvParam => e.replyBound)
    (by
      change ComputableInPolyTime (fun _ : EnvParam => Sum.inr ()) encEnvParam
        (encFinite iface.Channel)
      realize_ppt)
    (ComputableInPolyTime.const _)
    (by realize_ppt)
  exact (hq.map (ComputableInPolyTime.const true)).of_eq fun e => by
    dsimp only [oneControlEnv, iface]
    rw [ProbOracleComp.lowerWith_bind]
    simp [ProbOracleComp.lowerWith_pure, Functor.map_map]

private theorem hasPolyRequestCost_oneControlEnv {Q R : Type} (control : WordPort Q R) (q₀ : Q) :
    HasPolyRequestCost (multiBCPartyPort 3) control (oneControlEnv q₀) :=
  ⟨fun _ => (WordInterface.exec (multiBCPartyPort 3) control).requestCost (Sum.inr (Sum.inr q₀)),
    ComputableInPolyTime.const _, fun _ _ => by
      dsimp only [oneControlEnv, ProbOracleComp.query]
      exact ((OracleComp.IsCostBounded.liftBind (Sum.inr (Sum.inr q₀)) pure 0
        (fun _ => OracleComp.IsCostBounded.pure _ 0)).bind
        (fun _ => OracleComp.IsCostBounded.pure _ 0)).mono (by omega)⟩

private noncomputable def iterMultiEchoEnv {In Out : Type} :
    Environment 3 In Out (List Bool) (List Bool) :=
  fun κ _ => (fun s : List Bool => s.headD false) <$>
    OracleComp.iterate (κ + 1)
      (fun s => ProbOracleComp.query
        (spec := execSpec 3 In Out (List Bool) (List Bool))
        (Sum.inr s)) [true]

private theorem lowerWith_iterate {ι α : Type} {E : ι → Type} (I : WordInterface E) (b : ℕ)
    (k : ℕ) (step : α → ProbOracleComp E α) (init : α) :
    ProbOracleComp.lowerWith I b (OracleComp.iterate k step init) =
      OracleComp.iterate k (fun a => ProbOracleComp.lowerWith I b (step a)) init := by
  induction k generalizing init with
  | zero => simp [OracleComp.iterate_zero, ProbOracleComp.lowerWith_pure]
  | succ k ih =>
    rw [OracleComp.iterate_succ, OracleComp.iterate_succ, ProbOracleComp.lowerWith_bind, ih]

private theorem isPPT_iterMultiEchoEnv {In Out : Type}
    {party : WordPort (Fin 3 × In) (Option Out)} : iterMultiEchoEnv.IsPPT party bitsCtrl := by
  let iface := WordInterface.exec party bitsCtrl
  have hstep : IsOraclePPTOn (encProd encEnvParam encBits) encBits fun p =>
      ProbOracleComp.lowerWith iface p.1.replyBound
        (ProbOracleComp.query
          (spec := execSpec 3 In Out (List Bool) (List Bool)) (Sum.inr p.2)) := by
    have hq := iface.isOraclePPTOn_lowerWith_query
      (input := encProd encEnvParam encBits)
      (query := fun p : EnvParam × List Bool => Sum.inr p.2)
      (limit := fun p : EnvParam × List Bool => p.1.replyBound)
      (by
        change ComputableInPolyTime (fun _ : EnvParam × List Bool => (Sum.inr () : iface.Channel))
          (encProd encEnvParam encBits) (encFinite iface.Channel)
        realize_ppt)
      (by
        change ComputableInPolyTime (fun p : EnvParam × List Bool => bitsCtrl.query p.2)
          (encProd encEnvParam encBits) encBits
        exact ComputableInPolyTime.snd encEnvParam encBits)
      (by realize_ppt)
    exact hq.of_eq fun p => by
      rw [show (⇑(iface.reply (Sum.inr p.2)) : List Bool → List Bool) = id from
        funext Turing.MultiTapeTM.encBits_apply, id_map]
  have hgrowth :
      PolyBounded (fun e : EnvParam => (encEnvParam e).length) fun e => e.replyBound := by
    have hlen := (by realize_ppt : ComputableInPolyTime (fun e : EnvParam => e.replyBound)
      encEnvParam encUnary).polyBounded_length
    simpa [encUnary_apply, List.length_replicate] using hlen
  have hsupp : ∀ (e : EnvParam) (s next : List Bool),
      next ∈ OracleComp.support
        (ProbOracleComp.lowerWith iface e.replyBound
          (ProbOracleComp.query
            (spec := execSpec 3 In Out (List Bool) (List Bool)) (Sum.inr s))) →
      (encBits next).length ≤ (encBits s).length + e.replyBound := by
    intro e s next hnext
    simp only [ProbOracleComp.lowerWith, WordInterface.lowerQuery, ProbOracleComp.simulate_query,
      OracleComp.support, OracleComp.supportWith_map, Set.mem_image] at hnext
    obtain ⟨_, ⟨w, -, rfl⟩, rfl⟩ := hnext
    have hdec : (iface.decodeReply (.inr s)) (w.take e.replyBound) = w.take e.replyBound :=
      Decoder.bits.decode_enc (w.take e.replyBound)
    rw [hdec, Turing.MultiTapeTM.encBits_apply]
    exact (List.length_take_le e.replyBound w).trans (Nat.le_add_left _ _)
  have hit := IsOraclePPTOn.iterateWith_of_bounded_growth
    (by realize_ppt : ComputableInPolyTime (fun e : EnvParam => e.secParam + 1)
      encEnvParam encUnary)
    (ComputableInPolyTime.const ([true] : List Bool))
    hstep hgrowth hsupp
  have hmap : ComputableInPolyTime (fun s : List Bool => s.headD false) encBits encBool := by
    have hhd : ComputableInPolyTime (fun l : List Bool => l.head?)
        encBits (encSilentOption encBool) := by
      realize_ppt
    exact (ComputableInPolyTime.optionGetDWithInput hhd
      (ComputableInPolyTime.const false)).of_enc_eq fun l => by cases l <;> rfl
  exact (hit.map hmap).of_eq fun e => by
    dsimp only [iterMultiEchoEnv]
    rw [ProbOracleComp.lowerWith_map, lowerWith_iterate]

private theorem exists_pow_lt_two_pow (N d : ℕ) : ∃ κ, N ≤ κ ∧ κ ^ d < 2 ^ κ := by
  have hsq : ∀ k ≥ 5, k * k < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [Nat.pow_succ]
      nlinarith
  let m := max (max N d) 5
  refine ⟨2 ^ m, (le_max_left N d).trans ((le_max_left _ 5).trans Nat.lt_two_pow_self.le), ?_⟩
  have hmd : d ≤ m := (le_max_right N d).trans (le_max_left _ 5)
  calc (2 ^ m) ^ d = 2 ^ (m * d) := (Nat.pow_mul 2 m d).symm
    _ ≤ 2 ^ (m * m) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left m hmd)
    _ < 2 ^ (2 ^ m) := Nat.pow_lt_pow_right (by omega) (hsq m (le_max_right _ 5))

private theorem isCostBounded_exec_query_bind_inv
    {In Out α : Type} {cost : (ℕ ⊕ (Fin 3 × In ⊕ List Bool)) → ℕ} {q : List Bool} {k : ℕ}
    {cont : List Bool → ProbOracleComp (execSpec 3 In Out (List Bool) (List Bool)) α}
    (h : OracleComp.IsCostBounded cost
      (ProbOracleComp.query (spec := execSpec 3 In Out (List Bool) (List Bool)) (Sum.inr q) >>=
        cont) k) :
    ∃ n, k = n + cost (Sum.inr (Sum.inr q)) ∧ ∀ a, OracleComp.IsCostBounded cost (cont a) n := by
  generalize hp : (ProbOracleComp.query (spec := execSpec 3 In Out (List Bool) (List Bool))
    (Sum.inr q) >>= cont) = prog at h
  induction h with
  | pure =>
    dsimp only [ProbOracleComp.query, OracleComp.query] at hp
    cases hp
  | liftBind op cont' n hn =>
    dsimp only [ProbOracleComp.query, OracleComp.query] at hp
    injection hp with hq hc
    subst hq
    have hce : cont' = cont := by
      funext a
      have ha := congrFun (eq_of_heq hc) a
      dsimp only [Bind.bind, PFunctor.FreeM.bind, Pure.pure] at ha
      exact ha.symm
    subst hce
    exact ⟨n, rfl, hn⟩

private theorem not_hasPolyRequestCost_iterMultiEchoEnv {In Out : Type}
    {party : WordPort (Fin 3 × In) (Option Out)} :
    ¬ HasPolyRequestCost party bitsCtrl iterMultiEchoEnv := by
  rintro ⟨B, _, hB⟩
  have h1 := hB 1 []
  dsimp only [iterMultiEchoEnv] at h1
  rw [OracleComp.isCostBounded_map_iff, OracleComp.iterate_succ_bind 1] at h1
  obtain ⟨n, _, hn⟩ := isCostBounded_exec_query_bind_inv (q := [true]) h1
  have hbig := hn (List.replicate (B (1, []) + 1) true)
  rw [OracleComp.iterate_succ_bind 0] at hbig
  obtain ⟨m, hm, _⟩ :=
    isCostBounded_exec_query_bind_inv (q := List.replicate (B (1, []) + 1) true) hbig
  have hcost : (WordInterface.exec party bitsCtrl).requestCost
      (Sum.inr (Sum.inr (List.replicate (B (1, []) + 1) true))) ≥ B (1, []) + 2 := by
    dsimp only [WordInterface.requestCost, WordInterface.exec, bitsCtrl, WordPort.ofDecoder,
      WordInterface.sum, WordInterface.net]
    simp [Turing.MultiTapeTM.encBits_apply]
  omega

private theorem repliesFitOn_map_left {ιI ιE α β : Type} {I : ιI → Type} {E : ιE → Type}
    {m : Machine I E} {iI : WordInterface I} {iE : WordInterface E} {b L : ℕ}
    {State : Type} {oracle : iI.Channel × List Bool → StateT State PMF (List Bool)}
    {f : α → β} {prog : ProbOracleComp E α} {s0 : m.State} {s : State}
    (h : RepliesFitOn m iI iE b L oracle (f <$> prog) s0 s) :
    RepliesFitOn m iI iE b L oracle prog s0 s := by
  induction prog generalizing s0 s with
  | pure a => exact .pure a s0 s
  | liftBind op cont ih =>
    rcases op with m' | q
    · cases h with
      | coin hc => exact .coin fun a => ih a (hc a)
    · cases h with
      | query hlen hcont => exact .query hlen fun x hx => ih x.1.1 (hcont x hx)

private theorem not_adversaryCap_of_echoDoubling
    {In Out U V : Type} {party : WordPort (Fin 3 × In) (Option Out)} {net : WordPort U V}
    {S : Adversary 3 (List Bool) (List Bool) U V} {C : Finset (Fin 3)}
    (hstep : ∀ κ w (s : (S κ C).State),
      ∃ s', ((liftAdversary (n := 3) (In := In) (Out := Out) (S κ C)).handle (.inr w)).run s =
        pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap party net bitsCtrl S C iterMultiEchoEnv := by
  rintro ⟨cap, hcap, hfit⟩
  have hcomp : ComputableInPolyTime (fun κ : ℕ => cap ⟨κ, 0, []⟩) encUnary encUnary :=
    hcap.comp (by realize_ppt : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam))
      encUnary encEnvParam)
  obtain ⟨b, hb, hble⟩ := hcomp.polyBounded_length
  obtain ⟨d, hd⟩ := hb
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hd
  obtain ⟨κ, hκN, hκlt⟩ := exists_pow_lt_two_pow N d
  let M := liftAdversary (n := 3) (In := In) (Out := Out) (S κ C)
  let oracle : (WordInterface.exec party net).Channel × List Bool →
      StateT PUnit PMF (List Bool) := fun _ _ => PMF.pure ([], ())
  obtain ⟨s0, hs0⟩ := PMF.support_nonempty M.init.eval
  have hreach : ∀ j ≤ κ, ∃ (t : List Bool) (st : M.State), t.length = 2 ^ j ∧
      RepliesFitOn M (WordInterface.exec party net)
        (WordInterface.exec party bitsCtrl) 0 (cap ⟨κ, 0, []⟩) oracle
        (OracleComp.iterate (κ + 1 - j)
          (fun s => ProbOracleComp.query
            (spec := execSpec 3 In Out (List Bool) (List Bool)) (Sum.inr s)) t) st () := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨[true], s0, rfl, ?_⟩
      exact repliesFitOn_map_left (hfit ⟨κ, 0, []⟩ PUnit oracle () s0 hs0)
    | succ j ih =>
      obtain ⟨t, st, hlen, hf⟩ := ih (Nat.le_of_succ_le hj)
      rw [show κ + 1 - j = (κ + 1 - (j + 1)) + 1 by omega, OracleComp.iterate_succ_bind] at hf
      cases hf with
      | query _ hcont =>
        obtain ⟨st', hst'⟩ := hstep κ t st
        have hmem : ((t ++ t, st'), ()) ∈
            (ProbOracleComp.runWith oracle
              (ProbOracleComp.lowerWith (WordInterface.exec party net) 0
                ((M.handle (.inr t)).run st)) ()).support := by
          rw [hst', ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
          simp [PMF.support_pure]
        refine ⟨t ++ t, st', ?_, hcont _ hmem⟩
        rw [List.length_append, hlen, Nat.pow_succ, Nat.mul_two]
  obtain ⟨t, st, hlen, hf⟩ := hreach κ le_rfl
  rw [Nat.add_sub_cancel_left, OracleComp.iterate_succ_bind] at hf
  cases hf with
  | query hlen_le _ =>
    obtain ⟨st', hst'⟩ := hstep κ t st
    have hmem : ((t ++ t, st'), ()) ∈
        (ProbOracleComp.runWith oracle
          (ProbOracleComp.lowerWith (WordInterface.exec party net) 0
            ((M.handle (.inr t)).run st)) ()).support := by
      rw [hst', ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
      simp [PMF.support_pure]
    have hfit_le := hlen_le _ hmem
    dsimp only [WordInterface.exec, WordInterface.sum, WordInterface.net,
      bitsCtrl, WordPort.ofDecoder] at hfit_le
    rw [Turing.MultiTapeTM.encBits_apply, List.length_append, hlen] at hfit_le
    have htwo : 2 ^ κ < 2 ^ κ + 2 ^ κ := Nat.lt_add_of_pos_right (by positivity)
    have hble' : cap ⟨κ, 0, []⟩ ≤ b κ := by simpa [encUnary_apply] using hble κ
    have hcap_le : cap ⟨κ, 0, []⟩ ≤ κ ^ d := hble'.trans (hN κ hκN)
    omega

private def kCorrExec3 : MultiBCSid 3 := ⟨0, 0⟩
private def kHonExec3 : MultiBCSid 3 := ⟨1, 0⟩

private def multiSessionActs3 : List (Fin 3 × MultiBCInput 3) :=
  [ (0, (kCorrExec3, .broadcast [true, false]))
  , (0, (kHonExec3, .broadcast [false, true]))
  , (2, (kCorrExec3, .poll))
  ]

private def multiSessionFinal3 : Fin 3 × MultiBCInput 3 :=
  (2, (kHonExec3, .poll))

private def execCutCap : ℕ → ℕ := fun _ => 8

private theorem activeMultiDSEnv_hasPolyRequestCost (acts : List (MultiDSFullNetQ 3)) :
    HasPolyRequestCost (multiBCPartyPort 3) (multiDSRoutedNetPort 3) (activeMultiDSEnv acts) := by
  let cost := (WordInterface.exec (multiBCPartyPort 3) (multiDSRoutedNetPort 3)).requestCost
  have hacts : ∀ xs : List (MultiDSFullNetQ 3), ∃ c : ℕ,
      OracleComp.IsCostBounded cost (runMultiNet3 xs) c := by
    intro xs
    induction xs with
    | nil => exact ⟨0, .pure () 0⟩
    | cons a _ ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c + cost (Sum.inr (Sum.inr (Sum.inr a))), ?_⟩
      dsimp only [runMultiNet3, queryAdv, ProbOracleComp.query]
      exact ((OracleComp.IsCostBounded.liftBind (Sum.inr (Sum.inr (Sum.inr a))) pure 0
        (fun _ => .pure _ 0)).bind fun _ => hc).mono (by omega)
  obtain ⟨cActs, hcActs⟩ := hacts acts
  let c0 : ℕ := ((multiBCPartyPort 3).query (1, (kHon3, .broadcast []))).length + 1 +
    cActs + cost (.inr (.inl (2, (kHon3, .poll)))) + cost (.inr (.inl (2, (kCor3, .poll))))
  have _ : ComputableInPolyTime (fun _ : ℕ × List Bool => c0)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encUnary := .const c0
  refine ⟨fun p => p.2.length + c0, by realize_ppt, fun _ z => ?_⟩
  have hbc : ((multiBCPartyPort 3).query (1, (kHon3, .broadcast z))).length =
      z.length + ((multiBCPartyPort 3).query (1, (kHon3, .broadcast []))).length := by
    change (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encFinEnum (Fin 3))
      (Turing.MultiTapeTM.encProd (encMultiBCSid 3)
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits))
      (1, (kHon3, some z))).length =
      z.length + (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encFinEnum (Fin 3))
        (Turing.MultiTapeTM.encProd (encMultiBCSid 3)
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits))
        (1, (kHon3, some []))).length
    simp [Turing.MultiTapeTM.encProd_apply, Turing.MultiTapeTM.encSilentOption,
      Turing.MultiTapeTM.encBits_apply]
    omega
  have hq (i : Fin 3) (x : MultiBCInput 3) : OracleComp.IsCostBounded cost
      (queryParty (Out := BroadcastOutput (List Bool)) (AdvQ := TestRealQ3) (AdvR := TestRealR3)
        i x) (cost (.inr (.inl (i, x)))) :=
    (OracleComp.IsCostBounded.liftBind (cost := cost) (Sum.inr (Sum.inl (i, x))) pure 0
      (fun _ => .pure _ 0)).mono (by omega)
  dsimp only [activeMultiDSEnv]
  refine ((hq 1 (kHon3, .broadcast z)).bind fun _ =>
    hcActs.bind fun _ =>
      (hq 2 (kHon3, .poll)).bind fun _ =>
        (hq 2 (kCor3, .poll)).bind fun _ => .pure _ 0).mono ?_
  dsimp only [c0, cost, WordInterface.requestCost, WordInterface.exec, WordInterface.sum,
    WordInterface.net, Sum.elim]
  omega

private theorem computable_execCutCap :
    ComputableInPolyTime execCutCap encUnary encNat :=
  ComputableInPolyTime.const 8

example :
    (multiDSExecCutSource 3 (multiDSRoutedNetPort 3)).Eligible (multiDSRoutedNetPort 3) dummy3 ∧
    AdversaryRequestCostBounded (multiBCNetPort 3) (multiDSRoutedNetPort 3)
      (multiDSWordSim 3 2 execCutCap scalingMsgCap) ∧
    Computational.ExecCap (multiBCPartyPort 3) (multiBCBackPort 3) bitsCtrl
      (fMultiBCWord 3 (fun κ => 2 ^ 2 ^ κ) (fun κ => 2 ^ 2 ^ κ)).toProtocol
      (doubleAdvMachine (U := RoutedNetQ 3 (MultiBCInput 3) (MultiBCBackQ 3))
        (V := RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR 3 (List Bool)))) {0, 1}
      (seqPartyEnv multiSessionActs3 multiSessionFinal3) ∧
    Computational.ExecCap (multiBCPartyPort 3) (multiDSFullNetPort 3) (multiDSRoutedNetPort 3)
      (multiDSWordProtocol 3 2 (fun κ => 2 ^ 2 ^ κ) (fun κ => 2 ^ 2 ^ κ)) dummy3 {0, 1}
      (seqPartyEnv multiSessionActs3 multiSessionFinal3) := by
  have hZBits := seqPartyEnv_hasPolyRequestCost bitsCtrl multiSessionActs3 multiSessionFinal3
  have hZNet := seqPartyEnv_hasPolyRequestCost (multiDSRoutedNetPort 3)
    multiSessionActs3 multiSessionFinal3
  have hSimCost := adversaryRequestCostBounded_multiDSWordSim 3 2 execCutCap scalingMsgCap
    polyBounded_scalingMsgCap
  have hDoubleSim := steadyAdversaryAdmissible_doubleAdvMachine (multiBCNetPort 3)
  exact ⟨multiDSWordSource_eligible_dummy 3, hSimCost,
    execCap_fMultiBCWord_of_cost 3 (fun κ => 2 ^ 2 ^ κ) (fun κ => 2 ^ 2 ^ κ) bitsCtrl
      (isPPT_doubleAdvMachine (multiBCNetPort 3)) hDoubleSim.requestCostBounded {0, 1}
      (seqPartyEnv multiSessionActs3 multiSessionFinal3) hZBits,
    execCap_multiDSWordProtocol_of_cost 3 2 (fun κ => 2 ^ 2 ^ κ) (fun κ => 2 ^ 2 ^ κ)
      (multiDSRoutedNetPort 3) (multiDSWordSource_eligible_dummy 3).1
      (multiDSWordSource_eligible_dummy 3).2.requestCostBounded {0, 1}
      (seqPartyEnv multiSessionActs3 multiSessionFinal3) hZNet⟩

example :
    Computational.ConcreteEmulates
      (multiDSExecCutRuntimeSource 3 (multiDSRoutedNetPort 3))
      (multiDSExecCutRuntimeTarget 3 execCutCap (fun κ => 2 ^ κ) (multiDSRoutedNetPort 3))
      (multiDSWordProtocol 3 2 execCutCap (fun κ => 2 ^ κ))
      (fMultiBCWord 3 execCutCap (fun κ => 2 ^ κ)).toProtocol (fun _ b => b) (fun _ _ => 0) ∧
    Computational.EmulatesOn (multiBCPartyPort 3) (multiDSRoutedNetPort 3)
      (multiDSExecCutSource 3 (multiDSRoutedNetPort 3))
      (multiDSExecCutTarget 3 execCutCap (fun κ => 2 ^ κ) (multiDSRoutedNetPort 3))
      (multiDSWordProtocol 3 2 execCutCap (fun κ => 2 ^ κ))
      (fMultiBCWord 3 execCutCap (fun κ => 2 ^ κ)).toProtocol ∧
    Nonempty (Computational.Witness (multiBCPartyPort 3) (multiDSRoutedNetPort 3)
      (multiDSExecCutSource 3 (multiDSRoutedNetPort 3))
      (multiDSExecCutTarget 3 execCutCap (fun κ => 2 ^ κ) (multiDSRoutedNetPort 3))
      (multiDSWordProtocol 3 2 execCutCap (fun κ => 2 ^ κ))
      (fMultiBCWord 3 execCutCap (fun κ => 2 ^ κ)).toProtocol
      dummy3 (multiDSWordSim 3 2 execCutCap (fun κ => 2 ^ κ))) ∧
    Nonempty (Computational.Witness (multiBCPartyPort 3) (multiDSRoutedNetPort 3)
      (multiDSExecCutSource 3 (multiDSRoutedNetPort 3))
      (multiDSExecCutTarget 3 execCutCap (fun κ => 2 ^ κ) (multiDSRoutedNetPort 3))
      (multiDSWordProtocol 3 2 execCutCap (fun κ => 2 ^ κ))
      (fMultiBCWord 3 execCutCap (fun κ => 2 ^ κ)).toProtocol
      dummy3 (compSim (multiDSWordSim 3 2 execCutCap (fun κ => 2 ^ κ)) dummy3)) ∧
    IsPPT encBool (fun κ z => exec (fMultiBCWord 3 execCutCap (fun κ => 2 ^ κ)).toProtocol
      (compSim (multiDSWordSim 3 2 execCutCap (fun κ => 2 ^ κ)) dummy3) {0, 1}
      (seqPartyEnv multiSessionActs3 multiSessionFinal3) κ z) ∧
    IsPPT encBool (fun κ z => exec (multiDSWordProtocol 3 2 execCutCap (fun κ => 2 ^ κ))
      dummy3 {0, 1} (seqPartyEnv multiSessionActs3 multiSessionFinal3) κ z) ∧
    IsPPT encBool (fun κ z => exec (fMultiBCWord 3 execCutCap (fun κ => 2 ^ κ)).toProtocol
      (compSim (multiDSWordSim 3 2 execCutCap (fun κ => 2 ^ κ)) dummy3) {1, 2}
      (seqPartyEnv multiSessionActs3 multiSessionFinal3) κ z) ∧
    IsPPT encBool (fun κ z => exec (multiDSWordProtocol 3 2 execCutCap (fun κ => 2 ^ κ))
      dummy3 {1, 2} (seqPartyEnv multiSessionActs3 multiSessionFinal3) κ z) := by
  have hZppt := seqPartyEnv_isPPT (multiDSRoutedNetPort 3) multiSessionActs3 multiSessionFinal3
  have hZcost := seqPartyEnv_hasPolyRequestCost (multiDSRoutedNetPort 3)
    multiSessionActs3 multiSessionFinal3
  have hDummy := multiDSWordSource_eligible_dummy 3
  exact ⟨multiDSWord_execCut_concreteEmulates 3 computable_execCutCap computable_expMsgCap
      (multiDSRoutedNetPort 3),
    multiDSWord_emulatesOn_execCut_admissible 3 computable_execCutCap computable_expMsgCap
      (multiDSRoutedNetPort 3),
    ⟨multiDSWord_execCut_dummy_witness 3 computable_execCutCap computable_expMsgCap⟩,
    ⟨multiDSWord_execCut_admissible_witness 3 computable_execCutCap computable_expMsgCap
      (multiDSRoutedNetPort 3) hDummy⟩,
    isPPT_ideal_exec_multiDS_execCut 3 2 computable_execCutCap computable_expMsgCap
      (multiDSRoutedNetPort 3) hDummy ⟨hZppt, hZcost⟩,
    isPPT_real_exec_multiDS_execCut 3 2 computable_execCutCap computable_expMsgCap
      (multiDSRoutedNetPort 3) hDummy ⟨hZppt, hZcost⟩,
    isPPT_ideal_exec_multiDS_execCut 3 2 computable_execCutCap computable_expMsgCap
      (multiDSRoutedNetPort 3) hDummy ⟨hZppt, hZcost⟩,
    isPPT_real_exec_multiDS_execCut 3 2 computable_execCutCap computable_expMsgCap
      (multiDSRoutedNetPort 3) hDummy ⟨hZppt, hZcost⟩⟩

example (C : Finset (Fin 3)) :
    let Z := activeMultiDSEnv mixedActs3
    let draw : Computational.Sampler := fun κ => pure (Turing.MultiTapeTM.encUnary κ)
    (multiDSExecCutSource 3 (multiDSRoutedNetPort 3)).Tests
      (multiBCPartyPort 3) (multiDSRoutedNetPort 3) dummy3 {0} Z ∧
    (multiDSExecCutThresholdSource 3 1 (multiDSRoutedNetPort 3)).Tests
      (multiBCPartyPort 3) (multiDSRoutedNetPort 3) dummy3 {0} Z ∧
    (multiDSExecCutThresholdSource 3 1 (multiDSRoutedNetPort 3)).Tests
      (multiBCPartyPort 3) (multiDSRoutedNetPort 3) dummy3 Finset.univ Z ∧
    ¬ (multiDSExecCutThresholdSource 3 1 (multiDSRoutedNetPort 3)).Tests
      (multiBCPartyPort 3) (multiDSRoutedNetPort 3) dummy3 {0, 1} Z ∧
    (exec ds3 dummy3 {0} Z 1 [true, false]).eval = PMF.pure true ∧
    (exec bc3.toProtocol sim3_2 {0} Z 1 [true, false]).eval = PMF.pure true ∧
    (exec bc3.toProtocol (compSim sim3_2 dummy3) {0} Z 1 [true, false]).eval = PMF.pure true ∧
    IsPPT encBool (fun κ z => exec bc3.toProtocol (compSim sim3_2 dummy3) {0} Z κ z) ∧
    IsPPT encBool (fun κ z => exec ds3 dummy3 {0} Z κ z) ∧
    Computational.EmulatesOn (multiBCPartyPort 3) (multiDSRoutedNetPort 3)
      (multiDSExecCutThresholdSource 3 1 (multiDSRoutedNetPort 3))
      (multiDSExecCutTarget 3 execCutCap (fun κ => 2 ^ κ) (multiDSRoutedNetPort 3))
      (multiDSWordProtocol 3 1 execCutCap (fun κ => 2 ^ κ))
      (fMultiBCWord 3 execCutCap (fun κ => 2 ^ κ)).toProtocol ∧
    IsPPT encBool (fun κ z => exec (fMultiBCWord 3 execCutCap (fun κ => 2 ^ κ)).toProtocol
      (compSim (multiDSWordSim 3 1 execCutCap (fun κ => 2 ^ κ)) dummy3) {0} Z κ z) ∧
    IsPPT encBool (fun κ z => exec (multiDSWordProtocol 3 1 execCutCap (fun κ => 2 ^ κ))
      dummy3 {0} Z κ z) ∧
    ¬ (({0, 1} : Finset (Fin 3)).card ≤ 1 ∨ ({0, 1} : Finset (Fin 3)) = Finset.univ) ∧
    IsPPT encBool (fun κ z => exec (fMultiBCWord 3 execCutCap (fun κ => 2 ^ κ)).toProtocol
      (compSim (multiDSWordSim 3 1 execCutCap (fun κ => 2 ^ κ)) dummy3) {0, 1} Z κ z) ∧
    IsPPT encBool (fun κ z => exec (multiDSWordProtocol 3 1 execCutCap (fun κ => 2 ^ κ))
      dummy3 {0, 1} Z κ z) ∧
    (∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      ∀ κ, (multiDSExecCutRuntimeSource 3 (multiDSRoutedNetPort 3)).tester κ (budget κ)
          dummy3 C Z draw ∧
        (multiDSExecCutRuntimeTarget 3 testCap testMsgCap (multiDSRoutedNetPort 3)).tester κ
          (budget κ) (compSim sim3_2 dummy3) C Z draw ∧
        Game.advantage (Computational.sampled (exec ds3 dummy3 C Z) draw κ)
          (Computational.sampled (exec bc3.toProtocol (compSim sim3_2 dummy3) C Z) draw κ) = 0 ∧
        (multiDSExecCutThresholdRuntimeSource 3 1 (multiDSRoutedNetPort 3)).tester κ (budget κ)
          dummy3 {0} Z draw ∧
        (multiDSExecCutThresholdRuntimeSource 3 1 (multiDSRoutedNetPort 3)).tester κ (budget κ)
          dummy3 Finset.univ Z draw ∧
        ¬ (multiDSExecCutThresholdRuntimeSource 3 1 (multiDSRoutedNetPort 3)).tester κ (budget κ)
          dummy3 {0, 1} Z draw) := by
  intro Z draw
  have hZppt := activeMultiDSEnv_isPPT mixedActs3
  have hZcost := activeMultiDSEnv_hasPolyRequestCost mixedActs3
  have hDummy := multiDSWordSource_eligible_dummy 3
  have hreal := activeMultiDSEnv_real_of mixedActs3 [true, false] mixedActs3_outcomes
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  obtain ⟨b, hb, -, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZppt hdraw (fun _ => 0) (.const 0)
  have wC := multiDSWord_execCut_concreteWitness 3 testCap_poly testMsgCap_poly
    (multiDSRoutedNetPort 3) hDummy
  have hnot01 : ¬ (({0, 1} : Finset (Fin 3)).card ≤ 1 ∨ ({0, 1} : Finset (Fin 3)) = Finset.univ) :=
    by decide
  exact ⟨⟨hZppt, hZcost⟩, ⟨hZppt, hZcost, Or.inl (by decide)⟩, ⟨hZppt, hZcost, Or.inr rfl⟩,
    fun h => hnot01 h.2.2, hreal,
    (eval_exec_multiDSWordProtocol_eq_ideal 2 testCap testMsgCap {0}
      (Or.inl (by decide)) Z 1 [true, false]).symm.trans hreal,
    (eval_exec_multiDSWordProtocol_eq_ideal_adv 2 testCap testMsgCap dummy3 {0}
      (Or.inl (by decide)) Z 1 [true, false]).symm.trans hreal,
    isPPT_ideal_exec_multiDS_execCut 3 2 testCap_poly testMsgCap_poly
      (multiDSRoutedNetPort 3) hDummy ⟨hZppt, hZcost⟩,
    isPPT_real_exec_multiDS_execCut 3 2 testCap_poly testMsgCap_poly
      (multiDSRoutedNetPort 3) hDummy ⟨hZppt, hZcost⟩,
    multiDSWord_emulatesOn_execCut_admissible_of_card_le 3 1 computable_execCutCap
      computable_expMsgCap (multiDSRoutedNetPort 3),
    isPPT_ideal_exec_multiDS_execCut 3 1 computable_execCutCap computable_expMsgCap
      (multiDSRoutedNetPort 3) hDummy ⟨hZppt, hZcost⟩,
    isPPT_real_exec_multiDS_execCut 3 1 computable_execCutCap computable_expMsgCap
      (multiDSRoutedNetPort 3) hDummy ⟨hZppt, hZcost⟩,
    hnot01,
    isPPT_ideal_exec_multiDS_execCut 3 1 computable_execCutCap computable_expMsgCap
      (multiDSRoutedNetPort 3) hDummy ⟨hZppt, hZcost⟩,
    isPPT_real_exec_multiDS_execCut 3 1 computable_execCutCap computable_expMsgCap
      (multiDSRoutedNetPort 3) hDummy ⟨hZppt, hZcost⟩,
    ⟨b, hb, fun κ =>
      let ht := ⟨hZcost, Nat.zero_le _, hrun κ⟩
      ⟨ht, wC.carry κ (b κ) C Z draw ht,
        le_antisymm (wC.bound κ (b κ) C Z draw ht) zero_le,
        ⟨⟨hZcost, Or.inl (by decide)⟩, Nat.zero_le _, hrun κ⟩,
        ⟨⟨hZcost, Or.inr rfl⟩, Nat.zero_le _, hrun κ⟩,
        fun h => hnot01 h.1.2⟩⟩⟩

example (S : ExecAdversary 3 (MultiBCInput 3) (BroadcastOutput (List Bool))
      (MultiBCBackQ 3) (BroadcastBackR 3 (List Bool)) TestRealQ3 TestRealR3) :
    let Zf : Environment 3 (MultiBCInput 3) (BroadcastOutput (List Bool)) TestRealQ3 TestRealR3 :=
      fun _ _ => queryParty 1 (kHon3, .poll) >>= fun o =>
        pure (decide (o = some (.delivered (some [true]))))
    (multiDSExecCutSource 3 (multiDSRoutedNetPort 3)).Tests
      (multiBCPartyPort 3) (multiDSRoutedNetPort 3) dummy3 {0} Zf ∧
    (multiDSExecCutThresholdSource 3 1 (multiDSRoutedNetPort 3)).Tests
      (multiBCPartyPort 3) (multiDSRoutedNetPort 3) dummy3 {0} Zf ∧
    advantage forgeMultiDS3 bc3.toProtocol dummy3 S {0} Zf 1 [] = 1 ∧
    ¬ Computational.ConcreteEmulates
      (multiDSExecCutRuntimeSource 3 (multiDSRoutedNetPort 3))
      (multiDSExecCutRuntimeTarget 3 testCap testMsgCap (multiDSRoutedNetPort 3))
      forgeMultiDS3 bc3.toProtocol (fun _ b => b) (fun _ _ => 0) := by
  intro Zf
  obtain ⟨hWS, _, hadv⟩ := multiDSWordRealize_broken_protocol_separated S
  have hZfCost : HasPolyRequestCost (multiBCPartyPort 3) (multiDSRoutedNetPort 3) Zf :=
    ⟨fun _ => (WordInterface.exec (multiBCPartyPort 3) (multiDSRoutedNetPort 3)).requestCost
      (.inr (.inl (1, (kHon3, .poll)))), ComputableInPolyTime.const _, fun _ _ =>
        ((OracleComp.IsCostBounded.liftBind
          (cost := (WordInterface.exec (multiBCPartyPort 3) (multiDSRoutedNetPort 3)).requestCost)
          (Sum.inr (Sum.inl (1, (kHon3, .poll)))) pure 0
          (fun _ => .pure _ 0)).bind fun _ => .pure _ 0).mono (by
            dsimp only
            omega)⟩
  refine ⟨⟨hWS.1, hZfCost⟩, ⟨hWS.1, hZfCost, Or.inl (by decide)⟩, hadv, fun hE => ?_⟩
  obtain ⟨S', w'⟩ := hE dummy3 (multiDSWordSource_eligible_dummy 3)
  let draw : Computational.Sampler := fun _ => pure []
  obtain ⟨b, _, -, hrun⟩ := Computational.exists_polyRuntimeSchedule hWS.1
    ((ComputableInPolyTime.const ([] : List Bool)).isPPTOn) (fun _ => 0) (.const 0)
  have hb := w'.bound 1 (b 1) {0} Zf draw ⟨hZfCost, Nat.zero_le _, hrun 1⟩
  have h1 := (multiDSWordRealize_broken_protocol_separated S').2.2
  simp only [Computational.sampled, draw, ProbComp.eval_pure, PMF.pure_bind] at hb
  change Game.advantage _ _ = 1 at h1
  rw [h1] at hb
  exact one_ne_zero (le_antisymm hb zero_le)

private theorem compSim_doubleAdv_step (cap msgCap : ℕ → ℕ) (κ : ℕ) (w : List Bool)
    (s : ((compSim (multiDSWordSim 3 2 cap msgCap)
      (doubleAdvMachine (U := RoutedNetQ 3 (MultiBCInput 3) (MultiDSFullNetQ 3))
        (V := RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR 3 (List Bool))))) κ
      {0, 1}).State) :
    ∃ s', ((liftAdversary (n := 3) (In := MultiBCInput 3) (Out := BroadcastOutput (List Bool))
      ((compSim (multiDSWordSim 3 2 cap msgCap)
        (doubleAdvMachine (U := RoutedNetQ 3 (MultiBCInput 3) (MultiDSFullNetQ 3))
          (V := RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR 3 (List Bool))))) κ
        {0, 1})).handle (.inr w)).run s = pure (w ++ w, s') :=
  ⟨s, rfl⟩

example :
    (multiDSExecCutSource 3 bitsCtrl).Tests (multiBCPartyPort 3) bitsCtrl
      (doubleAdvMachine (U := RoutedNetQ 3 (MultiBCInput 3) (MultiDSFullNetQ 3))
        (V := RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR 3 (List Bool)))) {0, 1}
      (oneControlEnv [true]) ∧
    IsPPT encBool (fun κ z => exec (fMultiBCWord 3 execCutCap scalingMsgCap).toProtocol
      (compSim (multiDSWordSim 3 2 execCutCap scalingMsgCap) doubleAdvMachine)
      {0, 1} (oneControlEnv [true]) κ z) ∧
    IsPPT encBool (fun κ z => exec (multiDSWordProtocol 3 2 execCutCap scalingMsgCap)
      doubleAdvMachine {0, 1} (oneControlEnv [true]) κ z) ∧
    (multiDSWordTarget 3 (List Bool) (List Bool)).Eligible bitsCtrl
      (doubleAdvMachine (U := RoutedNetQ 3 (MultiBCInput 3) (MultiBCBackQ 3))
        (V := RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR 3 (List Bool)))) ∧
    (multiDSWordTarget 3 (List Bool) (List Bool)).Tests (multiBCPartyPort 3) bitsCtrl
      (doubleAdvMachine (U := RoutedNetQ 3 (MultiBCInput 3) (MultiBCBackQ 3))
        (V := RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR 3 (List Bool))))
      {0, 1} iterMultiEchoEnv ∧
    (multiDSWordTarget 3 (List Bool) (List Bool)).Eligible bitsCtrl
      (compSim (multiDSWordSim 3 2 execCutCap scalingMsgCap) doubleAdvMachine) ∧
    (multiDSWordTarget 3 (List Bool) (List Bool)).Tests (multiBCPartyPort 3) bitsCtrl
      (compSim (multiDSWordSim 3 2 execCutCap scalingMsgCap) doubleAdvMachine)
      {0, 1} iterMultiEchoEnv ∧
    (multiDSWordSource 3 bitsCtrl).Eligible bitsCtrl
      (doubleAdvMachine (U := RoutedNetQ 3 (MultiBCInput 3) (MultiDSFullNetQ 3))
        (V := RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR 3 (List Bool)))) ∧
    (multiDSWordSource 3 bitsCtrl).Tests (multiBCPartyPort 3) bitsCtrl
      (doubleAdvMachine (U := RoutedNetQ 3 (MultiBCInput 3) (MultiDSFullNetQ 3))
        (V := RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR 3 (List Bool))))
      {0, 1} iterMultiEchoEnv ∧
    ¬ Computational.AdversaryCap (multiBCPartyPort 3) (multiBCNetPort 3) bitsCtrl
      (doubleAdvMachine (U := RoutedNetQ 3 (MultiBCInput 3) (MultiBCBackQ 3))
        (V := RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR 3 (List Bool))))
      {0, 1} iterMultiEchoEnv ∧
    ¬ (multiDSExecCutTarget 3 execCutCap scalingMsgCap bitsCtrl).Tests (multiBCPartyPort 3) bitsCtrl
      (doubleAdvMachine (U := RoutedNetQ 3 (MultiBCInput 3) (MultiBCBackQ 3))
        (V := RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR 3 (List Bool))))
      {0, 1} iterMultiEchoEnv ∧
    ¬ Computational.AdversaryCap (multiBCPartyPort 3) (multiBCNetPort 3) bitsCtrl
      (compSim (multiDSWordSim 3 2 execCutCap scalingMsgCap) doubleAdvMachine)
      {0, 1} iterMultiEchoEnv ∧
    ¬ (multiDSExecCutTarget 3 execCutCap scalingMsgCap bitsCtrl).Tests (multiBCPartyPort 3) bitsCtrl
      (compSim (multiDSWordSim 3 2 execCutCap scalingMsgCap) doubleAdvMachine)
      {0, 1} iterMultiEchoEnv ∧
    ¬ (multiDSExecCutSource 3 bitsCtrl).Tests (multiBCPartyPort 3) bitsCtrl
      (doubleAdvMachine (U := RoutedNetQ 3 (MultiBCInput 3) (MultiDSFullNetQ 3))
        (V := RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR 3 (List Bool))))
      {0, 1} iterMultiEchoEnv ∧
    ¬ Nonempty (Computational.Witness (multiBCPartyPort 3) bitsCtrl
      (multiDSWordSource 3 bitsCtrl)
      (multiDSExecCutTarget 3 execCutCap scalingMsgCap bitsCtrl)
      (multiDSWordProtocol 3 2 execCutCap scalingMsgCap)
      (fMultiBCWord 3 execCutCap scalingMsgCap).toProtocol
      doubleAdvMachine
      (compSim (multiDSWordSim 3 2 execCutCap scalingMsgCap) doubleAdvMachine)) := by
  let A : ExecAdversary 3 (MultiBCInput 3) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ 3) (DSFullNetR 3 (List Bool)) (List Bool) (List Bool) :=
    doubleAdvMachine
  let S₀ : ExecAdversary 3 (MultiBCInput 3) (BroadcastOutput (List Bool))
      (MultiBCBackQ 3) (BroadcastBackR 3 (List Bool)) (List Bool) (List Bool) :=
    doubleAdvMachine
  let S := compSim (multiDSWordSim 3 2 execCutCap scalingMsgCap) A
  have hAdmA := steadyAdversaryAdmissible_doubleAdvMachine (multiDSRoutedNetPort 3)
  have hEligA : (multiDSExecCutSource 3 bitsCtrl).Eligible bitsCtrl A :=
    ⟨isPPT_doubleAdvMachine (multiDSRoutedNetPort 3), hAdmA⟩
  have hOnePPT := isPPT_oneControlEnv bitsCtrl [true]
  have hOneCost := hasPolyRequestCost_oneControlEnv bitsCtrl [true]
  have hS₀PPT : S₀.IsPPT (multiBCNetPort 3) bitsCtrl := isPPT_doubleAdvMachine (multiBCNetPort 3)
  have hSPPT : S.IsPPT (multiBCNetPort 3) bitsCtrl :=
    isPPT_compSim_multiDSWordSim 3 2 computable_execCutCap computable_scalingMsgCap hAdmA
  have hNotSim₀ : ¬ Computational.AdversaryCap (multiBCPartyPort 3) (multiBCNetPort 3)
      bitsCtrl S₀ {0, 1} iterMultiEchoEnv :=
    not_adversaryCap_of_echoDoubling (fun _ w s => ⟨s, rfl⟩)
  have hNotSim : ¬ Computational.AdversaryCap (multiBCPartyPort 3) (multiBCNetPort 3)
      bitsCtrl S {0, 1} iterMultiEchoEnv :=
    not_adversaryCap_of_echoDoubling (compSim_doubleAdv_step execCutCap scalingMsgCap)
  refine ⟨⟨hOnePPT, hOneCost⟩,
    isPPT_ideal_exec_multiDS_execCut 3 2 computable_execCutCap computable_scalingMsgCap
      bitsCtrl hEligA ⟨hOnePPT, hOneCost⟩,
    isPPT_real_exec_multiDS_execCut 3 2 computable_execCutCap computable_scalingMsgCap
      bitsCtrl hEligA ⟨hOnePPT, hOneCost⟩,
    ⟨hS₀PPT, trivial⟩, ⟨isPPT_iterMultiEchoEnv, trivial⟩,
    ⟨hSPPT, trivial⟩, ⟨isPPT_iterMultiEchoEnv, trivial⟩,
    ⟨hEligA.1, hAdmA⟩, ⟨isPPT_iterMultiEchoEnv, trivial⟩,
    hNotSim₀, fun h => hNotSim₀ h.2.1,
    hNotSim, fun h => hNotSim h.2.1,
    fun h => not_hasPolyRequestCost_iterMultiEchoEnv h.2, ?_⟩
  rintro ⟨w⟩
  exact hNotSim (w.carry {0, 1} iterMultiEchoEnv ⟨isPPT_iterMultiEchoEnv, trivial⟩).2.1

end CslibFrontierTests.Crypto.UCMultiBCDSWordState

end

/-! ## Multi-party commitment over Dolev–Strong and pairwise commitment tests (`#1212`) -/

section

namespace CslibFrontierTests.Crypto.UCMultiHComWordOfDolevStrong

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.DolevStrong Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private def mhCap (κ : ℕ) : ℕ := κ + 1

private theorem mhCap_polyTime : ComputableInPolyTime mhCap encUnary encNat :=
  ComputableInPolyTime.binary_add' ComputableInPolyTime.unary_to_binary (.const 1)

private theorem mhCap_polyBounded : PolynomiallyBounded mhCap :=
  PolynomiallyBounded.id.add (.const 1)

-- Computability witnesses (non-`noncomputable` bindings across the `module` boundary):
private def mhDSSubBack3 := multiHComOfDolevStrongSubBackPort 3
private def mhDSSubNet3 := multiHComOfDolevStrongSubNetPort 3
private def mhDSSubFam3 := multiHComOfDolevStrongSubFamily 3 1 mhCap
private def mhDSProto3 := multiHComWordProtocolOfDolevStrong 3 1 mhCap
private def mhDSSlotSim3 := multiHComWordSlotSimOfDolevStrong 3 1 mhCap
private def mhDSSim3 := multiHComWordSimOfDolevStrong 3 1 mhCap

/-- Scaling strict-PPT auxiliary-input sampler emitting `encUnary κ` (bit length `κ`). -/
private def scalingDraw : Computational.Sampler := fun κ => pure (encUnary κ)

private theorem isPPTOn_scalingDraw : IsPPTOn encUnary encBits scalingDraw :=
  (show ComputableInPolyTime encUnary encUnary encBits by realize_ppt).isPPTOn

/-- Interactive strict-PPT environment reading both `κ` and `z`: polls party `i` for a commitment
receipt of `sender` at slot `κ` (in range for `mhCap κ = κ + 1`) and XORs the check against
`some (.committed sender κ)` with `z.headD false`. -/
private def probeCommitEnv (n : ℕ) (i sender : Fin n) {Q R : Type} :
    Environment n (MultiHComInput n) (MultiHComOutput n) Q R :=
  fun κ z =>
    queryParty i (.queryCommit sender κ) >>= fun out =>
      pure (xor (decide (out = some (.committed sender κ))) (z.headD false))

private theorem isPPT_probeCommitEnv (n : ℕ) [NeZero n] (i sender : Fin n) {Q R : Type}
    (port : WordPort Q R) :
    (probeCommitEnv n i sender).IsPPT (multiHComPartyPort n) port := by
  let iface := WordInterface.exec (multiHComPartyPort n) port
  have hκ : ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  have hreq : ComputableInPolyTime
      (fun e : EnvParam => (multiHComPartyPort n).query (i, .queryCommit sender e.secParam))
      encEnvParam encBits :=
    ((ComputableInPolyTime.const (encOut := encFinEnum (Fin n)) i).prod
      (computable_multiHComInput_queryCommit (.const sender) hκ)).encoding_comp
  have hc : ComputableInPolyTime
      (fun e : EnvParam => MultiHComOutput.committed sender e.secParam)
      encEnvParam (encMultiHComOutput n) :=
    computable_multiHComOutput_committed (.const sender) hκ
  have htgt : ComputableInPolyTime
      (fun e : EnvParam => (multiHComPartyPort n).reply (some (.committed sender e.secParam)))
      encEnvParam encBits :=
    (show ComputableInPolyTime
        (fun e : EnvParam => (some (.committed sender e.secParam) : Option (MultiHComOutput n)))
        encEnvParam (encSilentOption (encMultiHComOutput n)) by realize_ppt).encoding_comp
  have hxor : ComputableInPolyTime (fun p : Bool × Bool => xor p.1 p.2)
      (encProd encBool encBool) encBool := .of_finite _
  have heq : ComputableInPolyTime
      (fun p : EnvParam × List Bool =>
        decide (p.2 = (multiHComPartyPort n).reply (some (.committed sender p.1.secParam))))
      (encProd encEnvParam encBits) encBool := by
    have _ := htgt.comp (ComputableInPolyTime.fst encEnvParam encBits)
    realize_ppt
  have haux : ComputableInPolyTime
      (fun p : EnvParam × List Bool => p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool :=
    (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp (by realize_ppt)
  have hpost : ComputableInPolyTime
      (fun p : EnvParam × List Bool =>
        xor (decide (p.2 = (multiHComPartyPort n).reply (some (.committed sender p.1.secParam))))
          (p.1.aux.headD false))
      (encProd encEnvParam encBits) encBool :=
    hxor.comp (heq.prod haux)
  refine (iface.isOraclePPTOn_lowerWith_queryBind
    (q := fun e : EnvParam => Sum.inl (i, .queryCommit sender e.secParam))
    (k := fun e w => pure (xor
      (decide (w = (multiHComPartyPort n).reply (some (.committed sender e.secParam))))
      (e.aux.headD false)))
    (.const (encOut := encFinite iface.Channel) (.inl ())) hreq (by realize_ppt)
    (iface.isOraclePPTOn_lowerWith_pure hpost)).of_eq fun e =>
      congrArg (ProbOracleComp.lowerWith iface e.replyBound) <| bind_congr fun r =>
        congrArg (fun b => pure (xor b (e.aux.headD false)))
          (decide_eq_decide.mpr (multiHComPartyPort n).reply.injective.eq_iff)

/-- Computable-binding consistency and port round-trips, including the `n = 1` (`pairCount 1 = 0`)
boundary where slot `0` still exposes `multiDSFullNetPort 1`. -/
private example :
    mhDSProto3 = composeHetFamily (multiHComHybridWordOfBC 3 mhCap) mhDSSubFam3 ∧
      mhDSSim3 = compSim (multiHComSimWordOfBC 3 mhCap) mhDSSlotSim3 ∧
      mhDSSubNet3 0 = (multiHComBCSubPartyPort 3 0).sum (mhDSSubBack3 0) ∧
      (multiHComOfDolevStrongRealNetPort 1).queryDecoder.decode
        ((multiHComOfDolevStrongRealNetPort 1).query (.inr (.outer (.step (.abort 0))))) =
        .inr (.outer (.step (.abort 0))) ∧
      (multiHComOfDolevStrongRealNetPort 1).queryDecoder.decode
        ((multiHComOfDolevStrongRealNetPort 1).query
          (.inr (.sub 0 (.inr (.inr (.inr (⟨0, 0⟩, .advanceRound))))))) =
        .inr (.sub 0 (.inr (.inr (.inr (⟨0, 0⟩, .advanceRound))))) ∧
      (∀ κ, (encUnary κ).length = κ) :=
  ⟨rfl, rfl, rfl, Decoder.decode_enc _ _, Decoder.decode_enc _ _,
    fun κ => by simp [encUnary_apply]⟩

/-- Strict-PPT, steadiness, and concrete/asymptotic emulation certificates over an arbitrary control
port for fixed `(n, t)` with `n ≥ 1`. -/
private theorem ofDS_certs_at (n t : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    let port := multiHComOfDolevStrongRealNetPort n
    let D := dummyAdversary n (MultiHComOfDolevStrongRealQ n) (MultiHComOfDolevStrongRealR n)
    (multiHComWordProtocolOfDolevStrong n t mhCap).IsPPT
        (multiHComPartyPort n) (multiHComOfDolevStrongCompNetPort n) ∧
      SteadyAdversaryAdmissible (multiHComIdealNetPort n) port
        (multiHComWordSimOfDolevStrong n t mhCap) ∧
      (multiHComWordSimOfDolevStrong n t mhCap).IsPPT (multiHComIdealNetPort n) port ∧
      (compSim (multiHComWordSimOfDolevStrong n t mhCap) D).IsPPT
        (multiHComIdealNetPort n) port ∧
      Computational.ConcreteEmulates
        (multiHComOfDolevStrongThresholdRuntimeSource n t control)
        (multiHComRuntimeTarget n control)
        (multiHComWordProtocolOfDolevStrong n t mhCap) (fMultiHComWord n mhCap).toProtocol
        (fun _ b => b) (fun κ _ => ((n * mhCap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      Computational.EmulatesOn (multiHComPartyPort n) control
        (multiHComOfDolevStrongThresholdSource n t control) (multiHComTarget n Q R)
        (multiHComWordProtocolOfDolevStrong n t mhCap) (fMultiHComWord n mhCap).toProtocol :=
  ⟨multiHComWordProtocolOfDolevStrong_isPPT n t mhCap_polyTime,
    steadyAdversaryAdmissible_multiHComWordSimOfDolevStrong n t mhCap_polyTime,
    multiHComWordSimOfDolevStrong_isPPT n t mhCap_polyTime,
    isPPT_compSim_multiHComWordSimOfDolevStrong n t mhCap_polyTime
      (multiHComOfDolevStrongThresholdSource_eligible_dummy n t).2,
    multiHComWordOfDolevStrong_concreteEmulates_of_syncAbort_of_card_le n t mhCap_polyTime control,
    multiHComWordOfDolevStrong_emulatesOn_fMultiHComWord_admissible_of_syncAbort_of_card_le
      n t mhCap_polyTime mhCap_polyBounded control⟩

-- Instantiate certificates across `(n, t) = (1, 0), (2, 1), (3, 1), (3, 2), (4, 2)` and the
-- superpolynomial binary capacity `cap κ = 2 ^ κ` (strict PPT, steadiness, concrete emulation).
private example {Q R : Type} (control : WordPort Q R) :=
  And.intro (ofDS_certs_at 1 0 control) <|
    And.intro (ofDS_certs_at 2 1 control) <|
      And.intro (ofDS_certs_at 3 1 control) <|
        And.intro (ofDS_certs_at 3 2 control) <|
          And.intro (ofDS_certs_at 4 2 control) <|
            And.intro
              (multiHComWordProtocolOfDolevStrong_isPPT 3 1 ComputableInPolyTime.binary_two_pow) <|
              And.intro
                (steadyAdversaryAdmissible_multiHComWordSimOfDolevStrong 3 1
                  ComputableInPolyTime.binary_two_pow)
                (multiHComWordOfDolevStrong_concreteEmulates_of_syncAbort_of_card_le 3 1
                  ComputableInPolyTime.binary_two_pow control)

/-- Exact execution equalities (`eq_compose` unconditionally including `|C| > t`, and `eq_ofBC`
whenever `C.card ≤ t ∨ C = Finset.univ`) across `n = 0, 1, 3, 4`. -/
private example (κ : ℕ) (z : List Bool)
    (Z₀ : Environment 0 (MultiHComInput 0) (MultiHComOutput 0)
      (MultiHComOfDolevStrongRealQ 0) (MultiHComOfDolevStrongRealR 0))
    (Z₁ : Environment 1 (MultiHComInput 1) (MultiHComOutput 1)
      (MultiHComOfDolevStrongRealQ 1) (MultiHComOfDolevStrongRealR 1))
    (Z₃ : Environment 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComOfDolevStrongRealQ 3) (MultiHComOfDolevStrongRealR 3))
    (Z₄ : Environment 4 (MultiHComInput 4) (MultiHComOutput 4)
      (MultiHComOfDolevStrongRealQ 4) (MultiHComOfDolevStrongRealR 4)) :=
  let D (n : ℕ) :=
    dummyAdversary n (MultiHComOfDolevStrongRealQ n) (MultiHComOfDolevStrongRealR n)
  And.intro (eval_exec_multiHComWordProtocolOfDolevStrong_eq_compose 0 mhCap (D 0) ∅ Z₀ κ z) <|
    And.intro
      (eval_exec_multiHComWordProtocolOfDolevStrong_eq_compose 1 mhCap (D 3) {0, 1} Z₃ κ z) <|
      And.intro
        (eval_exec_multiHComWordProtocolOfDolevStrong_eq_ofBC 0 mhCap
          (C := (∅ : Finset (Fin 0))) (.inl (by decide)) Z₀ κ z) <|
        And.intro
          (eval_exec_multiHComWordProtocolOfDolevStrong_eq_ofBC 0 mhCap
            (C := (∅ : Finset (Fin 1))) (.inl (by decide)) Z₁ κ z) <|
          And.intro
            (eval_exec_multiHComWordProtocolOfDolevStrong_eq_ofBC 1 mhCap
              (C := ({0} : Finset (Fin 3))) (.inl (by decide)) Z₃ κ z) <|
            And.intro
              (eval_exec_multiHComWordProtocolOfDolevStrong_eq_ofBC 1 mhCap
                (C := (Finset.univ : Finset (Fin 3))) (.inr rfl) Z₃ κ z)
              (eval_exec_multiHComWordProtocolOfDolevStrong_eq_ofBC 2 mhCap
                (C := ({0, 1} : Finset (Fin 4))) (.inl (by decide)) Z₄ κ z)

/-- Pointwise advantage bounds across `n = 0, 2, 3, 4, 5` and empty, singleton, threshold
`|C| = t`, dishonest-majority, and full corruption sets, with explicit `0 < multiHComErr < 1`
values whenever `C` is nonempty and at least two honest parties remain. -/
private example {Q R : Type} (z : List Bool)
    (A₀ : ExecAdversary 0 (MultiHComInput 0) (MultiHComOutput 0)
      (MultiHComOfDolevStrongCompNetQ 0) (MultiHComOfDolevStrongCompNetR 0) Q R)
    (Z₀ : Environment 0 (MultiHComInput 0) (MultiHComOutput 0) Q R)
    (A₂ : ExecAdversary 2 (MultiHComInput 2) (MultiHComOutput 2)
      (MultiHComOfDolevStrongCompNetQ 2) (MultiHComOfDolevStrongCompNetR 2) Q R)
    (Z₂ : Environment 2 (MultiHComInput 2) (MultiHComOutput 2) Q R)
    (A₃ : ExecAdversary 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComOfDolevStrongCompNetQ 3) (MultiHComOfDolevStrongCompNetR 3) Q R)
    (Z₃ : Environment 3 (MultiHComInput 3) (MultiHComOutput 3) Q R)
    (A₄ : ExecAdversary 4 (MultiHComInput 4) (MultiHComOutput 4)
      (MultiHComOfDolevStrongCompNetQ 4) (MultiHComOfDolevStrongCompNetR 4) Q R)
    (Z₄ : Environment 4 (MultiHComInput 4) (MultiHComOutput 4) Q R)
    (A₅ : ExecAdversary 5 (MultiHComInput 5) (MultiHComOutput 5)
      (MultiHComOfDolevStrongCompNetQ 5) (MultiHComOfDolevStrongCompNetR 5) Q R)
    (Z₅ : Environment 5 (MultiHComInput 5) (MultiHComOutput 5) Q R) :
    advantage (multiHComWordProtocolOfDolevStrong 0 0 mhCap) (fMultiHComWord 0 mhCap).toProtocol A₀
        (compSim (multiHComWordSimOfDolevStrong 0 0 mhCap) A₀) ∅ Z₀ 20 z = 0 ∧
      advantage (multiHComWordProtocolOfDolevStrong 2 1 mhCap) (fMultiHComWord 2 mhCap).toProtocol
        A₂ (compSim (multiHComWordSimOfDolevStrong 2 1 mhCap) A₂) {0} Z₂ 20 z = 0 ∧
      advantage (multiHComWordProtocolOfDolevStrong 3 1 mhCap) (fMultiHComWord 3 mhCap).toProtocol
        A₃ (compSim (multiHComWordSimOfDolevStrong 3 1 mhCap) A₃) ∅ Z₃ 20 z = 0 ∧
      (0 < multiHComErr 3 mhCap {0} 20 ∧ multiHComErr 3 mhCap {0} 20 < 1 ∧
        advantage (multiHComWordProtocolOfDolevStrong 3 1 mhCap) (fMultiHComWord 3 mhCap).toProtocol
          A₃ (compSim (multiHComWordSimOfDolevStrong 3 1 mhCap) A₃) {0} Z₃ 20 z ≤ 21 / 2 ^ 21) ∧
      advantage (multiHComWordProtocolOfDolevStrong 3 2 mhCap) (fMultiHComWord 3 mhCap).toProtocol
        A₃ (compSim (multiHComWordSimOfDolevStrong 3 2 mhCap) A₃) {0, 1} Z₃ 20 z = 0 ∧
      advantage (multiHComWordProtocolOfDolevStrong 3 1 mhCap) (fMultiHComWord 3 mhCap).toProtocol
        A₃ (compSim (multiHComWordSimOfDolevStrong 3 1 mhCap) A₃) Finset.univ Z₃ 20 z = 0 ∧
      (0 < multiHComErr 4 mhCap {0, 1} 20 ∧ multiHComErr 4 mhCap {0, 1} 20 < 1 ∧
        advantage (multiHComWordProtocolOfDolevStrong 4 2 mhCap) (fMultiHComWord 4 mhCap).toProtocol
          A₄ (compSim (multiHComWordSimOfDolevStrong 4 2 mhCap) A₄) {0, 1} Z₄ 20 z ≤ 42 / 2 ^ 21) ∧
      (0 < multiHComErr 5 mhCap {0, 1, 2} 20 ∧ multiHComErr 5 mhCap {0, 1, 2} 20 < 1 ∧
        advantage (multiHComWordProtocolOfDolevStrong 5 3 mhCap) (fMultiHComWord 5 mhCap).toProtocol
          A₅ (compSim (multiHComWordSimOfDolevStrong 5 3 mhCap) A₅) {0, 1, 2} Z₅ 20 z ≤
            63 / 2 ^ 21) := by
  have hzero {n t : ℕ} (A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) Q R)
      (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R) {C : Finset (Fin n)}
      (hC : C.card ≤ t ∨ C = Finset.univ) (he : multiHComErr n mhCap C 20 = 0) :
      advantage (multiHComWordProtocolOfDolevStrong n t mhCap) (fMultiHComWord n mhCap).toProtocol
        A (compSim (multiHComWordSimOfDolevStrong n t mhCap) A) C Z 20 z = 0 :=
    nonpos_iff_eq_zero.mp
      ((advantage_multiHComWordOfDolevStrong_compSim_le t mhCap A hC Z 20 z).trans_eq he)
  have h3 : multiHComErr 3 mhCap {0} 20 = 21 / 2 ^ 21 := by
    have hc : (Finset.univ \ ({0} : Finset (Fin 3))).card = 2 := by decide
    simp only [multiHComErr, hc, Finset.card_singleton, mhCap, inv_pow, div_eq_mul_inv]
    norm_num
  have h4 : multiHComErr 4 mhCap {0, 1} 20 = 42 / 2 ^ 21 := by
    have hc : (Finset.univ \ ({0, 1} : Finset (Fin 4))).card = 2 := by decide
    have hC : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    simp only [multiHComErr, hc, hC, mhCap, inv_pow, div_eq_mul_inv]
    norm_num
  have h5 : multiHComErr 5 mhCap {0, 1, 2} 20 = 63 / 2 ^ 21 := by
    have hc : (Finset.univ \ ({0, 1, 2} : Finset (Fin 5))).card = 2 := by decide
    have hC : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
    simp only [multiHComErr, hc, hC, mhCap, inv_pow, div_eq_mul_inv]
    norm_num
  exact ⟨hzero A₀ Z₀ (.inl (by decide)) (multiHComErr_empty 0 mhCap 20),
    hzero A₂ Z₂ (.inl (by decide)) (multiHComErr_of_le_two le_rfl mhCap {0} 20),
    hzero A₃ Z₃ (.inl (by decide)) (multiHComErr_empty 3 mhCap 20),
    ⟨h3 ▸ by norm_num, h3 ▸ by norm_num,
      (advantage_multiHComWordOfDolevStrong_compSim_le 1 mhCap A₃ (.inl (by decide))
        Z₃ 20 z).trans_eq h3⟩,
    hzero A₃ Z₃ (.inl (by decide)) (multiHComErr_of_honest_card_le_one mhCap (by decide) 20),
    hzero A₃ Z₃ (.inr rfl) (multiHComErr_univ 3 mhCap 20),
    ⟨h4 ▸ by norm_num, h4 ▸ by norm_num,
      (advantage_multiHComWordOfDolevStrong_compSim_le 2 mhCap A₄ (.inl (by decide))
        Z₄ 20 z).trans_eq h4⟩,
    ⟨h5 ▸ by norm_num, h5 ▸ by norm_num,
      (advantage_multiHComWordOfDolevStrong_compSim_le 3 mhCap A₅ (.inl (by decide))
        Z₅ 20 z).trans_eq h5⟩⟩

/-- Shared non-vacuity closeout for `multiHComWordProtocolOfDolevStrong n t mhCap` with the
`(κ, z)`-reading interactive environment `probeCommitEnv n i sender` and scaling sampler
`scalingDraw`: checks eligibility, `Tests`, `0 < err < 1` at `κ = 20`, `Negligible` advantage from
both the dummy and general witnesses, and a polynomial `RuntimeBudget` schedule. -/
private theorem ofDS_closeout (n t : ℕ) [NeZero n] (i sender : Fin n) (C : Finset (Fin n))
    (hC : C.card ≤ t ∨ C = Finset.univ)
    (hpos : (0 : ℝ≥0) < ((n * mhCap 20 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 21)
    (hlt : ((n * mhCap 20 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 21 < 1) :
    let port := multiHComOfDolevStrongRealNetPort n
    let D := dummyAdversary n (MultiHComOfDolevStrongRealQ n) (MultiHComOfDolevStrongRealR n)
    let SD := multiHComWordSimOfDolevStrong n t mhCap
    let Z : Environment n (MultiHComInput n) (MultiHComOutput n)
        (MultiHComOfDolevStrongRealQ n) (MultiHComOfDolevStrongRealR n) :=
      probeCommitEnv n i sender
    let err : ℝ≥0 := ((n * mhCap 20 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 21
    (multiHComOfDolevStrongThresholdSource n t port).Eligible port D ∧
      (multiHComOfDolevStrongThresholdSource n t port).Tests (multiHComPartyPort n) port D C Z ∧
      0 < err ∧ err < 1 ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (multiHComWordProtocolOfDolevStrong n t mhCap) D C Z)
          scalingDraw κ)
        (Computational.sampled (exec (fMultiHComWord n mhCap).toProtocol SD C Z)
          scalingDraw κ)) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (multiHComWordProtocolOfDolevStrong n t mhCap) D C Z)
          scalingDraw κ)
        (Computational.sampled (exec (fMultiHComWord n mhCap).toProtocol (compSim SD D) C Z)
          scalingDraw κ)) ∧
      ∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        (∀ κ, (multiHComOfDolevStrongThresholdRuntimeSource n t port).tester
          κ (budget κ) D C Z scalingDraw) ∧
        Game.advantage
          (Computational.sampled (exec (multiHComWordProtocolOfDolevStrong n t mhCap) D C Z)
            scalingDraw 20)
          (Computational.sampled (exec (fMultiHComWord n mhCap).toProtocol (compSim SD D) C Z)
            scalingDraw 20) ≤ err := by
  intro port D SD Z err
  have hD := multiHComOfDolevStrongThresholdSource_eligible_dummy n t
  have hZ := isPPT_probeCommitEnv n i sender port
  obtain ⟨budget, hbudget, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ isPPTOn_scalingDraw (fun _ => 0) (.const 0)
  have hcw := multiHComWordOfDolevStrong_concreteWitness_of_syncAbort_of_card_le
    n t mhCap_polyTime port hD
  have hdw := multiHComWordOfDolevStrongDummyWitness_of_syncAbort_of_card_le
    n t mhCap_polyTime mhCap_polyBounded
  have hgw := multiHComWordOfDolevStrongWitness_of_syncAbort_of_card_le
    n t mhCap_polyTime mhCap_polyBounded port hD
  exact ⟨hD, ⟨hZ, hC⟩, hpos, hlt,
    hdw.close C Z ⟨hZ, hC⟩ scalingDraw isPPTOn_scalingDraw,
    hgw.close C Z ⟨hZ, hC⟩ scalingDraw isPPTOn_scalingDraw,
    budget, hbudget, fun κ => ⟨hC, Nat.zero_le _, hrun κ⟩,
    hcw.bound 20 (budget 20) C Z scalingDraw ⟨hC, Nat.zero_le _, hrun 20⟩⟩

-- Positive closeout across `n = 1, 2, 3, 4` for `C = ∅`, singleton, `|C| = t`, `Finset.univ`, and
-- every `C : Finset (Fin 3)` at dishonest-majority threshold `t = n - 1 = 2`.
private example :=
  let e1p : (0 : ℝ≥0) < ((1 * mhCap 20 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 21 := by norm_num [mhCap]
  let e1l : ((1 * mhCap 20 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 21 < 1 := by norm_num [mhCap]
  let e2p : (0 : ℝ≥0) < ((2 * mhCap 20 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 21 := by norm_num [mhCap]
  let e2l : ((2 * mhCap 20 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 21 < 1 := by norm_num [mhCap]
  let e3p : (0 : ℝ≥0) < ((3 * mhCap 20 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 21 := by norm_num [mhCap]
  let e3l : ((3 * mhCap 20 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 21 < 1 := by norm_num [mhCap]
  let e4p : (0 : ℝ≥0) < ((4 * mhCap 20 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 21 := by norm_num [mhCap]
  let e4l : ((4 * mhCap 20 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 21 < 1 := by norm_num [mhCap]
  And.intro (ofDS_closeout 1 0 0 0 ∅ (.inl (by decide)) e1p e1l) <|
    And.intro (ofDS_closeout 2 1 1 0 ∅ (.inl (by decide)) e2p e2l) <|
      And.intro (ofDS_closeout 2 1 1 0 {0} (.inl (by decide)) e2p e2l) <|
        And.intro (ofDS_closeout 3 1 1 0 ∅ (.inl (by decide)) e3p e3l) <|
          And.intro (ofDS_closeout 3 1 1 0 {0} (.inl (by decide)) e3p e3l) <|
            And.intro (ofDS_closeout 3 1 1 0 Finset.univ (.inr rfl) e3p e3l) <|
              And.intro
                (fun C : Finset (Fin 3) =>
                  ofDS_closeout 3 2 2 0 C (card_le_pred_or_eq_univ C) e3p e3l) <|
                And.intro (ofDS_closeout 4 2 2 0 ∅ (.inl (by decide)) e4p e4l) <|
                  And.intro (ofDS_closeout 4 2 2 0 {0} (.inl (by decide)) e4p e4l)
                    (ofDS_closeout 4 2 2 0 {0, 1} (.inl (by decide)) e4p e4l)

/-- Non-dummy `SteadyAdversaryAdmissible` adversary witness over a distinct `List Bool` control port
(`UCMultiBCDSWordState.doubleAdvMachine` at `n = 3, t = 1, C = {0}`). -/
private example :
    let ctrl := UCMultiBCDSWordState.bitsCtrl
    let A : ExecAdversary 3 (MultiHComInput 3) (MultiHComOutput 3)
        (MultiHComOfDolevStrongCompNetQ 3) (MultiHComOfDolevStrongCompNetR 3)
        (List Bool) (List Bool) := UCMultiBCDSWordState.doubleAdvMachine
    let Z : Environment 3 (MultiHComInput 3) (MultiHComOutput 3) (List Bool) (List Bool) :=
      probeCommitEnv 3 1 0
    (multiHComOfDolevStrongThresholdSource 3 1 ctrl).Eligible ctrl A ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (multiHComWordProtocolOfDolevStrong 3 1 mhCap) A {0} Z)
          scalingDraw κ)
        (Computational.sampled (exec (fMultiHComWord 3 mhCap).toProtocol
          (compSim (multiHComWordSimOfDolevStrong 3 1 mhCap) A) {0} Z) scalingDraw κ)) := by
  intro ctrl A Z
  have hA : (multiHComOfDolevStrongThresholdSource 3 1 ctrl).Eligible ctrl A :=
    ⟨UCMultiBCDSWordState.isPPT_doubleAdvMachine (multiHComOfDolevStrongRealNetPort 3),
      UCMultiBCDSWordState.steadyAdversaryAdmissible_doubleAdvMachine
        (multiHComOfDolevStrongRealNetPort 3)⟩
  exact ⟨hA, (multiHComWordOfDolevStrongWitness_of_syncAbort_of_card_le 3 1 mhCap_polyTime
    mhCap_polyBounded ctrl hA).close {0} Z
      ⟨isPPT_probeCommitEnv 3 1 0 ctrl, .inl (by decide)⟩ scalingDraw isPPTOn_scalingDraw⟩

/-- Broken protocol replying `some (.committed sender (slot κ))` to every party query with no
commitment or delivery. -/
private def forgeMultiHCom (n : ℕ) (sender : Fin n) (slot : ℕ → ℕ) :
    Protocol n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) :=
  fun κ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl _ => pure (some (.committed sender (slot κ)))
        | .inr _ => pure (.inl .ack) }

private theorem eval_probeCommitEnv_forge (n : ℕ) (C : Finset (Fin n)) {i : Fin n} (hi : i ∉ C)
    (sender : Fin n) (slot : ℕ → ℕ) (κ : ℕ) (z : List Bool) :
    (exec (forgeMultiHCom n sender slot) (dummyAdversary n _ _) C
        (probeCommitEnv n i sender) κ z).eval =
      PMF.pure (xor (decide (slot κ = κ)) (z.headD false)) := by
  let MF := corruptRouter C (forgeMultiHCom n sender slot κ C)
  let u₀ : MF.State := ()
  have hs : (MF.handle (.inl (i, .queryCommit sender κ))).run u₀ =
      pure (some (.committed sender (slot κ)), u₀) :=
    congrFun (congrArg StateT.run
      (corruptRouter_handle_inl_of_notMem C (forgeMultiHCom n sender slot κ C) hi
        (.queryCommit sender κ))) ()
  rw [exec_dummyAdversary]
  change (MF.run (probeCommitEnv n i sender κ z)).eval = _
  rw [Machine.eval_run_eq_bind_closeEval,
    show MF.init.eval = PMF.pure u₀ from ProbComp.eval_pure _, PMF.pure_bind]
  dsimp only [probeCommitEnv, queryParty]
  rw [Machine.runFrom_bind, Machine.runFrom_query, hs, pure_bind, Machine.runFrom_pure,
    Machine.closeEval_pure, PMF.pure_map]
  simp

private theorem eval_probeCommitEnv_ideal (n : ℕ) (C : Finset (Fin n)) {i : Fin n} (hi : i ∉ C)
    (sender : Fin n)
    (S : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n))
      (MultiHComOfDolevStrongRealQ n) (MultiHComOfDolevStrongRealR n))
    (κ : ℕ) (z : List Bool) :
    (exec (fMultiHComWord n mhCap).toProtocol S C (probeCommitEnv n i sender) κ z).eval =
      PMF.pure (z.headD false) := by
  let MI := execMachine (fMultiHComWord n mhCap).toProtocol S κ C
  let s₀ : MultiHComWordState := MultiHComWordState.init (mhCap κ)
  let mk (sA : (S κ C).State) : MI.State := (sA, s₀)
  have hinit : MI.init.eval = (S κ C).init.eval.map mk := by
    change (pure s₀ >>= fun sP => (S κ C).init >>= fun sA => pure (sA, sP)).eval = _
    rw [pure_bind, ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    rfl
  change (MI.run (probeCommitEnv n i sender κ z)).eval = _
  rw [Machine.eval_run_eq_bind_closeEval, hinit, PMF.bind_map]
  refine Eq.trans (congrArg (PMF.bind (S κ C).init.eval) (funext fun sA => ?_))
    (PMF.bind_const _ _)
  have hnone : s₀.stepInput i (.queryCommit sender κ) = (none, s₀) := by
    simp [MultiHComWordState.stepInput, MultiHComWordState.init, s₀]
  have hs : (MI.handle (.inl (i, .queryCommit sender κ))).run (mk sA) = pure (none, mk sA) := by
    refine (execMachine_handle_inl_of_notMem (fMultiHComWord n mhCap).toProtocol S κ C hi
      (.queryCommit sender κ) (mk sA)).trans ?_
    change (fun p : Option (MultiHComOutput n) × MultiHComWordState => (p.1, (sA, p.2))) <$>
      ProbOracleComp.sample (pure (s₀.stepInput i (.queryCommit sender κ))) = _
    rw [hnone, ProbOracleComp.sample_pure, map_pure]
    rfl
  dsimp only [Function.comp_apply, probeCommitEnv, queryParty]
  rw [Machine.runFrom_bind, Machine.runFrom_query, hs, pure_bind, Machine.runFrom_pure,
    Machine.closeEval_pure, PMF.pure_map]
  simp

private theorem sampled_advantage_forge_eq_one
    (S : ExecAdversary 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComBackdoor 3) (Option (MultiHComOutput 3))
      (MultiHComOfDolevStrongRealQ 3) (MultiHComOfDolevStrongRealR 3)) (κ : ℕ) :
    Game.advantage
      (Computational.sampled
        (exec (forgeMultiHCom 3 0 id) (dummyAdversary 3 _ _) {0} (probeCommitEnv 3 1 0))
        scalingDraw κ)
      (Computational.sampled
        (exec (fMultiHComWord 3 mhCap).toProtocol S {0} (probeCommitEnv 3 1 0))
        scalingDraw κ) = 1 := by
  have h1 : (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
  simp only [Computational.sampled, scalingDraw, ProbComp.eval_pure, PMF.pure_bind,
    eval_probeCommitEnv_forge 3 {0} h1 0 id, eval_probeCommitEnv_ideal 3 {0} h1 0 S,
    id_eq, decide_true, Bool.true_xor]
  cases (encUnary κ).headD false <;> simp [Game.advantage, Game.succProbability]

/-- Refuted `EmulatesOn` and `ConcreteEmulates` witnesses, genuine `(κ, z)`-sensitivity of
`probeCommitEnv`, threshold-`t` and zero-state `RuntimeBudget` rejections, and non-negligibility of
`multiHComErr` at `cap κ = 2 ^ κ` (separating the concrete theorem from the asymptotic one). -/
theorem multiHComWordOfDolevStrong_negative_witnesses (b : Computational.RuntimeBudget) :
    let port := multiHComOfDolevStrongRealNetPort 3
    let D := dummyAdversary 3 (MultiHComOfDolevStrongRealQ 3) (MultiHComOfDolevStrongRealR 3)
    ¬ Computational.EmulatesOn (multiHComPartyPort 3) port
        (multiHComOfDolevStrongThresholdSource 3 1 port) (multiHComTarget 3 _ _)
        (forgeMultiHCom 3 0 id) (fMultiHComWord 3 mhCap).toProtocol ∧
      ¬ Computational.ConcreteEmulates
        (multiHComOfDolevStrongThresholdRuntimeSource 3 1 port) (multiHComRuntimeTarget 3 port)
        (forgeMultiHCom 3 0 id) (fMultiHComWord 3 mhCap).toProtocol (fun _ r => r)
        (fun κ _ => ((3 * mhCap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      (exec (forgeMultiHCom 3 0 fun _ => 0) D {0} (probeCommitEnv 3 1 0) 0 []).eval =
        PMF.pure true ∧
      (exec (forgeMultiHCom 3 0 fun _ => 0) D {0} (probeCommitEnv 3 1 0) 1 []).eval =
        PMF.pure false ∧
      (exec (fMultiHComWord 3 mhCap).toProtocol mhDSSim3 {0}
        (probeCommitEnv 3 1 0) 0 [false]).eval = PMF.pure false ∧
      (exec (fMultiHComWord 3 mhCap).toProtocol mhDSSim3 {0}
        (probeCommitEnv 3 1 0) 0 [true]).eval = PMF.pure true ∧
      ¬ (multiHComOfDolevStrongThresholdSource 3 1 port).Tests (multiHComPartyPort 3) port
        D {0, 1} (probeCommitEnv 3 2 0) ∧
      ¬ (multiHComOfDolevStrongThresholdRuntimeSource 3 1 port).tester 20 b
        D {0, 1} (probeCommitEnv 3 2 0) scalingDraw ∧
      ¬ (multiHComOfDolevStrongThresholdRuntimeSource 3 1 port).tester 0
        ⟨{ tapes := 1, states := 0, steps := 1 }, { tapes := 1, states := 1, steps := 1 }, 0, 0⟩
        D {0} (probeCommitEnv 3 1 0) scalingDraw ∧
      ¬ (multiHComOfDolevStrongThresholdRuntimeSource 3 1 port).tester 0
        ⟨{ tapes := 1, states := 1, steps := 1 }, { tapes := 1, states := 0, steps := 1 }, 0, 0⟩
        D {0} (probeCommitEnv 3 1 0) scalingDraw ∧
      ¬ Negligible (multiHComErr 3 (fun κ => 2 ^ κ) {0}) := by
  intro port D
  have h1 : (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
  have hD := multiHComOfDolevStrongThresholdSource_eligible_dummy 3 1
  have hZ := isPPT_probeCommitEnv 3 1 0 port
  have hbadC : ¬ (({0, 1} : Finset (Fin 3)).card ≤ 1 ∨
      ({0, 1} : Finset (Fin 3)) = Finset.univ) := by decide
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_, ?_, ?_,
    fun h => hbadC h.2, fun h => hbadC h.1,
    fun ⟨_, _, hr, _⟩ => Computational.not_withinEnvControlTime_zero_states hr,
    fun ⟨_, _, _, hs, _⟩ => Computational.not_withinSamplerControlTime_zero_states hs, ?_⟩
  · obtain ⟨S, w⟩ := h D hD
    have hneg := w.close {0} (probeCommitEnv 3 1 0) ⟨hZ, .inl (by decide)⟩
      scalingDraw isPPTOn_scalingDraw
    exact not_negligible_const one_ne_zero (negligible_of_le hneg fun κ =>
      (sampled_advantage_forge_eq_one S κ).ge)
  · obtain ⟨S, w⟩ := h D hD
    obtain ⟨budget, _, _, hrun⟩ :=
      Computational.exists_polyRuntimeSchedule hZ isPPTOn_scalingDraw (fun _ => 0) (.const 0)
    have hle := w.bound 20 (budget 20) {0} (probeCommitEnv 3 1 0) scalingDraw
      ⟨.inl (by decide), Nat.zero_le _, hrun 20⟩
    rw [sampled_advantage_forge_eq_one S 20] at hle
    exact not_lt_of_ge hle (by norm_num [mhCap])
  · exact (eval_probeCommitEnv_forge 3 {0} h1 0 (fun _ => 0) 0 []).trans (by simp)
  · exact (eval_probeCommitEnv_forge 3 {0} h1 0 (fun _ => 0) 1 []).trans (by simp)
  · simpa using eval_probeCommitEnv_ideal 3 {0} h1 0 mhDSSim3 0 [false]
  · simpa using eval_probeCommitEnv_ideal 3 {0} h1 0 mhDSSim3 0 [true]
  · have hcard : (Finset.univ \ ({0} : Finset (Fin 3))).card = 2 := by decide
    have hconst : multiHComErr 3 (fun κ => 2 ^ κ) {0} = fun _ => (2 : ℝ≥0)⁻¹ := by
      funext κ
      simp only [multiHComErr, hcard, Finset.card_singleton, one_mul, Nat.cast_pow, Nat.cast_ofNat,
        pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
    rw [hconst]
    exact not_negligible_const (by norm_num)

/-! ### Execution-capped target `multiHComExecCutTarget` (`#1212` / `#10521`) -/

private theorem hasPolyRequestCost_probeCommitEnv (n : ℕ) [NeZero n] (i sender : Fin n)
    {Q R : Type} (port : WordPort Q R) :
    HasPolyRequestCost (multiHComPartyPort n) port (probeCommitEnv n i sender) := by
  have hκ : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) (encProd encUnary encBits)
      encNat := ComputableInPolyTime.unary_to_binary.comp (.fst encUnary encBits)
  have _ : ComputableInPolyTime (fun p : ℕ × List Bool =>
      (multiHComPartyPort n).query (i, .queryCommit sender p.1)) (encProd encUnary encBits)
      encBits :=
    ((ComputableInPolyTime.const (encOut := encFinEnum (Fin n)) i).prod
      (computable_multiHComInput_queryCommit (.const sender) hκ)).encoding_comp
  exact ⟨fun p => ((multiHComPartyPort n).query (i, .queryCommit sender p.1)).length + 1 + 0,
    by realize_ppt, fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

/-- Interactive environment: party `i` commits to the bit `z.headD false` at slot `κ`, the
adversary receives the control query `q κ`, and `probeCommitEnv n i i` decides the output. -/
private def commitProbeEnv (n : ℕ) (i : Fin n) {Q R : Type} (q : ℕ → Q) :
    Environment n (MultiHComInput n) (MultiHComOutput n) Q R := fun κ z =>
  queryParty i (.commit κ (z.headD false)) >>= fun _ =>
    queryAdv (q κ) >>= fun _ => probeCommitEnv n i i κ z

private theorem computable_commit_query (n : ℕ) [NeZero n] (i : Fin n) {α : Type}
    {enc : α ↪ List Bool} {κ : α → ℕ} {z : α → List Bool}
    (hκ : ComputableInPolyTime κ enc encUnary) (hz : ComputableInPolyTime z enc encBits) :
    ComputableInPolyTime
      (fun a => (multiHComPartyPort n).query (i, .commit (κ a) ((z a).headD false))) enc encBits :=
  ((ComputableInPolyTime.const (encOut := encFinEnum (Fin n)) i).prod
    (computable_multiHComInput_commit (ComputableInPolyTime.unary_to_binary.comp hκ)
      ((ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
        hz))).encoding_comp

private theorem isPPT_commitProbeEnv (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    {port : WordPort Q R} {q : ℕ → Q}
    (hq : ComputableInPolyTime (fun κ => port.query (q κ)) encUnary encBits) :
    (commitProbeEnv n i q).IsPPT (multiHComPartyPort n) port := by
  let iface := WordInterface.exec (multiHComPartyPort n) port
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    realize_ppt
  have hsec : ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encUnary := by
    realize_ppt
  exact iface.isOraclePPTOn_lowerWith_queryIgnore
    (fun e : EnvParam => Sum.inl (i, .commit e.secParam (e.aux.headD false)))
    (.const (encOut := encFinite iface.Channel) (.inl ()))
    (computable_commit_query n i hsec (by realize_ppt)) hlim
    (iface.isOraclePPTOn_lowerWith_queryIgnore (fun e : EnvParam => Sum.inr (q e.secParam))
      (.const (encOut := encFinite iface.Channel) (.inr ())) (hq.comp hsec) hlim
      (isPPT_probeCommitEnv n i i port))

private theorem hasPolyRequestCost_commitProbeEnv (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    {port : WordPort Q R} {q : ℕ → Q}
    (hq : ComputableInPolyTime (fun κ => port.query (q κ)) encUnary encBits) :
    HasPolyRequestCost (multiHComPartyPort n) port (commitProbeEnv n i q) := by
  obtain ⟨B, hB, hle⟩ := hasPolyRequestCost_probeCommitEnv n i i port
  have hs := ComputableInPolyTime.fst encUnary encBits
  have _ := computable_commit_query n i hs (.snd encUnary encBits)
  have _ := hq.comp hs
  exact ⟨fun p => ((multiHComPartyPort n).query (i, .commit p.1 (p.2.headD false))).length + 1 +
      ((port.query (q p.1)).length + 1 + B p), by realize_ppt, fun κ z =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => hle κ z⟩

/-- Backdoor query advancing the synchronous round of Dolev–Strong session `⟨0, i⟩` in slot `0`. -/
private def dsAdvance {n : ℕ} (i : Fin n) : MultiHComOfDolevStrongRealQ n :=
  .inr (.sub 0 (.inr (.inr (.inr (⟨0, i⟩, .advanceRound)))))

/-- Positive check of the execution-capped results with `commitProbeEnv`, which also drives the
Dolev–Strong slot, and the scaling sampler `scalingDraw`: source and target acceptance, both
`Computational.ExecCap`s, both closed output laws, negligible advantage for the dummy and general
witnesses, and a polynomial `RuntimeBudget` schedule with advantage below `1` at `κ = 20`. -/
private theorem ofDS_execCut_closeout (n t : ℕ) [NeZero n] (i : Fin n) (C : Finset (Fin n))
    (hC : C.card ≤ t ∨ C = Finset.univ)
    (hlt : ((n * mhCap 20 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 21 < 1) :
    let party := multiHComPartyPort n
    let port := multiHComOfDolevStrongRealNetPort n
    let D := dummyAdversary n (MultiHComOfDolevStrongRealQ n) (MultiHComOfDolevStrongRealR n)
    let S := multiHComWordSimOfDolevStrong n t mhCap
    let π := multiHComWordProtocolOfDolevStrong n t mhCap
    let φ := (fMultiHComWord n mhCap).toProtocol
    let Z := commitProbeEnv n i (R := MultiHComOfDolevStrongRealR n) fun _ => dsAdvance i
    (multiHComOfDolevStrongExecCutThresholdSource n t port).Eligible port D ∧
      (multiHComOfDolevStrongExecCutThresholdSource n t port).Tests party port D C Z ∧
      (multiHComExecCutTarget n mhCap port).Tests party port S C Z ∧
      (multiHComExecCutTarget n mhCap port).Tests party port (compSim S D) C Z ∧
      Computational.ExecCap party (multiHComOfDolevStrongCompNetPort n) port π D C Z ∧
      IsPPT encBool (fun κ z => exec φ (compSim S D) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec π D C Z κ z) ∧
      Negligible (fun κ => Game.advantage (Computational.sampled (exec π D C Z) scalingDraw κ)
        (Computational.sampled (exec φ S C Z) scalingDraw κ)) ∧
      Negligible (fun κ => Game.advantage (Computational.sampled (exec π D C Z) scalingDraw κ)
        (Computational.sampled (exec φ (compSim S D) C Z) scalingDraw κ)) ∧
      ∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        (∀ κ, (multiHComOfDolevStrongExecCutThresholdRuntimeSource n t port).tester
            κ (budget κ) D C Z scalingDraw ∧
          (multiHComExecCutRuntimeTarget n mhCap port).tester
            κ (budget κ) (compSim S D) C Z scalingDraw) ∧
        Game.advantage (Computational.sampled (exec π D C Z) scalingDraw 20)
          (Computational.sampled (exec φ (compSim S D) C Z) scalingDraw 20) < 1 := by
  intro party port D S π φ Z
  have hD := multiHComOfDolevStrongThresholdSource_eligible_dummy n t
  have hq := ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits)
    (port.query (dsAdvance i))
  have hZ : Z.IsPPT party port := isPPT_commitProbeEnv n i hq
  have hcost : HasPolyRequestCost party port Z := hasPolyRequestCost_commitProbeEnv n i hq
  have hT : (multiHComOfDolevStrongExecCutThresholdSource n t port).Tests party port D C Z :=
    ⟨hZ, hC, hcost⟩
  have hdw := multiHComWordOfDolevStrong_execCut_dummy_witness_of_syncAbort_of_card_le
    n t mhCap_polyTime mhCap_polyBounded
  have hgw := multiHComWordOfDolevStrong_execCut_admissible_witness_of_syncAbort_of_card_le
    n t mhCap_polyTime mhCap_polyBounded port hD
  have hcw := multiHComWordOfDolevStrong_execCut_concreteWitness_of_syncAbort_of_card_le
    n t mhCap_polyTime port hD
  obtain ⟨budget, hbudget, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ isPPTOn_scalingDraw (fun _ => 0) (.const 0)
  have hB (κ : ℕ) : (multiHComOfDolevStrongExecCutThresholdRuntimeSource n t port).tester
      κ (budget κ) D C Z scalingDraw := ⟨⟨hC, hcost⟩, Nat.zero_le _, hrun κ⟩
  exact ⟨hD, hT, hdw.carry C Z hT, hgw.carry C Z hT,
    execCap_multiHComWordProtocolOfDolevStrong_of_cost n t mhCap hD.1
      hD.2.requestCostBounded C Z hcost,
    isPPT_ideal_exec_multiHComWordOfDolevStrong_of_cost n t mhCap_polyTime hD.1
      hD.2.requestCostBounded C hZ hcost,
    isPPT_real_exec_multiHComWordOfDolevStrong_of_cost n t mhCap_polyTime hD.1
      hD.2.requestCostBounded C hZ hcost,
    hdw.close C Z hT scalingDraw isPPTOn_scalingDraw,
    hgw.close C Z hT scalingDraw isPPTOn_scalingDraw,
    budget, hbudget, fun κ => ⟨hB κ, hcw.carry κ (budget κ) C Z scalingDraw (hB κ)⟩,
    (hcw.bound 20 (budget 20) C Z scalingDraw (hB 20)).trans_lt hlt⟩

-- `n = 1, 2, 3, 4` with empty, singleton, `|C| = t`, and full corruption sets, and every
-- `C : Finset (Fin 3)` at the dishonest-majority threshold `t = 2`.
private example :=
  And.intro (ofDS_execCut_closeout 1 0 0 ∅ (.inl (by decide)) (by norm_num [mhCap])) <|
    And.intro (ofDS_execCut_closeout 1 0 0 Finset.univ (.inr rfl) (by norm_num [mhCap])) <|
      And.intro (ofDS_execCut_closeout 2 1 1 {0} (.inl (by decide)) (by norm_num [mhCap])) <|
        And.intro (ofDS_execCut_closeout 3 1 1 {0} (.inl (by decide)) (by norm_num [mhCap])) <|
          And.intro (ofDS_execCut_closeout 3 1 1 Finset.univ (.inr rfl) (by norm_num [mhCap])) <|
            And.intro
              (fun C : Finset (Fin 3) =>
                ofDS_execCut_closeout 3 2 2 C (card_le_pred_or_eq_univ C) (by norm_num [mhCap]))
              (ofDS_execCut_closeout 4 2 2 {0, 1} (.inl (by decide)) (by norm_num [mhCap]))

/-- Emulation over an arbitrary control port, asymptotic at `cap κ = κ + 1` and `cap = 0`, and
concrete at `cap κ = 2 ^ κ`, where `multiHComErr` is not negligible. -/
private example {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiHComPartyPort 3) control
        (multiHComOfDolevStrongExecCutThresholdSource 3 1 control)
        (multiHComExecCutTarget 3 mhCap control)
        (multiHComWordProtocolOfDolevStrong 3 1 mhCap) (fMultiHComWord 3 mhCap).toProtocol ∧
      Computational.EmulatesOn (multiHComPartyPort 1) control
        (multiHComOfDolevStrongExecCutThresholdSource 1 0 control)
        (multiHComExecCutTarget 1 (fun _ => 0) control)
        (multiHComWordProtocolOfDolevStrong 1 0 fun _ => 0)
        (fMultiHComWord 1 fun _ => 0).toProtocol ∧
      Computational.ConcreteEmulates
        (multiHComOfDolevStrongExecCutThresholdRuntimeSource 3 1 control)
        (multiHComExecCutRuntimeTarget 3 (fun κ => 2 ^ κ) control)
        (multiHComWordProtocolOfDolevStrong 3 1 fun κ => 2 ^ κ)
        (fMultiHComWord 3 fun κ => 2 ^ κ).toProtocol (fun _ b => b)
        (fun κ _ => ((3 * 2 ^ κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  ⟨multiHComWordOfDolevStrong_emulatesOn_execCut_admissible_of_syncAbort_of_card_le 3 1
      mhCap_polyTime mhCap_polyBounded control,
    multiHComWordOfDolevStrong_emulatesOn_execCut_admissible_of_syncAbort_of_card_le 1 0
      (.const 0) (.const 0) control,
    multiHComWordOfDolevStrong_execCut_concreteEmulates_of_syncAbort_of_card_le 3 1
      ComputableInPolyTime.binary_two_pow control⟩

/-- Boundary `n = 0`: the composed network has no queries, hence no `WordPort`, so the `[NeZero n]`
hypotheses of the profiles are needed. The pointwise bound still holds and vanishes. -/
private example {Q R : Type}
    (A : ExecAdversary 0 (MultiHComInput 0) (MultiHComOutput 0)
      (MultiHComOfDolevStrongCompNetQ 0) (MultiHComOfDolevStrongCompNetR 0) Q R)
    (Z : Environment 0 (MultiHComInput 0) (MultiHComOutput 0) Q R) (κ : ℕ) (z : List Bool) :
    IsEmpty (WordPort (MultiHComOfDolevStrongCompNetQ 0) (MultiHComOfDolevStrongCompNetR 0)) ∧
      advantage (multiHComWordProtocolOfDolevStrong 0 0 mhCap) (fMultiHComWord 0 mhCap).toProtocol
        A (compSim (multiHComWordSimOfDolevStrong 0 0 mhCap) A) ∅ Z κ z = 0 := by
  refine ⟨⟨fun p => ?_⟩, le_antisymm ((advantage_multiHComWordOfDolevStrong_compSim_le 0 mhCap A
    (.inr rfl) Z κ z).trans_eq (multiHComErr_empty 0 mhCap κ)) zero_le⟩
  rcases p.queryDecoder.decode [] with (nq | ⟨i, _⟩) | ⟨j, sq⟩
  · exact nq.actor.elim0
  · exact i.elim0
  · cases j using Fin.cases with
    | zero =>
      rcases sq with ⟨i, _⟩ | ⟨sid, _⟩ | ⟨i, _⟩ | ⟨sid, _⟩
      · exact i.elim0
      · exact sid.sender.elim0
      · exact i.elim0
      · exact sid.sender.elim0
    | succ e => exact Fin.elim0 e

/-- Beyond the corruption threshold (`|C| = 2 > t = 1`) and at the superpolynomial capacity
`cap κ = 2 ^ κ`, the source profile rejects the test, while the simulator request-cost bound, both
execution caps, and both closed output laws still hold. -/
private example :
    let party := multiHComPartyPort 3
    let port := multiHComOfDolevStrongRealNetPort 3
    let D := dummyAdversary 3 (MultiHComOfDolevStrongRealQ 3) (MultiHComOfDolevStrongRealR 3)
    let S := multiHComWordSimOfDolevStrong 3 1 fun κ => 2 ^ κ
    let π := multiHComWordProtocolOfDolevStrong 3 1 fun κ => 2 ^ κ
    let φ := (fMultiHComWord 3 fun κ => 2 ^ κ).toProtocol
    let Z := commitProbeEnv 3 2 (R := MultiHComOfDolevStrongRealR 3) fun _ => dsAdvance 2
    ¬ (multiHComOfDolevStrongExecCutThresholdSource 3 1 port).Tests party port D {0, 1} Z ∧
      AdversaryRequestCostBounded (multiHComIdealNetPort 3) port S ∧
      Computational.ExecCap party (multiHComBackPort 3) port φ S {0, 1} Z ∧
      Computational.ExecCap party (multiHComOfDolevStrongCompNetPort 3) port π D {0, 1} Z ∧
      IsPPT encBool (fun κ z => exec φ (compSim S D) {0, 1} Z κ z) ∧
      IsPPT encBool (fun κ z => exec π D {0, 1} Z κ z) := by
  intro party port D S π φ Z
  have hcap := ComputableInPolyTime.binary_two_pow
  have hD := multiHComOfDolevStrongThresholdSource_eligible_dummy 3 1
  have hq := ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits)
    (port.query (dsAdvance 2))
  have hZ : Z.IsPPT party port := isPPT_commitProbeEnv 3 2 hq
  have hcost : HasPolyRequestCost party port Z := hasPolyRequestCost_commitProbeEnv 3 2 hq
  have hbad : ¬ (({0, 1} : Finset (Fin 3)).card ≤ 1 ∨ ({0, 1} : Finset (Fin 3)) = Finset.univ) := by
    decide
  exact ⟨fun h => hbad h.2.1,
    (steadyAdversaryAdmissible_multiHComWordSimOfDolevStrong 3 1 hcap).requestCostBounded,
    execCap_fMultiHComWord_of_cost 3 (fun κ => 2 ^ κ)
      (multiHComWordSimOfDolevStrong_isPPT 3 1 hcap)
      (steadyAdversaryAdmissible_multiHComWordSimOfDolevStrong 3 1 hcap).requestCostBounded
      {0, 1} Z hcost,
    execCap_multiHComWordProtocolOfDolevStrong_of_cost 3 1 (fun κ => 2 ^ κ) hD.1
      hD.2.requestCostBounded {0, 1} Z hcost,
    isPPT_ideal_exec_multiHComWordOfDolevStrong_of_cost 3 1 hcap hD.1 hD.2.requestCostBounded
      {0, 1} hZ hcost,
    isPPT_real_exec_multiHComWordOfDolevStrong_of_cost 3 1 hcap hD.1 hD.2.requestCostBounded
      {0, 1} hZ hcost⟩

/-- `execCap_multiHComWordProtocolOfDolevStrong_of_cost` needs no computability or growth assumption
on `cap`: it holds for an arbitrary `cap : ℕ → ℕ` and, in particular, for the doubly exponential
schedule `fun κ => 2 ^ 2 ^ κ`, which is not `ComputableInPolyTime _ encUnary encNat`. -/
private example (cap : ℕ → ℕ) (C : Finset (Fin 3)) :
    let party := multiHComPartyPort 3
    let port := multiHComOfDolevStrongRealNetPort 3
    let D := dummyAdversary 3 (MultiHComOfDolevStrongRealQ 3) (MultiHComOfDolevStrongRealR 3)
    let Z := commitProbeEnv 3 2 (R := MultiHComOfDolevStrongRealR 3) fun _ => dsAdvance 2
    ¬ ComputableInPolyTime (fun κ => 2 ^ 2 ^ κ) encUnary encNat ∧
      Computational.ExecCap party (multiHComOfDolevStrongCompNetPort 3) port
        (multiHComWordProtocolOfDolevStrong 3 1 fun κ => 2 ^ 2 ^ κ) D C Z ∧
      Computational.ExecCap party (multiHComOfDolevStrongCompNetPort 3) port
        (multiHComWordProtocolOfDolevStrong 3 1 cap) D C Z := by
  intro party port D Z
  have hD := multiHComOfDolevStrongThresholdSource_eligible_dummy 3 1
  have hcost : HasPolyRequestCost party port Z :=
    hasPolyRequestCost_commitProbeEnv 3 2 (.const (port.query (dsAdvance 2)))
  refine ⟨fun hcomp => ?_,
    execCap_multiHComWordProtocolOfDolevStrong_of_cost 3 1 (fun κ => 2 ^ 2 ^ κ) hD.1
      hD.2.requestCostBounded C Z hcost,
    execCap_multiHComWordProtocolOfDolevStrong_of_cost 3 1 cap hD.1
      hD.2.requestCostBounded C Z hcost⟩
  obtain ⟨b, ⟨d, hd⟩, hble⟩ := hcomp.polyBounded_length
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hd
  obtain ⟨κ, hκN, hκlt⟩ := UCMultiBCDSWordState.exists_pow_lt_two_pow N d
  have hle : (encNat (2 ^ 2 ^ κ)).length ≤ κ ^ d :=
    (hble κ).trans (by simpa [encUnary_apply, List.length_replicate] using hN κ hκN)
  have hsz : 2 ^ κ < (encNat (2 ^ 2 ^ κ)).length := by
    rw [length_encNat_eq_size, ← Nat.not_le, Nat.size_le]
    exact Nat.lt_irrefl _
  omega

/-- `DolevStrong.multiDSWordStep_exists_pot_le` yields a single constant `G ≥ 1` independent of both
`cap` and `msgCap` bounding every first-step reply from the empty table. -/
private example :
    ∃ G ≥ 1, ∀ (cap msgCap : ℕ) (C : Finset (Fin 3))
      (q : (Fin 3 × MultiBCInput 3) ⊕ DolevStrong.MultiDSFullNetQ 3),
      let iE := WordInterface.protocol (multiBCPartyPort 3) (DolevStrong.multiDSFullNetPort 3)
      (iE.reply q (DolevStrong.multiDSWordStep 1 cap msgCap C q []).1).length ≤
        G * ((iE.request q).length + 1) := by
  obtain ⟨G, _, hG, h0, hstep⟩ := DolevStrong.multiDSWordStep_exists_pot_le 3 1
  exact ⟨G, hG, fun cap msgCap C q => by
    simpa only [h0, Nat.zero_add] using (hstep cap msgCap C q []).1⟩

/-! #### An `AdversaryRequestCostBounded` adversary that is not `SteadyAdversaryAdmissible` -/

private def pollQuery : MultiHComOfDolevStrongRealQ 3 := .inl ((0 : Fin 3), .queryCommit 0 0)

/-- Adversary answering each control word with its state, which it then replaces by the encoded
network reply to `pollQuery`: one fixed request per activation, but state growth that depends on the
reply bound. -/
private noncomputable def lastReplyAdv :
    ExecAdversary 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComOfDolevStrongCompNetQ 3) (MultiHComOfDolevStrongCompNetR 3)
      (List Bool) (List Bool) := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => do
      let r ← ProbOracleComp.query
        (spec := netSpec (MultiHComOfDolevStrongRealQ 3) (MultiHComOfDolevStrongRealR 3)) pollQuery
      return (s, (multiHComOfDolevStrongRealNetPort 3).reply r) }

private theorem isPPT_lastReplyAdv :
    lastReplyAdv.IsPPT (multiHComOfDolevStrongRealNetPort 3)
      UCMultiBCDSWordState.bitsCtrl := by
  let iN := WordInterface.net (multiHComOfDolevStrongRealNetPort 3)
  let EArg := encHandlerCall (encPPTParam 3)
    (encFinite (WordInterface.net UCMultiBCDSWordState.bitsCtrl).Channel) encBits
  obtain ⟨bound, hbound_poly, hbound_le⟩ := iN.exists_polyBounded_reply_take (n := 3)
  obtain ⟨c, d, hcd⟩ := hbound_poly.exists_le
  have hq : IsOraclePPTOn (Operation := iN.Channel) EArg encBits fun x =>
      iN.reply pollQuery <$> ProbOracleComp.lowerWith iN x.1.replyBound
        (ProbOracleComp.query (spec := netSpec _ _) pollQuery) :=
    iN.isOraclePPTOn_lowerWith_query (.const (iN.channel pollQuery))
      (.const (iN.request pollQuery)) (by
        unfold EArg encHandlerCall
        fun_prop)
  have hmap := hq.map_with (output := encProd encBits encBits) (f := fun x w => (x.2.2, w))
    (by realize_ppt)
  have hfst := (ComputableInPolyTime.fst (encPPTParam 3) encBits).polyBounded_length
  refine ⟨{ codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
            init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => by
              dsimp only [lastReplyAdv]
              rw [map_pure]
              rfl
            handle := hmap.of_eq fun x => by
              dsimp only [wordHandle, lastReplyAdv, StateT.run, iN]
              rw [ProbOracleComp.lowerWith_bind]
              simp only [Functor.map_map, ProbOracleComp.lowerWith_pure]
              rfl
            normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
            growth := fun p _ => bound p
            growth_poly := ((PolyBounded.const c).mul ((hfst.add (.const 1)).pow d)).mono
              fun x => hcd x.1
            preserve := fun p req s y hy => ?_ }⟩
  rw [wordHandle] at hy
  dsimp only [lastReplyAdv, StateT.run] at hy
  rw [ProbOracleComp.lowerWith_bind] at hy
  simp only [ProbOracleComp.lowerWith_pure] at hy
  obtain ⟨z, hz, hyz⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  obtain ⟨r, hr, hzr⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
  rw [OracleComp.eq_of_mem_supportWith_pure hzr] at hyz
  obtain ⟨rfl, rfl⟩ := hyz.symm
  obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound pollQuery hr
  have hb := hbound_le p pollQuery u
  rw [List.take_of_length_le hu] at hb
  exact hb.trans (Nat.le_add_left _ _)

private theorem adversaryRequestCostBounded_lastReplyAdv :
    AdversaryRequestCostBounded (multiHComOfDolevStrongRealNetPort 3)
      UCMultiBCDSWordState.bitsCtrl lastReplyAdv :=
  ⟨fun _ _ => ((multiHComOfDolevStrongRealNetPort 3).query pollQuery).length + 1 + 0, .const _,
    fun _ _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

private theorem not_steady_lastReplyAdv :
    ¬ SteadyAdversaryAdmissible (multiHComOfDolevStrongRealNetPort 3)
      UCMultiBCDSWordState.bitsCtrl lastReplyAdv := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let net := multiHComOfDolevStrongRealNetPort 3
  let ctrl := UCMultiBCDSWordState.bitsCtrl
  let r : ℕ → MultiHComOfDolevStrongRealR 3 := fun k => .inl (some (.committed 0 k))
  let st : ℕ → List Bool := fun k => (cert.codec 0 ∅).enc (net.reply (r k))
  let s₀ : (lastReplyAdv 0 ∅).State := ([] : List Bool)
  let req : (WordInterface.net ctrl).Channel × List Bool := ((), [])
  have hle (k : ℕ) :
      (st k).length ≤ ((cert.codec 0 ∅).enc s₀).length + cert.growth ⟨0, 0, ∅⟩ [] := by
    have hmem : (encBits [], st k) ∈ OracleComp.support
        (wordHandle lastReplyAdv (WordInterface.net net) (WordInterface.net ctrl)
          cert.codec ⟨0, (net.reply (r k)).length, ∅⟩ req ((cert.codec 0 ∅).enc s₀)) := by
      rw [wordHandle, WordCodec.decode_enc]
      dsimp only [lastReplyAdv, StateT.run, s₀]
      rw [ProbOracleComp.lowerWith_bind]
      refine OracleComp.mem_supportWith_map_iff.mpr ⟨([], net.reply (r k)),
        OracleComp.mem_supportWith_bind_iff.mpr ⟨r k,
          (WordInterface.net net).mem_support_lowerWith_query pollQuery (r k) _ le_rfl, ?_⟩, rfl⟩
      rw [ProbOracleComp.lowerWith_pure]
      exact Set.mem_singleton _
    exact (cert.preserve _ req s₀ _ hmem).trans
      (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ _ []) _)
  refine Set.infinite_range_of_injective (f := st) (fun a b h => ?_)
    ((List.finite_length_le Bool _).subset (Set.range_subset_iff.mpr hle))
  have hr : r a = r b := net.reply.injective ((cert.codec 0 ∅).enc.injective h)
  exact (MultiHComOutput.committed.inj (Option.some.inj (Sum.inl.inj hr))).2

private theorem computable_bitsCtrl_unary :
    ComputableInPolyTime (fun κ => UCMultiBCDSWordState.bitsCtrl.query (encUnary κ))
      encUnary encBits :=
  (show ComputableInPolyTime encUnary encUnary encBits by realize_ppt).encoding_comp

/-- `lastReplyAdv` is not steady, hence not eligible for the source profile, but satisfies the real
execution cap and both closed output laws for every corruption set. -/
private example (C : Finset (Fin 3)) :
    let ctrl := UCMultiBCDSWordState.bitsCtrl
    let Z := commitProbeEnv 3 2 (R := List Bool) fun κ => encUnary κ
    ¬ (multiHComOfDolevStrongExecCutThresholdSource 3 1 ctrl).Eligible ctrl lastReplyAdv ∧
      Computational.ExecCap (multiHComPartyPort 3) (multiHComOfDolevStrongCompNetPort 3) ctrl
        (multiHComWordProtocolOfDolevStrong 3 1 mhCap) lastReplyAdv C Z ∧
      IsPPT encBool (fun κ z => exec (fMultiHComWord 3 mhCap).toProtocol
        (compSim (multiHComWordSimOfDolevStrong 3 1 mhCap) lastReplyAdv) C Z κ z) ∧
      IsPPT encBool (fun κ z =>
        exec (multiHComWordProtocolOfDolevStrong 3 1 mhCap) lastReplyAdv C Z κ z) :=
  have hZ := isPPT_commitProbeEnv 3 2 computable_bitsCtrl_unary
  have hcost := hasPolyRequestCost_commitProbeEnv 3 2 computable_bitsCtrl_unary
  ⟨fun h => not_steady_lastReplyAdv h.2,
    execCap_multiHComWordProtocolOfDolevStrong_of_cost 3 1 mhCap isPPT_lastReplyAdv
      adversaryRequestCostBounded_lastReplyAdv C _ hcost,
    isPPT_ideal_exec_multiHComWordOfDolevStrong_of_cost 3 1 mhCap_polyTime isPPT_lastReplyAdv
      adversaryRequestCostBounded_lastReplyAdv C hZ hcost,
    isPPT_real_exec_multiHComWordOfDolevStrong_of_cost 3 1 mhCap_polyTime isPPT_lastReplyAdv
      adversaryRequestCostBounded_lastReplyAdv C hZ hcost⟩

/-! #### Refuted emulation and separation from the uncapped target -/

/-- The forged commitment receipt of `forgeMultiHCom` refutes both emulation notions between the
execution-capped profiles, through a test that the source accepts. -/
private example :
    let port := multiHComOfDolevStrongRealNetPort 3
    ¬ Computational.EmulatesOn (multiHComPartyPort 3) port
        (multiHComOfDolevStrongExecCutThresholdSource 3 1 port)
        (multiHComExecCutTarget 3 mhCap port)
        (forgeMultiHCom 3 0 id) (fMultiHComWord 3 mhCap).toProtocol ∧
      ¬ Computational.ConcreteEmulates
        (multiHComOfDolevStrongExecCutThresholdRuntimeSource 3 1 port)
        (multiHComExecCutRuntimeTarget 3 mhCap port)
        (forgeMultiHCom 3 0 id) (fMultiHComWord 3 mhCap).toProtocol (fun _ r => r)
        (fun κ _ => ((3 * mhCap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
  intro port
  have hD := multiHComOfDolevStrongThresholdSource_eligible_dummy 3 1
  have hZ := isPPT_probeCommitEnv 3 1 0 port
  have hcost := hasPolyRequestCost_probeCommitEnv 3 1 0 port
  have hC : ({0} : Finset (Fin 3)).card ≤ 1 ∨ ({0} : Finset (Fin 3)) = Finset.univ :=
    .inl (by decide)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, w⟩ := h _ hD
    exact not_negligible_const one_ne_zero (negligible_of_le
      (w.close {0} _ ⟨hZ, hC, hcost⟩ scalingDraw isPPTOn_scalingDraw) fun κ =>
        (sampled_advantage_forge_eq_one S κ).ge)
  · obtain ⟨S, w⟩ := h _ hD
    obtain ⟨budget, _, _, hrun⟩ :=
      Computational.exists_polyRuntimeSchedule hZ isPPTOn_scalingDraw (fun _ => 0) (.const 0)
    have hle := w.bound 20 (budget 20) {0} (probeCommitEnv 3 1 0) scalingDraw
      ⟨⟨hC, hcost⟩, Nat.zero_le _, hrun 20⟩
    rw [sampled_advantage_forge_eq_one S 20] at hle
    exact not_lt_of_ge hle (by norm_num [mhCap])

/-- Separation from the uncapped target (`#10521`): the control-word doubling adversary
`UCMultiBCDSWordState.doubleAdvMachine` is eligible, and its execution-capped witness covers the
bounded `commitProbeEnv`. With the echo environment `UCMultiBCDSWordState.iterMultiEchoEnv`, the
uncapped source and target accept it and its simulator, whereas `multiHComExecCutTarget` and
`multiHComOfDolevStrongExecCutThresholdSource` reject them, so the same simulator is no witness from
the uncapped source to the execution-capped target. -/
private example :
    let party := multiHComPartyPort 3
    let ctrl := UCMultiBCDSWordState.bitsCtrl
    let A : ExecAdversary 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComOfDolevStrongCompNetQ 3) (MultiHComOfDolevStrongCompNetR 3)
      (List Bool) (List Bool) := UCMultiBCDSWordState.doubleAdvMachine
    let S := compSim (multiHComWordSimOfDolevStrong 3 1 mhCap) A
    let Z := commitProbeEnv 3 2 (R := List Bool) fun κ => encUnary κ
    let E : Environment 3 (MultiHComInput 3) (MultiHComOutput 3) (List Bool) (List Bool) :=
      UCMultiBCDSWordState.iterMultiEchoEnv
    (multiHComOfDolevStrongExecCutThresholdSource 3 1 ctrl).Eligible ctrl A ∧
      (multiHComExecCutTarget 3 mhCap ctrl).Tests party ctrl S {0} Z ∧
      (multiHComOfDolevStrongThresholdSource 3 1 ctrl).Tests party ctrl A {0} E ∧
      (multiHComTarget 3 (List Bool) (List Bool)).Tests party ctrl S {0} E ∧
      ¬ (multiHComExecCutTarget 3 mhCap ctrl).Tests party ctrl S {0} E ∧
      ¬ (multiHComOfDolevStrongExecCutThresholdSource 3 1 ctrl).Tests party ctrl A {0} E ∧
      ¬ Nonempty (Computational.Witness party ctrl
        (multiHComOfDolevStrongThresholdSource 3 1 ctrl) (multiHComExecCutTarget 3 mhCap ctrl)
        (multiHComWordProtocolOfDolevStrong 3 1 mhCap) (fMultiHComWord 3 mhCap).toProtocol
        A S) := by
  intro party ctrl A S Z E
  have hA : (multiHComOfDolevStrongExecCutThresholdSource 3 1 ctrl).Eligible ctrl A :=
    ⟨UCMultiBCDSWordState.isPPT_doubleAdvMachine _,
      UCMultiBCDSWordState.steadyAdversaryAdmissible_doubleAdvMachine _⟩
  have hC : ({0} : Finset (Fin 3)).card ≤ 1 ∨ ({0} : Finset (Fin 3)) = Finset.univ :=
    .inl (by decide)
  have hE : E.IsPPT party ctrl := UCMultiBCDSWordState.isPPT_iterMultiEchoEnv
  have hreject : ¬ (multiHComExecCutTarget 3 mhCap ctrl).Tests party ctrl S {0} E := fun h =>
    UCMultiBCDSWordState.not_adversaryCap_of_echoDoubling (fun _ _ s => ⟨s, rfl⟩) h.2.1
  exact ⟨hA,
    (multiHComWordOfDolevStrong_execCut_admissible_witness_of_syncAbort_of_card_le 3 1
      mhCap_polyTime mhCap_polyBounded ctrl hA).carry {0} Z
        ⟨isPPT_commitProbeEnv 3 2 computable_bitsCtrl_unary, hC,
          hasPolyRequestCost_commitProbeEnv 3 2 computable_bitsCtrl_unary⟩,
    ⟨hE, hC⟩, ⟨hE, trivial⟩, hreject,
    fun h => UCMultiBCDSWordState.not_hasPolyRequestCost_iterMultiEchoEnv h.2.2,
    fun ⟨w⟩ => hreject (w.carry {0} E ⟨hE, hC⟩)⟩

end CslibFrontierTests.Crypto.UCMultiHComWordOfDolevStrong

end
