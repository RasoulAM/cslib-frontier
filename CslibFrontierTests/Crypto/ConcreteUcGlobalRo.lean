/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.GlobalROConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ObservableROConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ProgrammableROConcrete
import Mathlib.Tactic.NormNum

/-!
# Concrete UC Global-RO Checks

Non-vacuous concrete finite-security checks for
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.GlobalROConcrete`,
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ObservableROConcrete`, and
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ProgrammableROConcrete`:
* exact `1 / 8` cache-miss probability mass (`gRO_closeEval_handle_miss_apply`), `0`-cost
  multi-query cached runs (`gRO_runFrom_isCostBounded_of_cached`), and tight composed `GlobalExec`
  call budgets;
* `q = 1` query minimality (`ProbOracleComp.IsQueryBounded · 1`, including private coins,
  `advantage = 0`, at both `C = ∅` and `C = {(0 : Fin 1)}`) contrasted with `q = 2` concrete
  separations (`7 / 8` at `outLen 2 = 3`, `1` for `flipROProto` at `1 ≤ outLen 2`) and `< 1`
  threshold refutations;
* `ProgrammableROConcrete` plain-UC local realization and `1 / 3 < 1` drift sharpness at
  `Val := Fin 3`, authenticated `progROReinstallProto` emulation and tight composition, and
  `1`-vs-`2` authenticated separations (`0` at `q = 1`, `2 / 3` and `1` at `q = 2`);
* `ObservableROConcrete` exact coin-bit hit/miss bounds (`0` on hit, `2` vs. `¬ 1` on miss at
  `Val := Fin 3`), zero-cost observe-only and cached runs, tight authenticated `GlobalExec`
  budgets, non-zero-query `.observe`/`.program` erasure on `Inside D` protocols and logging-policy
  invariance, `0`-error authorized `.observe` realization and composition, and sharp `1`-vs-`2` /
  `0`-vs-`1` separations (including plain-UC `ConcreteProfile.ofCalls` refutation at `qZ = 1`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcGlobalRo

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

private def linearOutLen (κ : ℕ) : ℕ := κ + 1

private theorem gro_cache_miss_mass_one_eighth :
    let q₀ : List Bool := [true, false]
    let v : List Bool := [true, false, true]
    Machine.closeEval (((gRO linearOutLen 2).handle q₀).run []) (v, (q₀, v) :: []) =
      (1 / 8 : ℝ≥0∞) := by
  intro q₀ v
  have hmiss : ([] : List (List Bool × List Bool)).lookup q₀ = none := rfl
  have hlen : v.length = linearOutLen 2 := rfl
  rw [gRO_closeEval_handle_miss_apply linearOutLen 2 q₀ [] v hmiss hlen]
  change ((2 : ℝ≥0∞) ^ 3)⁻¹ = (1 / 8 : ℝ≥0∞)
  norm_num

private theorem gro_cached_two_queries_zero_coins_and_tight_run :
    let q₀ : List Bool := [true, false]
    let v : List Bool := [true, false, true]
    OracleComp.IsQueryBounded ((gRO linearOutLen 2).runFrom (sameKeyCheckProg q₀) [(q₀, v)]) 0 ∧
      OracleComp.IsCostBounded gROCoinBitCost
        ((gRO linearOutLen 2).runFrom (sameKeyCheckProg q₀) [(q₀, v)]) 0 ∧
      OracleComp.IsCostBounded gROCoinBitCost
        ((gRO linearOutLen 2).runFrom (sameKeyCheckProg q₀) []) 6 ∧
      OracleComp.IsQueryBounded ((gRO linearOutLen 2).runFrom (sameKeyCheckProg q₀) []) 2 ∧
      OracleComp.IsQueryBounded ((gRO linearOutLen 2).run (sameKeyCheckProg q₀)) 2 := by
  intro q₀ v
  have hsat :
      OracleComp.QueriesSatisfy
        (Sum.elim (fun _ => False) (fun q => ([(q₀, v)].lookup q).isSome))
        (sameKeyCheckProg q₀) := by
    refine OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
    · simp [List.lookup, q₀]
    · refine OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
      · simp [List.lookup, q₀]
      · exact OracleComp.QueriesSatisfy.pure _
  have hcb :
      OracleComp.IsCostBounded
        (Sum.elim (fun k => Nat.clog 2 (k + 1)) (fun _ => linearOutLen 2))
        (sameKeyCheckProg q₀) 6 := by
    dsimp only [sameKeyCheckProg]
    exact ((OracleComp.IsCostBounded.query
        (spec := probOracleSpec (netSpec (List Bool) (List Bool))) (.inr q₀)).bind fun _ =>
      (OracleComp.IsCostBounded.query
        (spec := probOracleSpec (netSpec (List Bool) (List Bool))) (.inr q₀)).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by simp [linearOutLen])
  have hprog : OracleComp.IsQueryBounded (sameKeyCheckProg q₀) 2 := by
    dsimp only [sameKeyCheckProg]
    exact ((OracleComp.IsCostBounded.query
        (spec := probOracleSpec (netSpec (List Bool) (List Bool))) (.inr q₀)).bind fun _ =>
      (OracleComp.IsCostBounded.query
        (spec := probOracleSpec (netSpec (List Bool) (List Bool))) (.inr q₀)).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  exact ⟨gRO_runFrom_isCostBounded_of_cached linearOutLen 2 (sameKeyCheckProg q₀) [(q₀, v)] hsat,
    gRO_runFrom_isCostBounded_of_cached linearOutLen 2 (sameKeyCheckProg q₀) [(q₀, v)] hsat,
    gRO_runFrom_isCostBounded_coinBits linearOutLen 2 (sameKeyCheckProg q₀) [] hcb,
    gRO_runFrom_isQueryBounded linearOutLen 2 (sameKeyCheckProg q₀) [] hprog,
    gRO_run_isQueryBounded linearOutLen 2 (sameKeyCheckProg q₀) hprog⟩

private theorem gROReaderProto_isBounded (κ : ℕ) (C : Finset (Fin 1)) :
    (gROReaderProto κ C).IsBounded 1 := by
  dsimp only [Machine.IsBounded, gROReaderProto]
  refine ⟨(OracleComp.IsCostBounded.pure _ 0).mono (by decide), fun q _ => ?_⟩
  rcases q with ⟨_, x⟩ | _
  · dsimp only [OracleComp.IsQueryBounded, StateT.run, StateT.lift]
    rw [bind_pure_comp, OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
    exact OracleComp.IsCostBounded.query (spec := probOracleSpec (netSpec (List Bool) (List Bool)))
      (Sum.inr x)
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (by decide)

private theorem globalExec_gRO_and_gCompose_tight_budget :
    let ρ : GlobalHybridProtocol 1 (List Bool) (List Bool) Unit Unit (List Bool) (List Bool)
        (netSpec (List Bool) (List Bool)) :=
      fun _ _ =>
        { State := Unit
          init := pure ()
          handle
            | .inl (_, x) => StateT.lift (ProbOracleComp.query
                (spec := partySpec 1 (List Bool) (List Bool) ⊕ₒ netSpec (List Bool) (List Bool))
                (.inl ((0 : Fin 1), true :: x)))
            | .inr _ => pure () }
    let A₁ := gDummyAdversary 1 (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool))
    let A₂ := gDummyAdversary 1
      (RoutedNetQ 1 (List Bool) (Unit ⊕ RoutedNetQ 1 (List Bool) Unit))
      (RoutedNetR (List Bool) (Unit ⊕ RoutedNetR (List Bool) Unit))
      (netSpec (List Bool) (List Bool))
    let Z₁ : GlobalTest 1 (List Bool) (List Bool)
        (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
        (netSpec (List Bool) (List Bool)) := ⟨∅, roMismatchEnv [], []⟩
    let Z₂ : GlobalTest 1 (List Bool) (List Bool)
        (RoutedNetQ 1 (List Bool) (Unit ⊕ RoutedNetQ 1 (List Bool) Unit))
        (RoutedNetR (List Bool) (Unit ⊕ RoutedNetR (List Bool) Unit))
        (netSpec (List Bool) (List Bool)) := ⟨∅, roMismatchEnv [], []⟩
    OracleComp.IsQueryBounded
        (GlobalExec (gRO linearOutLen) gROReaderProto A₁ Z₁.corrupted Z₁.env 2 Z₁.aux)
        (ucAbsorbBound (ucAbsorbBound 2 1) 1) ∧
      OracleComp.IsQueryBounded
        (GlobalExec (gRO linearOutLen) (gCompose ρ gROReaderProto) A₂
          Z₂.corrupted Z₂.env 2 Z₂.aux)
        (ucAbsorbBound (ucAbsorbBound (ucAbsorbBound 2 1) 1) 1) := by
  intro ρ A₁ A₂ Z₁ Z₂
  have hρ : (ρ 2 ∅).IsBounded 1 := by
    refine ⟨(OracleComp.IsCostBounded.pure _ 0).mono (by decide), fun q _ => ?_⟩
    rcases q with ⟨_, x⟩ | _
    · dsimp only [ρ, StateT.run, StateT.lift]
      rw [bind_pure_comp]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query
          (spec := probOracleSpec (partySpec 1 (List Bool) (List Bool) ⊕ₒ
            netSpec (List Bool) (List Bool)))
          (Sum.inr (Sum.inl ((0 : Fin 1), true :: x))))
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (by decide)
  have hA₁ : (A₁ 2 ∅).IsBounded 1 := by
    have h := gDummyAdversary_polyBounded 1 (RoutedNetQ 1 (List Bool) Unit)
      (RoutedNetR (List Bool) Unit) (netSpec (List Bool) (List Bool)) 2 ∅
    rwa [Polynomial.eval_one] at h
  have hA₂ : (A₂ 2 ∅).IsBounded 1 := by
    have h := gDummyAdversary_polyBounded 1
      (RoutedNetQ 1 (List Bool) (Unit ⊕ RoutedNetQ 1 (List Bool) Unit))
      (RoutedNetR (List Bool) (Unit ⊕ RoutedNetR (List Bool) Unit))
      (netSpec (List Bool) (List Bool)) 2 ∅
    rwa [Polynomial.eval_one] at h
  exact ⟨globalExec_gRO_isQueryBounded (test := Z₁) (gROReaderProto_isBounded 2 ∅) hA₁
      (roMismatchEnv_withinCalls [] 2 ∅ []),
    globalExec_gRO_gCompose_isQueryBounded (test := Z₂) hρ
      (gROReaderProto_isBounded 2 ∅) hA₂ (roMismatchEnv_withinCalls [] 2 ∅ [])⟩

private def oneQueryGlobalEnv :
    GlobalEnvironment 1 (List Bool) (List Bool)
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)) :=
  fun _ _ => do
    let coin ← ProbOracleComp.sample (ProbComp.unifFin 1)
    let r ← ProbOracleComp.query
      (spec := execSpec 1 (List Bool) (List Bool) (RoutedNetQ 1 (List Bool) Unit)
        (RoutedNetR (List Bool) Unit) ⊕ₒ netSpec (List Bool) (List Bool))
      (.inl (.inl ((0 : Fin 1), [coin.val == 0])))
    return r.isSome

private def oneQueryOracleProg : ProbOracleComp (netSpec (List Bool) (List Bool)) Bool := do
  let coin ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let v ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) [coin.val == 0]
  return !v.isEmpty

private theorem sharpness_one_vs_two_queries :
    gAdvantage (gRO linearOutLen) gROReaderProto (indepROFunc linearOutLen).toGlobalProtocol
        (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _) ∅ oneQueryGlobalEnv 2 [] = 0 ∧
      gAdvantage (gRO linearOutLen) gROReaderProto (indepROFunc linearOutLen).toGlobalProtocol
        (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _) {(0 : Fin 1)}
        oneQueryGlobalEnv 2 [] = 0 ∧
      gAdvantage (gRO linearOutLen) gROReaderProto flipROProto
        (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _) ∅ oneQueryGlobalEnv 2 [] = 0 ∧
      gAdvantage (gRO linearOutLen) gROReaderProto flipROProto
        (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _) {(0 : Fin 1)}
        oneQueryGlobalEnv 2 [] = 0 ∧
      Game.advantage ((gRO linearOutLen 2).run oneQueryOracleProg).eval
        ((uncachedROSetup linearOutLen 2).run oneQueryOracleProg).eval = 0 ∧
      (∀ S, gAdvantage (gRO linearOutLen) gROReaderProto
          (indepROFunc linearOutLen).toGlobalProtocol
          (gDummyAdversary 1 _ _ _) S ∅ (roMismatchEnv [false]) 2 [] = (7 / 8 : ℝ≥0) ∧
        ¬ Game.IndistinguishableWithin (gDummyGame (gRO linearOutLen) gROReaderProto)
          (gGame (gRO linearOutLen) (indepROFunc linearOutLen).toGlobalProtocol S)
          gWithinCalls (fun _ _ => (5 / 8 : ℝ≥0)) ∧
        ¬ Game.IndistinguishableWithin (gDummyGame (gRO linearOutLen) gROReaderProto)
          (gGame (gRO linearOutLen) (indepROFunc linearOutLen).toGlobalProtocol S)
          (fun _ (_ : ULift.{1} ℕ) _ => True) (fun _ _ => (5 / 8 : ℝ≥0))) ∧
      ¬ GRealizesWithin (gRO linearOutLen) gROReaderProto (indepROFunc linearOutLen) 1
        (fun _ _ _ => (5 / 8 : ℝ≥0)) ∧
      (∀ S, gAdvantage (gRO linearOutLen) gROReaderProto flipROProto
        (gDummyAdversary 1 _ _ _) S ∅ (roMismatchEnv [false]) 2 [] = 1 ∧
        ¬ Game.IndistinguishableWithin (gDummyGame (gRO linearOutLen) gROReaderProto)
          (gGame (gRO linearOutLen) flipROProto S) gWithinCalls (fun _ _ => (3 / 4 : ℝ≥0))) ∧
      Game.advantage ((gRO linearOutLen 2).run (sameKeyCheckProg [false])).eval
        ((uncachedROSetup linearOutLen 2).run (sameKeyCheckProg [false])).eval = (7 / 8 : ℝ≥0) ∧
      ¬ Game.IndistinguishableWithin
        (fun (D : ℕ → List Bool → ProbOracleComp (netSpec (List Bool) (List Bool)) Bool) k =>
          ((gRO linearOutLen k).run (D k [])).eval)
        (fun (D : ℕ → List Bool → ProbOracleComp (netSpec (List Bool) (List Bool)) Bool) k =>
          ((uncachedROSetup linearOutLen k).run (D k [])).eval)
        Game.WithinQueries (fun _ _ => (5 / 8 : ℝ≥0)) := by
  have honeG : ProbOracleComp.IsQueryBounded (oneQueryGlobalEnv 2 []) 1 := by
    dsimp only [oneQueryGlobalEnv]
    rw [ProbOracleComp.sample_unifFin]
    have hq : ∀ coin : Fin 2, ProbOracleComp.IsQueryBounded
        (do
          let r ← ProbOracleComp.query
            (spec := execSpec 1 (List Bool) (List Bool) (RoutedNetQ 1 (List Bool) Unit)
              (RoutedNetR (List Bool) Unit) ⊕ₒ netSpec (List Bool) (List Bool))
            (.inl (.inl ((0 : Fin 1), [coin.val == 0])))
          return r.isSome) 1 := fun coin => by
      rw [bind_pure_comp]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
    simpa [Nat.zero_add] using
      (OracleComp.IsCostBounded.query
        (cost := Sum.elim (fun _ => 0) (fun _ => 1))
        (spec := probOracleSpec _) (.inl 1)).bind hq
  have honeO : ProbOracleComp.IsQueryBounded oneQueryOracleProg 1 := by
    dsimp only [oneQueryOracleProg]
    rw [ProbOracleComp.sample_unifFin]
    have hq : ∀ coin : Fin 2, ProbOracleComp.IsQueryBounded
        (do
          let v ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) [coin.val == 0]
          return !v.isEmpty) 1 := fun coin => by
      rw [bind_pure_comp]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
    simpa [Nat.zero_add] using
      (OracleComp.IsCostBounded.query
        (cost := Sum.elim (fun _ => 0) (fun _ => 1))
        (spec := probOracleSpec _) (.inl 1)).bind hq
  have hle : ((2⁻¹ : ℝ≥0) ^ linearOutLen 2 : ℝ≥0) ≤ 1 := by
    exact NNReal.coe_le_coe.mp (by push_cast [linearOutLen]; norm_num)
  have hval : (1 - (2⁻¹ : ℝ≥0) ^ linearOutLen 2 : ℝ≥0) = 7 / 8 := by
    ext
    rw [NNReal.coe_sub hle]
    push_cast [linearOutLen]
    norm_num
  have hsep : (5 / 8 : ℝ≥0) < 1 - (2⁻¹ : ℝ≥0) ^ linearOutLen 2 := by
    rw [hval]
    norm_num
  have hflip : (3 / 4 : ℝ≥0) < 1 := by norm_num
  refine ⟨gRO_advantage_reader_indepRO_within_one_eq_zero linearOutLen ∅ oneQueryGlobalEnv 2 []
      honeG,
    gRO_advantage_reader_indepRO_within_one_eq_zero linearOutLen {(0 : Fin 1)}
      oneQueryGlobalEnv 2 [] honeG,
    gRO_advantage_reader_flipRO_within_one_eq_zero linearOutLen ∅ oneQueryGlobalEnv 2 [] honeG,
    gRO_advantage_reader_flipRO_within_one_eq_zero linearOutLen {(0 : Fin 1)}
      oneQueryGlobalEnv 2 [] honeG,
    gRO_advantage_uncached_within_one_eq_zero linearOutLen 2 oneQueryOracleProg honeO,
    fun S => ⟨(gRO_advantage_reader_indepRO_eq linearOutLen [false] S 2 []).trans hval,
      not_gIndistinguishableWithin_gROReader_indepRO linearOutLen [false] S 2 2 []
        (roMismatchEnv_withinCalls [false] 2 ∅ []) hsep,
      not_gIndistinguishableWithin_gROReader_indepRO linearOutLen [false] S 2 (ULift.up 2) []
        trivial hsep⟩,
    not_gRealizesWithin_gROReader_indepRO linearOutLen 1 (fun _ _ _ => (5 / 8 : ℝ≥0)) 2 hsep,
    fun S => ⟨gRO_advantage_reader_flipRO_eq_one (by decide : 1 ≤ linearOutLen 2) [false] S [],
      not_gIndistinguishableWithin_gROReader_flipRO (by decide : 1 ≤ linearOutLen 2) [false] S
        2 [] (roMismatchEnv_withinCalls [false] 2 ∅ []) hflip⟩,
    (gRO_advantage_uncached_twoQueries_eq linearOutLen [false] 2).trans hval,
    not_indistinguishableWithin_gRO_uncached linearOutLen [false] 2 2
      (sameKeyCheckProg_isQueryBounded [false]) hsep⟩

section ProgrammableROChecks

open Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.Computational
open Cslib.Crypto.Protocols.UC.ProgrammableRO

private def progROCallProfile :
    ConcreteProfile 1 Bool (Fin 3) Unit Unit (RoutedNetQ 1 Bool Unit) (RoutedNetR (Fin 3) Unit) ℕ
    where
  adversary := fun A => ∀ κ C, (A κ C).IsBounded 1
  tester := fun κ q _ _ Z _ => OracleComp.IsQueryBounded (Z κ []) q

private def progRORelayHybrid :
    GlobalHybridProtocol 1 Bool (Fin 3) Unit Unit Bool (Fin 3)
      (Inside {p : Position Bool 1 | p.sid = false} (Reply Bool (fun _ : Bool => Fin 3))) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun q _ => match q with
        | .inl (i, x) => do
          let v ← ProbOracleComp.query
            (spec := partySpec 1 Bool (Fin 3) ⊕ₒ
              Inside {p : Position Bool 1 | p.sid = false} (Reply Bool (fun _ : Bool => Fin 3)))
            (.inl (i, x))
          return (v, ())
        | .inr () => pure ((), ()) }

private def progROOneQueryGlobalEnv :
    GlobalEnvironment 1 Bool (Fin 3) (RoutedNetQ 1 Bool Unit) (RoutedNetR (Fin 3) Unit)
      (Stamped (Position Bool 1) (Reply Bool (fun _ : Bool => Fin 3))) :=
  fun _ _ => do
    let r ← ProbOracleComp.query
      (spec := execSpec 1 Bool (Fin 3) (RoutedNetQ 1 Bool Unit) (RoutedNetR (Fin 3) Unit) ⊕ₒ
        Stamped (Position Bool 1) (Reply Bool (fun _ : Bool => Fin 3)))
      (.inl (.inl ((0 : Fin 1), false)))
    return r.isSome

private theorem progROOneQueryGlobalEnv_bounded (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (progROOneQueryGlobalEnv κ z) 1 :=
  (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem progRO_part3_drift_sharpness :
    let p := progROCallProfile
    let A₀ := dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR (Fin 3) Unit)
    ConcreteEmulates p p (localProgROProto Bool (Fin 3)) (indepTypedROFunc Bool (Fin 3)).toProtocol
        (fun _ r => r) (fun _ _ => 0) ∧
      ConcreteEmulates p p (localProgROProto Bool (Fin 3))
        (localProgRODriftProto Bool (Fin 3) false 0 1) (fun _ r => r) (fun _ _ => 1 / 3) ∧
      advantage (localProgROProto Bool (Fin 3)) (localProgRODriftProto Bool (Fin 3) false 0 1)
        A₀ A₀ ∅ (localProgRODriftCheckEnv Bool (Fin 3) false) 2 [] = 1 / 3 ∧
      ¬ ConcreteWitness p p (localProgROProto Bool (Fin 3))
        (localProgRODriftProto Bool (Fin 3) false 0 1)
        A₀ A₀ (fun _ r => r) (fun _ _ => 1 / 4) := by
  dsimp only
  have hval : (Fintype.card (Fin 3) : ℝ≥0)⁻¹ = (1 / 3 : ℝ≥0) := by norm_num
  have hlt : (1 / 4 : ℝ≥0) < (Fintype.card (Fin 3) : ℝ≥0)⁻¹ := by
    rw [hval]
    norm_num
  have hv : (1 : Fin 3) ≠ 0 := by decide
  have htest :
      progROCallProfile.tester 2 2
        (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR (Fin 3) Unit)) ∅
        (localProgRODriftCheckEnv Bool (Fin 3) false) (fun _ => pure []) :=
    localProgRODriftCheckEnv_isQueryBounded Bool (Fin 3) false 2 []
  refine ⟨localProgROProto_concreteEmulates_indepTypedROFunc Bool (Fin 3) progROCallProfile,
    ?_,
    (localProgROProto_drift_advantage_eq Bool (Fin 3) false 0 1 hv _ _ 2 []).trans hval,
    not_concreteWitness_localProgRO_drift_of_lt (p := progROCallProfile)
      (t := progROCallProfile) Bool (Fin 3) false 0 1 hv _ _ 2 2 htest hlt⟩
  convert localProgROProto_concreteEmulates_drift Bool (Fin 3) false 0 1 progROCallProfile using 2
  simp only [hval]

private theorem progRO_part4_auth_and_separations :
    let D : Set (Position Bool 1) := {p | p.sid = true}
    let f : Fin 3 → Fin 3 := fun v => v + 1
    AuthEmulatesWithin (resource 1 Bool (fun _ : Bool => Fin 3)) Position.party
        (progROReinstallProto Bool (Fin 3) true D rfl fun _ => rfl)
        (progROReaderProto Bool (Fin 3) true D fun _ => rfl)
        Polynomial.X (fun _ _ _ => 0) ∧
      AuthEmulatesWithin (resource 1 Bool (fun _ : Bool => Fin 3)) Position.party
        (GlobalPort.compose progRORelayHybrid
          (progROReinstallProto Bool (Fin 3) true D rfl fun _ => rfl))
        (GlobalPort.compose progRORelayHybrid
          (progROReaderProto Bool (Fin 3) true D fun _ => rfl))
        Polynomial.X (fun _ _ _ => 0) ∧
      (∀ C : Finset (Fin 1),
        gAdvantage (resource 1 Bool (fun _ : Bool => Fin 3))
          (bindTarget (inside D) (progROReaderProto Bool (Fin 3) true D fun _ => rfl))
          (bindTarget (inside D) ((indepTypedROFunc Bool (Fin 3)).toGlobalProtocol
            (GSpec := Inside D (Reply Bool (fun _ : Bool => Fin 3)))))
          (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _)
          C progROOneQueryGlobalEnv 2 [] = 0 ∧
        gAdvantage (resource 1 Bool (fun _ : Bool => Fin 3))
          (bindTarget (inside D) (progROReaderProto Bool (Fin 3) true D fun _ => rfl))
          (bindTarget (inside D) (progROFreshProgProto Bool (Fin 3) true D rfl rfl))
          (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _)
          C progROOneQueryGlobalEnv 2 [] = 0 ∧
        gAdvantage (resource 1 Bool (fun _ : Bool => Fin 3))
          (bindTarget (inside D) (progROReaderProto Bool (Fin 3) true D fun _ => rfl))
          (bindTarget (inside D) (progRODerangeProgProto Bool (Fin 3) true D rfl rfl f))
          (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _)
          C progROOneQueryGlobalEnv 2 [] = 0) ∧
      (∀ S : GlobalExecAdversary 1 Bool (Fin 3) Unit Unit (RoutedNetQ 1 Bool Unit)
          (RoutedNetR (Fin 3) Unit)
          (Stamped (Position Bool 1) (Reply Bool (fun _ : Bool => Fin 3))),
        gAdvantage (resource 1 Bool (fun _ : Bool => Fin 3))
            (bindTarget (inside D) (progROReaderProto Bool (Fin 3) true D fun _ => rfl))
            (bindTarget (inside D) ((indepTypedROFunc Bool (Fin 3)).toGlobalProtocol
              (GSpec := Inside D (Reply Bool (fun _ : Bool => Fin 3)))))
            (gDummyAdversary 1 _ _ _)
            S ∅ (progROMismatchEnv Bool (Fin 3) true false) 2 [] = 2 / 3 ∧
          gAdvantage (resource 1 Bool (fun _ : Bool => Fin 3))
            (bindTarget (inside D) (progROReaderProto Bool (Fin 3) true D fun _ => rfl))
            (bindTarget (inside D) (progROFreshProgProto Bool (Fin 3) true D rfl rfl))
            (gDummyAdversary 1 _ _ _)
            S ∅ (progROMismatchEnv Bool (Fin 3) true false) 2 [] = 2 / 3 ∧
          gAdvantage (resource 1 Bool (fun _ : Bool => Fin 3))
            (bindTarget (inside D) (progROReaderProto Bool (Fin 3) true D fun _ => rfl))
            (bindTarget (inside D) (progRODerangeProgProto Bool (Fin 3) true D rfl rfl f))
            (gDummyAdversary 1 _ _ _)
            S ∅ (progROMismatchEnv Bool (Fin 3) true false) 2 [] = 1 ∧
          ¬ Game.IndistinguishableWithin
              (gDummyGame (resource 1 Bool (fun _ : Bool => Fin 3))
                (bindTarget (inside D) (progROReaderProto Bool (Fin 3) true D fun _ => rfl)))
              (gGame (resource 1 Bool (fun _ : Bool => Fin 3))
                (bindTarget (inside D) ((indepTypedROFunc Bool (Fin 3)).toGlobalProtocol
                  (GSpec := Inside D (Reply Bool (fun _ : Bool => Fin 3))))) S)
              gWithinCalls (fun _ _ => (1 / 2 : ℝ≥0))) ∧
      ¬ AuthEmulatesWithin (resource 1 Bool (fun _ : Bool => Fin 3)) Position.party
        (progROReaderProto Bool (Fin 3) true D fun _ => rfl)
        ((indepTypedROFunc Bool (Fin 3)).toGlobalProtocol
          (GSpec := Inside D (Reply Bool (fun _ : Bool => Fin 3))))
        1 (fun _ _ _ => 1 / 2) ∧
      ¬ AuthEmulatesWithin (resource 1 Bool (fun _ : Bool => Fin 3)) Position.party
        (progROReaderProto Bool (Fin 3) true D fun _ => rfl)
        (progROFreshProgProto Bool (Fin 3) true D rfl rfl) 1 (fun _ _ _ => 1 / 2) ∧
      ¬ AuthEmulatesWithin (resource 1 Bool (fun _ : Bool => Fin 3)) Position.party
        (progROReaderProto Bool (Fin 3) true D fun _ => rfl)
        (progRODerangeProgProto Bool (Fin 3) true D rfl rfl f) 1 (fun _ _ _ => 3 / 4) := by
  dsimp only
  have hval : 1 - (Fintype.card (Fin 3) : ℝ≥0)⁻¹ = (2 / 3 : ℝ≥0) := by
    have hcard : (Fintype.card (Fin 3) : ℝ≥0) = 3 := by norm_num
    rw [hcard]
    apply NNReal.coe_injective
    have hle : (3 : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_num)
    rw [NNReal.coe_sub hle]
    norm_num
  have hlt23 : (1 / 2 : ℝ≥0) < 1 - (Fintype.card (Fin 3) : ℝ≥0)⁻¹ := by
    rw [hval]
    norm_num
  have hlt1 : (3 / 4 : ℝ≥0) < 1 := by norm_num
  have hf : ∀ v : Fin 3, v + 1 ≠ v := by decide
  refine ⟨progROReinstall_authEmulatesWithin true _ rfl fun _ => rfl,
    progROReinstall_compose true _ _ rfl (fun _ => rfl) progRORelayHybrid,
    fun C =>
      ⟨progRO_auth_indep_within_one_eq_zero true _ (fun _ => rfl) C progROOneQueryGlobalEnv 2 []
          (progROOneQueryGlobalEnv_bounded 2 []),
        progRO_auth_freshProg_within_one_eq_zero true _ rfl rfl C
          progROOneQueryGlobalEnv 2 [] (progROOneQueryGlobalEnv_bounded 2 []),
        progRO_auth_derangeProg_within_one_eq_zero true _ rfl rfl (fun v => v + 1)
          C progROOneQueryGlobalEnv 2 [] (progROOneQueryGlobalEnv_bounded 2 [])⟩,
    fun S =>
      ⟨(gAdvantage_progROReader_indepTypedRO_eq true false _ (fun _ => rfl) _ S 2 []).trans hval,
        (gAdvantage_progROReader_freshProg_eq true false _ rfl rfl _ S 2 []).trans
          hval,
        gAdvantage_progROReader_derangeProg_eq true false _ rfl rfl _ hf _ S 2 [],
        not_gIndistinguishableWithin_progROReader_indepTypedRO true _ (fun _ => rfl) S 2 hlt23⟩,
    not_authEmulatesWithin_progROReader_indepTypedRO true _ (fun _ => rfl) 2 hlt23,
    not_authEmulatesWithin_progROReader_freshProg true _ rfl rfl 2 hlt23,
    not_authEmulatesWithin_progROReader_derangeProg true _ rfl rfl _ hf 2 hlt1⟩

end ProgrammableROChecks

section ObservableROChecks

open Cslib.Crypto.Protocols.UC.Computational
open Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.ObservableRO
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)

private abbrev ObsVal : Bool → Type := fun _ => Fin 3

private def obsHashOnlyProto (D : Set (Position Unit 1))
    (h0 : (⟨(), some 0⟩ : Position Unit 1) ∈ D) :
    GlobalProtocol 1 Bool (Fin 3) Unit Unit (Inside D (HashReply Unit ObsVal)) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (_, x) => fun s => do
          let v ← ProbOracleComp.query (spec := Inside D (HashReply Unit ObsVal))
            (⟨⟨(), some 0⟩, h0⟩, ((), x))
          return (some v, s)
      | .inr _ => fun s => pure ((), s)
  }

private def obsRelayHybrid :
    GlobalHybridProtocol 1 Bool (Fin 3) Unit Unit Bool (Fin 3)
      (Inside (Set.univ : Set (Position Unit 1)) (ObsReply Unit ObsVal)) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (i, x) => fun s => do
          let r ← ProbOracleComp.query
            (spec := (fun _ : Fin 1 × Bool => Option (Fin 3)) ⊕ₒ
              Inside (Set.univ : Set (Position Unit 1)) (ObsReply Unit ObsVal))
            (.inl (i, x))
          return (r, s)
      | .inr _ => fun s => pure ((), s)
  }

private def obsOnlyProg :
    ProbOracleComp (Stamped (Position Unit 1) (ObsReply Unit ObsVal))
      (Option (List (Sigma ObsVal))) :=
  ProbOracleComp.query (spec := Stamped (Position Unit 1) (ObsReply Unit ObsVal))
    (.component ⟨(), none⟩, .observe)

private def obsCachedProg :
    ProbOracleComp (Stamped (Position Unit 1) (ObsReply Unit ObsVal)) (Fin 3) := do
  let v ← ProbOracleComp.query (spec := Stamped (Position Unit 1) (ObsReply Unit ObsVal))
    (.component ⟨(), some 0⟩, .hash () false)
  let _ ← ProbOracleComp.query (spec := Stamped (Position Unit 1) (ObsReply Unit ObsVal))
    (.component ⟨(), none⟩, .observe)
  return v

private def obsOneQueryProg :
    ProbOracleComp (Stamped (Position Unit 1) (ObsReply Unit ObsVal)) Bool := do
  let v : Fin 3 ← ProbOracleComp.query (spec := Stamped (Position Unit 1) (ObsReply Unit ObsVal))
    (.environment, .hash () false)
  return v == 0

private def obsProbeAdv :
    ScopedAdv (Set.univ : Set (Position Unit 1)) Position.party Unit Bool
      (RoutedNetQ 1 Bool Unit) (RoutedNetR (Fin 3) Unit) (ObsReply Unit ObsVal) :=
  fun _ C => {
    State := Unit
    init := pure ()
    handle := fun _ s => do
      let log? ← ProbOracleComp.query
        (spec := netSpec (RoutedNetQ 1 Bool Unit) (RoutedNetR (Fin 3) Unit) ⊕ₒ
          Inside (access (Set.univ : Set (Position Unit 1)) Position.party C)
            (ObsReply Unit ObsVal))
        (.inr (⟨.adversary, trivial⟩, .observe))
      return ((log? : Option _).isSome, s) }

private def obsProbeEnv :
    GlobalEnvironment 1 Bool (Fin 3) Unit Bool
      (Inside (outside (Set.univ : Set (Position Unit 1)) Position.party ∅)
        (ObsReply Unit ObsVal)) :=
  fun _ _ =>
    let spec := execSpec 1 Bool (Fin 3) Unit Bool ⊕ₒ
      Inside (outside (Set.univ : Set (Position Unit 1)) Position.party ∅) (ObsReply Unit ObsVal)
    do
      let _ ← ProbOracleComp.query (spec := spec) (.inr (⟨.environment, trivial⟩, .hash () false))
      let r ← ProbOracleComp.query (spec := spec) (.inl (.inl ((0 : Fin 1), false)))
      let advSaw ← ProbOracleComp.query (spec := spec) (.inl (.inr ()))
      let envLog? ← ProbOracleComp.query (spec := spec) (.inr (⟨.environment, trivial⟩, .observe))
      return (r : Option (Fin 3)).isSome && ((advSaw : Bool) || (envLog? : Option _).isSome)

private def progProbeAdv :
    ScopedAdv (Set.univ : Set (Position Unit 1)) Position.party Unit Bool
      (RoutedNetQ 1 Bool Unit) (RoutedNetR (Fin 3) Unit) (ProgrammableRO.Reply Unit ObsVal) :=
  fun _ C => {
    State := Unit
    init := pure ()
    handle := fun _ s => do
      let ok ← ProbOracleComp.query
        (spec := netSpec (RoutedNetQ 1 Bool Unit) (RoutedNetR (Fin 3) Unit) ⊕ₒ
          Inside (access (Set.univ : Set (Position Unit 1)) Position.party C)
            (ProgrammableRO.Reply Unit ObsVal))
        (.inr (⟨.adversary, trivial⟩, .program [⟨false, 1⟩]))
      return (ok, s) }

private def progProbeEnv :
    GlobalEnvironment 1 Bool (Fin 3) Unit Bool
      (Inside (outside (Set.univ : Set (Position Unit 1)) Position.party ∅)
        (ProgrammableRO.Reply Unit ObsVal)) :=
  fun _ _ =>
    let spec := execSpec 1 Bool (Fin 3) Unit Bool ⊕ₒ
      Inside (outside (Set.univ : Set (Position Unit 1)) Position.party ∅)
        (ProgrammableRO.Reply Unit ObsVal)
    do
      let advOk ← ProbOracleComp.query (spec := spec) (.inl (.inr ()))
      let envOk ← ProbOracleComp.query (spec := spec)
        (.inr (⟨.environment, trivial⟩, .program [⟨false, 2⟩]))
      let r ← ProbOracleComp.query (spec := spec) (.inl (.inl ((0 : Fin 1), false)))
      let v : Fin 3 ← ProbOracleComp.query (spec := spec)
        (.inr (⟨.environment, trivial⟩, .read () false))
      return (advOk : Bool) || (envOk : Bool) || (r : Option (Fin 3)) == some 1 || v == 2

private theorem obsRO_cost_and_budget_checks :
    obsROCoinBitCost (n := 1) ObsVal (.environment, .hash () false) = 2 ∧
      obsROCoinBitCost (n := 1) (Sid := Unit) ObsVal (.environment, .observe) = 0 ∧
      OracleComp.IsCostBounded gROCoinBitCost
        (((obsResource 1 Unit ObsVal crossSessionLog 2).handle
          (.environment, .hash () false)).run
            ⟨⟨fun _ _ => some (0 : Fin 3)⟩, fun _ => []⟩) 0 ∧
      OracleComp.IsCostBounded gROCoinBitCost
        (((obsResource 1 Unit ObsVal crossSessionLog 2).handle
          (.environment, .hash () false)).run ObsState.empty) 2 ∧
      ¬ OracleComp.IsCostBounded gROCoinBitCost
        (((obsResource 1 Unit ObsVal crossSessionLog 2).handle
          (.environment, .hash () false)).run ObsState.empty) 1 ∧
      OracleComp.IsCostBounded gROCoinBitCost
        (((obsResource 1 Unit ObsVal crossSessionLog 2).handle
          (.environment, .hash () false)).run ObsState.empty)
        (obsROCoinBitCost (n := 1) ObsVal (.environment, .hash () false)) ∧
      OracleComp.IsCostBounded gROCoinBitCost
        ((obsResource 1 Unit ObsVal crossSessionLog 2).runFrom
          (sameSessionLogCheckProg (V := ObsVal) () 0 false) ObsState.empty) 2 ∧
      OracleComp.IsCostBounded gROCoinBitCost
        ((obsResource 1 Unit ObsVal crossSessionLog 2).runFrom obsOnlyProg ObsState.empty) 0 ∧
      OracleComp.IsCostBounded gROCoinBitCost
        ((obsResource 1 Unit ObsVal crossSessionLog 2).runFrom obsCachedProg
          ⟨⟨fun _ _ => some (0 : Fin 3)⟩, fun _ => []⟩) 0 ∧
      OracleComp.IsQueryBounded
        ((obsResource 1 Unit ObsVal crossSessionLog 2).run
          (sameSessionLogCheckProg (V := ObsVal) () 0 false)) 2 ∧
      OracleComp.IsQueryBounded
        (GlobalExec (obsResource 1 Unit ObsVal crossSessionLog)
          (bindTarget (inside Set.univ)
            (obsROReaderProto Bool (Fin 3) () Set.univ fun _ => trivial))
          (routeAccess obsProbeAdv) ∅
          (bindEnv (install (outside Set.univ Position.party ∅)) obsProbeEnv) 2 [])
        (ucAbsorbBound (ucAbsorbBound 4 1) 1) := by
  have hclog : Nat.clog 2 (Fintype.card (ObsVal false)) = 2 := by
    have hcard : Fintype.card (ObsVal false) = 3 := Fintype.card_fin 3
    rw [hcard]
    decide
  have hcb : gROCoinBitCost (.inl (Fintype.card (ObsVal false) - 1)) = 2 := by
    change Nat.clog 2 (Fintype.card (ObsVal false) - 1 + 1) = 2
    rw [Nat.sub_add_cancel Fintype.card_pos, hclog]
  have hmiss := obsResource_handle_isCostBounded_hash_miss_iff (n := 1) (V := ObsVal) gROCoinBitCost
    crossSessionLog 2 .environment () false ObsState.empty rfl
  have hsameCB : OracleComp.IsCostBounded
      (Sum.elim (fun k => Nat.clog 2 (k + 1)) (obsROCoinBitCost (n := 1) (Sid := Unit) ObsVal))
      (sameSessionLogCheckProg (V := ObsVal) () 0 false) 2 := by
    refine ((OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono ?_
    simp only [Sum.elim_inr, obsROCoinBitCost_hash, Fintype.card_fin, obsROCoinBitCost_observe,
      add_zero]
    decide
  have hobs0 : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 1) (obsROHashCost (n := 1) (Sid := Unit) (X := Bool))) obsOnlyProg 0 :=
    (OracleComp.IsCostBounded.query _).mono (by simp [obsROHashCost])
  have hπB :
      (obsROReaderProto (n := 1) Bool (Fin 3) () Set.univ (fun _ => trivial) 2 ∅).IsBounded 1 :=
    ⟨.pure _ 1, fun q s => by
      rcases q with ⟨_, _⟩ | _
      · exact ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by decide)
      · exact .pure _ 1⟩
  have hAB : (obsProbeAdv 2 ∅).IsBounded 1 :=
    ⟨.pure _ 1, fun _ _ =>
      ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by decide)⟩
  have hZB : OracleComp.IsQueryBounded (obsProbeEnv 2 []) 4 :=
    ((OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by decide)
  refine ⟨(obsROCoinBitCost_hash (n := 1) ObsVal .environment () false).trans hclog,
    obsROCoinBitCost_observe (n := 1) (Sid := Unit) ObsVal .environment,
    obsResource_handle_isCostBounded_hash_hit ObsVal gROCoinBitCost crossSessionLog 2
      .environment () false ⟨⟨fun _ _ => some 0⟩, fun _ => []⟩ 0 rfl,
    (hmiss 2).mpr (by omega),
    fun h1 => (by decide : ¬ (2 ≤ 1)) (hcb ▸ (hmiss 1).mp h1),
    obsResource_handle_isCostBounded_coinBits ObsVal crossSessionLog 2
      (.environment, .hash () false) ObsState.empty,
    obsResource_runFrom_isCostBounded_coinBits ObsVal crossSessionLog 2 _ hsameCB ObsState.empty,
    obsResource_runFrom_isCostBounded_zero_of_observeOnly ObsVal gROCoinBitCost crossSessionLog 2
      obsOnlyProg hobs0 ObsState.empty,
    obsResource_runFrom_isCostBounded_of_cached ObsVal gROCoinBitCost crossSessionLog 2
      obsCachedProg ⟨⟨fun _ _ => some 0⟩, fun _ => []⟩
      (OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query rfl) fun _ =>
        OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query trivial) fun _ => .pure _),
    obsResource_run_isQueryBounded ObsVal crossSessionLog 2 _
      (((OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by decide)),
    globalExec_obsResource_auth_isQueryBounded ObsVal crossSessionLog _ obsProbeAdv ∅ obsProbeEnv
      hπB hAB hZB⟩

private theorem obsRO_erasure_and_policy_checks :
    (∀ (p : ProbOracleComp
        (OracleSpec.empty ⊕ₒ fun r : Unit × ObsRequest Unit Bool => ObsReply Unit ObsVal r.2) Unit),
      mapGlobalPort eraseProgram (mapGlobalPort (fun
        | .hash sid x =>
            ProbOracleComp.query (spec := ProgrammableRO.Reply Unit ObsVal) (.read sid x)
        | .observe => pure none) p) = mapGlobalPort eraseObserve p) ∧
      (GlobalExec (obsResource 1 Unit ObsVal crossSessionLog)
          (bindTarget (B := Stamped (Position Unit 1) (ObsReply Unit ObsVal))
            (Prod.map id toObsReq)
            (bindTarget (inside Set.univ) (obsHashOnlyProto Set.univ trivial)))
          (bindAdv (B := Stamped (Position Unit 1) (ObsReply Unit ObsVal))
            (Prod.map id toObsReq) (routeAccess fun k c => ⟨(obsProbeAdv k c).State,
              (obsProbeAdv k c).init, fun q s =>
                mapGlobalPort eraseObserve (((obsProbeAdv k c).handle q).run s)⟩)) ∅
          (bindEnv (B := Stamped (Position Unit 1) (ObsReply Unit ObsVal))
            (Prod.map id toObsReq)
            (bindEnv (install (outside Set.univ Position.party ∅)) fun k w =>
              mapGlobalPort eraseObserve (obsProbeEnv k w))) 2 []).eval =
        (GlobalExec (ProgrammableRO.resource 1 Unit ObsVal)
          (bindTarget (B := Stamped (Position Unit 1) (ProgrammableRO.Reply Unit ObsVal))
            (Prod.map id toProgReq)
            (bindTarget (inside Set.univ) (obsHashOnlyProto Set.univ trivial)))
          (bindAdv (B := Stamped (Position Unit 1) (ProgrammableRO.Reply Unit ObsVal))
            (Prod.map id toProgReq) (routeAccess fun k c => ⟨(obsProbeAdv k c).State,
              (obsProbeAdv k c).init, fun q s =>
                mapGlobalPort eraseObserve (((obsProbeAdv k c).handle q).run s)⟩)) ∅
          (bindEnv (B := Stamped (Position Unit 1) (ProgrammableRO.Reply Unit ObsVal))
            (Prod.map id toProgReq)
            (bindEnv (install (outside Set.univ Position.party ∅)) fun k w =>
              mapGlobalPort eraseObserve (obsProbeEnv k w))) 2 []).eval ∧
      GlobalExec (obsResource 1 Unit ObsVal crossSessionLog)
          (bindTarget (inside Set.univ)
            (obsROCheckObserveProto Bool (Fin 3) () Set.univ trivial fun _ => trivial))
          (routeAccess obsProbeAdv) ∅
          (bindEnv (install (outside Set.univ Position.party ∅)) obsProbeEnv) 2 [] =
        GlobalExec (obsResource 1 Unit ObsVal crossSessionLog)
          (bindTarget (inside Set.univ)
            (obsROCheckObserveProto Bool (Fin 3) () Set.univ trivial fun _ => trivial))
          (bindAdv (B := Stamped (Position Unit 1) (ObsReply Unit ObsVal))
            (Prod.map id toObsReq) (routeAccess fun k c => ⟨(obsProbeAdv k c).State,
              (obsProbeAdv k c).init, fun q s =>
                mapGlobalPort eraseObserve (((obsProbeAdv k c).handle q).run s)⟩)) ∅
          (bindEnv (B := Stamped (Position Unit 1) (ObsReply Unit ObsVal))
            (Prod.map id toObsReq)
            (bindEnv (install (outside Set.univ Position.party ∅)) fun k w =>
              mapGlobalPort eraseObserve (obsProbeEnv k w))) 2 [] ∧
      GlobalExec (ProgrammableRO.resource 1 Unit ObsVal)
          (bindTarget (inside Set.univ)
            (ProgrammableRO.progROReinstallProto Bool (Fin 3) () Set.univ trivial fun _ => trivial))
          (routeAccess progProbeAdv) ∅
          (bindEnv (install (outside Set.univ Position.party ∅)) progProbeEnv) 2 [] =
        GlobalExec (ProgrammableRO.resource 1 Unit ObsVal)
          (bindTarget (inside Set.univ)
            (ProgrammableRO.progROReinstallProto Bool (Fin 3) () Set.univ trivial fun _ => trivial))
          (bindAdv (B := Stamped (Position Unit 1) (ProgrammableRO.Reply Unit ObsVal))
            (Prod.map id toProgReq) (routeAccess fun k c => ⟨(progProbeAdv k c).State,
              (progProbeAdv k c).init, fun q s =>
                mapGlobalPort eraseProgram (((progProbeAdv k c).handle q).run s)⟩)) ∅
          (bindEnv (B := Stamped (Position Unit 1) (ProgrammableRO.Reply Unit ObsVal))
            (Prod.map id toProgReq)
            (bindEnv (install (outside Set.univ Position.party ∅)) fun k w =>
              mapGlobalPort eraseProgram (progProbeEnv k w))) 2 [] ∧
      ((obsResource 1 Unit ObsVal crossSessionLog 2).run obsOneQueryProg).eval =
        ((obsResource 1 Unit ObsVal nonFuncLog 2).run obsOneQueryProg).eval ∧
      (GlobalExec (obsResource 1 Unit ObsVal crossSessionLog)
          (bindTarget (inside Set.univ)
            (obsROReaderProto Bool (Fin 3) () Set.univ fun _ => trivial))
          (routeAccess obsProbeAdv) ∅
          (bindEnv (install (outside Set.univ Position.party ∅)) obsProbeEnv) 2 []).eval =
        (GlobalExec (obsResource 1 Unit ObsVal nonFuncLog)
          (bindTarget (inside Set.univ)
            (obsROReaderProto Bool (Fin 3) () Set.univ fun _ => trivial))
          (routeAccess obsProbeAdv) ∅
          (bindEnv (install (outside Set.univ Position.party ∅)) obsProbeEnv) 2 []).eval ∧
      AuthEmulatesWithin (ProgrammableRO.resource 1 Unit ObsVal) Position.party
        (bindTarget (B := Inside Set.univ (ProgrammableRO.Reply Unit ObsVal))
          (Prod.map id toProgReq) (obsHashOnlyProto Set.univ trivial))
        (bindTarget (B := Inside Set.univ (ProgrammableRO.Reply Unit ObsVal))
          (Prod.map id toProgReq) (obsHashOnlyProto Set.univ trivial))
        Polynomial.X (fun _ _ _ => 0) :=
  ⟨fun p => mapGlobalPort_comp _ eraseProgram eraseObserve
      (fun | .hash _ _ | .observe => rfl) p,
    eval_globalExec_obsResource_hashOnly_eq_progResource crossSessionLog _ _ ∅ _ 2 [],
    globalExec_obsResource_eraseObserve (fun _ => trivial) crossSessionLog
      (obsROCheckObserveProto Bool (Fin 3) () Set.univ trivial fun _ => trivial)
      obsProbeAdv ∅ obsProbeEnv 2 [],
    globalExec_progResource_eraseProgram (fun _ => trivial)
      (ProgrammableRO.progROReinstallProto Bool (Fin 3) () Set.univ trivial fun _ => trivial)
      progProbeAdv ∅ progProbeEnv 2 [],
    obsResource_run_eval_eq_of_policy_agree ∅ crossSessionLog nonFuncLog 2 obsOneQueryProg
      ((ProbOracleComp.QueriesSatisfy.query (by simp)).bind fun _ => .pure _),
    eval_globalExec_obsResource_policy_eq_of_auth (fun _ => trivial) crossSessionLog nonFuncLog
      (obsROReaderProto Bool (Fin 3) () Set.univ fun _ => trivial) obsProbeAdv ∅ obsProbeEnv 2 []
      (fun q s => by
        rcases q with ⟨_, _⟩ | _
        · exact (ProbOracleComp.QueriesSatisfy.query (by simp)).bind fun _ => .pure _
        · exact .pure _),
    (authEmulatesWithin_obsResource_iff_progResource (fun _ => trivial) crossSessionLog
      (obsHashOnlyProto Set.univ trivial) (obsHashOnlyProto Set.univ trivial)).mp
      (AuthEmulatesWithin.refl _ _)⟩

private theorem obsRO_realization_and_separations :
    (∀ (A : GlobalExecAdversary 1 Bool (Fin 3) Unit Unit Unit Unit
        (Stamped (Position Unit 1) (ObsReply Unit ObsVal))) C Z,
      (GlobalExec (obsResource 1 Unit ObsVal crossSessionLog)
          (bindTarget (inside Set.univ)
            (obsROCheckObserveProto Bool (Fin 3) () Set.univ trivial fun _ => trivial))
          A C Z 2 []).eval =
        (GlobalExec (obsResource 1 Unit ObsVal crossSessionLog)
          (bindTarget (inside Set.univ)
            (obsROReaderProto Bool (Fin 3) () Set.univ fun _ => trivial))
          A C Z 2 []).eval) ∧
      AuthEmulatesWithin (obsResource 1 Unit ObsVal crossSessionLog) Position.party
        (obsROCheckObserveProto Bool (Fin 3) () Set.univ trivial fun _ => trivial)
        (obsROReaderProto Bool (Fin 3) () Set.univ fun _ => trivial)
        Polynomial.X (fun _ _ _ => 0) ∧
      AuthEmulatesWithin (obsResource 1 Unit ObsVal crossSessionLog) Position.party
        (GlobalPort.compose obsRelayHybrid
          (obsROCheckObserveProto Bool (Fin 3) () Set.univ trivial fun _ => trivial))
        (GlobalPort.compose obsRelayHybrid
          (obsROReaderProto Bool (Fin 3) () Set.univ fun _ => trivial))
        Polynomial.X (fun _ _ _ => 0) ∧
      Game.advantage ((obsResource 1 Unit ObsVal crossSessionLog 2).run obsOneQueryProg).eval
        ((obsResource 1 Unit ObsVal nonFuncLog 2).run obsOneQueryProg).eval = 0 ∧
      Game.advantage ((obsResource 1 Unit ObsVal crossSessionLog 2).run
          (sameSessionLogCheckProg (V := ObsVal) () 0 false)).eval
        ((obsResource 1 Unit ObsVal nonFuncLog 2).run
          (sameSessionLogCheckProg (V := ObsVal) () 0 false)).eval = 1 ∧
      ¬ Game.IndistinguishableWithin
        (fun (D : ℕ → List Bool → ProbOracleComp (Stamped (Position Unit 1) (ObsReply Unit ObsVal))
            Bool) k => ((obsResource 1 Unit ObsVal crossSessionLog k).run (D k [])).eval)
        (fun (D : ℕ → List Bool → ProbOracleComp (Stamped (Position Unit 1) (ObsReply Unit ObsVal))
            Bool) k => ((obsResource 1 Unit ObsVal nonFuncLog k).run (D k [])).eval)
        Game.WithinQueries (fun _ _ => (3 / 4 : ℝ≥0)) ∧
      (∀ (A S : GlobalExecAdversary 1 Bool (Fin 3) Unit Unit Unit Unit
          (Stamped (Position Unit 1) (ObsReply Unit ObsVal))),
        gAdvantage (obsResource 1 Unit ObsVal crossSessionLog)
          (bindTarget (inside Set.univ)
            (obsROCheckObserveProto Bool (Fin 3) () Set.univ trivial
              fun i => Fin.eq_zero i ▸ trivial))
          (bindTarget (inside Set.univ) (obsROUnauthObserveProto Bool (Fin 3) () Set.univ trivial))
          A S ∅
          (bindEnv (Prod.mk .environment) (obsROObserveCheckEnv Bool (Fin 3) false)) 2 [] = 1) ∧
      ¬ AuthEmulatesWithin (obsResource 1 Unit ObsVal crossSessionLog) Position.party
        (obsROCheckObserveProto Bool (Fin 3) () Set.univ trivial fun i => Fin.eq_zero i ▸ trivial)
        (obsROUnauthObserveProto Bool (Fin 3) () Set.univ trivial)
        Polynomial.X (fun _ _ _ => (3 / 4 : ℝ≥0)) ∧
      (∀ C (Z : GlobalEnvironment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)
          (Stamped (Position Unit 1) (ObsReply Unit ObsVal))),
        ProbOracleComp.IsQueryBounded (Z 2 []) 1 →
        gAdvantage (obsResource 1 Unit ObsVal crossSessionLog)
          (bindTarget (inside Set.univ)
            (obsROSelfLogProbeProto Bool (Fin 3) () Set.univ trivial trivial))
          (bindTarget (inside Set.univ) (obsROFalseProto Bool (Fin 3) Set.univ))
          (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _) C Z 2 [] = 0) ∧
      (∀ (A S : GlobalExecAdversary 1 Bool Bool Unit Unit Unit Unit
          (Stamped (Position Unit 1) (ObsReply Unit ObsVal))),
        gAdvantage (obsResource 1 Unit ObsVal crossSessionLog)
          (bindTarget (inside Set.univ)
            (obsROSelfLogProbeProto Bool (Fin 3) () Set.univ trivial trivial))
          (bindTarget (inside Set.univ) (obsROFalseProto Bool (Fin 3) Set.univ))
          A S ∅
          (bindEnv (Prod.mk .environment) (obsROLogProbeEnv Bool (Fin 3) () false)) 2 [] = 1) ∧
      ¬ AuthEmulatesWithin (obsResource 1 Unit ObsVal crossSessionLog) Position.party
        (obsROSelfLogProbeProto Bool (Fin 3) () Set.univ trivial trivial)
        (obsROFalseProto Bool (Fin 3) Set.univ)
        Polynomial.X (fun _ _ _ => (3 / 4 : ℝ≥0)) ∧
      (∀ (A S : GlobalExecAdversary 1 Bool Bool Unit Unit Unit Unit
          (Stamped (Position Unit 1) (ObsReply Unit ObsVal))),
        gAdvantage (obsResource 1 Unit ObsVal nonFuncLog)
          (bindTarget (inside Set.univ)
            (obsROSelfLogProbeProto Bool (Fin 3) () Set.univ trivial trivial))
          (bindTarget (inside Set.univ) (obsROFalseProto Bool (Fin 3) Set.univ))
          A S ∅
          (bindEnv (Prod.mk .environment)
            (obsROSinglePartyProbeEnv Bool (Fin 3) false)) 2 [] = 1) ∧
      ¬ AuthEmulatesWithin (obsResource 1 Unit ObsVal nonFuncLog) Position.party
        (obsROSelfLogProbeProto Bool (Fin 3) () Set.univ trivial trivial)
        (obsROFalseProto Bool (Fin 3) Set.univ)
        Polynomial.X (fun _ _ _ => (3 / 4 : ℝ≥0)) := by
  have hlt : (3 / 4 : ℝ≥0) < 1 := by norm_num
  have h1q : ProbOracleComp.IsQueryBounded obsOneQueryProg 1 :=
    ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).mono (by decide)
  refine ⟨fun A C Z => globalExec_obsROCheckObserve_eq_reader crossSessionLog () Set.univ trivial
      (fun _ => trivial) A C Z 2 [],
    obsROCheckObserve_authEmulatesWithin crossSessionLog () Set.univ trivial (fun _ => trivial),
    obsROCheckObserve_compose crossSessionLog () Set.univ Set.univ trivial (fun _ => trivial)
      obsRelayHybrid,
    obsResource_policy_within_one_eq_zero crossSessionLog nonFuncLog 2 obsOneQueryProg h1q,
    obsResource_crossSession_nonFunc_twoQueries_eq_one (V := ObsVal) () 0 false 2,
    not_indistinguishableWithin_crossSession_nonFunc (V := ObsVal) () 0 false 2 2
      (sameSessionLogCheckProg_isQueryBounded (V := ObsVal) () 0 false) hlt,
    fun A S => gAdvantage_obsROCheckObserve_unauth_eq_one crossSessionLog () false Set.univ
      trivial trivial A S 2 [],
    not_authEmulatesWithin_obsROCheckObserve_unauth crossSessionLog () Set.univ
      trivial trivial 2 hlt,
    fun C Z hZ =>
      obsRO_crossSession_selfLog_within_one_eq_zero () Set.univ trivial trivial C Z 2 [] hZ,
    fun A S => gAdvantage_obsROSelfLog_false_eq_one crossSessionLog () false rfl Set.univ
      trivial trivial A S 2 [],
    not_authEmulatesWithin_obsROSelfLog_false crossSessionLog () rfl Set.univ trivial trivial 2 hlt,
    fun A S =>
      gAdvantage_obsROSelfLog_nonFunc_oneQuery_eq_one () false Set.univ trivial trivial A S 2 [],
    not_authEmulatesWithin_obsROSelfLog_nonFunc_false () Set.univ trivial trivial 2 hlt⟩

private theorem obsRO_plain_uc_separation
    (qA qS : ℕ → ℕ) (A S : ExecAdversary 1 Bool Bool Unit Unit Unit Unit) :
    OracleComp.IsQueryBounded
        (localObsROProbeEnv Bool (AdvQ := Unit) (AdvR := Unit) false 2 []) 1 ∧
      advantage (localObsROLogProto Bool (Fin 3) crossSessionLog)
        (localObsROLogProto Bool (Fin 3) nonFuncLog) A S ∅
        (localObsROProbeEnv Bool false) 2 [] = 1 ∧
      ¬ ConcreteWitness
        (ConcreteProfile.ofCalls qA) (ConcreteProfile.ofCalls qS)
        (localObsROLogProto Bool (Fin 3) crossSessionLog)
        (localObsROLogProto Bool (Fin 3) nonFuncLog) A S
        (fun _ qZ => qZ) (fun _ qZ => if qZ = 1 then (3 / 4 : ℝ≥0) else 1) :=
  ⟨localObsROProbeEnv_isQueryBounded Bool false 2 [],
    localObsROLogProto_advantage_eq_one Bool (Fin 3) false A S 2 [],
    not_concreteWitness_localObsRO_crossSession_nonFunc Bool (Fin 3) false A S 2 1
      ⟨trivial, fun z _ => localObsROProbeEnv_isQueryBounded Bool false 2 z⟩
      (by norm_num)⟩

end ObservableROChecks

end CslibFrontierTests.Crypto.ConcreteUcGlobalRo
