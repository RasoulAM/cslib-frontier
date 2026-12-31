/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSession
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Concrete `Game.IndistinguishableWithin` dynamic multi-session UC composition

Original library infrastructure equipping dynamic first-touch multi-session UC composition
(`UC.composeDyn`) over arbitrary `[DecidableEq SID]`
(`CslibFrontier/Crypto/Protocols/UC/DynamicMultiSession.lean`) with `Game.IndistinguishableWithin`
bounds, reusing `UCTest`, `ucWithinCalls`, `ucGame`, `ucDummyGame`, `ucAbsorbBound`, and
`compSim_indistinguishableWithin_of_dummy` from `CslibFrontier.Crypto.Protocols.UC.ConcreteCalls`.

The router-bounded dummy composition theorem
`indistinguishableWithin_composeDyn_dummy_of_routerBound` is indexed by the exact concrete query
count `b : ℕ` issued by `absorbDynHybrid` to the dynamic session router, yielding error
`((b + 1 : ℕ) : ℝ≥0) * ε κ (dynSessionHopBound b (qπ κ) (qφ κ) (qD κ))` for arbitrary `ℕ → ℕ`
protocol/simulator schedules and error surface `ε : ℕ → ℕ → ℝ≥0` (no `Polynomial` bounds needed).
Both `indistinguishableWithin_composeDyn_dummy` and `indistinguishableWithin_composeDyn` specialize
it under `ucWithinCalls` (`Resource := ℕ`).

## Model and scope

All theorems live in `cslib-frontier`'s statistical, unbounded-local-computation, call-bounded,
static-corruption, fixed-`n`-party, depth-1 dynamic-SID, pull-only UC port model (#6043, #11047).
Both `ucWithinCalls` (`OracleComp.IsQueryBounded`) and `Machine.IsBounded` charge `1` per **external
oracle query and private random sample** on every execution path (unlike
`ProbOracleComp.IsQueryBounded`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.StaticDynRouterWithin`: `Resource := ℕ` predicate bounding total calls
  of `absorbDynHybrid test.corrupted ρ test.env κ test.aux` by `b`.
* `Cslib.Crypto.Protocols.UC.dynSessionHopBound`: explicit concrete single-hop
  distinguisher call-budget formula built from `Cslib.Crypto.Protocols.UC.ucSessionUnitBound`.

## Main results

* `Cslib.Crypto.Protocols.UC.isCostBounded_liftDynParty_const`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_liftDynSubNet`,
  `Cslib.Crypto.Protocols.UC.dynHybridSim_isExtQueryBounded`: constant-cost transport through
  `liftDynParty`, and external-query budgets for `liftDynSubNet` and `dynHybridSim`.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_absorbDynHybrid_concrete`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_dynSessionHopEnv_concrete`: pointwise concrete
  call-budget transfers for `absorbDynHybrid` and `dynSessionHopEnv`.
* `Cslib.Crypto.Protocols.UC.indistinguishableWithin_composeDyn_dummy_of_routerBound`:
  router-bounded `(b + 1) * ε` concrete dynamic multi-session composition indexed by call bound `b`.
* `Cslib.Crypto.Protocols.UC.indistinguishableWithin_composeDyn_dummy`,
  `Cslib.Crypto.Protocols.UC.indistinguishableWithin_composeDyn`: dummy and general-adversary
  concrete dynamic multi-session composition under `ucWithinCalls` for arbitrary `ℕ → ℕ` schedules.
* `Cslib.Crypto.Protocols.UC.eval_exec_composeDyn_eq_of_represent`: exact UC execution equivalence
  when the calling hybrid protocol is replaced along a state representation.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 6.1 (Theorem 22 and
  Corollaries 23–24; ePrint 2000/067 of Feb 11, 2020, pp. 61–62).
* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]: `SSP.parFin`, `SSP.advantage_parFin_le_sum`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR BackQ BackR : Type}
  {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}

/-! ### Program lifts and external-query budget of `dynHybridSim` -/

/-- Lifting a dynamic-SID party program through `liftDynParty` preserves cost budgets charging every
private sample `a` and every subroutine call `c`. -/
theorem isCostBounded_liftDynParty_const {SID α : Type} {a c t : ℕ}
    {program : ProbOracleComp (dynPartySpec SID n SubIn SubOut) α}
    (h : OracleComp.IsCostBounded (Sum.elim (fun _ => a) (fun _ => c)) program t) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => a) (fun _ => c))
      (liftDynParty (NQ := NQ₁) (NR := NR₁) program) t :=
  h.interpret fun
    | .inl _ => OracleComp.IsCostBounded.query _
    | .inr _ => OracleComp.IsCostBounded.query _

/-- Lifting a session program through `liftDynSubNet` preserves its external-only
`ProbOracleComp.IsQueryBounded` query budget with zero overhead. -/
theorem isExtQueryBounded_liftDynSubNet {SID α : Type} (sid : SID)
    {program : ProbOracleComp (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)) α}
    {t : ℕ} (h : ProbOracleComp.IsQueryBounded program t) :
    ProbOracleComp.IsQueryBounded
      (liftDynSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) sid program) t :=
  h.interpret fun
    | .inl _ => OracleComp.IsCostBounded.query _
    | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

/-- Dynamic-SID counterpart of `hybridSim_isExtQueryBounded`: `dynHybridSim S` makes at most
`max tS 1` external queries per activation. Lazily initializing a session draws only private coins,
so it adds no external query. -/
theorem dynHybridSim_isExtQueryBounded {SID : Type} [DecidableEq SID]
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {κ tS : ℕ} {C : Finset (Fin n)} (hS : (S κ C).IsExtQueryBounded tS) :
    (dynHybridSim (SID := SID) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      S κ C).IsExtQueryBounded (max tS 1) := by
  rintro (_ | _ | ⟨sid, q⟩) s
  · exact ((OracleComp.isCostBounded_run_lift_map s).mpr
      (ProbOracleComp.IsQueryBounded.query _)).mono (le_max_right tS 1)
  · exact ((OracleComp.isCostBounded_run_lift_map s).mpr
      (ProbOracleComp.IsQueryBounded.query _)).mono (le_max_right tS 1)
  · have hbody (st : (S κ C).State) := (isExtQueryBounded_liftDynSubNet (In := In) (Out := Out)
      (NetQ := NetQ) (NetR := NetR) sid ((OracleComp.isCostBounded_map_iff
        (fun x => ((Sum.inr (Sum.inr x.1) : RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)),
          Function.update s sid (some x.2))) _ _).mpr (hS q st))).mono (le_max_left tS 1)
    dsimp only [dynHybridSim, dynHybridSimMachine, StateT.run]
    cases s sid with
    | none => exact (ProbOracleComp.IsQueryBounded.sample _).bind_zero_left hbody
    | some _ => exact (OracleComp.IsCostBounded.pure _ 0).bind_zero_left hbody

/-! ### Dynamic-router call predicate and concrete call-budget formulas -/

/-- Dynamic router call predicate: at security parameter `κ`, the absorbed dynamic-SID environment
`absorbDynHybrid test.corrupted ρ test.env κ test.aux` satisfies `OracleComp.IsQueryBounded · b`
(counting both external oracle queries and private random samples). -/
@[expose] def StaticDynRouterWithin {SID : Type}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut) :
    ℕ → ℕ → UCTest n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)) → Prop :=
  fun κ b test => OracleComp.IsQueryBounded (absorbDynHybrid test.corrupted ρ test.env κ test.aux) b

/-- Total-call budget of each single-hop distinguisher `dynSessionHopEnv` when `absorbDynHybrid`
satisfies `OracleComp.IsQueryBounded · b`. -/
@[expose] def dynSessionHopBound (b qπ qφ qD : ℕ) : ℕ :=
  ucAbsorbBound b ((b + 1) * ucSessionUnitBound qπ qφ qD)

/-- Pointwise concrete call-budget transfer for `absorbDynHybrid C ρ Z κ z`. -/
theorem isQueryBounded_absorbDynHybrid_concrete {SID : Type}
    (C : Finset (Fin n))
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))}
    {qρ qZ κ : ℕ} {z : List Bool}
    (hρ : (ρ κ C).IsBounded qρ) (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    OracleComp.IsQueryBounded (absorbDynHybrid C ρ Z κ z) (ucAbsorbBound qZ qρ) :=
  Machine.isQueryBounded_link (isBounded_routeCorrupt C (isBounded_dynHybridWrap hρ)) hZ

/-- Pointwise concrete call-budget transfer for each single-hop distinguisher `dynSessionHopEnv`
under an exact dynamic router call bound `b`. -/
theorem isQueryBounded_dynSessionHopEnv_concrete {SID : Type} [DecidableEq SID]
    (C : Finset (Fin n))
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))}
    {qπ qφ qD κ b : ℕ} {z : List Bool}
    (hπ : (π κ C).IsBounded qπ) (hφ : (φ κ C).IsBounded qφ) (hS : (S κ C).IsBounded qD)
    (hb : OracleComp.IsQueryBounded (absorbDynHybrid C ρ Z κ z) b)
    (j₀ : Fin (b + 1)) :
    ∀ κ' z', OracleComp.IsQueryBounded (dynSessionHopEnv C ρ π φ S Z κ z b j₀ κ' z')
      (dynSessionHopBound b qπ qφ qD) := by
  intro κ' z'
  dsimp only [dynSessionHopEnv]
  by_cases hcond : κ' = κ ∧ z' = z
  · rcases hcond with ⟨rfl, rfl⟩
    simp only [↓reduceIte, and_self]
    have hreal : ∀ _ : Fin (b + 1),
        (corruptRouter C (π κ' C)).IsBounded (ucSessionUnitBound qπ qφ qD) := fun _ =>
      (isBounded_routeCorrupt C hπ).mono (by dsimp [ucSessionUnitBound]; omega)
    have hideal : ∀ _ : Fin (b + 1),
        (execMachine φ S κ' C).IsBounded (ucSessionUnitBound qπ qφ qD) := fun _ =>
      (isBounded_execMachine hφ hS).mono (by
        dsimp [ucSessionUnitBound]
        have h1 : qD ≤ qD * (qφ + 1) := Nat.le_mul_of_pos_right qD (Nat.succ_pos qφ)
        have h2 : qD * max 1 qφ ≤ qD * (qφ + 1) := Nat.mul_le_mul_left qD (by omega)
        rw [Nat.succ_mul]
        omega)
    exact SSP.isQueryBounded_hybridDistinguisher _ _ j₀ hreal hideal
      (SSP.isQueryBounded_link_allocMachine b _ hb)
  · simp only [hcond, ↓reduceIte]
    exact OracleComp.IsCostBounded.pure false _

/-! ### Concrete dynamic multi-session composition via `Game.IndistinguishableWithin` -/

/-- Router-call-bounded concrete dynamic multi-session composition in the statistical, call-bounded
port model (#6043, #11047): for any `[DecidableEq SID]` and single-session `ucWithinCalls` bound
`ε : ℕ → ℕ → ℝ≥0`, `composeDyn ρ π` and `composeDyn ρ φ` (under `dynHybridSim S`) are
indistinguishable within `((b + 1 : ℕ) : ℝ≥0) * ε κ (dynSessionHopBound b (qπ κ) (qφ κ) (qD κ))`
against every `test` whose absorbed environment satisfies `StaticDynRouterWithin ρ κ b`. -/
theorem indistinguishableWithin_composeDyn_dummy_of_routerBound
    {SID : Type} [DecidableEq SID]
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {qπ qφ qD : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hπ : ∀ κ C, (π κ C).IsBounded (qπ κ))
    (hφ : ∀ κ C, (φ κ C).IsBounded (qφ κ))
    (hS : ∀ κ C, (S κ C).IsBounded (qD κ))
    (h : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S) ucWithinCalls ε) :
    Game.IndistinguishableWithin
      (ucDummyGame (composeDyn ρ π))
      (ucGame (composeDyn ρ φ) (dynHybridSim S))
      (StaticDynRouterWithin ρ)
      (fun κ b => ((b + 1 : ℕ) : ℝ≥0) * ε κ (dynSessionHopBound b (qπ κ) (qφ κ) (qD κ))) := by
  intro κ b test hb
  refine (advantage_composeDyn_le_sum ρ π φ S test.corrupted test.env κ test.aux hb).trans ?_
  calc ∑ j : Fin (b + 1),
        advantage π φ (dummyAdversary n _ _) S test.corrupted
          (dynSessionHopEnv test.corrupted ρ π φ S test.env κ test.aux b j) κ test.aux
      ≤ ∑ _j : Fin (b + 1), ε κ (dynSessionHopBound b (qπ κ) (qφ κ) (qD κ)) :=
        Finset.sum_le_sum fun j _ =>
          h κ (dynSessionHopBound b (qπ κ) (qφ κ) (qD κ))
            ⟨test.corrupted, dynSessionHopEnv test.corrupted ρ π φ S test.env κ test.aux b j,
              test.aux⟩
            (isQueryBounded_dynSessionHopEnv_concrete test.corrupted (hπ κ test.corrupted)
              (hφ κ test.corrupted) (hS κ test.corrupted) hb j κ test.aux)
    _ = ((b + 1 : ℕ) : ℝ≥0) * ε κ (dynSessionHopBound b (qπ κ) (qφ κ) (qD κ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Concrete dummy dynamic multi-session composition under `ucWithinCalls` (`Resource := ℕ`) along
arbitrary `ℕ → ℕ` schedules `qρ`, `qπ`, `qφ`, `qD` (no `Polynomial` required). -/
theorem indistinguishableWithin_composeDyn_dummy
    {SID : Type} [DecidableEq SID]
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {qρ qπ qφ qD : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hπ : ∀ κ C, (π κ C).IsBounded (qπ κ))
    (hφ : ∀ κ C, (φ κ C).IsBounded (qφ κ))
    (hS : ∀ κ C, (S κ C).IsBounded (qD κ))
    (h : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S) ucWithinCalls ε) :
    Game.IndistinguishableWithin
      (ucDummyGame (composeDyn ρ π))
      (ucGame (composeDyn ρ φ) (dynHybridSim S))
      ucWithinCalls
      (fun κ qZ => ((ucAbsorbBound qZ (qρ κ) + 1 : ℕ) : ℝ≥0) *
        ε κ (dynSessionHopBound (ucAbsorbBound qZ (qρ κ)) (qπ κ) (qφ κ) (qD κ))) :=
  fun κ qZ test hZ =>
    indistinguishableWithin_composeDyn_dummy_of_routerBound hπ hφ hS h κ (ucAbsorbBound qZ (qρ κ))
      test (isQueryBounded_absorbDynHybrid_concrete test.corrupted (hρ κ test.corrupted) hZ)

/-- Concrete general-adversary dynamic multi-session composition under `ucWithinCalls`
(`Resource := ℕ`) along arbitrary `ℕ → ℕ` schedules `qρ`, `qπ`, `qφ`, `qD`, `qA` (no `Polynomial`
required). -/
theorem indistinguishableWithin_composeDyn
    {SID : Type} [DecidableEq SID]
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (A : ExecAdversary n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)) (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR)
    {qρ qπ qφ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hπ : ∀ κ C, (π κ C).IsBounded (qπ κ))
    (hφ : ∀ κ C, (φ κ C).IsBounded (qφ κ))
    (hS : ∀ κ C, (S κ C).IsBounded (qD κ))
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    (h : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S) ucWithinCalls ε) :
    Game.IndistinguishableWithin
      (ucGame (composeDyn ρ π) A)
      (ucGame (composeDyn ρ φ) (compSim (dynHybridSim S) A))
      ucWithinCalls
      (fun κ qZ =>
        let b := ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ)
        ((b + 1 : ℕ) : ℝ≥0) * ε κ (dynSessionHopBound b (qπ κ) (qφ κ) (qD κ))) :=
  compSim_indistinguishableWithin_of_dummy
    (indistinguishableWithin_composeDyn_dummy hρ hπ hφ hS h) A hA

/-! ### Exact state-representation transfer for dynamic-SID hybrid protocols -/

section Represent

variable {SID NQ NR : Type}

private theorem dynHybridWrap_handle_map
    (M₁ M₂ : Machine (dynPartySpec SID n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (rep : M₁.State → M₂.State)
    (hstep : ∀ q s, Prod.map _root_.id rep <$> (M₁.handle q).run s = (M₂.handle q).run (rep s))
    (q : (Fin n × In) ⊕ DynNetQ SID NetQ NQ) (s : M₁.State) :
    ((dynHybridWrap (NQ := NQ) (NR := NR) M₂).handle q).run (rep s) =
      Prod.map _root_.id rep <$> ((dynHybridWrap (NQ := NQ) (NR := NR) M₁).handle q).run s := by
  rcases q with p | oq | ⟨sid, sq⟩
  · exact (congrArg liftDynParty (hstep (.inl p) s).symm).trans (OracleComp.interpret_map _ _ _)
  · refine Eq.trans (congrArg liftDynParty ?_) (OracleComp.interpret_map _ _ _)
    rw [StateT.run_map, StateT.run_map, ← hstep (.inr oq) s, Functor.map_map]
    exact LawfulFunctor.comp_map
      (fun p : NetR × M₁.State => ((Sum.inl p.1 : NetR ⊕ NR), p.2)) (Prod.map _root_.id rep)
      ((M₁.handle (.inr oq)).run s)
  · change (StateT.lift _).run _ = _ <$> (StateT.lift _).run _
    simp only [StateT.run_lift]
    rfl

/-- Exact UC execution equivalence for dynamic-SID composition when the calling hybrid protocol
`ρ₁` is replaced by `ρ₂` along a state representation `rep`: if `rep` carries the initial
distribution of `ρ₁` to that of `ρ₂` and commutes with every activation as a program, then
`composeDyn ρ₁ σ` and `composeDyn ρ₂ σ` have equal output distributions over any subroutine `σ`. -/
theorem eval_exec_composeDyn_eq_of_represent [DecidableEq SID]
    (ρ₁ ρ₂ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR)
    (A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (rep : (ρ₁ κ C).State → (ρ₂ κ C).State)
    (hinit : (ρ₁ κ C).init.eval.map rep = (ρ₂ κ C).init.eval)
    (hstep : ∀ q s, Prod.map _root_.id rep <$> ((ρ₁ κ C).handle q).run s =
      ((ρ₂ κ C).handle q).run (rep s)) :
    (exec (composeDyn ρ₁ σ) A C Z κ z).eval = (exec (composeDyn ρ₂ σ) A C Z κ z).eval := by
  refine eval_exec_eq_of_protocol_represent (composeDyn ρ₁ σ) (composeDyn ρ₂ σ) A C Z κ z
    (Prod.map rep _root_.id) ?_ fun q s => ?_
  · simp only [composeDyn, Machine.comp, dynHybridWrap, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map, ← hinit, PMF.bind_map]
    rfl
  · rcases s with ⟨sA, sP⟩
    let R := dynSessionRouter (SID := SID) C (σ κ C)
    have h₁ := Machine.closeEval_comp_handle (dynHybridWrap (ρ₁ κ C)) R q sA sP
    have h₂ := Machine.closeEval_comp_handle (dynHybridWrap (ρ₂ κ C)) R q (rep sA) sP
    have hrun := (congrArg (fun p => Machine.closeEval (R.runFrom p sP))
      (dynHybridWrap_handle_map (ρ₁ κ C) (ρ₂ κ C) rep hstep q sA)).trans
        ((congrArg Machine.closeEval (Machine.runFrom_map R _ _ sP)).trans
          (Machine.closeEval_map _ _))
    refine (congrArg (PMF.map _) h₁).trans ((PMF.map_comp _ _ _).trans ?_)
    refine Eq.trans ?_ ((congrArg (PMF.map _) hrun).symm.trans h₂.symm)
    refine Eq.trans ?_ (PMF.map_comp _ _ _).symm
    exact congrArg (PMF.map · _) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)

end Represent

end Cslib.Crypto.Protocols.UC

end
