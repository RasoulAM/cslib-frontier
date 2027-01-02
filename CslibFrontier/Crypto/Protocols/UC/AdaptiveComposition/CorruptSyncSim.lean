/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition.Internal
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.SuppCases

/-!
# Exact adaptive composition for simulators that skip repeated `.corrupt` queries

`eval_adaptiveExec_compose_sim_of_corruptSync` gives an exact regrouping of `adaptiveHybridSim`, but
assumes `AdaptiveAdversary.CorruptSync` for the subroutine simulator from *every* pair of simulator
and router states. A simulator that answers a repeated `.corrupt i` from its own state without
querying its network port satisfies this only on reachable states. This module covers such
simulators in this library's snapshot adaptive UC model (library infrastructure toward #8377, no
cited result).

## Main definitions

* `Cslib.Crypto.Protocols.UC.AdaptiveAdversary.withCorruptSync`: the simulator `S` followed by one
  extra `.corrupt i` query at the end of each `.corrupt i` activation.

## Main results

* `Cslib.Crypto.Protocols.UC.adaptiveExecMachine_adaptiveHybridSim_withCorruptSync`: the extra
  query never changes the composed execution machine.
* `Cslib.Crypto.Protocols.UC.AdaptiveAdversary.corruptSync_withCorruptSync`: with the extra query,
  `AdaptiveAdversary.CorruptSync` holds if `S` corrupts only the party it is asked to corrupt.
* `Cslib.Crypto.Protocols.UC.eval_adaptiveExec_withCorruptSync`: the extra query does not change
  the standalone execution under an invariant between simulator states and corruption sets.
* `Cslib.Crypto.Protocols.UC.eval_adaptiveExec_compose_sim_of_invariant`: exact regrouping for `S`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Machine (closeEval closeEval_bind mem_support_closeEval_runFrom_invariant)
open AdaptiveCompositionInternal

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ : Type}
  {NQ₁ NR₁ View₁ NQ₂ NR₂ View₂ α β : Type}

/-- Library construction (no cited definition): the simulator that behaves as `S` and re-issues
`.corrupt i` to its own network port at the end of every `.corrupt i` activation, discarding the
reply. -/
@[expose] def AdaptiveAdversary.withCorruptSync
    (S : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)) :
    AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁) where
  initial := S.initial
  machine κ :=
    { State := (S.machine κ).State
      init := (S.machine κ).init
      handle q := fun s => do
        let x ← ((S.machine κ).handle q).run s
        match q with
        | .corrupt i =>
          let _ ← ProbOracleComp.query (.corrupt i)
          pure x
        | _ => pure x }

variable {S : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
    (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)}

/-- Two consecutive `.corrupt i` queries act as one. -/
private theorem adaptiveRouter_corrupt_corrupt (P : AdaptiveProtocol n In Out NetQ NetR View₁)
    (κ : ℕ) (C : Finset (Fin n)) (i : Fin n) (rs : AdaptiveRouterState (P.machine κ).State View₁ n)
    (k : _ → ProbOracleComp OracleSpec.empty β) :
    ((((adaptiveRouter .adaptive P κ C).handle (.inr (.corrupt i))).run rs) >>= fun y =>
      (((adaptiveRouter .adaptive P κ C).handle (.inr (.corrupt i))).run y.2) >>= k) =
    (((adaptiveRouter .adaptive P κ C).handle (.inr (.corrupt i))).run rs) >>= k := by
  by_cases hi : i ∈ rs.corrupted <;> simp [adaptiveRouter, StateT.run, hi]

/-- Under `adaptiveHybridSim .adaptive`, which itself queries `.corrupt i` right after the
subroutine simulator's `.corrupt i` activation, `S.withCorruptSync` and `S` give equal execution
machines. -/
theorem adaptiveExecMachine_adaptiveHybridSim_withCorruptSync (C₀ : ℕ → Finset (Fin n))
    (P : AdaptiveProtocol n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₂)
      (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)) (κ : ℕ) :
    adaptiveExecMachine .adaptive P (adaptiveHybridSim .adaptive C₀ S.withCorruptSync) κ =
      adaptiveExecMachine .adaptive P (adaptiveHybridSim .adaptive C₀ S) κ := by
  refine congrArg (Machine.mk _ _) (funext fun q => funext fun ⟨⟨sS, C⟩, rs⟩ => ?_)
  rcases q with q | (⟨i, x⟩ | i | (q | q))
  · rfl
  · rfl
  · refine congrArg (_ <$> ·) ?_
    dsimp only [liftAdaptiveAdversary, Machine.liftRight, adaptiveHybridSim,
      adaptiveHybridSimMachine, AdaptiveAdversary.withCorruptSync, StateT.run]
    uc_norm [liftSimSubNet_bind, liftSimSubNet_query_corrupt, Finset.mem_insert_self,
      liftSimSubNet_pure, ite_true]
    refine bind_congr fun x => ?_
    exact adaptiveRouter_corrupt_corrupt P κ (C₀ κ) i x.2 _
  · rfl
  · refine congrArg (_ <$> ·) ?_
    cases q <;>
    · dsimp only [liftAdaptiveAdversary, Machine.liftRight, adaptiveHybridSim, routedToAdaptiveNetQ,
        adaptiveHybridSimMachine, AdaptiveAdversary.withCorruptSync, StateT.run]
      rw [bind_pure]

/-- Split a run of a lifted sequential network program at its first component. -/
theorem mem_support_runFrom_liftAdaptiveNet_bind {In₁ Out₁ NQ NR V : Type}
    {M : Machine OracleSpec.empty (adaptiveProtocolSpec n In₁ Out₁ NQ NR V)}
    {p : ProbOracleComp (netSpec (AdaptiveNetQ n In₁ NQ) (AdaptiveNetR Out₁ NR V)) α}
    {f : α → ProbOracleComp (netSpec (AdaptiveNetQ n In₁ NQ) (AdaptiveNetR Out₁ NR V)) β}
    {s : M.State} {x : β × M.State}
    (hx : x ∈ (closeEval (M.runFrom (liftAdaptiveNet (p >>= f)) s)).support) :
    ∃ y ∈ (closeEval (M.runFrom (liftAdaptiveNet p) s)).support,
      x ∈ (closeEval (M.runFrom (liftAdaptiveNet (f y.1)) y.2)).support := by
  unfold liftAdaptiveNet at hx
  supp_cases hx [Machine.liftRightProgram_bind, Machine.runFrom_bind, closeEval_bind]
    with ⟨y, hy, h⟩
  exact ⟨y, hy, h⟩

/-- A result of running a lifted network program against any machine is a possible result of the
program itself. -/
theorem fst_mem_support_of_runFrom_liftAdaptiveNet {In₁ Out₁ NQ NR V : Type}
    (M : Machine OracleSpec.empty (adaptiveProtocolSpec n In₁ Out₁ NQ NR V))
    (prog : ProbOracleComp (netSpec (AdaptiveNetQ n In₁ NQ) (AdaptiveNetR Out₁ NR V)) α)
    (s : M.State) {x : α × M.State}
    (hx : x ∈ (closeEval (M.runFrom (liftAdaptiveNet prog) s)).support) :
    x.1 ∈ OracleComp.support prog := by
  induction prog using OracleComp.induction generalizing s with
  | pure a =>
    change x ∈ (closeEval (pure (a, s))).support at hx
    supp_cases hx [Machine.closeEval_pure]
    exact Set.mem_singleton_self _
  | query_bind q k ih =>
    obtain ⟨⟨r, s₁⟩, -, h⟩ := mem_support_runFrom_liftAdaptiveNet_bind hx
    exact OracleComp.mem_supportWith_bind_iff.mpr ⟨r, by simp, ih r s₁ h⟩

/-- A lifted network program that corrupts only parties in `D` grows the router's corruption set by
at most `D`. -/
theorem corrupted_of_runFrom_liftAdaptiveNet {In₁ Out₁ NQ NR V : Type}
    (P : AdaptiveProtocol n In₁ Out₁ NQ NR V) (κ : ℕ) (C : Finset (Fin n))
    (D : Finset (Fin n))
    (prog : ProbOracleComp (netSpec (AdaptiveNetQ n In₁ NQ) (AdaptiveNetR Out₁ NR V)) α)
    (hprog : ProbOracleComp.QueriesSatisfy (fun q => ∀ i, q = .corrupt i → i ∈ D) prog)
    (rs : AdaptiveRouterState (P.machine κ).State V n)
    {x : α × AdaptiveRouterState (P.machine κ).State V n}
    (hx : x ∈ (closeEval ((adaptiveRouter .adaptive P κ C).runFrom
      (liftAdaptiveNet prog) rs)).support) :
    rs.corrupted ⊆ x.2.corrupted ∧ x.2.corrupted ⊆ D ∪ rs.corrupted := by
  have hinv : ProbOracleComp.QueriesSatisfy (fun q => ∀ i, q = .inr (.corrupt i) → i ∈ D)
      (liftAdaptiveNet (n := n) (In := In₁) (Out := Out₁) prog) := by
    rw [liftAdaptiveNet, Machine.liftRightProgram_eq_simulate]
    exact ProbOracleComp.QueriesSatisfy.simulate hprog fun q hq =>
      .query fun i hi => hq i (Sum.inr.inj hi)
  refine mem_support_closeEval_runFrom_invariant (adaptiveRouter .adaptive P κ C) _
    (fun r₁ r₂ => r₁.corrupted ⊆ r₂.corrupted ∧ r₂.corrupted ⊆ D ∪ r₁.corrupted)
    (fun _ => ⟨subset_rfl, Finset.subset_union_right⟩)
    (fun h₁ h₂ => ⟨h₁.1.trans h₂.1, h₂.2.trans (by grind)⟩) _ hinv rs hx fun q r y hq hy => ?_
  rw [corrupted_of_mem_support_adaptiveRouter_handle _ P κ C q r hy]
  rcases q with q | (_ | i | _)
  · grind
  · grind
  · grind [hq i rfl]
  · grind

/-- `S.withCorruptSync` satisfies `CorruptSync` whenever `S` queries `.corrupt i` only while
answering `.corrupt i`. -/
theorem AdaptiveAdversary.corruptSync_withCorruptSync
    (φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂)
    (hS : ∀ κ q s, ProbOracleComp.QueriesSatisfy
      (fun q' => ∀ i, q' = .corrupt i → q = .corrupt i) (((S.machine κ).handle q).run s)) :
    S.withCorruptSync.CorruptSync .adaptive S.initial φ := by
  refine ⟨rfl, fun κ q s rs _ x hx => ?_⟩
  obtain ⟨y, hy, hx⟩ := mem_support_runFrom_liftAdaptiveNet_bind hx
  have key {D : Finset (Fin n)} (hD : ∀ i, q = .corrupt i → i ∈ D) :=
    corrupted_of_runFrom_liftAdaptiveNet φ κ _ D _
      ((hS κ q s).mono fun q' h i hi => hD i (h i hi)) rs hy
  cases q with
  | corrupt i =>
    obtain ⟨r, hr, hx⟩ := mem_support_runFrom_liftAdaptiveNet_bind hx
    have hr := corrupted_of_mem_support_adaptiveRouter_handle .adaptive φ κ _
      (.inr (.corrupt i)) _ hr
    obtain rfl := Machine.mem_support_closeEval_pure.mp hx
    grind [key (D := {i}) (by simp)]
  | _ =>
    obtain rfl := Machine.mem_support_closeEval_pure.mp hx
    grind [key (D := ∅) (by simp)]

/-- `S.withCorruptSync` and `S` induce the same output distribution against `φ` when a relation `J`
between simulator states and corruption sets holds initially, is preserved by every activation, and
every `.corrupt i` activation from a related state leaves `i` corrupted. -/
theorem eval_adaptiveExec_withCorruptSync (φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂)
    (κ : ℕ) (J : (S.machine κ).State → Finset (Fin n) → Prop) (z : List Bool)
    (hinit : ∀ s ∈ (S.machine κ).init.eval.support, J s (S.initial κ))
    (hstep : ∀ q s rs, J s rs.corrupted →
      ∀ r s' rs', ((r, s'), rs') ∈ (closeEval ((adaptiveRouter .adaptive φ κ (S.initial κ)).runFrom
        (liftAdaptiveNet (((S.machine κ).handle q).run s)) rs)).support →
        J s' rs'.corrupted ∧ ∀ i, q = .corrupt i → i ∈ rs'.corrupted)
    (Z : AdaptiveEnvironment n SubIn SubOut (AdaptiveNetQ n SubIn NQ₁)
      (AdaptiveNetR SubOut NR₁ View₁)) :
    (adaptiveExec .adaptive φ S.withCorruptSync Z κ z).eval =
      (adaptiveExec .adaptive φ S Z κ z).eval := by
  let M₁ := adaptiveExecMachine .adaptive φ S.withCorruptSync κ
  let M₂ := adaptiveExecMachine .adaptive φ S κ
  refine PMF.ext fun b => ?_
  change closeEval (M₁.link (Z κ z)) b = closeEval (M₂.link (Z κ z)) b
  simp only [Machine.link, ← bind_pure_comp]
  refine closeEval_bind_congr_of_mem_support _ _ _ b fun s₀ hs₀ => ?_
  have hJ₀ : J s₀.1 s₀.2.corrupted := by
    uc_norm [M₁, adaptiveExecMachine, Machine.comp, adaptiveRouter] at hs₀
    supp_cases hs₀ with ⟨_, -, s, hs, rfl⟩
    exact hinit s hs
  refine closeEval_runFrom_eq_intertwine M₁ M₂ (fun s₁ s₂ => s₁ = s₂ ∧ J s₁.1 s₁.2.corrupted)
    (Z κ z) s₀ s₀ ⟨rfl, hJ₀⟩ (fun x => pure x.1) (fun x => pure x.1) b (fun _ _ _ _ => rfl) ?_
  rintro q ⟨s, rs⟩ _ k₁ k₂ ⟨rfl, hJ⟩ hcont
  rcases q with q | q
  · refine closeEval_bind_congr_of_mem_support _ _ _ b fun y hy => hcont _ _ _ ⟨rfl, ?_⟩
    uc_norm [M₁, adaptiveExecMachine, Machine.comp, liftAdaptiveAdversary, Machine.liftRight] at hy
    supp_cases hy [StateT.run, closeEval_bind, Machine.closeEval_pure] with ⟨r, hr, rfl⟩
    exact (corrupted_of_mem_support_adaptiveRouter_handle _ φ κ _ _ _ hr).symm ▸ hJ
  · dsimp only [M₁, M₂, adaptiveExecMachine, Machine.comp, StateT.run, liftAdaptiveAdversary,
      Machine.liftRight, AdaptiveAdversary.withCorruptSync]
    cases q <;> uc_norm <;> rw [PMF.bind_apply, PMF.bind_apply] <;>
      refine Probability.PMF.tsum_mul_congr_support _ fun ⟨⟨r, s'⟩, rs'⟩ hx => ?_ <;>
      obtain ⟨hJ', hi⟩ := hstep _ s rs hJ r s' rs' hx
    · exact hcont _ _ _ ⟨rfl, hJ'⟩
    · uc_norm [adaptiveRouter, StateT.run, hi _ rfl, ite_true]
      exact hcont _ _ _ ⟨rfl, hJ'⟩
    · exact hcont _ _ _ ⟨rfl, hJ'⟩

/-- Exact regrouping of `adaptiveHybridSim .adaptive S.initial S` for a simulator `S` that queries
`.corrupt i` only while answering `.corrupt i` and maintains the invariant `J` of
`eval_adaptiveExec_withCorruptSync`, without assuming `S.CorruptSync`. -/
theorem eval_adaptiveExec_compose_sim_of_invariant
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂)
    (hρ : ρ.ViewStableOnCorrupt) (hφ : φ.ViewStableOnCorrupt) (κ : ℕ)
    (hS : ∀ q s, ProbOracleComp.QueriesSatisfy
      (fun q' => ∀ i, q' = .corrupt i → q = .corrupt i) (((S.machine κ).handle q).run s))
    (J : (S.machine κ).State → Finset (Fin n) → Prop) (z : List Bool)
    (hinit : ∀ s ∈ (S.machine κ).init.eval.support, J s (S.initial κ))
    (hstep : ∀ q s rs, J s rs.corrupted →
      ∀ r s' rs', ((r, s'), rs') ∈ (closeEval ((adaptiveRouter .adaptive φ κ (S.initial κ)).runFrom
        (liftAdaptiveNet (((S.machine κ).handle q).run s)) rs)).support →
        J s' rs'.corrupted ∧ ∀ i, q = .corrupt i → i ∈ rs'.corrupted)
    (Z : AdaptiveEnvironment n In Out (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁))) :
    (adaptiveExec .adaptive (composeAdaptive ρ φ) (adaptiveHybridSim .adaptive S.initial S)
        Z κ z).eval =
      (adaptiveExec .adaptive φ S (absorbAdaptiveHybrid .adaptive S.initial ρ Z) κ z).eval := by
  let φκ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂ :=
    { machine := fun _ => φ.machine κ
      view := fun _ => φ.view κ
      onCorrupt := fun _ => φ.onCorrupt κ
      memory := φ.memory }
  let Sκ : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁) :=
    { initial := S.initial
      machine := fun _ => S.machine κ }
  have hφκ : φκ.ViewStableOnCorrupt := fun hne _ i j s => hφ hne κ i j s
  have hSync : Sκ.withCorruptSync.CorruptSync .adaptive Sκ.initial φκ :=
    AdaptiveAdversary.corruptSync_withCorruptSync φκ (fun _ q s => hS q s)
  rw [← eval_adaptiveExec_withCorruptSync φ κ J z hinit hstep]
  refine Eq.trans ?_ (eval_adaptiveExec_compose_sim_of_corruptSync .adaptive Sκ.initial ρ φκ hρ hφκ
    Sκ.withCorruptSync hSync Z κ z)
  rw [adaptiveExec, adaptiveExec, adaptiveExecMachine_adaptiveHybridSim_withCorruptSync]
  have hrouter : adaptiveRouter .adaptive (composeAdaptive ρ φ) κ (S.initial κ) =
      adaptiveRouter .adaptive (composeAdaptive ρ φκ) κ (S.initial κ) := by
    simp only [adaptiveRouter, AdaptiveProtocol.applyInitialCorruptions, composeAdaptive,
      subPartyMachine, AdaptiveProtocol.recordSnapshot, AdaptiveProtocol.corruptionReport, φκ]
    rfl
  exact congrArg (fun M => ((liftAdaptiveAdversary (adaptiveHybridSimMachine .adaptive
    (S.initial κ) (S.machine κ))).comp M |>.run (Z κ z)).eval) hrouter

end Cslib.Crypto.Protocols.UC
