/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordConcrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordExecCut
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Machine.Potential
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# `UC.TypedPush` Pull-Bridge Lift for Multi-Word Synchronous Signatures

Original library formulation (no cited theorem claimed) lifting `MultiWordConcrete` and
`MultiWordExecCut` for `multiSyncSigProtocol` (over `fMultiSyncNet`, targeting
`DolevStrong.fMultiSyncSigWord`) into the statically typed three-role pull-to-push bridge
`UC.TypedPush` (`ucTypedPushSystem`, `ucTypedPushGame`, `ucPullBridgeFuel`).

## Model and scope

* **Wrapper-only static-corruption embedding (not ITM UC):** all theorems quantify over embedded
  pull-model wrappers (`ucEnvComp`, `ucAdvComp`, `ucProtoComp`) inside `ucTypedPushSystem`,
  inheriting the fixed-`(n, rounds)`, opaque-`fMultiSyncNet`, exponential-in-`(n * rounds)`
  padding, static-corruption word-port model of `MultiWordConcrete` and `MultiWordExecCut`. No
  equivalence with [Canetti2020] interactive Turing machines or standalone `UC.TypedPush`
  computational realization (`#5285`) is claimed.
* **Amortized linear simulator fuel:** because `not_isExtQueryBounded_multiSyncSigSim` rules out
  any uniform per-activation external-query bound on `multiSyncSigSim` in the active regime, the
  standard `PullBridge` lift does not apply directly. Tracking buffered adversary-injected packets
  (`MultiSyncSigSimState.bufferedCount`) as a potential via
  `OracleComp.IsCostBoundedWithPotential` and `Machine.isCostBoundedWithPotential_runFrom` yields
  linear amortized simulator fuel
  `ucPullBridgeFuel bZ (multiSyncSigSimQueryFactor n (cap κ) rounds C)` (`n + 1` active,
  `multiSyncSigSimZeroBound n (cap κ) C` inactive), while real-side `IsPPT` needs only tight
  real-only fuel `ucPullBridgeFuel (bZ κ z) (tA κ)`.
* **Security hypotheses and open boundaries:** `execCut` closeness results assume
  `WordSignatureScheme.EUFCMA` and inherit `SteadyAdversaryAdmissible` (`#5293`),
  `HasPolyRequestCost`, and direct per-run environment query bounds
  `hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)`.
  `multiSyncSig_typedPush_indistinguishableWithin_of_eufCma_reduction` is a conditional
  algebraic transfer step taking caller-supplied reduction membership `hMap` outside
  `IsExactMultiSyncSigRegime` (not a standalone computational theorem; `#5285`, `#5293`, `#1212`).
  The bridge equations, zero-timeout completion, inactive sampling budget, exact-regime
  indistinguishability, closed `IsPPT` output laws, and fuel-sharpness theorems are unconditional.

## Main definitions

* `Cslib.Crypto.Protocols.UC.multiSyncSigSimQueryFactor`: amortized per-activation ideal-query
  factor of `multiSyncSigSim` (`multiSyncSigSimZeroBound n c C` inactive, `n + 1` active).
* `Cslib.Crypto.Protocols.UC.multiSyncSigFuelEnv`: universal zero-coin `bZ`-query witness
  environment attaining advantage `1` at both real (`4 * bZ + 1`) and simulator
  (`2 * bZ * (n + 2) + 1`) fuel thresholds.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_multiSyncSigSim`,
  `Cslib.Crypto.Protocols.UC.eval_exec_ucTypedPushSystem_multiSyncSigSim`,
  `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_multiSyncSigSim_none_eq_zero`,
  `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_compSim_multiSyncSigSim`,
  `Cslib.Crypto.Protocols.UC.eval_exec_ucTypedPushSystem_compSim_multiSyncSigSim`: amortized
  pull-to-push distribution equivalences and zero-timeout completion for `multiSyncSigSim` and
  `compSim (multiSyncSigSim ...) A`.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_run_ucTypedPushSystem_multiSyncSigSim_of_inactive`:
  concrete reachable-run sampling-call budget in the inactive regime.
* `Cslib.Crypto.Protocols.UC.multiSyncSig_exact_dummy_typedPush_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.multiSyncSig_typedPush_indistinguishableWithin_of_eufCma_reduction`:
  exact zero-error `Game.IndistinguishableWithin` and conditional EUF-CMA algebraic transfer.
* `Cslib.Crypto.Protocols.UC.multiSyncSig_execCut_dummy_typedPush_close`,
  `Cslib.Crypto.Protocols.UC.multiSyncSig_execCut_admissible_typedPush_close`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_multiSyncSig_execCut_typedPush`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_multiSyncSig_execCut_typedPush`: `Profile.execCut`
  EUF-CMA `Computational.Close` and unconditional real/ideal strict-PPT output laws.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_multiSyncSigFuelEnv`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigFuelEnv_real_typedPush_fuel_sharp`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigFuelEnv_sim_typedPush_fuel_sharp`,
  `Cslib.Crypto.Protocols.UC.advantage_multiSyncSigFuelEnv_real_vs_sim_eq_one`: exact real and
  ideal-simulator fuel sharpness and advantage-`1` real-vs-simulator fuel-gap separation.

## References

* [D. Boneh, V. Shoup][BonehShoup2023], Section 13.1: concrete EUF-CMA game context.
* [R. Canetti][Canetti2004], Sections 2.2-2.3: UC signature realization context.
* [R. Canetti][Canetti2020], Sections 3.1.2 and 4: single-token activation and static corruption.
* [D. Dolev, H. R. Strong][DolevStrong1983], Section 4 (pp. 661-663): synchronous signature chains.
* [S. Goldwasser, S. Micali, R. L. Rivest][GoldwasserMicaliRivest1988]: EUF-CMA security context.
-/

public section
namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC.TypedPush
open Cslib.ForMathlib.List (upsertAssoc assocWeightSum assocWeightSum_upsertAssoc_of_none
  assocWeightSum_upsertAssoc_of_some assocWeightSum_getD_le mem_upsertAssoc_cases)
open Turing.MultiTapeTM (ComputableInPolyTime encBool encNat encUnary)
open DolevStrong (MultiSyncSigIn fMultiSyncSigWord multiSyncSigPartyPort)
open scoped NNReal

/-! ### 1. Amortized potential-bounded pull-to-push bridge -/

/-- Amortized per-activation ideal-query factor of `multiSyncSigSim S n rounds cap κ C`:
`multiSyncSigSimZeroBound n c C` when inactive (`n = 0 ∨ c = 0 ∨ rounds = 0`), else `n + 1`. -/
@[expose] def multiSyncSigSimQueryFactor (n c rounds : ℕ) (C : Finset (Fin n)) : ℕ :=
  if n = 0 ∨ c = 0 ∨ rounds = 0 then multiSyncSigSimZeroBound n c C else n + 1

private abbrev ExtPotBound {ι : Type} {I : ι → Type} {S α : Type} (pot : S → ℕ)
    (p : ProbOracleComp I (α × S)) (b : ℕ) : Prop :=
  OracleComp.IsCostBoundedWithPotential (Sum.elim (fun _ => 0) fun _ => 1) (fun y => pot y.2) p b
private theorem extPotBound_bind_const {ι S α β : Type} {I : ι → Type} (pot : S → ℕ)
    {p : ProbOracleComp I α} {k : α → ProbOracleComp I (β × S)} {b c : ℕ}
    (hp : ProbOracleComp.IsQueryBounded p b) (hk : ∀ a, ExtPotBound pot (k a) c) :
    ExtPotBound pot (p >>= k) (b + c) :=
  (OracleComp.IsCostBoundedWithPotential.zero_iff.mpr hp).bind
    fun a => by simpa only [Nat.add_zero] using hk a
private theorem extPotBound_simulate {ι₁ ι₂ S α : Type} {I₂ : ι₂ → Type} {g : ι₁ → ι₂}
    {pot : S → ℕ} {p : ProbOracleComp (fun q => I₂ (g q)) (α × S)} {b : ℕ}
    (hp : ExtPotBound pot p b) :
    ExtPotBound pot
      (ProbOracleComp.simulate (fun q => ProbOracleComp.query (spec := I₂) (g q)) p) b := by
  induction hp with
  | pure y n h => exact .pure y n h
  | liftBind u cont n _ ih =>
    rcases u with k | q
    · rw [show OracleComp.query (Sum.inl k) = ProbOracleComp.sample (ProbComp.unifFin k) from rfl,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      exact .liftBind (Sum.inl k) _ n ih
    · rw [show OracleComp.query (Sum.inr q) = ProbOracleComp.query q from rfl,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
      exact .liftBind (Sum.inr (g q)) _ n ih
private theorem extPotBound_comp {ι₁ ι₂ α S₂ : Type} {I₁ : ι₁ → Type} {I₂ : ι₂ → Type}
    (M : Machine I₁ I₂) {pot : M.State → ℕ} {c : ℕ}
    (hM : ∀ q s, ExtPotBound pot ((M.handle q).run s) (c + pot s))
    {p : ProbOracleComp I₂ (α × S₂)} {b : ℕ} (hp : ProbOracleComp.IsQueryBounded p b)
    (s₁ : M.State) :
    ExtPotBound (fun s : S₂ × M.State => pot s.2)
      (Equiv.prodAssoc α S₂ M.State <$> M.runFrom p s₁) (b * c + pot s₁) :=
  (Machine.isCostBoundedWithPotential_runFrom M (c := Sum.elim (fun _ => 0) fun _ => c)
    (fun _ => le_rfl) pot hM (hp.mul_of_le fun q => by cases q <;> simp) s₁).map
    (Equiv.prodAssoc α S₂ M.State)

private abbrev netBufWeight {n : ℕ} (net : SyncNetState n (SyncSignedChain n)) : ℕ :=
  Finset.univ.sum fun j => (net.injected j).card
private def simPot {S : WordSignatureScheme} {n κ : ℕ} (c rounds : ℕ)
    (st : MultiSyncSigSimState S n κ) : ℕ :=
  if n = 0 ∨ c = 0 ∨ rounds = 0 then 0 else st.bufferedCount
private theorem length_syncSigVerifiedInjections_le {n : ℕ} (S : WordSignatureScheme)
    (sender : Fin n) (pks : Fin n → Option (List Bool)) (r : ℕ)
    (inj : Fin n → Finset (SyncSignedChain n)) :
    (syncSigVerifiedInjections S sender pks r inj).length ≤ ∑ j : Fin n, (inj j).card := by
  rw [syncSigVerifiedInjections, List.length_flatMap]
  refine (List.sum_le_sum (g := fun j => (inj j).card) fun j _ =>
    (List.length_map ..).trans_le ((Turing.MultiTapeTM.length_sortedFinsetList ..).trans_le
      (Finset.card_filter_le _ _))).trans ?_
  rw [← List.sum_toFinset _ (List.nodup_finRange n),
    show (List.finRange n).toFinset = Finset.univ from Finset.ext fun _ => by simp]
private theorem sum_update_insert_le {n : ℕ} (inj : Fin n → Finset (SyncSignedChain n)) (j : Fin n)
    (pkt : SyncSignedChain n) :
    Finset.univ.sum (fun j' => (Function.update inj j (insert pkt (inj j)) j').card) ≤
      Finset.univ.sum (fun j' => (inj j').card) + 1 := by
  have hcard := Finset.card_insert_le pkt (inj j)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase (f := fun j' => (inj j').card) _ (Finset.mem_univ j),
    Function.update_self, Finset.sum_congr rfl fun j' hj' => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj')]]
  omega
private theorem extPotBound_syncSigSim_active {S : WordSignatureScheme} {n rounds κ : ℕ}
    (C : Finset (Fin n)) (k : MultiBCSid n) (q : SyncSigFullNetQ n) (sst : SyncSigSimState n) :
    ExtPotBound (fun s : SyncSigSimState n => netBufWeight s.net)
      (((syncSigSim (taggedWordSig S k) n k.sender rounds κ C).handle (.inr q)).run sst)
      (n + 1 + netBufWeight sst.net) := by
  let pot : SyncSigSimState n → ℕ := fun s => netBufWeight s.net
  let b := netBufWeight sst.net
  have hp : ProbOracleComp.IsQueryBounded (pollSyncSigParties n) n :=
    (isCostBounded_pollSyncSigParties n _ fun _ => le_rfl).mono (Nat.mul_one n).le
  have hreg (i : Fin n) (pk : List Bool) : netBufWeight (sst.net.registerKey i pk) = b := by
    dsimp only [SyncNetState.registerKey, b]
    split_ifs <;> rfl
  rcases q with ⟨i⟩ | ⟨i, x⟩ | (⟨i⟩ | ⟨i⟩ | ⟨j, pkt⟩ | _) <;> dsimp only [syncSigSim, StateT.run]
  · split_ifs <;> exact .pure _ _ (by simp [hreg, b])
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
    · cases x with
      | registerKey pk => exact .pure _ _ (by simp [hreg, b])
      | sendRound _ _ => exact .pure _ _ (by simp)
      | readInbox =>
        exact (extPotBound_bind_const pot hp fun _ => .pure _ b le_rfl).mono (by omega)
    · exact .pure _ _ (by simp)
  · split_ifs <;> try exact .pure _ _ (by simp)
    exact (extPotBound_bind_const pot (.query _) fun _ => .pure _ b le_rfl).mono (by omega)
  · split_ifs <;> try exact .pure _ _ (by simp)
    refine (extPotBound_bind_const pot (c := b) (.query _) fun _ => ?_).mono (by omega)
    split_ifs
    · exact (extPotBound_bind_const pot (c := b) (.sample _) fun _ =>
        .pure _ b (by simp [pot, b, SyncSigSimState.cacheOutbox])).mono (by omega)
    · exact .pure _ b le_rfl
  · dsimp only [SyncNetState.onBackdoor]
    split_ifs
    · exact .pure _ _ ((sum_update_insert_le sst.net.injected j pkt).trans (by
        dsimp only [netBufWeight]
        omega))
    · exact .pure _ _ (by simp)
  · split_ifs <;> try exact .pure _ _ (by simp)
    refine (extPotBound_bind_const pot (c := b + 1) hp fun _ => ?_).mono (by omega)
    split_ifs <;> try exact .pure _ _ (by simp [pot, b])
    exact (extPotBound_bind_const pot (c := 0 + (1 + 0))
      ((OracleComp.IsCostBounded.mapM fun (p : Fin n × _) _ =>
        ProbOracleComp.IsQueryBounded.query
          (spec := netSpec (SyncSigIdealQ n) (SyncSigIdealR n)) (.inr (.inject p.1 p.2))).mono
        ((mul_one _).trans_le (length_syncSigVerifiedInjections_le (taggedWordSig S k) k.sender _ _
          sst.net.injected)))
      fun _ => extPotBound_bind_const pot (c := 1 + 0) (.sample _) fun _ =>
        extPotBound_bind_const pot (c := 0) (.query _) fun _ =>
          .pure _ 0 (by simp [pot, SyncSigSimState.advance])).mono (by
      dsimp only [b, netBufWeight]
      omega)

private theorem extPotBound_multiSyncSigSim (S : WordSignatureScheme) (n rounds : ℕ)
    (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) (q : MultiSyncSigRealQ n)
    (st : MultiSyncSigSimState S n κ) :
    ExtPotBound (simPot (cap κ) rounds) (((multiSyncSigSim S n rounds cap κ C).handle q).run st)
      (multiSyncSigSimQueryFactor n (cap κ) rounds C + simPot (cap κ) rounds st) := by
  by_cases hin : n = 0 ∨ cap κ = 0 ∨ rounds = 0
  · rw [show simPot (S := S) (n := n) (κ := κ) (cap κ) rounds = fun _ => 0 from
      funext fun _ => ite_eq_left hin, multiSyncSigSimQueryFactor, ite_eq_left hin, Nat.add_zero]
    exact OracleComp.IsCostBoundedWithPotential.zero_iff.mpr
      (isExtQueryBounded_multiSyncSigSim_of_inactive S rounds cap κ C hin q st)
  · rw [show simPot (S := S) (n := n) (κ := κ) (cap κ) rounds = MultiSyncSigSimState.bufferedCount
      from funext fun _ => ite_eq_right hin, multiSyncSigSimQueryFactor, ite_eq_right hin]
    rcases q with _ | nq
    · exact .pure _ _ (Nat.le_add_left _ _)
    · dsimp only [multiSyncSigSim, StateT.run]
      split_ifs <;> try exact .pure _ _ (Nat.le_add_left _ _)
      set p := multiSyncSigFullNetQEquiv n nq
      have hle : netBufWeight (st.getSession C p.1) ≤ st.bufferedCount := by
        simpa [MultiSyncSigSimState.getSession, MultiSyncSigSimState.bufferedCount,
          assocWeightSum, netBufWeight] using
          assocWeightSum_getD_le (fun _ => netBufWeight) st.sessions p.1 { corrupt := C }
      have hsim := extPotBound_simulate (I₂ := netSpec (MultiSyncSigIdealQ n) (SyncSigIdealR n))
        (g := multiSyncSigLiftIdealQ p.1) (extPotBound_syncSigSim_active (S := S)
          (rounds := rounds) (κ := κ) C p.1 p.2 ⟨st.keys.keys, st.getSession C p.1⟩)
      dsimp only at hsim
      rw [← bind_pure_comp]
      refine (hsim.bind (m := st.bufferedCount - netBufWeight (st.getSession C p.1))
        fun y => .pure _ _ ?_).mono (by omega)
      have hbal : assocWeightSum (fun _ => netBufWeight) (upsertAssoc p.1 y.2.net st.sessions) +
          netBufWeight (st.getSession C p.1) = st.bufferedCount + netBufWeight y.2.net := by
        simp only [MultiSyncSigSimState.getSession, MultiSyncSigSimState.bufferedCount]
        cases hl : st.sessions.lookup p.1
        · simpa [assocWeightSum, netBufWeight] using
            assocWeightSum_upsertAssoc_of_none (fun _ => netBufWeight) y.2.net hl
        · simpa [assocWeightSum] using
            assocWeightSum_upsertAssoc_of_some (fun _ => netBufWeight) y.2.net hl
      simpa only [MultiSyncSigSimState.bufferedCount, assocWeightSum] using (by omega :
        assocWeightSum (fun _ => netBufWeight) (upsertAssoc p.1 y.2.net st.sessions) ≤
          st.bufferedCount - netBufWeight (st.getSession C p.1) + netBufWeight y.2.net)

private theorem advance_query_bind {ι α : Type} {I : ι → Type} (q : ι)
    (k : I q → ProbOracleComp I α) :
    advance (OracleComp.query (.inr q) >>= k) = pure (.wait q k) := by
  rw [← PFunctor.FreeM.bind_eq_bind]
  exact advance_query q k
private def advQueryLoop {n : ℕ} {In Out AdvQ AdvR : Type} (k : ℕ) (qfn : ℕ → AdvQ) :
    ProbOracleComp (execSpec n In Out AdvQ AdvR) Bool :=
  Nat.rec (pure true) (fun j ih => queryAdv (qfn j) >>= fun _ => ih) k
private theorem isQueryBounded_advQueryLoop {n : ℕ} {In Out AdvQ AdvR : Type} (k : ℕ)
    (qfn : ℕ → AdvQ) :
    OracleComp.IsQueryBounded (advQueryLoop (n := n) (In := In) (Out := Out)
      (AdvQ := AdvQ) (AdvR := AdvR) k qfn) k := by
  induction k with
  | zero => exact .pure _ 0
  | succ j ih => exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1)
      (Sum.inr (Sum.inr (qfn j)))).bind fun _ => ih).mono (by omega)

private inductive MinExtQueriesInv {ι : Type} {I : ι → Type} {S α : Type} (Post : S → Prop) :
    ProbOracleComp I (α × S) → ℕ → Prop
  | pure (r : α) (s : S) (h : Post s) : MinExtQueriesInv Post (Pure.pure (r, s)) 0
  | sample {k cont m} (ih : ∀ a, MinExtQueriesInv Post (cont a) m) :
      MinExtQueriesInv Post (OracleComp.query (.inl k) >>= cont) m
  | query (q : ι) (cont : I q → ProbOracleComp I (α × S)) (m : ℕ)
      (ih : ∀ r, MinExtQueriesInv Post (cont r) m) :
      MinExtQueriesInv Post (OracleComp.query (.inr q) >>= cont) (m + 1)

section BridgeEngine
variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
  (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
  (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ)

private abbrev PotSys (sE : Option (UCEnvCont n In Out AdvQ AdvR))
    (sA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State) (sP : (π κ C).State) :
    SystemState (ucTypedPushSystem π A C Z κ) := ⟨sE, fun i => PushRole.casesOn i sA sP⟩
private noncomputable def potRunEnv (f : ℕ)
    (ts : SchedulerState (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR))
    (st : SystemState (ucTypedPushSystem π A C Z κ))
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) Bool) : ProbComp (Option Bool) :=
  (SchedulerState.output ∘ Prod.fst) <$> ((ucEnvAction <$> advance prog) >>= fun x =>
    runFrom (ucTypedPushSystem π A C Z κ) f
      (ts.stepEnv (ucWiring n In Out NetQ NetR AdvQ AdvR) x.1) { st with env := x.2 })
private noncomputable def potRunAdv (f : ℕ)
    (ts : SchedulerState (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR))
    (st : SystemState (ucTypedPushSystem π A C Z κ))
    (sub : ProbOracleComp (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
      (AdvR × (A κ C).State)) : ProbComp (Option Bool) :=
  (SchedulerState.output ∘ Prod.fst) <$> ((ucAdvAction <$> advance sub) >>= fun x =>
    runFrom (ucTypedPushSystem π A C Z κ) f
      (ts.stepNode (ucWiring n In Out NetQ NetR AdvQ AdvR) .adv x.1) (st.updateNode .adv x.2))
private theorem potSys_updAdv (sE) (sA sA' : UCAdvState n In Out NetQ NetR AdvR (A κ C).State)
    (sP : (π κ C).State) :
    (PotSys π A C Z κ sE sA sP).updateNode .adv sA' = PotSys π A C Z κ sE sA' sP :=
  congrArg (SystemState.mk (S := ucTypedPushSystem π A C Z κ) sE)
    (funext fun | .adv => rfl | .proto => rfl)
private theorem potSys_updProto (sE) (sA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State)
    (sP : (π κ C).State) (sP' : (corruptRouter C (π κ C)).State) :
    (PotSys π A C Z κ sE sA sP).updateNode .proto sP' = PotSys π A C Z κ sE sA sP' :=
  congrArg (SystemState.mk (S := ucTypedPushSystem π A C Z κ) sE)
    (funext fun | .adv => rfl | .proto => rfl)
private theorem potRunEnv_sample (f ts st k cont) :
    potRunEnv π A C Z κ f ts st (OracleComp.query (.inl k) >>= cont) =
      ProbComp.unifFin k >>= fun a => potRunEnv π A C Z κ f ts st (cont a) := by
  simp only [potRunEnv, map_bind]
  rfl
private theorem potRunAdv_sample (f ts st k kA) :
    potRunAdv π A C Z κ f ts st (OracleComp.query (.inl k) >>= kA) =
      ProbComp.unifFin k >>= fun a => potRunAdv π A C Z κ f ts st (kA a) := by
  simp only [potRunAdv, map_bind]
  rfl
private theorem potProto_handle (inp : PortInput (ucProtoSig n In Out NetQ NetR))
    (sP : (π κ C).State) :
    ((ucTypedPushSystem π A C Z κ).comp .proto).handle inp sP =
      match inp with
      | ⟨.partyQuery, (i, x)⟩ =>
        (fun y => (PushOutcome.emit PushProtoOut.partyReply y.1, y.2)) <$>
          Machine.closeProgram (((corruptRouter C (π κ C)).handle (.inl (i, x))).run sP)
      | ⟨.netQuery, rq⟩ =>
        (fun y => (PushOutcome.emit PushProtoOut.netReply y.1, y.2)) <$>
          Machine.closeProgram (((corruptRouter C (π κ C)).handle (.inr rq)).run sP) := by
  rcases inp with ⟨_ | _, _⟩ <;> simp only [ucTypedPushSystem, execSystem, ucProtoComp,
    bind_pure_comp]

private theorem potRunAdv_eq {pot : (A κ C).State → ℕ} {q cont sub bA b' tA f ts s₁ sP}
    (hsub : ExtPotBound pot sub bA)
    (houter : ∀ r f' ts' sE' sA' sP', ts'.output = none → ts'.halted = ∅ →
      2 * b' * (tA + 1) + 2 * pot sA' ≤ f' →
      potRunEnv π A C Z κ f' ts' (PotSys π A C Z κ sE' (.idle sA') sP') (cont r) =
        (some ∘ Prod.fst) <$>
          Machine.closeProgram ((execMachine π A κ C).runFrom (cont r) (sA', sP')))
    (ho : ts.output = none) (hh : ts.halted = ∅) (hf : 2 * bA + 1 + 2 * b' * (tA + 1) ≤ f) :
    potRunAdv π A C Z κ f ts (PotSys π A C Z κ (some ⟨.inr q, cont⟩) s₁ sP) sub =
      (some ∘ Prod.fst) <$> (Machine.closeProgram ((corruptRouter C (π κ C)).runFrom
          (liftNet sub) sP) >>= fun ⟨⟨r, sA'⟩, sP'⟩ =>
        Machine.closeProgram ((execMachine π A κ C).runFrom (cont r) (sA', sP'))) := by
  let S := ucTypedPushSystem π A C Z κ
  let R := corruptRouter C (π κ C)
  induction hsub generalizing f ts s₁ sP with
  | pure res b hpot =>
    obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ f)
    simp only [potRunAdv, advance_pure, map_pure, pure_bind, ucAdvAction, potSys_updAdv, liftNet]
    rw [runFrom_succ_env S f' (by exact ho) (by rfl)]
    exact houter res.1 f' _ _ res.2 sP ho hh (by omega)
  | liftBind u kA b _ ih =>
    rcases u with k | rq
    · rw [potRunAdv_sample, show R.runFrom (liftNet (OracleComp.query (.inl k) >>= kA)) sP = _ from
          liftRight_runFrom_sample (partySpec n In Out) R k kA sP,
        Machine.closeProgram_bind, Machine.closeProgram_sample, bind_assoc, map_bind]
      exact bind_congr fun a => ih a ho hh hf
    · simp only [Sum.elim_inr] at hf
      obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ f)
      rw [potRunAdv, advance_query_bind, map_pure, pure_bind, potSys_updAdv,
        runFrom_succ_node S (f' + 1) (by exact ho) (by rfl) (by simp [ucAdvAction, hh]),
        show (PotSys π A C Z κ _ _ sP).node .proto = sP from rfl,
        potProto_handle π A C Z κ ⟨.netQuery, rq⟩ sP]
      refine (congrArg (Functor.map (SchedulerState.output ∘ Prod.fst)) (bind_map_left ..)).trans ?_
      rw [map_bind, show R.runFrom (liftNet (OracleComp.query (.inr rq) >>= kA)) sP = _ from
          liftRight_runFrom_query (partySpec n In Out) R rq kA sP,
        Machine.closeProgram_bind, bind_assoc, map_bind]
      refine bind_congr fun y => ?_
      rw [potSys_updProto π A C Z κ _ _ sP y.2,
        runFrom_succ_node S f' (by exact ho) (by rfl) (by simp [ucAdvAction, hh])]
      exact ih y.1 ho (by simp [ucAdvAction, hh]) (by omega)

private theorem potRunEnv_eq {pot : (A κ C).State → ℕ} {tA prog bZ f ts sE sA sP}
    (hA : ∀ q s, ExtPotBound pot (((A κ C).handle q).run s) (tA + pot s))
    (hprog : ProbOracleComp.IsQueryBounded prog bZ) (ho : ts.output = none) (hh : ts.halted = ∅)
    (hf : 2 * bZ * (tA + 1) + 2 * pot sA ≤ f) :
    potRunEnv π A C Z κ f ts (PotSys π A C Z κ sE (.idle sA) sP) prog =
      (some ∘ Prod.fst) <$> Machine.closeProgram ((execMachine π A κ C).runFrom prog (sA, sP)) := by
  let S := ucTypedPushSystem π A C Z κ
  induction hprog generalizing f ts sE sA sP with
  | pure b _ =>
    simp only [potRunEnv, advance_pure, map_pure, pure_bind, ucEnvAction]
    rw [runFrom_of_output_isSome S f (by simp)]
    rfl
  | liftBind u cont b' _ ih =>
    rcases u with k | (⟨i, x⟩ | q)
    · rw [potRunEnv_sample, show (execMachine π A κ C).runFrom (OracleComp.query (.inl k) >>= cont)
          (sA, sP) = _ from machine_runFrom_sample (execMachine π A κ C) k cont (sA, sP),
        Machine.closeProgram_bind, Machine.closeProgram_sample, map_bind]
      exact bind_congr fun a => ih a ho hh hf
    · simp only [Sum.elim_inr] at hf
      obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' (by nlinarith : 2 ≤ f)
      rw [potRunEnv, advance_query_bind, map_pure, pure_bind,
        runFrom_succ_node S (f' + 1) (by exact ho) (by rfl) (by simp [ucEnvAction, hh]),
        show (PotSys π A C Z κ _ _ sP).node .proto = sP from rfl,
        potProto_handle π A C Z κ ⟨.partyQuery, (i, x)⟩ sP]
      refine (congrArg (Functor.map (SchedulerState.output ∘ Prod.fst)) (bind_map_left ..)).trans ?_
      rw [map_bind, show (execMachine π A κ C).runFrom
          (OracleComp.query (.inr (.inl (i, x))) >>= cont) (sA, sP) = _ from
          execMachine_runFrom_party .., Machine.closeProgram_bind, map_bind]
      refine bind_congr fun y => ?_
      rw [potSys_updProto π A C Z κ _ _ sP y.2, runFrom_succ_env S f' (by exact ho) (by rfl)]
      exact ih y.1 ho (by simp [ucEnvAction, hh]) (by nlinarith)
    · simp only [Sum.elim_inr] at hf
      obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' (by nlinarith : 1 ≤ f)
      rw [potRunEnv, advance_query_bind, map_pure, pure_bind,
        runFrom_succ_node S f' (by exact ho) (by rfl) (by simp [ucEnvAction, hh]),
        show (execMachine π A κ C).runFrom (OracleComp.query (.inr (.inr q)) >>= cont) (sA, sP) =
          _ from execMachine_runFrom_adv_split .., Machine.closeProgram_bind]
      exact potRunAdv_eq π A C Z κ (hA q sA) (fun r _ _ _ _ _ => ih r) ho
        (by simp [ucEnvAction, hh]) (by nlinarith)

private theorem eval_run_ucTypedPushSystem_of_pot {pot : (A κ C).State → ℕ} {bZ tA fuel : ℕ}
    (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hinit : ∀ sA ∈ (A κ C).init.eval.support, pot sA = 0)
    (hA : ∀ q s, ExtPotBound pot (((A κ C).handle q).run s) (tA + pot s))
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (run (ucTypedPushSystem π A C Z κ) z fuel).eval = (UC.exec π A C Z κ z).eval.map some := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ((Nat.succ_pos _).trans_le hfuel).ne'
  simp only [eval_run, eval_init_ucTypedPushSystem π A C Z κ, eval_exec_eq_bind_closeProgram,
    pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun sA hsA =>
    congrArg ((π κ C).init.eval.bind) (funext fun sP => ?_)
  rw [← ProbComp.eval_map]
  change ((SchedulerState.output ∘ Prod.fst) <$> runFrom (ucTypedPushSystem π A C Z κ) (f + 1)
    (SchedulerState.initial z) (PotSys π A C Z κ none (.idle sA) sP)).eval = _
  rw [runFrom_succ_env (ucTypedPushSystem π A C Z κ) f (d := .start z) rfl rfl]
  refine (congrArg ProbComp.eval (potRunEnv_eq π A C Z κ hA hZ rfl rfl
    (by simpa [hinit sA hsA] using Nat.le_of_succ_le_succ hfuel))).trans ?_
  simp only [pmf_norm]

private theorem minAdv_none {Post : (A κ C).State → Prop} {sub m tail f ts sE s₁ sP}
    (hsub : MinExtQueriesInv Post sub m) (ho : ts.output = none) (hh : ts.halted = ∅)
    (hf : f ≤ 2 * m + tail)
    (hnext : ∀ r sA' sP' ts' f', Post sA' → ts'.token = .env (.deliver ⟨.advReply, r⟩) →
      ts'.output = none → ts'.halted = ∅ → f' ≤ tail →
      ((SchedulerState.output ∘ Prod.fst) <$> runFrom (ucTypedPushSystem π A C Z κ) f' ts'
        (PotSys π A C Z κ sE (.idle sA') sP')).eval = PMF.pure none) :
    (potRunAdv π A C Z κ f ts (PotSys π A C Z κ sE s₁ sP) sub).eval = PMF.pure none := by
  let S := ucTypedPushSystem π A C Z κ
  induction hsub generalizing f ts s₁ sP with
  | @pure r sA' hp =>
    simp only [potRunAdv, advance_pure, map_pure, pure_bind, ucAdvAction, potSys_updAdv]
    exact hnext r sA' sP _ f hp rfl ho hh (by omega)
  | @sample k kA m _ ih =>
    rw [potRunAdv_sample, ProbComp.eval_bind]
    drop_uniform with a
    exact ih a ho hh hf
  | @query rq kA m _ ih =>
    rw [potRunAdv, advance_query_bind, map_pure, pure_bind, potSys_updAdv]
    rcases f with _ | f₁
    · simp [ucAdvAction, runFrom, ho]
    · rw [runFrom_succ_node S f₁ (by exact ho) (by rfl) (by simp [ucAdvAction, hh]),
        show (PotSys π A C Z κ _ _ sP).node .proto = sP from rfl,
        potProto_handle π A C Z κ ⟨.netQuery, rq⟩ sP]
      refine (congrArg (fun p => ProbComp.eval ((SchedulerState.output ∘ Prod.fst) <$> p))
        (bind_map_left ..)).trans ?_
      rw [map_bind, ProbComp.eval_bind]
      drop_uniform with y
      rcases f₁ with _ | f'
      · simp [ucAdvAction, runFrom, ho]
      · rw [potSys_updProto π A C Z κ _ _ sP y.2,
          runFrom_succ_node S f' (by exact ho) (by rfl) (by simp [ucAdvAction, hh])]
        exact ih y.1 ho (by simp [ucAdvAction, hh]) (by omega)

private theorem advQueryLoop_run_none (bZ m fuel : ℕ) (qfn : ℕ → AdvQ) (z : List Bool)
    (Inv : ℕ → (A κ C).State → Prop) (hinit : ∀ sA ∈ (A κ C).init.eval.support, Inv bZ sA)
    (hAdv : ∀ j sA, j < bZ → Inv (j + 1) sA →
      MinExtQueriesInv (Inv j) (((A κ C).handle (qfn j)).run sA) m)
    (hfuel : fuel < ucPullBridgeFuel bZ m) :
    (run (ucTypedPushSystem π A C (fun _ _ => advQueryLoop bZ qfn) κ) z fuel).eval =
      PMF.pure none := by
  let Z' : Environment n In Out AdvQ AdvR := fun _ _ => advQueryLoop bZ qfn
  let S := ucTypedPushSystem π A C Z' κ
  have hloop : ∀ j f ts sE sA sP, j ≤ bZ → Inv j sA → ts.output = none → ts.halted = ∅ →
      f < 2 * j * (m + 1) →
      (potRunEnv π A C Z' κ f ts (PotSys π A C Z' κ sE (.idle sA) sP) (advQueryLoop j qfn)).eval =
        PMF.pure none := by
    intro j
    induction j with
    | zero => exact fun _ _ _ _ _ _ _ _ _ hf => absurd hf (by simp)
    | succ j ih =>
      intro f ts sE sA sP hj hInv ho hh hf
      rw [potRunEnv, show advQueryLoop (j + 1) qfn =
          (queryAdv (qfn j) >>= fun _ => advQueryLoop j qfn) from rfl, queryAdv,
        ProbOracleComp.query, advance_query_bind, map_pure]
      refine (congrArg (fun p => ProbComp.eval ((SchedulerState.output ∘ Prod.fst) <$> p))
        (pure_bind ..)).trans ?_
      rcases f with _ | f'
      · simp [ucEnvAction, runFrom, ho]
      · simp only [ucEnvAction]
        change ((SchedulerState.output ∘ Prod.fst) <$> runFrom S (f' + 1)
          (ts.stepEnv _ (.emit .advQuery (qfn j))) (PotSys π A C Z' κ
            (some ⟨.inr (qfn j), fun _ => advQueryLoop j qfn⟩) (.idle sA) sP)).eval = PMF.pure none
        rw [runFrom_succ_node S f' (by exact ho) (by rfl) (by simp [hh])]
        refine minAdv_none π A C Z' κ (tail := 2 * j * (m + 1)) (hAdv j sA (by omega) hInv) ho
          (by simp [hh]) (by nlinarith) fun _ sA' sP' ts' f'' hInv' ht' ho' hh' hf'' => ?_
        rcases f'' with _ | f'''
        · simp [runFrom, ho']
        · rw [runFrom_succ_env S f''' ho' ht']
          exact ih f''' ts' _ sA' sP' (by omega) hInv' ho' hh' (by omega)
  rw [eval_run, show ucTypedPushSystem π A C (fun _ _ => advQueryLoop bZ qfn) κ = S from rfl,
    eval_init_ucTypedPushSystem π A C Z' κ]
  simp only [pmf_norm]
  refine (PMF.bind_congr_on_support ((A κ C).init.eval) _ _ fun sA hsA => ?_).trans
    (PMF.bind_const _ _)
  drop_uniform with sP
  rw [show SystemState.mk (S := S) none (fun i => PushRole.casesOn i (UCAdvState.idle sA) sP) =
      PotSys π A C Z' κ none (.idle sA) sP from rfl, ← ProbComp.eval_map]
  rcases fuel with _ | f
  · simp [runFrom, SchedulerState.initial]
  · rw [runFrom_succ_env S f (d := .start z) rfl rfl]
    exact hloop bZ f (SchedulerState.initial z) none sA sP le_rfl (hinit sA hsA) rfl rfl
      (Nat.lt_of_succ_lt_succ hfuel)

private theorem eval_exec_advQueryLoop (z : List Bool) (k : ℕ) (qfn : ℕ → AdvQ) :
    (UC.exec π A C (fun _ _ => advQueryLoop k qfn) κ z).eval = PMF.pure true := by
  have hrun (s : (execMachine π A κ C).State) :
      (Machine.closeProgram ((execMachine π A κ C).runFrom (advQueryLoop k qfn) s)).eval.map
        Prod.fst = PMF.pure true := by
    induction k generalizing s with
    | zero => exact (congrArg (PMF.map Prod.fst) (ProbComp.eval_pure _)).trans (PMF.pure_map ..)
    | succ j ih =>
      rw [show advQueryLoop (j + 1) qfn = (queryAdv (qfn j) >>= fun _ => advQueryLoop j qfn)
          from rfl, queryAdv, Machine.runFrom_bind, Machine.runFrom_query,
        Machine.closeProgram_bind, ProbComp.eval_bind, PMF.map_bind]
      drop_uniform with y
      exact ih y.2
  rw [UC.eval_exec_eq_bind_closeProgram]
  drop_uniform with sA
  drop_uniform with sP
  exact (ProbComp.eval_map ..).trans (hrun (sA, sP))
end BridgeEngine

/-! ### 2. Pull-to-push bridge equations, zero-timeout completion, & sampling budgets -/
section PullToPushBridge
variable {n : ℕ} (S : WordSignatureScheme) (rounds : ℕ) (cap msgCap : ℕ → ℕ) (C : Finset (Fin n))
section SimBridge
variable (Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
    (MultiSyncSigRealQ n) (SyncSigRealR n)) (κ : ℕ) (z : List Bool) {bZ fuel : ℕ}
  (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
  (hfuel : ucPullBridgeFuel bZ (multiSyncSigSimQueryFactor n (cap κ) rounds C) ≤ fuel)
include hZ hfuel

/-- Amortized pull-to-push `run` equivalence for `multiSyncSigSim`. -/
theorem eval_run_ucTypedPushSystem_multiSyncSigSim :
    (run (ucTypedPushSystem (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (multiSyncSigSim S n rounds cap) C Z κ) z fuel).eval =
      (UC.exec (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (multiSyncSigSim S n rounds cap) C Z κ z).eval.map some :=
  eval_run_ucTypedPushSystem_of_pot _ _ C Z κ z hZ (fun sA hsA => by
    dsimp only [multiSyncSigSim] at hsA
    supp_cases hsA with ⟨_, _, rfl⟩
    simp only [simPot, MultiSyncSigSimState.bufferedCount, List.map_nil, List.sum_nil, ite_self])
    (extPotBound_multiSyncSigSim S n rounds cap κ C) hfuel

/-- Amortized pull-to-push `exec` equivalence for `multiSyncSigSim`. -/
theorem eval_exec_ucTypedPushSystem_multiSyncSigSim :
    (TypedPush.exec (ucTypedPushSystem (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (multiSyncSigSim S n rounds cap) C Z κ) z fuel).eval =
      (UC.exec (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (multiSyncSigSim S n rounds cap) C Z κ z).eval :=
  (TypedPush.eval_exec ..).trans ((congrArg (PMF.map _)
    (eval_run_ucTypedPushSystem_multiSyncSigSim S rounds cap msgCap C Z κ z hZ hfuel)).trans
    ((PMF.map_comp ..).trans (PMF.map_id _)))

/-- Zero timeout probability for `multiSyncSigSim` at amortized fuel. -/
theorem eval_run_ucTypedPushSystem_multiSyncSigSim_none_eq_zero :
    (run (ucTypedPushSystem (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (multiSyncSigSim S n rounds cap) C Z κ) z fuel).eval none = 0 := by
  rw [eval_run_ucTypedPushSystem_multiSyncSigSim S rounds cap msgCap C Z κ z hZ hfuel,
    PMF.map_apply]
  simp
end SimBridge

section CompSimBridge
variable {AdvQ AdvR : Type}
  (A : ExecAdversary n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
    (MultiSyncSigFullNetQ n) (SyncSigFullNetR n) AdvQ AdvR)
  (Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) AdvQ AdvR)
  (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
  (hA : (A κ C).IsExtQueryBounded tA)
  (hfuel : ucPullBridgeFuel bZ (tA * multiSyncSigSimQueryFactor n (cap κ) rounds C) ≤ fuel)
include hZ hA hfuel

/-- Amortized pull-to-push `run` equivalence for `compSim (multiSyncSigSim S n rounds cap) A`. -/
theorem eval_run_ucTypedPushSystem_compSim_multiSyncSigSim :
    (run (ucTypedPushSystem (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (compSim (multiSyncSigSim S n rounds cap) A) C Z κ) z fuel).eval =
      (UC.exec (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (compSim (multiSyncSigSim S n rounds cap) A) C Z κ z).eval.map some :=
  eval_run_ucTypedPushSystem_of_pot _ _ C Z κ z hZ (fun ⟨sA, sS⟩ hs => by
    dsimp only [compSim, Machine.comp, multiSyncSigSim] at hs
    supp_cases hs with ⟨sS', hsS', _, _, heq⟩
    rcases hsS' with ⟨_, _, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    simp only [simPot, MultiSyncSigSimState.bufferedCount, List.map_nil, List.sum_nil, ite_self])
    (fun q ⟨sA, sS⟩ => extPotBound_comp (multiSyncSigSim S n rounds cap κ C)
      (extPotBound_multiSyncSigSim S n rounds cap κ C) (hA q sA) sS) hfuel

/-- Amortized pull-to-push `exec` equivalence for `compSim (multiSyncSigSim S n rounds cap) A`. -/
theorem eval_exec_ucTypedPushSystem_compSim_multiSyncSigSim :
    (TypedPush.exec (ucTypedPushSystem (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (compSim (multiSyncSigSim S n rounds cap) A) C Z κ) z fuel).eval =
      (UC.exec (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (compSim (multiSyncSigSim S n rounds cap) A) C Z κ z).eval :=
  (TypedPush.eval_exec ..).trans ((congrArg (PMF.map _)
    (eval_run_ucTypedPushSystem_compSim_multiSyncSigSim S rounds cap msgCap C A Z κ z hZ hA
      hfuel)).trans ((PMF.map_comp ..).trans (PMF.map_id _)))
end CompSimBridge

/-- Concrete reachable-run sampling-call budget for `multiSyncSigSim` in the inactive regime. -/
theorem isQueryBounded_run_ucTypedPushSystem_multiSyncSigSim_of_inactive
    (Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigRealQ n) (SyncSigRealR n)) {κ qK tZ : ℕ} (hin : n = 0 ∨ cap κ = 0 ∨ rounds = 0)
    (hK : OracleComp.IsQueryBounded (S.keyGen κ) qK) {z : List Bool}
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    let b := max ((n - C.card) * qK) (multiSyncSigSimZeroBound n (cap κ) C)
    (run (ucTypedPushSystem (fMultiSyncSigWord n rounds cap msgCap).toProtocol
      (multiSyncSigSim S n rounds cap) C Z κ) z fuel).IsQueryBounded (b + fuel * max tZ b) := by
  intro b
  simpa only [Nat.add_zero, Nat.max_zero] using isQueryBounded_run_ucTypedPushSystem
    (π := (fMultiSyncSigWord n rounds cap msgCap).toProtocol)
    ⟨.pure _ 0, fun q _ => by rcases q with ⟨_, _⟩ | _ <;> exact .pure _ 0⟩
    (isBounded_multiSyncSigSim_of_inactive S rounds cap κ qK C hin hK) hZ fuel
end PullToPushBridge

/-! ### 3. Concrete `Game.IndistinguishableWithin`, conditional EUF-CMA, & `Profile.execCut` -/
section ConcreteAndAsymptotic
variable {n : ℕ} (S : WordSignatureScheme) (rounds : ℕ) (cap msgCap : ℕ → ℕ)

/-- Exact zero-error `Game.IndistinguishableWithin` on `IsExactMultiSyncSigRegime`. -/
theorem multiSyncSig_exact_dummy_typedPush_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → UCTest n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigRealQ n) (SyncSigRealR n) → Prop}
    {bZ : ℕ → Resource → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hC : ∀ κ r t, Within κ r t → IsExactMultiSyncSigRegime rounds (cap κ) t.corrupted)
    (hZb : ∀ κ r t, Within κ r t → ProbOracleComp.IsQueryBounded (t.env κ t.aux) (bZ κ r))
    (hfR : ∀ κ r t, Within κ r t → ucPullBridgeFuel (bZ κ r) 1 ≤ fuelR κ t.aux)
    (hfI : ∀ κ r t, Within κ r t →
      ucPullBridgeFuel (bZ κ r) (multiSyncSigSimQueryFactor n (cap κ) rounds t.corrupted) ≤
        fuelI κ t.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (multiSyncSigProtocol S n rounds cap msgCap) (dummyAdversary n _ _) fuelR)
      (ucTypedPushGame (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (multiSyncSigSim S n rounds cap) fuelI) Within (fun _ _ => 0) := fun κ r t hW => by
  rw [ucTypedPushGame_eq_ucGame _ (dummyAdversary n _ _) fuelR (hZb κ r t hW)
      (Machine.isExtQueryBounded_id _) (hfR κ r t hW), show ucTypedPushGame _ _ fuelI t κ = _ from
      eval_exec_ucTypedPushSystem_multiSyncSigSim S rounds cap msgCap t.corrupted t.env κ t.aux
        (hZb κ r t hW) (hfI κ r t hW)]
  exact multiSyncSig_exact_dummy_indistinguishableWithin S rounds cap msgCap Within hC κ r t hW

/-- **Conditional algebraic transfer step (not a standalone computational theorem; assumes
caller-supplied reduction membership `hMap` outside `IsExactMultiSyncSigRegime`, leaving standalone
concrete computational security open under `#5285`, `#5293`, `#1212`):** lifts EUF-CMA
`Game.SuccWithin` to `ucTypedPushGame` with separate real/ideal fuel budgets and exact `0` /
`(n - 1) * εF` error (no `cap` factor). -/
theorem multiSyncSig_typedPush_indistinguishableWithin_of_eufCma_reduction
    {AdvQ AdvR : Type} {UCRes FRes : Type*}
    (A : ExecAdversary n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigFullNetQ n) (SyncSigFullNetR n) AdvQ AdvR)
    {WithinUC : ℕ → UCRes → UCTest n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) AdvQ AdvR → Prop}
    {WithinF : ℕ → FRes → Forger → Prop} {εF : ℕ → FRes → ℝ≥0} (mapRes : ℕ → UCRes → FRes)
    {bZ : ℕ → UCRes → ℕ} {tA : ℕ → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hA : ∀ κ C, (A κ C).IsExtQueryBounded (tA κ))
    (hZb : ∀ κ r t, WithinUC κ r t → ProbOracleComp.IsQueryBounded (t.env κ t.aux) (bZ κ r))
    (hfR : ∀ κ r t, WithinUC κ r t → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuelR κ t.aux)
    (hfI : ∀ κ r t, WithinUC κ r t →
      ucPullBridgeFuel (bZ κ r) (tA κ * multiSyncSigSimQueryFactor n (cap κ) rounds t.corrupted) ≤
        fuelI κ t.aux)
    (hEUF : Game.SuccWithin (fun f κ => (S.eufCmaGame f κ).eval) WithinF εF)
    (hMap : ∀ κ r t, WithinUC κ r t → ¬ IsExactMultiSyncSigRegime rounds (cap κ) t.corrupted →
      WithinF κ (mapRes κ r) (multiSyncSigForger S n rounds cap msgCap t.corrupted
        (absorbAdversary t.corrupted A t.env) (fun _ => pure t.aux))) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (multiSyncSigProtocol S n rounds cap msgCap) A fuelR)
      (ucTypedPushGame (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (compSim (multiSyncSigSim S n rounds cap) A) fuelI) WithinUC
      (fun κ r => if n ≤ 1 ∨ rounds = 0 ∨ cap κ = 0 then 0
        else ((n - 1 : ℕ) : ℝ≥0) * εF κ (mapRes κ r)) := fun κ r t hW => by
  rw [ucTypedPushGame_eq_ucGame _ A fuelR (hZb κ r t hW) (hA κ t.corrupted) (hfR κ r t hW),
    show ucTypedPushGame _ _ fuelI t κ = _ from
      eval_exec_ucTypedPushSystem_compSim_multiSyncSigSim S rounds cap msgCap t.corrupted A t.env κ
        t.aux (hZb κ r t hW) (hA κ t.corrupted) (hfI κ r t hW)]
  exact multiSyncSig_indistinguishableWithin_of_eufCma_of_reduction_within S rounds cap msgCap A
    mapRes hEUF hMap κ r t hW

section ExecCut
variable [NeZero n] (hcap : ComputableInPolyTime cap encUnary encNat)
  (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
include hcap hmsgCap

/-- Asymptotic `Profile.execCut` EUF-CMA `Computational.Close` (`dummyAdversary` vs
`multiSyncSigSim`; wrapper-only, not ITM UC or `#5285`). -/
theorem multiSyncSig_execCut_dummy_typedPush_close (hS : S.EUFCMA) (C : Finset (Fin n))
    {Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigRealQ n) (SyncSigRealR n)}
    (hZ : (multiSyncSigExecCutSource n (multiSyncSigRealNetPort n)).Tests
      (multiSyncSigPartyPort n) (multiSyncSigRealNetPort n) (dummyAdversary n _ _) C Z)
    {bZ fuelR fuelI : ℕ → List Bool → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hfR : ∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuelR κ z)
    (hfI : ∀ κ z,
      ucPullBridgeFuel (bZ κ z) (multiSyncSigSimQueryFactor n (cap κ) rounds C) ≤ fuelI κ z) :
    Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem (multiSyncSigProtocol S n rounds cap msgCap)
        (dummyAdversary n _ _) C Z κ) z (fuelR κ z))
      (fun κ z => TypedPush.exec (ucTypedPushSystem
        (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (multiSyncSigSim S n rounds cap) C Z κ) z (fuelI κ z)) :=
  (Computational.Close.of_eval_eq fun κ z => eval_exec_ucTypedPushSystem _ (dummyAdversary n _ _)
    C Z κ z (hZb κ z) (Machine.isExtQueryBounded_id _) (hfR κ z)).trans
    (((multiSyncSig_execCut_dummy_witness S hS n rounds hcap hmsgCap).close C Z hZ).trans
      (Computational.Close.of_eval_eq fun κ z => (eval_exec_ucTypedPushSystem_multiSyncSigSim S
        rounds cap msgCap C Z κ z (hZb κ z) (hfI κ z)).symm))

section ExecCutGeneral
variable {Q R : Type} (control : WordPort Q R)
  {A : ExecAdversary n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
    (MultiSyncSigFullNetQ n) (SyncSigFullNetR n) Q R}
  (C : Finset (Fin n)) {tA : ℕ → ℕ} (hAext : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
  {Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) Q R}
  (hZ : (multiSyncSigExecCutSource n control).Tests (multiSyncSigPartyPort n) control A C Z)
  {bZ : ℕ → List Bool → ℕ} (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
include hAext hZ hZb

/-- Asymptotic `Profile.execCut` EUF-CMA `Computational.Close` for eligible `A` against
`compSim (multiSyncSigSim ...) A` (wrapper-only; inherits `SteadyAdversaryAdmissible` `#5293`
and `HasPolyRequestCost`; `#1212`, not ITM UC or standalone `TypedPush` `#5285`). -/
theorem multiSyncSig_execCut_admissible_typedPush_close (hS : S.EUFCMA)
    (hA : (multiSyncSigExecCutSource n control).Eligible control A)
    {fuelR fuelI : ℕ → List Bool → ℕ} (hfR : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z)
    (hfI : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * multiSyncSigSimQueryFactor n (cap κ) rounds C)
      ≤ fuelI κ z) :
    Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem (multiSyncSigProtocol S n rounds cap msgCap)
        A C Z κ) z (fuelR κ z))
      (fun κ z => TypedPush.exec (ucTypedPushSystem
        (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (compSim (multiSyncSigSim S n rounds cap) A) C Z κ) z (fuelI κ z)) :=
  (Computational.Close.of_eval_eq fun κ z => eval_exec_ucTypedPushSystem _ A C Z κ z (hZb κ z)
    (hAext κ) (hfR κ z)).trans
    (((multiSyncSig_execCut_admissible_witness S hS n rounds hcap hmsgCap control hA).close C Z
      hZ).trans (Computational.Close.of_eval_eq fun κ z =>
        (eval_exec_ucTypedPushSystem_compSim_multiSyncSigSim S rounds cap msgCap C A Z κ z
          (hZb κ z) (hAext κ) (hfI κ z)).symm))

section PPT
variable (hA : A.IsPPT (multiSyncSigRealNetPort n) control)
  (hA_cost : AdversaryRequestCostBounded (multiSyncSigRealNetPort n) control A)
include hA hA_cost

/-- Real-side strict-PPT output law (`IsPPT encBool`) under tight real-only fuel (no `S.EUFCMA`). -/
theorem isPPT_real_exec_multiSyncSig_execCut_typedPush {fuel : ℕ → List Bool → ℕ}
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec
      (ucTypedPushSystem (multiSyncSigProtocol S n rounds cap msgCap) A C Z κ) z (fuel κ z)) :=
  (isPPT_real_exec_multiSyncSig_execCut S n rounds hcap hmsgCap control hA hA_cost C hZ).congr
    fun κ z => (eval_exec_ucTypedPushSystem _ A C Z κ z (hZb κ z) (hAext κ) (hfuel κ z)).symm

/-- Ideal-side strict-PPT output law (`IsPPT encBool`) at amortized linear fuel (no `S.EUFCMA`). -/
theorem isPPT_ideal_exec_multiSyncSig_execCut_typedPush {fuel : ℕ → List Bool → ℕ}
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * multiSyncSigSimQueryFactor n (cap κ) rounds C)
      ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
      (fMultiSyncSigWord n rounds cap msgCap).toProtocol
      (compSim (multiSyncSigSim S n rounds cap) A) C Z κ) z (fuel κ z)) :=
  (isPPT_ideal_exec_multiSyncSig_execCut S n rounds hcap hmsgCap control hA hA_cost C hZ).congr
    fun κ z => (eval_exec_ucTypedPushSystem_compSim_multiSyncSigSim S rounds cap msgCap C A Z κ z
      (hZb κ z) (hAext κ) (hfuel κ z)).symm
end PPT
end ExecCutGeneral
end ExecCut
end ConcreteAndAsymptotic

/-! ### 4. Exact zero-timeout fuel-sharpness & real-vs-simulator fuel-gap separations -/

/-- Universal zero-coin `bZ`-query witness attaining both tight thresholds:
`ucPullBridgeFuel bZ 1 = 4 * bZ + 1` (real) and `ucPullBridgeFuel bZ (n + 1)` (simulator). -/
@[expose] def multiSyncSigFuelEnv (n : ℕ) [NeZero n] (bZ : ℕ) :
    Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigRealQ n) (SyncSigRealR n) :=
  fun _ _ => Nat.rec (pure true)
    (fun j ih => queryAdv (.inr (.inr (.inr (⟨j, 0⟩, .advanceRound)))) >>= fun _ => ih) bZ

/-- `multiSyncSigFuelEnv n bZ` makes at most `bZ` total calls (`0` private coins). -/
theorem isQueryBounded_multiSyncSigFuelEnv {n : ℕ} [NeZero n] (bZ κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (multiSyncSigFuelEnv n bZ κ z) bZ :=
  isQueryBounded_advQueryLoop bZ _

private theorem minExtQueriesInv_pi {ι : Type} {I : ι → Type} {S α β : Type} {Post : S → Prop}
    {k m : ℕ} (qfn : Fin k → ι) (g : ∀ i, I (qfn i) → β)
    {cont : (Fin k → β) → ProbOracleComp I (α × S)}
    (hcont : ∀ vs, MinExtQueriesInv Post (cont vs) m) :
    MinExtQueriesInv Post
      ((OracleComp.pi fun i => g i <$> ProbOracleComp.query (qfn i)) >>= cont) (k + m) := by
  induction k generalizing m with
  | zero => simpa only [OracleComp.pi_zero, pure_bind, Nat.zero_add] using hcont _
  | succ k ih =>
    simp only [OracleComp.pi_succ, ProbOracleComp.query, map_eq_pure_bind, bind_assoc, pure_bind,
      Nat.succ_add]
    exact .query (qfn 0) _ _ fun r =>
      ih (fun i => qfn i.succ) (fun i => g i.succ) (fun vs => hcont (Fin.cons (g 0 r) vs))
private theorem minExtQueriesInv_sim_advance {n : ℕ} [NeZero n] (S : WordSignatureScheme)
    {rounds : ℕ} (hr : 1 ≤ rounds) {cap : ℕ → ℕ} {κ bZ j : ℕ} (hcap : bZ ≤ cap κ) (hj : j < bZ)
    (sS : MultiSyncSigSimState S n κ) (hInv : ∀ e ∈ sS.sessions, j + 1 ≤ e.1.sid) :
    MinExtQueriesInv (fun s : MultiSyncSigSimState S n κ => ∀ e ∈ s.sessions, j ≤ e.1.sid)
      (((multiSyncSigSim S n rounds cap κ Finset.univ).handle
        (.inr (.inr (.inr (⟨j, 0⟩, .advanceRound))))).run sS) (n + 1) := by
  let k : MultiBCSid n := ⟨j, 0⟩
  have hfit : multiSyncSigNetQFits Finset.univ (cap κ) (.inr (.inr (k, .advanceRound))) = true := by
    simp only [multiSyncSigNetQFits, k, decide_eq_true_eq]
    omega
  have hlook : sS.sessions.lookup k = none := List.lookup_eq_none_iff.mpr fun e he =>
    bne_iff_ne.mpr fun hke => absurd (hke ▸ hInv e he) (by simp [k])
  have hinj : syncSigVerifiedInjections (taggedWordSig S k) k.sender (fun _ => none) 0
      (fun _ => ∅) = [] := List.eq_nil_iff_length_eq_zero.mpr (Nat.eq_zero_of_le_zero (by
    simpa using length_syncSigVerifiedInjections_le (taggedWordSig S k) k.sender (fun _ => none) 0
      (fun _ => ∅)))
  change MinExtQueriesInv _ (((multiSyncSigSim S n rounds cap κ Finset.univ).handle
    (.inr (.inr (.inr (k, .advanceRound))))).run sS) (n + 1)
  dsimp only [multiSyncSigSim, StateT.run]
  simp only [hfit, ↓reduceIte, multiSyncSigFullNetQEquiv, Equiv.coe_fn_mk,
    MultiSyncSigSimState.getSession, hlook, Option.getD_none, syncSigSim,
    show (0 : ℕ) < rounds from hr, Finset.mem_univ, not_true_eq_false, false_and,
    IsEmpty.forall_iff, implies_true, hinj, List.mapM_nil, pure_bind, sampleMissingOutboxes,
    OracleComp.pi_pure, ProbOracleComp.sample_pure, pollSyncSigParties,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pi, ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, multiSyncSigLiftQuery, queryNet,
    map_bind]
  refine minExtQueriesInv_pi (I := netSpec (MultiSyncSigIdealQ n) (SyncSigIdealR n))
    (fun i => multiSyncSigLiftIdealQ k (.inr (.inspectParty i)))
    (fun _ => extractSyncSigPartyView) fun _ => ?_
  simp only [map_pure]
  exact .query _ _ 0 fun _ => .pure _ _ fun e he => (mem_upsertAssoc_cases he).elim
    (fun h1 => by rw [h1]) (fun he' => Nat.le_of_succ_le (hInv e he'))
private theorem fuelSharp_of_eval {Node : Type} [DecidableEq Node] [FinEnum Node]
    {eSig : PortSig} {nSig : Node → PortSig} {sys : TypedSystem eSig nSig} {z : List Bool}
    {f₁ f₂ : ℕ} (h₁ : (run sys z f₁).eval = PMF.pure none)
    (h₂ : (run sys z f₂).eval = PMF.pure (some true)) :
    (run sys z f₁).eval = PMF.pure none ∧ (run sys z f₂).eval = PMF.pure (some true) ∧
      Game.advantage (typedPushGame sys z f₁) (typedPushGame sys z f₂) = 1 :=
  ⟨h₁, h₂, by simp only [typedPushGame, TypedPush.eval_exec, h₁, h₂, PMF.pure_map, Option.getD_none,
    Option.getD_some, Game.advantage_pure_false_left, Game.succProbability_pure_true]⟩

section FuelSharpness
variable {n : ℕ} [NeZero n] (S : WordSignatureScheme) (rounds : ℕ) (cap msgCap : ℕ → ℕ)

/-- Exact real-side fuel sharpness at `ucPullBridgeFuel bZ 1 = 4 * bZ + 1`. -/
theorem multiSyncSigFuelEnv_real_typedPush_fuel_sharp (C : Finset (Fin n)) (κ bZ : ℕ)
    (z : List Bool) {fuel₁ fuel₂ : ℕ} (h₁ : fuel₁ < ucPullBridgeFuel bZ 1)
    (h₂ : ucPullBridgeFuel bZ 1 ≤ fuel₂) :
    let sys := ucTypedPushSystem (multiSyncSigProtocol S n rounds cap msgCap)
      (dummyAdversary n _ _) C (multiSyncSigFuelEnv n bZ) κ
    (run sys z fuel₁).eval = PMF.pure none ∧ (run sys z fuel₂).eval = PMF.pure (some true) ∧
      Game.advantage (typedPushGame sys z fuel₁) (typedPushGame sys z fuel₂) = 1 :=
  fuelSharp_of_eval (advQueryLoop_run_none (multiSyncSigProtocol S n rounds cap msgCap)
      (dummyAdversary n _ _) C κ bZ 1 fuel₁ (fun j => .inr (.inr (.inr (⟨j, 0⟩, .advanceRound)))) z
      (fun _ _ => True) (fun _ _ => trivial)
      (fun _ _ _ _ => .query _ (fun r => Pure.pure (r, ())) 0 (fun r => .pure r () trivial)) h₁)
    ((eval_run_ucTypedPushSystem (multiSyncSigProtocol S n rounds cap msgCap) (dummyAdversary n _ _)
      C (multiSyncSigFuelEnv n bZ) κ z
      ((isQueryBounded_multiSyncSigFuelEnv bZ κ z).of_le fun q => by cases q <;> simp)
      (Machine.isExtQueryBounded_id _) h₂).trans
      ((congrArg (PMF.map some) (eval_exec_advQueryLoop _ _ C κ z bZ _)).trans (PMF.pure_map ..)))

/-- Exact ideal-simulator fuel sharpness at `ucPullBridgeFuel bZ (n + 1)` (`C = Finset.univ`,
`1 ≤ rounds`, `bZ ≤ cap κ`). -/
theorem multiSyncSigFuelEnv_sim_typedPush_fuel_sharp {rounds : ℕ} (hr : 1 ≤ rounds) {κ bZ : ℕ}
    (hcap : bZ ≤ cap κ) (z : List Bool) {fuel₁ fuel₂ : ℕ}
    (h₁ : fuel₁ < ucPullBridgeFuel bZ (n + 1)) (h₂ : ucPullBridgeFuel bZ (n + 1) ≤ fuel₂) :
    let sys := ucTypedPushSystem (fMultiSyncSigWord n rounds cap msgCap).toProtocol
      (multiSyncSigSim S n rounds cap) Finset.univ (multiSyncSigFuelEnv n bZ) κ
    (run sys z fuel₁).eval = PMF.pure none ∧ (run sys z fuel₂).eval = PMF.pure (some true) ∧
      Game.advantage (typedPushGame sys z fuel₁) (typedPushGame sys z fuel₂) = 1 :=
  fuelSharp_of_eval (advQueryLoop_run_none (fMultiSyncSigWord n rounds cap msgCap).toProtocol
      (multiSyncSigSim S n rounds cap) Finset.univ κ bZ (n + 1) fuel₁
      (fun j => .inr (.inr (.inr (⟨j, 0⟩, .advanceRound)))) z
      (fun j sS => ∀ e ∈ sS.sessions, j ≤ e.1.sid) (fun sS hsS => by
        dsimp only [multiSyncSigSim] at hsS
        supp_cases hsS with ⟨_, _, rfl⟩
        exact fun _ he => nomatch he)
      (fun j sS hj hInv => minExtQueriesInv_sim_advance S hr hcap hj sS hInv) h₁)
    ((eval_run_ucTypedPushSystem_multiSyncSigSim S rounds cap msgCap Finset.univ
      (multiSyncSigFuelEnv n bZ) κ z
      ((isQueryBounded_multiSyncSigFuelEnv bZ κ z).of_le fun q => by cases q <;> simp) (by
        have hfac : multiSyncSigSimQueryFactor n (cap κ) rounds Finset.univ ≤ n + 1 := by
          simp only [multiSyncSigSimQueryFactor, multiSyncSigSimZeroBound]
          split_ifs <;> omega
        simp only [ucPullBridgeFuel] at h₂ ⊢
        nlinarith)).trans
      ((congrArg (PMF.map some) (eval_exec_advQueryLoop _ _ Finset.univ κ z bZ _)).trans
        (PMF.pure_map ..)))

/-- Real-vs-simulator fuel-gap separation: at `C = Finset.univ` (`0` pull error), any
`ucPullBridgeFuel bZ 1 ≤ fuelR` vs `fuelI < ucPullBridgeFuel bZ (n + 1)` gives advantage `1`. -/
theorem advantage_multiSyncSigFuelEnv_real_vs_sim_eq_one {rounds : ℕ} (hr : 1 ≤ rounds)
    {κ bZ fuelR fuelI : ℕ} (hcap : bZ ≤ cap κ) (z : List Bool)
    (hfR : ucPullBridgeFuel bZ 1 ≤ fuelR) (hfI : fuelI < ucPullBridgeFuel bZ (n + 1)) :
    Game.advantage
      (typedPushGame (ucTypedPushSystem (multiSyncSigProtocol S n rounds cap msgCap)
        (dummyAdversary n _ _) Finset.univ (multiSyncSigFuelEnv n bZ) κ) z fuelR)
      (typedPushGame (ucTypedPushSystem (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (multiSyncSigSim S n rounds cap) Finset.univ (multiSyncSigFuelEnv n bZ) κ) z fuelI) =
      1 := by
  have ⟨_, hreal, _⟩ := multiSyncSigFuelEnv_real_typedPush_fuel_sharp (n := n) S rounds cap msgCap
    Finset.univ κ bZ z (fuel₁ := 0) (Nat.succ_pos _) hfR
  have ⟨hlt, _, _⟩ := multiSyncSigFuelEnv_sim_typedPush_fuel_sharp (n := n) S cap msgCap hr hcap z
    hfI le_rfl
  simp only [typedPushGame, TypedPush.eval_exec, hreal, hlt, PMF.pure_map, Option.getD_some,
    Option.getD_none, Game.advantage_pure_false, Game.succProbability_pure_true]
end FuelSharpness

/-! ### 5. Closed non-vacuous inline examples -/
private def aaSig : WordSignatureScheme :=
  ⟨fun _ => pure ([], []), fun _ _ => pure [], fun _ _ _ => true,
    (ComputableInPolyTime.const ([], [])).isPPTOn, (ComputableInPolyTime.const []).isPPTOn,
    ComputableInPolyTime.const true, fun _ _ _ _ _ _ _ => rfl⟩

private example :
    multiSyncSigSimQueryFactor 2 2 1 (Finset.univ : Finset (Fin 2)) = 3 ∧
      (run (ucTypedPushSystem (fMultiSyncSigWord 2 1 (fun _ => 2) (fun _ => 0)).toProtocol
        (multiSyncSigSim aaSig 2 1 (fun _ => 2)) Finset.univ (multiSyncSigFuelEnv 2 2) 0) []
        17).eval none = 0 ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame (multiSyncSigProtocol aaSig 2 1 (fun _ => 2) (fun _ => 0))
          (dummyAdversary 2 _ _) (fun _ _ => 9))
        (ucTypedPushGame (fMultiSyncSigWord 2 1 (fun _ => 2) (fun _ => 0)).toProtocol
          (multiSyncSigSim aaSig 2 1 (fun _ => 2)) (fun _ _ => 17))
        (fun κ (_ : ℕ) t => t.corrupted = Finset.univ ∧
          ProbOracleComp.IsQueryBounded (t.env κ t.aux) 2) (fun _ _ => 0) :=
  ⟨by decide, eval_run_ucTypedPushSystem_multiSyncSigSim_none_eq_zero aaSig 1 _ _ Finset.univ
      (multiSyncSigFuelEnv 2 2) 0 []
      ((isQueryBounded_multiSyncSigFuelEnv 2 0 []).of_le fun q => by cases q <;> simp) (by decide),
    multiSyncSig_exact_dummy_typedPush_indistinguishableWithin aaSig 1 _ _ (bZ := fun _ _ => 2)
      (fun _ _ _ h => .inr (.inr (.inr h.1))) (fun _ _ _ h => h.2) (fun _ _ _ _ => by decide)
      (fun _ _ _ _ => by simp [multiSyncSigSimQueryFactor, ucPullBridgeFuel])⟩

private example :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
      (multiSyncSigProtocol aaSig 2 1 (fun _ => 2) (fun _ => 0)) (dummyAdversary 2 _ _)
      ({1} : Finset (Fin 2)) (fun _ _ => pure true) κ) z 1) ∧
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
      (fMultiSyncSigWord 2 1 (fun _ => 2) (fun _ => 0)).toProtocol
      (compSim (multiSyncSigSim aaSig 2 1 (fun _ => 2)) (dummyAdversary 2 _ _))
      ({1} : Finset (Fin 2)) (fun _ _ => pure true) κ) z 1) := by
  have hZ : (multiSyncSigExecCutSource 2 (multiSyncSigRealNetPort 2)).Tests
      (multiSyncSigPartyPort 2) (multiSyncSigRealNetPort 2) (dummyAdversary 2 _ _) ({1} : Finset _)
      (fun _ _ => pure true) :=
    ⟨WordInterface.isOraclePPTOn_lowerWith_pure _ (.const true),
      ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩⟩
  exact ⟨isPPT_real_exec_multiSyncSig_execCut_typedPush aaSig 1 _ _ (.const 2) (.const 0)
      (multiSyncSigRealNetPort 2) {1} (fun _ => Machine.isExtQueryBounded_id _)
      hZ (bZ := fun _ _ => 0) (fun _ _ => .pure _ 0)
      (Adversary.isPPT_dummyAdversary 2 _) (steadyAdversaryAdmissible_dummy 2 _).requestCostBounded
      (fun _ _ => by decide),
    isPPT_ideal_exec_multiSyncSig_execCut_typedPush aaSig 1 _ _ (.const 2) (.const 0)
      (multiSyncSigRealNetPort 2) {1} (fun _ => Machine.isExtQueryBounded_id _)
      hZ (bZ := fun _ _ => 0) (fun _ _ => .pure _ 0)
      (Adversary.isPPT_dummyAdversary 2 _) (steadyAdversaryAdmissible_dummy 2 _).requestCostBounded
      (fun _ _ => by decide)⟩

private example :
    let rSys := ucTypedPushSystem (multiSyncSigProtocol aaSig 2 1 (fun _ => 2) (fun _ => 0))
      (dummyAdversary 2 _ _) Finset.univ (multiSyncSigFuelEnv 2 2) 0
    let iSys := ucTypedPushSystem (fMultiSyncSigWord 2 1 (fun _ => 2) (fun _ => 0)).toProtocol
      (multiSyncSigSim aaSig 2 1 (fun _ => 2)) Finset.univ (multiSyncSigFuelEnv 2 2) 0
    Game.advantage (typedPushGame rSys [] 8) (typedPushGame rSys [] 9) = 1 ∧
      Game.advantage (typedPushGame iSys [] 16) (typedPushGame iSys [] 17) = 1 ∧
      Game.advantage (typedPushGame rSys [] 9) (typedPushGame iSys [] 9) = 1 := by
  have ⟨_, _, hR⟩ := multiSyncSigFuelEnv_real_typedPush_fuel_sharp (n := 2) aaSig 1 (fun _ => 2)
    (fun _ => 0) Finset.univ 0 2 [] (fuel₁ := 8) (fuel₂ := 9) (by decide) (by decide)
  have ⟨_, _, hI⟩ := multiSyncSigFuelEnv_sim_typedPush_fuel_sharp (n := 2) aaSig (fun _ => 2)
    (fun _ => 0) (rounds := 1) le_rfl (κ := 0) (bZ := 2) le_rfl [] (fuel₁ := 16) (fuel₂ := 17)
    (by decide) (by decide)
  exact ⟨hR, hI, advantage_multiSyncSigFuelEnv_real_vs_sim_eq_one aaSig _ _ le_rfl le_rfl []
    (by decide) (by decide)⟩

end Cslib.Crypto.Protocols.UC
end
