/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.JointStateExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordTypedPush
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.JointState
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Potential
import CslibFrontier.Tactic.SuppCases

/-!
# Amortized Potential Budgets and Pull-to-Push Bridges for Joint-State `SyncSig`

Provides amortized external-query potential bounds (`extPotBound_jucMultiSyncSigSim`), inactive
query/call/sampling budgets, universal-state `IsExtQueryBounded` failure
(`not_isExtQueryBounded_jucMultiSyncSigSim`), pull-to-push distribution equivalences and
zero-timeout completion for `jucMultiSyncSigSim`, `compSim (jucMultiSyncSigSim ...) A`,
`hybridSim`, and `jointDemuxRelay`, and `ucUntagJointProto (pushMultiSession ...)` compatibility.
Reuses `UC.TypedPush.Potential` and `SyncSig.MultiWordTypedPush`.

Wrapper-only static-corruption embedding over fixed `m, n, rounds` and opaque `fMultiSyncNet`; no
equivalence with [CanettiRabin2003] or [Canetti2020] interactive Turing machines is claimed.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC.TypedPush
open DolevStrong (fMultiSyncSigWord)

/-! ### 1. Potential bounds, inactive budgets, and `IsExtQueryBounded` failure -/

section Budgets

private theorem isExtQueryBounded_reindexSim {n : ℕ} {Q₁ Q₂ R J₁ J₂ RJ : Type}
    (fQ : Q₁ → Q₂) (gJ : J₂ → J₁) {S : Adversary n Q₂ R J₂ RJ} {κ t : ℕ} {C : Finset (Fin n)}
    (hS : (S κ C).IsExtQueryBounded t) :
    (reindexSim fQ gJ S κ C).IsExtQueryBounded t := fun q st =>
  OracleComp.IsCostBoundedWithPotential.zero_iff.mp
    (extPotBound_simulate (pot := fun _ => 0)
      (OracleComp.IsCostBoundedWithPotential.zero_iff.mpr (hS (fQ q) st)))

private theorem isBounded_reindexSim {n : ℕ} {Q₁ Q₂ R J₁ J₂ RJ : Type}
    (fQ : Q₁ → Q₂) (gJ : J₂ → J₁) {S : Adversary n Q₂ R J₂ RJ} {κ t : ℕ} {C : Finset (Fin n)}
    (hS : (S κ C).IsBounded t) :
    (reindexSim fQ gJ S κ C).IsBounded t :=
  ⟨hS.1, fun q st => by
    dsimp only [reindexSim]
    exact ProbOracleComp.isQueryBounded_simulate_withSamples
      (fun j => OracleComp.IsCostBounded.query (Sum.inr (gJ j))) (hS.2 (fQ q) st)⟩

private theorem isExtQueryBounded_jointDemuxRelay {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut BackQ BackR : Type} (κ : ℕ) (C : Finset (Fin n)) :
    (jointDemuxRelay (m := m) (n := n) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (SubIn := SubIn) (SubOut := SubOut) (BackQ := BackQ) (BackR := BackR) κ C).IsExtQueryBounded
      1 := fun q s => by
  change ProbOracleComp.IsQueryBounded ((fun r => (r, s)) <$> queryNet (demuxNetQuery q)) 1
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)

private theorem jucMultiSyncSigSim_init_pot {m n rounds : ℕ} [NeZero m]
    (S : WordSignatureScheme) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (sA : (jucMultiSyncSigSim S m n rounds cap κ C).State)
    (hsA : sA ∈ (jucMultiSyncSigSim S m n rounds cap κ C).init.eval.support) :
    multiSyncSigSimPot (m * cap κ) rounds sA = 0 := by
  dsimp only [jucMultiSyncSigSim, reindexSim, multiSyncSigSim] at hsA
  supp_cases hsA with ⟨_, _, rfl⟩
  simp only [multiSyncSigSimPot, MultiSyncSigSimState.bufferedCount, List.map_nil, List.sum_nil,
    ite_self]

/-- Amortized external-query potential bound for one activation of `jucMultiSyncSigSim` (matching
`multiSyncSigSim` at session cap `m * cap κ`, with no extra factor from packing/unpacking). -/
theorem extPotBound_jucMultiSyncSigSim {m n rounds : ℕ} [NeZero m] (S : WordSignatureScheme)
    (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) (q : JucMultiSyncSigRealQ m n)
    (st : MultiSyncSigSimState S n κ) :
    ExtPotBound (multiSyncSigSimPot (m * cap κ) rounds)
      (((jucMultiSyncSigSim S m n rounds cap κ C).handle q).run st)
      (multiSyncSigSimQueryFactor n (m * cap κ) rounds C +
        multiSyncSigSimPot (m * cap κ) rounds st) :=
  extPotBound_simulate (I₂ := netSpec (JucMultiSyncSigIdealQ m n) (SyncSigIdealR n))
    (g := jucUnpackMultiIdealQ m)
    (extPotBound_multiSyncSigSim S n rounds (fun k => m * cap k) κ C (jucPackMultiRealQ m q) st)

/-- Uniform external-query bound for `jucMultiSyncSigSim` in the inactive regime
(`n = 0 ∨ cap κ = 0 ∨ rounds = 0`). -/
theorem isExtQueryBounded_jucMultiSyncSigSim_of_inactive {m n rounds : ℕ} [NeZero m]
    (S : WordSignatureScheme) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (hin : n = 0 ∨ cap κ = 0 ∨ rounds = 0) :
    (jucMultiSyncSigSim S m n rounds cap κ C).IsExtQueryBounded
      (multiSyncSigSimZeroBound n (m * cap κ) C) :=
  isExtQueryBounded_reindexSim (jucPackMultiRealQ m) (jucUnpackMultiIdealQ m)
    (isExtQueryBounded_multiSyncSigSim_of_inactive S rounds (fun k => m * cap k) κ C
      (by rcases hin with h | h | h <;> simp [h]))

/-- Uniform total-call bound for `jucMultiSyncSigSim` in the inactive regime. -/
theorem isBounded_jucMultiSyncSigSim_of_inactive {m n rounds : ℕ} [NeZero m]
    (S : WordSignatureScheme) (cap : ℕ → ℕ) (κ qK : ℕ) (C : Finset (Fin n))
    (hin : n = 0 ∨ cap κ = 0 ∨ rounds = 0) (hK : OracleComp.IsQueryBounded (S.keyGen κ) qK) :
    (jucMultiSyncSigSim S m n rounds cap κ C).IsBounded
      (max ((n - C.card) * qK) (multiSyncSigSimZeroBound n (m * cap κ) C)) :=
  isBounded_reindexSim (jucPackMultiRealQ m) (jucUnpackMultiIdealQ m)
    (isBounded_multiSyncSigSim_of_inactive S rounds (fun k => m * cap k) κ qK C
      (by rcases hin with h | h | h <;> simp [h]) hK)

/-- Concrete reachable-run sampling-call budget for `jucMultiSyncSigSim` in the inactive regime. -/
theorem isQueryBounded_run_jucMultiSyncSigSim_of_inactive {m n rounds : ℕ} [NeZero m]
    (S : WordSignatureScheme) (cap msgCap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : JucMultiSyncSigEnv m n (JucMultiSyncSigRealQ m n) (SyncSigRealR n))
    {κ qK tZ : ℕ} (hin : n = 0 ∨ cap κ = 0 ∨ rounds = 0)
    (hK : OracleComp.IsQueryBounded (S.keyGen κ) qK) {z : List Bool}
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    let b := max ((n - C.card) * qK) (multiSyncSigSimZeroBound n (m * cap κ) C)
    (run (ucTypedPushSystem
      ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
      (jucMultiSyncSigSim S m n rounds cap) C Z κ) z fuel).IsQueryBounded
      (b + fuel * max tZ b) := by
  intro b
  simpa only [Nat.add_zero, Nat.max_zero] using isQueryBounded_run_ucTypedPushSystem
    (π := ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol)
    ⟨.pure _ 0, fun q s => by
      rcases q with ⟨i, req⟩ | req <;>
        cases h : s.sessions req.ssid <;>
        dsimp only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession,
          lazySessionStep, fMultiSyncSigWord, StateT.run, liftM, monadLift, StateT.lift] <;>
        simp only [h, bind_pure_comp, map_pure] <;>
        exact .pure _ 0⟩
    (isBounded_jucMultiSyncSigSim_of_inactive S cap κ qK C hin hK) hZ fuel

private def jucUnpackMultiRealQ {n : ℕ} (m : ℕ) [NeZero m] :
    MultiSyncSigRealQ n → JucMultiSyncSigRealQ m n
  | .inl (i, (k, x)) =>
    let p := jucUnpackSid m k
    .inl (i, ⟨p.1, (p.2, x)⟩)
  | .inr nq =>
    let e := multiSyncSigFullNetQEquiv n nq
    let p := jucUnpackSid m e.1
    .inr ⟨p.1, (multiSyncSigFullNetQEquiv n).symm (p.2, e.2)⟩

private theorem jucPackMultiRealQ_unpack {m n : ℕ} [NeZero m] (q : MultiSyncSigRealQ n) :
    jucPackMultiRealQ m (jucUnpackMultiRealQ m q) = q := by
  rcases q with ⟨i, ⟨k, x⟩⟩ | nq
  · exact congrArg (fun k' => Sum.inl (i, (k', x))) (jucPackSid_unpack k)
  · simp only [jucPackMultiRealQ, jucUnpackMultiRealQ, jucPackMultiNetQ, Sum.map_inr,
      Equiv.apply_symm_apply, jucPackSid_unpack, Prod.mk.eta, Equiv.symm_apply_apply]

/-- No fixed `B` bounds `jucMultiSyncSigSim`'s external queries over all states when `m ≥ 1`,
`n ≥ 1`, `rounds ≥ 1`, and `cap κ ≥ 1` (hence `¬ Machine.IsBounded B`). -/
theorem not_isExtQueryBounded_jucMultiSyncSigSim {m n rounds : ℕ} [NeZero m]
    (S : WordSignatureScheme) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (hn : 1 ≤ n) (hr : 1 ≤ rounds) (hc : 1 ≤ cap κ) (B : ℕ) :
    ¬ (jucMultiSyncSigSim S m n rounds cap κ C).IsExtQueryBounded B := fun hb => by
  have hm : 1 ≤ m := NeZero.pos m
  have hmc : 1 ≤ m * cap κ := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨q, st, -, hnot⟩ := exists_not_isQueryBounded_multiSyncSigSim_handle S C hn hr
    (cap := fun k => m * cap k) (κ := κ) hmc B
  have hq := (hb (jucUnpackMultiRealQ m q) st).mono (Nat.le_add_left B n)
  have hback := ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0)
    (cost := fun _ : JucMultiSyncSigIdealQ m n => 1) (cost' := fun _ => 1)
    (handler := fun iq => queryNet (jucPackMultiIdealQ m iq))
    (fun _ => OracleComp.IsCostBounded.query _) hq
  dsimp only [jucMultiSyncSigSim, reindexSim, StateT.run] at hback
  rw [jucPackMultiRealQ_unpack] at hback
  have hid : ∀ {α : Type} (p : ProbOracleComp (netSpec (MultiSyncSigIdealQ n) (SyncSigIdealR n))
      α), ProbOracleComp.simulate (fun j => queryNet (jucPackMultiIdealQ m j))
        (ProbOracleComp.simulate (fun j => queryNet (jucUnpackMultiIdealQ m j)) p) = p := by
    intro α p
    induction p using ProbOracleComp.induction with
    | pure _ => rfl
    | sample_bind _ _ ih =>
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ih]
    | query_bind j cont ih =>
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, queryNet]
      cases j with
      | inl x =>
        rw [jucPackMultiIdealQ_unpack (.inl x)]
        congr 1; funext a; exact ih a
      | inr x =>
        rw [jucPackMultiIdealQ_unpack (.inr x)]
        congr 1; funext a; exact ih a
  exact hnot (hid (((multiSyncSigSim S n rounds (fun k => m * cap k) κ C).handle q).run st) ▸
    hback)

end Budgets

/-! ### 2. Pull-to-push bridge equations, `pushMultiSession`, and completion -/

section Bridge

variable {m n : ℕ} [NeZero m] (S : WordSignatureScheme) (rounds : ℕ) (cap msgCap : ℕ → ℕ)
  (C : Finset (Fin n))

/-- Amortized pull-to-push `run` equivalence for `jucMultiSyncSigSim`. -/
theorem eval_run_ucTypedPushSystem_jucMultiSyncSigSim
    (Z : JucMultiSyncSigEnv m n (JucMultiSyncSigRealQ m n) (SyncSigRealR n))
    (κ : ℕ) (z : List Bool) {bZ fuel : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuel : ucPullBridgeFuel bZ (multiSyncSigSimQueryFactor n (m * cap κ) rounds C) ≤ fuel) :
    (run (ucTypedPushSystem
        ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
        (jucMultiSyncSigSim S m n rounds cap) C Z κ) z fuel).eval =
      (UC.exec ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
        (jucMultiSyncSigSim S m n rounds cap) C Z κ z).eval.map some :=
  eval_run_ucTypedPushSystem_of_pot _ _ C Z κ z hZ (jucMultiSyncSigSim_init_pot S cap κ C)
    (extPotBound_jucMultiSyncSigSim S cap κ C) hfuel

/-- Amortized pull-to-push `exec` equivalence for `jucMultiSyncSigSim`. -/
theorem eval_exec_ucTypedPushSystem_jucMultiSyncSigSim
    (Z : JucMultiSyncSigEnv m n (JucMultiSyncSigRealQ m n) (SyncSigRealR n))
    (κ : ℕ) (z : List Bool) {bZ fuel : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuel : ucPullBridgeFuel bZ (multiSyncSigSimQueryFactor n (m * cap κ) rounds C) ≤ fuel) :
    (TypedPush.exec (ucTypedPushSystem
        ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
        (jucMultiSyncSigSim S m n rounds cap) C Z κ) z fuel).eval =
      (UC.exec ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
        (jucMultiSyncSigSim S m n rounds cap) C Z κ z).eval :=
  eval_exec_ucTypedPushSystem_of_pot _ _ C Z κ z hZ (jucMultiSyncSigSim_init_pot S cap κ C)
    (extPotBound_jucMultiSyncSigSim S cap κ C) hfuel

/-- Zero timeout probability for `jucMultiSyncSigSim` at amortized fuel. -/
theorem eval_run_ucTypedPushSystem_jucMultiSyncSigSim_none_eq_zero
    (Z : JucMultiSyncSigEnv m n (JucMultiSyncSigRealQ m n) (SyncSigRealR n))
    (κ : ℕ) (z : List Bool) {bZ fuel : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuel : ucPullBridgeFuel bZ (multiSyncSigSimQueryFactor n (m * cap κ) rounds C) ≤ fuel) :
    (run (ucTypedPushSystem
        ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
        (jucMultiSyncSigSim S m n rounds cap) C Z κ) z fuel).eval none = 0 :=
  eval_run_ucTypedPushSystem_of_pot_none_eq_zero _ _ C Z κ z hZ
    (jucMultiSyncSigSim_init_pot S cap κ C) (extPotBound_jucMultiSyncSigSim S cap κ C) hfuel

section CompSimSub

variable {AdvQ AdvR : Type} (A : JucMultiSyncSigAdv m n AdvQ AdvR)
  (Z : JucMultiSyncSigEnv m n AdvQ AdvR) (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
  (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
  (hfuel : ucPullBridgeFuel bZ (tA * multiSyncSigSimQueryFactor n (m * cap κ) rounds C) ≤ fuel)
include hZ hA hfuel

omit hZ hA hfuel in
private theorem compSim_jucSim_init_pot
    (s : (compSim (jucMultiSyncSigSim S m n rounds cap) A κ C).State)
    (hs : s ∈ (compSim (jucMultiSyncSigSim S m n rounds cap) A κ C).init.eval.support) :
    multiSyncSigSimPot (m * cap κ) rounds s.2 = 0 := by
  dsimp only [compSim, Machine.comp] at hs
  supp_cases hs with ⟨sS, hsS, _, _, heq⟩
  exact (Prod.mk.inj heq).2 ▸ jucMultiSyncSigSim_init_pot S cap κ C sS hsS

/-- Amortized pull-to-push `run` equivalence for `compSim (jucMultiSyncSigSim ...) A`. -/
theorem eval_run_ucTypedPushSystem_compSim_jucMultiSyncSigSim :
    (run (ucTypedPushSystem
        ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
        (compSim (jucMultiSyncSigSim S m n rounds cap) A) C Z κ) z fuel).eval =
      (UC.exec ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
        (compSim (jucMultiSyncSigSim S m n rounds cap) A) C Z κ z).eval.map some :=
  eval_run_ucTypedPushSystem_of_pot _ _ C Z κ z hZ (compSim_jucSim_init_pot S rounds cap C A κ)
    (fun q ⟨sA, sS⟩ => extPotBound_comp (jucMultiSyncSigSim S m n rounds cap κ C)
      (extPotBound_jucMultiSyncSigSim S cap κ C) (hA q sA) sS) hfuel

/-- Amortized pull-to-push `exec` equivalence for `compSim (jucMultiSyncSigSim ...) A`. -/
theorem eval_exec_ucTypedPushSystem_compSim_jucMultiSyncSigSim :
    (TypedPush.exec (ucTypedPushSystem
        ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
        (compSim (jucMultiSyncSigSim S m n rounds cap) A) C Z κ) z fuel).eval =
      (UC.exec ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
        (compSim (jucMultiSyncSigSim S m n rounds cap) A) C Z κ z).eval :=
  eval_exec_ucTypedPushSystem_of_pot _ _ C Z κ z hZ (compSim_jucSim_init_pot S rounds cap C A κ)
    (fun q ⟨sA, sS⟩ => extPotBound_comp (jucMultiSyncSigSim S m n rounds cap κ C)
      (extPotBound_jucMultiSyncSigSim S cap κ C) (hA q sA) sS) hfuel

/-- Zero timeout probability for `compSim (jucMultiSyncSigSim ...) A` at amortized fuel. -/
theorem eval_run_ucTypedPushSystem_compSim_jucMultiSyncSigSim_none_eq_zero :
    (run (ucTypedPushSystem
        ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
        (compSim (jucMultiSyncSigSim S m n rounds cap) A) C Z κ) z fuel).eval none = 0 :=
  eval_run_ucTypedPushSystem_of_pot_none_eq_zero _ _ C Z κ z hZ
    (compSim_jucSim_init_pot S rounds cap C A κ)
    (fun q ⟨sA, sS⟩ => extPotBound_comp (jucMultiSyncSigSim S m n rounds cap κ C)
      (extPotBound_jucMultiSyncSigSim S cap κ C) (hA q sA) sS) hfuel

/-- Exact `run` compatibility connecting `ucUntagJointProto (pushMultiSession (Fin m)
(ucProtoComp fMultiSyncSigWord.toProtocol))` directly to pull-model `UC.exec` (via
`ucTypedPushSystem`). -/
theorem eval_run_jucMultiSyncSig_pushMultiSession_eq :
    (run (execSystem
      (ucUntagJointProto (pushMultiSession (Fin m)
        (ucProtoComp (fMultiSyncSigWord n rounds cap msgCap).toProtocol κ C)))
      (ucAdvComp (compSim (jucMultiSyncSigSim S m n rounds cap) A) κ C)
      (ucEnvComp Z κ)) z fuel).eval =
      (UC.exec ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
        (compSim (jucMultiSyncSigSim S m n rounds cap) A) C Z κ z).eval.map some :=
  (eval_run_execSystem_ucUntagJointProto_pushMultiSession
    (fMultiSyncSigWord n rounds cap msgCap) κ C _ _ z fuel).trans
    (eval_run_ucTypedPushSystem_compSim_jucMultiSyncSigSim S rounds cap msgCap C A Z κ z hZ hA
      hfuel)

end CompSimSub

section ComposeBridge

variable {In Out NetQ NetR AdvQ AdvR : Type}
  (A : JucMultiSyncSigComposeAdv m n In Out NetQ NetR AdvQ AdvR)
  (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}

private theorem compSim_hybridJuc_init_pot
    (s : (compSim (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (jucMultiSyncSigSim S m n rounds cap)) A κ C).State)
    (hs : s ∈ (compSim (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (jucMultiSyncSigSim S m n rounds cap)) A κ C).init.eval.support) :
    multiSyncSigSimPot (m * cap κ) rounds s.2 = 0 := by
  dsimp only [compSim, Machine.comp, hybridSim, hybridSimMachine] at hs
  supp_cases hs with ⟨sS, hsS, _, _, heq⟩
  exact (Prod.mk.inj heq).2 ▸ jucMultiSyncSigSim_init_pot S cap κ C sS hsS

private theorem extPotBound_compSim_hybridJuc
    (hA : (A κ C).IsExtQueryBounded tA)
    (q : AdvQ)
    (s : (compSim (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (jucMultiSyncSigSim S m n rounds cap)) A κ C).State) :
    ExtPotBound (fun st => multiSyncSigSimPot (m * cap κ) rounds st.2)
      (((compSim (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (jucMultiSyncSigSim S m n rounds cap)) A κ C).handle q).run s)
      (tA * max 1 (multiSyncSigSimQueryFactor n (m * cap κ) rounds C) +
        multiSyncSigSimPot (m * cap κ) rounds s.2) :=
  extPotBound_comp
    (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (jucMultiSyncSigSim S m n rounds cap) κ C)
    (extPotBound_hybridSim (extPotBound_jucMultiSyncSigSim S cap κ C)) (hA q s.1) s.2

private theorem compSim_demux_hybridJuc_init_pot
    (s : (compSim jointDemuxRelay (compSim (hybridSim (In := In) (Out := Out) (NetQ := NetQ)
      (NetR := NetR) (jucMultiSyncSigSim S m n rounds cap)) A) κ C).State)
    (hs : s ∈ (compSim jointDemuxRelay (compSim (hybridSim (In := In) (Out := Out) (NetQ := NetQ)
      (NetR := NetR) (jucMultiSyncSigSim S m n rounds cap)) A) κ C).init.eval.support) :
    multiSyncSigSimPot (m * cap κ) rounds s.1.2 = 0 := by
  dsimp only [compSim, Machine.comp] at hs
  supp_cases hs with ⟨_, _, sB, ⟨sH, hsH, _, _, rfl⟩, heq⟩
  exact (congrArg (fun x => multiSyncSigSimPot (m * cap κ) rounds x.1.2) heq).trans
    (jucMultiSyncSigSim_init_pot S cap κ C sH hsH)

private theorem extPotBound_compSim_demux_hybridJuc
    (hA : (A κ C).IsExtQueryBounded tA) (q : AdvQ)
    (s : (compSim jointDemuxRelay (compSim (hybridSim (In := In) (Out := Out) (NetQ := NetQ)
      (NetR := NetR) (jucMultiSyncSigSim S m n rounds cap)) A) κ C).State) :
    ExtPotBound (fun st => multiSyncSigSimPot (m * cap κ) rounds st.1.2)
      (((compSim jointDemuxRelay (compSim (hybridSim (In := In) (Out := Out) (NetQ := NetQ)
        (NetR := NetR) (jucMultiSyncSigSim S m n rounds cap)) A) κ C).handle q).run s)
      (tA * max 1 (multiSyncSigSimQueryFactor n (m * cap κ) rounds C) +
        multiSyncSigSimPot (m * cap κ) rounds s.1.2) :=
  extPotBound_comp_one (jointDemuxRelay κ C) (isExtQueryBounded_jointDemuxRelay κ C)
    (extPotBound_compSim_hybridJuc S rounds cap C A κ hA q s.1) s.2

section WithComposeFuel

variable (ρ : JucMultiSyncSigHybrid m n In Out NetQ NetR)
  (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
  (hfuel : ucPullBridgeFuel bZ (tA * max 1 (multiSyncSigSimQueryFactor n (m * cap κ) rounds C))
    ≤ fuel)
include hZ hA hfuel

/-- Amortized pull-to-push `run` equivalence for `compose ρ.toJoint (fMultiSyncSigWord
...).multiSession` with `compSim (hybridSim (jucMultiSyncSigSim ...)) A`. -/
theorem eval_run_ucTypedPushSystem_hybridSim_jucMultiSyncSigSim :
    (run (ucTypedPushSystem (compose ρ.toJoint
        ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol)
        (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A) C Z κ) z fuel).eval =
      (UC.exec (compose ρ.toJoint
        ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol)
        (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A) C Z κ z).eval.map some :=
  eval_run_ucTypedPushSystem_of_pot _ _ C Z κ z hZ
    (compSim_hybridJuc_init_pot S rounds cap C A κ)
    (extPotBound_compSim_hybridJuc S rounds cap C A κ hA) hfuel

/-- Amortized pull-to-push `exec` equivalence for `compose ρ.toJoint (fMultiSyncSigWord
...).multiSession` with `compSim (hybridSim (jucMultiSyncSigSim ...)) A`. -/
theorem eval_exec_ucTypedPushSystem_hybridSim_jucMultiSyncSigSim :
    (TypedPush.exec (ucTypedPushSystem (compose ρ.toJoint
        ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol)
        (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A) C Z κ) z fuel).eval =
      (UC.exec (compose ρ.toJoint
        ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol)
        (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A) C Z κ z).eval :=
  eval_exec_ucTypedPushSystem_of_pot _ _ C Z κ z hZ
    (compSim_hybridJuc_init_pot S rounds cap C A κ)
    (extPotBound_compSim_hybridJuc S rounds cap C A κ hA) hfuel

/-- Zero timeout probability for `compose ρ.toJoint (fMultiSyncSigWord ...).multiSession` with
`compSim (hybridSim (jucMultiSyncSigSim ...)) A`. -/
theorem eval_run_ucTypedPushSystem_hybridSim_jucMultiSyncSigSim_none_eq_zero :
    (run (ucTypedPushSystem (compose ρ.toJoint
        ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol)
        (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A) C Z κ) z fuel).eval none =
      0 :=
  eval_run_ucTypedPushSystem_of_pot_none_eq_zero _ _ C Z κ z hZ
    (compSim_hybridJuc_init_pot S rounds cap C A κ)
    (extPotBound_compSim_hybridJuc S rounds cap C A κ hA) hfuel

/-- Amortized pull-to-push `run` equivalence for `composeMulti ρ (fMultiSyncSigWord ...)` with
`compSim jointDemuxRelay (compSim (hybridSim (jucMultiSyncSigSim ...)) A)`. -/
theorem eval_run_ucTypedPushSystem_composeMulti_jucMultiSyncSigSim :
    (run (ucTypedPushSystem (composeMulti ρ (fMultiSyncSigWord n rounds cap msgCap).toProtocol)
        (compSim jointDemuxRelay (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A))
        C Z κ) z fuel).eval =
      (UC.exec (composeMulti ρ (fMultiSyncSigWord n rounds cap msgCap).toProtocol)
        (compSim jointDemuxRelay (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A))
        C Z κ z).eval.map some :=
  eval_run_ucTypedPushSystem_of_pot _ _ C Z κ z hZ
    (compSim_demux_hybridJuc_init_pot S rounds cap C A κ)
    (extPotBound_compSim_demux_hybridJuc S rounds cap C A κ hA) hfuel

/-- Amortized pull-to-push `exec` equivalence for `composeMulti ρ (fMultiSyncSigWord ...)` with
`compSim jointDemuxRelay (compSim (hybridSim (jucMultiSyncSigSim ...)) A)`. -/
theorem eval_exec_ucTypedPushSystem_composeMulti_jucMultiSyncSigSim :
    (TypedPush.exec (ucTypedPushSystem
        (composeMulti ρ (fMultiSyncSigWord n rounds cap msgCap).toProtocol)
        (compSim jointDemuxRelay (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A))
        C Z κ) z fuel).eval =
      (UC.exec (composeMulti ρ (fMultiSyncSigWord n rounds cap msgCap).toProtocol)
        (compSim jointDemuxRelay (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A))
        C Z κ z).eval :=
  eval_exec_ucTypedPushSystem_of_pot _ _ C Z κ z hZ
    (compSim_demux_hybridJuc_init_pot S rounds cap C A κ)
    (extPotBound_compSim_demux_hybridJuc S rounds cap C A κ hA) hfuel

/-- Zero timeout probability for `composeMulti ρ (fMultiSyncSigWord ...)` with
`compSim jointDemuxRelay (compSim (hybridSim (jucMultiSyncSigSim ...)) A)`. -/
theorem eval_run_ucTypedPushSystem_composeMulti_jucMultiSyncSigSim_none_eq_zero :
    (run (ucTypedPushSystem (composeMulti ρ (fMultiSyncSigWord n rounds cap msgCap).toProtocol)
        (compSim jointDemuxRelay (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A))
        C Z κ) z fuel).eval none = 0 :=
  eval_run_ucTypedPushSystem_of_pot_none_eq_zero _ _ C Z κ z hZ
    (compSim_demux_hybridJuc_init_pot S rounds cap C A κ)
    (extPotBound_compSim_demux_hybridJuc S rounds cap C A κ hA) hfuel

end WithComposeFuel
end ComposeBridge
end Bridge

end Cslib.Crypto.Protocols.UC
end
