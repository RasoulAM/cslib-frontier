/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.JointStateExecCut.Subroutine
public import CslibFrontier.Crypto.Protocols.UC.PPT.JointStateExecCut.Steady
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.MultiSessionSim
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-capped joint-state UC composition for `SyncSig`

Instantiates `Computational.Profile.execCut` joint-state UC composition
(`CslibFrontier/Crypto/Protocols/UC/PPT/JointStateExecCut.lean` and
`CslibFrontier/Crypto/Protocols/UC/PPT/JointStateExecCut/Steady.lean`) on fixed-`m`-session
protocols compiled via `MultiHybridProtocol.toJoint` over one shared-key `multiSyncSigProtocol`
instance under `WordSignatureScheme.EUFCMA`:

1. **Composed `fMultiSyncSigWord` JUC realization (`jucMultiSyncSigProtocol`):**
   `jucMultiSyncSigCompose_execCut_admissible_witness`,
   `jucMultiSyncSigCompose_emulatesOn_execCut_admissible`, `execCap_jucMultiSyncSigHybrid_of_cost`,
   closed `IsPPT encBool` output laws (`isPPT_exec_jucMultiSyncSigCompose_of_cost`), concrete
   `(n - C.card)`-loss EUF-CMA bound (`advantage_jucMultiSyncSigCompose_le_eufCma`, factor `1` in
   `m` and `cap`) with `isOraclePPT_jucMultiSyncSigComposeCutForger`, exact `0`-error endpoints at
   `C = ∅` and `C = Finset.univ`, and zero-error `ConcreteEmulates` over
   `ConcreteProfile.ofPPTBudget` and `ConcreteProfile.ofRuntime` (not `ofFullRuntime`).
2. **Obstructions:** universal-state `¬ Machine.IsReplyBounded` for `fMultiSyncSigWord`,
   `fSyncSigWord.multiSessionProtocol`, `fMultiSyncSigWord.multiSessionProtocol`,
   `multiSyncSigProtocol`, `jucMultiSyncSigProtocol`, and `multiSyncSigSim`
   (for any `∃ k, 1 ≤ cap k`).

Model boundary: fixed `m, n ≥ 1`, fixed `rounds`, static corruption, pull-only, untagged-output
word-port UC over `fMultiSyncNet` (round-`0` rogue-key-capable PKI). No equivalence with ITM JUC
[CanettiRabin2003], ITM UC [Canetti2020], `Computational.Realizes`, or
`Computational.BoundedEmulation` is claimed.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open DolevStrong
  (MultiSyncSigIn MultiSyncSigBackQ MultiSyncSigWordState multiSyncSigInPort multiSyncSigPartyPort
    multiSyncSigBackPort multiSyncSigIdealNetPort fMultiSyncSigWord)
open scoped ENNReal NNReal

/-! ### 1. `toJoint` JUC composition over `fMultiSyncSigWord` (`jucMultiSyncSigProtocol`) -/

/-- Fixed-`m` parent hybrid protocol invoking `fMultiSyncSigWord`. -/
abbrev JucMultiSyncSigHybrid (m n : ℕ) (In Out NetQ NetR : Type) : Type 1 :=
  MultiHybridProtocol m n In Out NetQ NetR (MultiSyncSigIn n) (SyncSigOut n (List Bool))

/-- Outer real-world execution adversary for `compose ρ.toJoint (jucMultiSyncSigProtocol ...)`. -/
abbrev JucMultiSyncSigComposeAdv (m n : ℕ) (In Out NetQ NetR Q R : Type) : Type 1 :=
  ExecAdversary n In Out (NetQ ⊕ JucMultiSyncSigRealQ m n) (NetR ⊕ SyncSigRealR n) Q R

/-- Source profile for `compose ρ.toJoint (jucMultiSyncSigProtocol ...)`. -/
@[expose] def jucMultiSyncSigComposeSource {In Out NetQ NetR AdvQ AdvR : Type} (m n : ℕ)
    [NeZero m] [NeZero n] (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (control : WordPort AdvQ AdvR) :
    Computational.Profile n In Out (NetQ ⊕ JucMultiSyncSigRealQ m n)
      (NetR ⊕ SyncSigRealR n) AdvQ AdvR where
  network := WordPort.sum party (jointRealNetPort m n raw (multiSyncSigInPort n)
    (jucMultiSyncSigNetPort m n))
  adversary := SteadyAdversaryAdmissible (WordPort.sum party (jointRealNetPort m n raw
    (multiSyncSigInPort n) (jucMultiSyncSigNetPort m n))) control
  tester _ _ Z := HasPolyRequestCost party control Z

/-- `Profile.execCut` ideal target for `composeMulti ρ (fMultiSyncSigWord ...).toProtocol`. -/
@[expose] def jucMultiSyncSigComposeTarget {In Out NetQ NetR AdvQ AdvR : Type} (m n rounds : ℕ)
    [NeZero n] (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (cap msgCap : ℕ → ℕ) (ρ : JucMultiSyncSigHybrid m n In Out NetQ NetR)
    (control : WordPort AdvQ AdvR) :
    Computational.Profile n In Out (MultiNetQ m NetQ (MultiSyncSigIdealQ n))
      (NetR ⊕ SyncSigIdealR n) AdvQ AdvR :=
  Computational.Profile.execCut party
    (jointMultiNetPort m n raw (multiSyncSigInPort n) (multiSyncSigBackPort n)) control
    (composeMulti ρ (fMultiSyncSigWord n rounds cap msgCap).toProtocol)

section MultiCompose
variable {m n : ℕ} [NeZero m] [NeZero n] {In Out NetQ NetR AdvQ AdvR : Type}
  (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)

local notation "compRealNet" => WordPort.sum party (jointRealNetPort m n raw
  (multiSyncSigInPort n) (jucMultiSyncSigNetPort m n))
local notation "compHybNet" => WordPort.sum party (jointHybridNetPort m n raw
  (multiSyncSigInPort n) (multiSyncSigBackPort n))

/-- `dummyAdversary` is eligible for `jucMultiSyncSigComposeSource`. -/
theorem jucMultiSyncSigComposeSource_eligible_dummy :
    (jucMultiSyncSigComposeSource m n party raw compRealNet).Eligible compRealNet
      (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

private theorem hasPolyRequestCost_absorb_hybrid_jucMultiSim (S : WordSignatureScheme)
    (rounds : ℕ) (cap : ℕ → ℕ) (C : Finset (Fin n))
    {Z : Environment n In Out (RoutedNetQ n In (NetQ ⊕ JucMultiSyncSigRealQ m n))
      (RoutedNetR Out (NetR ⊕ SyncSigRealR n))} (hZ : HasPolyRequestCost party compRealNet Z) :
    HasPolyRequestCost party compHybNet
      (absorbAdversary C (hybridSim (jucMultiSyncSigSim S m n rounds cap)) Z) := by
  let gF := 16 * m + 10
  let mF := 24 * m + 15
  let mStep b := (n * (n + 4) + b * gF * (b * gF + 2 * n + 5) + 2) * ((b + 1) * mF + 1) * mF
  refine hasPolyRequestCost_absorb_of_growth party compHybNet compRealNet
    (hybridSim (jucMultiSyncSigSim S m n rounds cap)) (fun _ _ s => s.injectedSize)
    (fun _ _ _ hst => by
      supp_cases hst [hybridSim, hybridSimMachine, jucMultiSyncSigSim, reindexSim,
        multiSyncSigSim, ProbComp.eval_map] with ⟨_, -, rfl⟩
      rfl) gF mStep (by realize_ppt [mStep]) (fun b κ C' q st hst hq => ?_) C hZ
  have h1 (k : ℕ) (hk : k ≤ b) : k + 1 ≤ mStep b := by
    dsimp only [mStep, mF, gF]
    exact (show k + 1 ≤ (b + 1) * (24 * m + 15) + 1 by nlinarith).trans
      ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega)))
  have hstEq (q' : RoutedNetQ n In (NetQ ⊕ JucMultiSyncSigIdealQ m n))
      (rMap : RoutedNetR Out (NetR ⊕ SyncSigIdealR n) → RoutedNetR Out (NetR ⊕ SyncSigRealR n)) :
      ∀ y ∈ OracleComp.support ((fun r => (rMap r, st)) <$> queryNet q'), st = y.2 :=
    fun _ hy => (fun ⟨_, _, h⟩ => (Prod.mk.inj h).2) (OracleComp.mem_supportWith_map_iff.mp hy)
  rcases q with pq | nq | sq
  · exact ⟨((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query (Sum.inr (Sum.inl pq)))).mono
      (h1 _ hq), fun _ hy => hstEq _ _ _ hy ▸ Nat.le_add_right _ _⟩
  · exact ⟨((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (.query (Sum.inr (Sum.inr (Sum.inl nq))))).mono (h1 _ hq),
      fun _ hy => hstEq _ _ _ hy ▸ Nat.le_add_right _ _⟩
  · have hl : ((jucMultiSyncSigRealNetPort m n).query sq).length + 2 =
        ((compRealNet).query (.inr (.inr sq))).length := rfl
    refine ⟨(isCostBounded_liftSubNet party raw _ ((isCostBounded_jucMultiSyncSigSim S rounds cap κ
        C' sq st).bind fun a => .pure (Sum.inr (Sum.inr a.1), a.2) 0)).mono (by
          dsimp only [mStep, mF, gF] at hst ⊢
          rw [Nat.add_zero, Nat.mul_assoc]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right
            (Nat.add_le_add_left (Nat.mul_le_mul hst (by omega)) _) _) (by nlinarith)) (by omega)),
      fun y hy => ?_⟩
    simp only [hybridSim, hybridSimMachine, StateT.run, liftSubNet, OracleComp.support,
      OracleComp.supportWith_interpret] at hy
    obtain ⟨u, hu, hr⟩ := OracleComp.mem_supportWith_bind_iff.mp (show y ∈ OracleComp.support
        ((((jucMultiSyncSigSim S m n rounds cap κ C').handle sq).run st) >>=
          fun a => pure (Sum.inr (Sum.inr a.1), a.2)) from
      OracleComp.supportWith_mono (fun _ _ _ => Set.mem_univ _) _ hy)
    have h' : y.2 = u.2 := (Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hr)).2
    exact h' ▸ by
      dsimp only [gF]
      nlinarith [injectedSize_jucMultiSyncSigSim_step_le S rounds cap κ C' sq st u hu]

omit [NeZero m] in
private theorem protocolCap_composeMulti_fMultiSyncSigWord_of_cost (rounds : ℕ)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1) encBits
      (encFinite (Fin n))) {ρ : JucMultiSyncSigHybrid m n In Out NetQ NetR}
    (hρ : SteadyMultiHybrid party raw (multiSyncSigInPort n) ρ) {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) {Q R : Type}
    (A : ExecAdversary n In Out (MultiNetQ m NetQ (MultiSyncSigIdealQ n))
      (NetR ⊕ SyncSigIdealR n) Q R) (C : Finset (Fin n)) (Z : Environment n In Out Q R)
    (hZ : HasPolyRequestCost party (WordPort.sum party (jointMultiNetPort m n raw
      (multiSyncSigInPort n) (multiSyncSigBackPort n))) (absorbAdversary C A Z)) :
    Computational.ProtocolCap party (jointMultiNetPort m n raw (multiSyncSigInPort n)
      (multiSyncSigBackPort n)) (composeMulti ρ (fMultiSyncSigWord n rounds cap msgCap).toProtocol)
      A C Z :=
  ((composeFamily_isPPT_of_steady hρ.cert hρ.steady hρ.budget hρ.budget_poly hρ.sends
      (WordPort.computable_partyIndex (multiSyncSigInPort n))
      (fun _ => (DolevStrong.fMultiSyncSigWord_isPPT n rounds hcap hmsgCap).toProtocol)
    ).corruptRouter hparty).replyCapOn_of_cost C (absorbAdversary C A Z) hZ

section UncondCompose
variable {m n : ℕ} [NeZero m] (S : WordSignatureScheme) (rounds : ℕ) (cap msgCap : ℕ → ℕ)
  (ρ : JucMultiSyncSigHybrid m n In Out NetQ NetR)
  (A : JucMultiSyncSigComposeAdv m n In Out NetQ NetR AdvQ AdvR)

/-- Concrete `(n - C.card)`-loss EUF-CMA advantage bound for composed `jucMultiSyncSigProtocol`
(factor `1` in `m` and `cap`; arbitrary `ρ, cap, msgCap`, no `S.EUFCMA` or `IsPPT`). -/
theorem advantage_jucMultiSyncSigCompose_le_eufCma (C : Finset (Fin n))
    (Z : Environment n In Out AdvQ AdvR) (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
        (Computational.sampled (exec (compose ρ.toJoint
          (jucMultiSyncSigProtocol S m n rounds cap msgCap)) A C Z) draw κ)
        (Computational.sampled (exec (composeMulti ρ
          (fMultiSyncSigWord n rounds cap msgCap).toProtocol)
          (compSim jointDemuxRelay (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A))
          C Z) draw κ) ≤
      ((n - C.card : ℕ) : ℝ≥0) *
        Game.succProbability (S.eufCmaGame (multiSyncSigForger S n rounds (fun k => m * cap k)
          msgCap C (jucMultiSyncSigLiftEnv m (Computational.innerTester ρ.toJoint C A Z)) draw)
          κ).eval := by
  refine (congrArg₂ Game.advantage
    (congrArg (PMF.bind _) (funext fun z => by rw [exec_eq_exec_dummy, exec_compose_dummy]))
    (congrArg (PMF.bind _) (funext fun z => by
      rw [← exec_compose_toJoint_multiSession_relay, exec_compSim,
        eval_exec_compose_hybridSim]))).trans_le ?_
  simpa only [Computational.sampled, exec_compSim, absorbAdversary_dummy] using
    advantage_jucMultiSyncSig_le_eufCma S m rounds cap msgCap (dummyAdversary n _ _) C
      (Computational.innerTester ρ.toJoint C A Z) draw κ

/-- Exact `0`-error composed execution equality at `C = ∅` (arbitrary `ρ, cap, msgCap`). -/
theorem eval_exec_jucMultiSyncSigCompose_of_empty (Z : Environment n In Out AdvQ AdvR) (κ : ℕ)
    (z : List Bool) :
    (exec (compose ρ.toJoint (jucMultiSyncSigProtocol S m n rounds cap msgCap)) A ∅ Z κ z).eval =
      (exec (composeMulti ρ (fMultiSyncSigWord n rounds cap msgCap).toProtocol)
        (compSim jointDemuxRelay (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A))
        ∅ Z κ z).eval := by
  rw [exec_eq_exec_dummy, exec_compose_dummy, ← exec_compose_toJoint_multiSession_relay,
    exec_compSim, eval_exec_compose_hybridSim]
  simpa only [exec_compSim, absorbAdversary_dummy] using
    eval_exec_jucMultiSyncSig_of_empty S m rounds cap msgCap (dummyAdversary n _ _) _ κ z

/-- Exact `0`-error composed execution equality at `C = Finset.univ`. -/
theorem eval_exec_jucMultiSyncSigCompose_of_univ (Z : Environment n In Out AdvQ AdvR) (κ : ℕ)
    (z : List Bool) :
    (exec (compose ρ.toJoint (jucMultiSyncSigProtocol S m n rounds cap msgCap)) A Finset.univ Z κ
        z).eval =
      (exec (composeMulti ρ (fMultiSyncSigWord n rounds cap msgCap).toProtocol)
        (compSim jointDemuxRelay (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A))
        Finset.univ Z κ z).eval := by
  rw [exec_eq_exec_dummy, exec_compose_dummy, ← exec_compose_toJoint_multiSession_relay,
    exec_compSim, eval_exec_compose_hybridSim]
  simpa only [exec_compSim, absorbAdversary_dummy] using
    eval_exec_jucMultiSyncSig_of_univ S m rounds cap msgCap (dummyAdversary n _ _) _ κ z

end UncondCompose

section PPTCompose
variable (S : WordSignatureScheme) (rounds : ℕ)
  (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1) encBits
    (encFinite (Fin n))) {ρ : JucMultiSyncSigHybrid m n In Out NetQ NetR}
  (hρ : SteadyMultiHybrid party raw (multiSyncSigInPort n) ρ) {cap msgCap : ℕ → ℕ}
  (hcap : ComputableInPolyTime cap encUnary encNat)
  (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
include hparty hρ hcap hmsgCap

/-- Closed uniform strict-PPT output laws (`IsPPT encBool`) on the real, hybrid, and ideal
endpoints (no `S.EUFCMA` or `SteadyAdversaryAdmissible`). -/
theorem isPPT_exec_jucMultiSyncSigCompose_of_cost (control : WordPort AdvQ AdvR)
    {A : JucMultiSyncSigComposeAdv m n In Out NetQ NetR AdvQ AdvR}
    (hA : A.IsPPT compRealNet control) (hA_cost : AdversaryRequestCostBounded compRealNet control A)
    (C : Finset (Fin n)) {Z : Environment n In Out AdvQ AdvR} (hZ : Z.IsPPT party control)
    (hZ_cost : HasPolyRequestCost party control Z)
    {SimH : ExecAdversary n In Out (NetQ ⊕ JucMultiSyncSigIdealQ m n) (NetR ⊕ SyncSigIdealR n)
      AdvQ AdvR} (hSimH : SimH.IsPPT compHybNet control)
    (hSimH_cap : Computational.ExecCap party (jointHybridNetPort m n raw (multiSyncSigInPort n)
      (multiSyncSigBackPort n)) control
      (compose ρ.toJoint ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol)
      SimH C Z) :
    IsPPT encBool (fun κ z => exec (compose ρ.toJoint
        (jucMultiSyncSigProtocol S m n rounds cap msgCap)) A C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (compose ρ.toJoint
        ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol) SimH C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (composeMulti ρ
        (fMultiSyncSigWord n rounds cap msgCap).toProtocol) (compSim jointDemuxRelay SimH)
        C Z κ z) :=
  ⟨isPPT_exec_of_cost hparty (hρ.isPPT_compose_toJoint (jucMultiSyncSigProtocol_isPPT S m n rounds
      hcap hmsgCap)) hA hA_cost C hZ hZ_cost,
    isPPT_exec_compose_toJoint_multiSession_of_execCut hparty hρ.cert hρ.steady hρ.budget
      hρ.budget_poly hρ.sends (DolevStrong.fMultiSyncSigWord_isPPT n rounds hcap hmsgCap) hSimH
      C hZ hSimH_cap⟩

/-- Ideal-side `Computational.ExecCap` paired with
`compSim (hybridSim (jucMultiSyncSigSim ...)) A` (no `S.EUFCMA` or `SteadyAdversaryAdmissible`). -/
theorem execCap_jucMultiSyncSigHybrid_of_cost (control : WordPort AdvQ AdvR)
    {A : JucMultiSyncSigComposeAdv m n In Out NetQ NetR AdvQ AdvR}
    (hA : A.IsPPT compRealNet control) (hA_cost : AdversaryRequestCostBounded compRealNet control A)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR)
    (hZ : HasPolyRequestCost party control Z) :
    Computational.ExecCap party (jointHybridNetPort m n raw (multiSyncSigInPort n)
      (multiSyncSigBackPort n)) control
      (compose ρ.toJoint ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol)
      (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A) C Z := by
  refine ⟨Computational.adversaryCap_compSim_of_cost party _ _ control
      ((jucMultiSyncSigSim_isPPT S m n rounds hcap).hybridSim party raw) hA hA_cost C Z hZ,
    (protocolCap_compose_toJoint_multiSession_iff party raw (multiSyncSigInPort n)
      (multiSyncSigBackPort n) ρ (fMultiSyncSigWord n rounds cap msgCap) _ C Z).mpr
      (protocolCap_composeMulti_fMultiSyncSigWord_of_cost party raw rounds hparty hρ hcap hmsgCap
        _ C Z ?_)⟩
  rw [absorbAdversary_compSim]
  refine hasPolyRequestCost_absorbAdversary party _ _
    (adversaryRequestCostBounded_jointDemuxRelay (multiSyncSigBackPort n)) C _ ?_
  rw [absorbAdversary_compSim]
  exact hasPolyRequestCost_absorb_hybrid_jucMultiSim party raw S rounds cap C
    (hasPolyRequestCost_absorbAdversary party _ control hA_cost C Z hZ)

/-- End-to-end `Profile.execCut` `Computational.Witness` under `S.EUFCMA`. -/
theorem jucMultiSyncSigCompose_execCut_admissible_witness (hS : S.EUFCMA)
    (control : WordPort AdvQ AdvR) {A : JucMultiSyncSigComposeAdv m n In Out NetQ NetR AdvQ AdvR}
    (hA : (jucMultiSyncSigComposeSource m n party raw control).Eligible control A) :
    Computational.Witness party control (jucMultiSyncSigComposeSource m n party raw control)
      (jucMultiSyncSigComposeTarget m n rounds party raw cap msgCap ρ control)
      (compose ρ.toJoint (jucMultiSyncSigProtocol S m n rounds cap msgCap))
      (composeMulti ρ (fMultiSyncSigWord n rounds cap msgCap).toProtocol)
      A (compSim jointDemuxRelay (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A)) :=
  let hSimH := hA.2.isPPT_compSim ((jucMultiSyncSigSim_isPPT S m n rounds hcap).hybridSim party raw)
  let F := fMultiSyncSigWord n rounds cap msgCap
  (Computational.oneChildWitness ρ.toJoint (jucMultiSyncSigProtocol S m n rounds cap msgCap)
    (F.multiSession (Fin m)).toProtocol (jucMultiSyncSigSim S m n rounds cap) party control
    (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigRealNetPort m n)
    (jucMultiSyncSigComposeSource m n party raw control)
    (Computational.Profile.execCut party (jointHybridNetPort m n raw (multiSyncSigInPort n)
      (multiSyncSigBackPort n)) control (compose ρ.toJoint (F.multiSession (Fin m)).toProtocol))
    (jucMultiSyncSigSubSource m n (jucMultiSyncSigRealNetPort m n))
    (jucMultiSyncSigSubTarget m n rounds cap msgCap (jucMultiSyncSigRealNetPort m n))
    (jucMultiSyncSig_execCut_dummy_witness S hS m n rounds hcap hmsgCap) A ⟨hSimH, trivial⟩
    (fun C _ hZ => ⟨hρ.isPPT_innerTester hparty hA.1 hA.2.requestCostBounded C hZ.1 hZ.2,
      hρ.hasPolyRequestCost_innerTester hA.2.requestCostBounded C hZ.2⟩)
    (fun C Z hZ _ => ⟨hZ.1, execCap_jucMultiSyncSigHybrid_of_cost party raw S rounds hparty hρ
      hcap hmsgCap control hA.1 hA.2.requestCostBounded C Z hZ.2⟩)).trans
    { eligible := ⟨hSimH.comp_of_replyBounded_subsingleton (isPPT_jointDemuxRelay party raw _ _)
        (isReplyBounded_jointDemuxRelay party raw _ _)
        (fun _ _ => inferInstanceAs (Subsingleton PUnit)), trivial⟩
      carry := fun _ _ hZ => ⟨hZ.1, execCap_composeMulti_compSim_jointDemuxRelay hZ.2⟩
      close := fun C Z _ => Computational.Close.of_eval_eq
        (exec_compose_toJoint_multiSession_relay ρ F _ C Z) }

/-- End-to-end `Profile.execCut` `Computational.EmulatesOn` under `S.EUFCMA` (fixed `m, n ≥ 1`,
`rounds`, static corruption, `SteadyMultiHybrid ρ`, `SteadyAdversaryAdmissible` adversaries,
`HasPolyRequestCost` environments; not ITM JUC [CanettiRabin2003] or `Computational.Realizes`). -/
theorem jucMultiSyncSigCompose_emulatesOn_execCut_admissible (hS : S.EUFCMA)
    (control : WordPort AdvQ AdvR) :
    Computational.EmulatesOn party control (jucMultiSyncSigComposeSource m n party raw control)
      (jucMultiSyncSigComposeTarget m n rounds party raw cap msgCap ρ control)
      (compose ρ.toJoint (jucMultiSyncSigProtocol S m n rounds cap msgCap))
      (composeMulti ρ (fMultiSyncSigWord n rounds cap msgCap).toProtocol) :=
  fun _ hA => ⟨_, jucMultiSyncSigCompose_execCut_admissible_witness party raw S rounds hparty hρ
    hcap hmsgCap hS control hA⟩

/-- Strict oracle-PPT certificate for the composed cut EUF-CMA forger `multiSyncSigCutForger`. -/
theorem isOraclePPT_jucMultiSyncSigComposeCutForger {control : WordPort AdvQ AdvR}
    {A : JucMultiSyncSigComposeAdv m n In Out NetQ NetR AdvQ AdvR}
    (hA : A.IsPPT compRealNet control) (hA_cost : AdversaryRequestCostBounded compRealNet control A)
    (C : Finset (Fin n)) {Z : Environment n In Out AdvQ AdvR} (hZ : Z.IsPPT party control)
    (hZ_cost : HasPolyRequestCost party control Z) {draw : Computational.Sampler}
    (hdraw : IsPPTOn encUnary encBits draw) {sigBound : ℕ → ℕ → ℕ}
    (hsig : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) {replyCap : EnvParam → ℕ}
    (hrc : ComputableInPolyTime replyCap encEnvParam encUnary) :
    IsOraclePPT (encProd encBits encBits)
      (multiSyncSigCutForger S n rounds (fun k => m * cap k) msgCap C
        (jucMultiSyncSigLiftEnv m (Computational.innerTester ρ.toJoint C A Z)) draw sigBound
        replyCap) :=
  isOraclePPT_jucMultiSyncSigCutForger S m n rounds hcap hmsgCap C
    (hρ.isPPT_innerTester hparty hA hA_cost C hZ hZ_cost) hdraw hsig hrc

/-- Zero-error `PPTEnvBudget`-indexed `ConcreteEmulates` when `C = ∅ ∨ C = Finset.univ`. -/
theorem jucMultiSyncSigCompose_trivialC_concreteEmulates_ppt (control : WordPort AdvQ AdvR)
    (minCap₁ minCap₂ : ℕ → ℕ) (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    Computational.ConcreteEmulates
      (Computational.ConcreteProfile.ofPPTBudget party control
        ((jucMultiSyncSigComposeSource m n party raw control).andTester
          fun _ C _ => C = ∅ ∨ C = Finset.univ) minCap₁)
      (Computational.ConcreteProfile.ofPPTBudget party control
        (jucMultiSyncSigComposeTarget m n rounds party raw cap msgCap ρ control) minCap₂)
      (compose ρ.toJoint (jucMultiSyncSigProtocol S m n rounds cap msgCap))
      (composeMulti ρ (fMultiSyncSigWord n rounds cap msgCap).toProtocol)
      (fun _ b => b) (fun _ _ => 0) := by
  intro A hA
  let hSimA := hA.2.isPPT_compSim ((jucMultiSyncSigSim_isPPT S m n rounds hcap).hybridSim party raw)
  refine ⟨compSim jointDemuxRelay (compSim (hybridSim (jucMultiSyncSigSim S m n rounds cap)) A),
    ⟨hSimA.comp_of_replyBounded_subsingleton (isPPT_jointDemuxRelay party raw _ _)
      (isReplyBounded_jointDemuxRelay party raw _ _)
      (fun _ _ => inferInstanceAs (Subsingleton PUnit)), trivial⟩,
    fun κ _ C Z _ ⟨⟨hZc, _⟩, hmc, hbr⟩ =>
      ⟨execCap_composeMulti_compSim_jointDemuxRelay (execCap_jucMultiSyncSigHybrid_of_cost party
        raw S rounds hparty hρ hcap hmsgCap control hA.1 hA.2.requestCostBounded C Z hZc),
        (hmin κ).trans hmc, hbr⟩, fun κ _ C Z draw ⟨⟨_, hC⟩, _, _⟩ => ?_⟩
  rcases hC with rfl | rfl <;>
    simp only [Computational.sampled, eval_exec_jucMultiSyncSigCompose_of_empty,
      eval_exec_jucMultiSyncSigCompose_of_univ, Game.advantage_self, le_refl]

/-- Zero-error `RuntimeBudget`-indexed `ConcreteEmulates` when `C = ∅ ∨ C = Finset.univ` (via
`ConcreteEmulates.of_pptBudget_runtime`; not `ConcreteProfile.ofFullRuntime`; no `S.EUFCMA`). -/
theorem jucMultiSyncSigCompose_trivialC_concreteEmulates_runtime (control : WordPort AdvQ AdvR)
    (minCap₁ minCap₂ : ℕ → ℕ) (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    Computational.ConcreteEmulates
      (Computational.ConcreteProfile.ofRuntime party control
        ((jucMultiSyncSigComposeSource m n party raw control).andTester
          fun _ C _ => C = ∅ ∨ C = Finset.univ) minCap₁)
      (Computational.ConcreteProfile.ofRuntime party control
        (jucMultiSyncSigComposeTarget m n rounds party raw cap msgCap ρ control) minCap₂)
      (compose ρ.toJoint (jucMultiSyncSigProtocol S m n rounds cap msgCap))
      (composeMulti ρ (fMultiSyncSigWord n rounds cap msgCap).toProtocol)
      (fun _ b => b) (fun _ _ => 0) :=
  match (jucMultiSyncSigCompose_trivialC_concreteEmulates_ppt party raw S rounds hparty hρ hcap
    hmsgCap control minCap₁ minCap₂ hmin).of_pptBudget_runtime hmin with
  | ⟨_, _, _, _, h⟩ => h

end PPTCompose

end MultiCompose

/-! ### 2. Sharp `¬ Machine.IsReplyBounded` obstructions -/

private theorem not_isReplyBounded_multiSession_of_inbox {m n : ℕ} [NeZero m] [NeZero n]
    {SubIn BackQ BackR : Type} (F : IdealFunctionality n SubIn (SyncSigOut n (List Bool)) BackQ
      BackR) {subIn : WordPort SubIn (SyncSigOut n (List Bool))} {back : WordPort BackQ BackR}
    (hrep : ∀ r, (jointSubPartyPort m n subIn).reply r = (syncSigPartyPort n).reply r)
    (i0 : Fin n) (x0 : SubIn) (stOf : SyncSigChain n (List Bool) → F.State)
    (hstep : ∀ ch, F.onInput i0 x0 (stOf ch) = pure (some (.inbox 1 {ch}), stOf ch)) :
    ¬ Machine.IsReplyBounded (F.multiSessionProtocol (Fin m)) WordInterface.empty
      (WordInterface.protocol (jointSubPartyPort m n subIn) (jointSubBackPort m back)) := by
  rintro ⟨bound, -, hle⟩
  let p : PPTParam n := ⟨0, 0, ∅⟩
  let j0 : Fin m := ⟨0, NeZero.pos m⟩
  let ch : SyncSigChain n (List Bool) := ⟨List.replicate (bound p) false, []⟩
  let s : Fin m → Option F.State := fun _ => some (stOf ch)
  have h1 := hle p (.inl (i0, ⟨j0, x0⟩)) s
    (some (.inbox 1 {ch}), Function.update s j0 (some (stOf ch))) (by
      simp only [IdealFunctionality.multiSessionProtocol, lazySessionStep, s, StateT.run, hstep,
        pure_bind, id_eq, ProbOracleComp.sample_pure, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_pure, OracleComp.supportWith_pure]
      rfl)
  exact Nat.not_lt_of_ge h1
    (hrep (some (.inbox 1 {ch})) ▸ length_inbox_singleton_gt 1 (bound p) ch (by simp [ch]))

/-- Universal-state `Machine.IsReplyBounded` fails for
`(fSyncSigWord n sender rounds).multiSessionProtocol (Fin m)` for all `m, n ≥ 1`. -/
theorem not_isReplyBounded_multiSessionProtocol_fSyncSigWord (m n : ℕ) [NeZero m] [NeZero n]
    (sender : Fin n) (rounds : ℕ) :
    ¬ Machine.IsReplyBounded ((fSyncSigWord n sender rounds).multiSessionProtocol (Fin m))
      WordInterface.empty
      (WordInterface.protocol (jointSubPartyPort m n (syncSigInPort n))
        (jointSubBackPort m (syncSigBackPort n))) :=
  not_isReplyBounded_multiSession_of_inbox (fSyncSigWord n sender rounds) (fun _ => rfl) sender
    .readInbox (fun ch => { corrupt := ∅, currentRound := 1, prevHonest := {ch} }) fun _ => by
      simp [fSyncSigWord, SyncSigWordState.onInput, SyncSigWordState.prevInbox]

/-- Universal-state `Machine.IsReplyBounded` fails for
`(fMultiSyncSigWord n rounds cap msgCap).multiSessionProtocol (Fin m)` for all `m, n ≥ 1`. -/
theorem not_isReplyBounded_multiSessionProtocol_fMultiSyncSigWord (m n rounds : ℕ) [NeZero m]
    [NeZero n] (cap msgCap : ℕ → ℕ) :
    ¬ Machine.IsReplyBounded ((fMultiSyncSigWord n rounds cap msgCap).multiSessionProtocol (Fin m))
      WordInterface.empty
      (WordInterface.protocol (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigBackPort m n)) := by
  let i0 : Fin n := ⟨0, NeZero.pos n⟩
  let k0 : MultiBCSid n := ⟨0, i0⟩
  exact not_isReplyBounded_multiSession_of_inbox (fMultiSyncSigWord n rounds cap msgCap)
    (fun _ => rfl) i0 (k0, .readInbox) (fun ch => MultiSyncSigWordState.mk 1 0 ∅
      [(k0, { corrupt := ∅, currentRound := 1, prevHonest := {ch} })]) fun _ => by
      simp [fMultiSyncSigWord, MultiSyncSigWordState.onInput,
        MultiSyncSigWordState.getSession, SyncSigWordState.onInput, SyncSigWordState.prevInbox,
        DolevStrong.syncSigInFits, k0, Cslib.ForMathlib.List.upsertAssoc]

/-- Universal-state `Machine.IsReplyBounded` fails for `(fMultiSyncSigWord ...).toProtocol` for
every `n ≥ 1`, `rounds`, `cap`, and `msgCap`. -/
theorem not_isReplyBounded_fMultiSyncSigWord (n rounds : ℕ) [NeZero n] (cap msgCap : ℕ → ℕ) :
    ¬ Machine.IsReplyBounded (fMultiSyncSigWord n rounds cap msgCap).toProtocol WordInterface.empty
      (WordInterface.protocol (multiSyncSigPartyPort n) (multiSyncSigBackPort n)) :=
  fun h => not_isReplyBounded_multiSessionProtocol_fMultiSyncSigWord 1 n rounds cap msgCap
    (h.multiSessionProtocol (WordPort.finDecoder 1))

private theorem length_inspectKey_some_gt {n : ℕ} [NeZero n] (pk : List Bool) :
    pk.length < ((syncNetBackPort n).reply (.key (some pk))).length := by
  change pk.length < (false :: encOption encBits (some pk)).length
  enc_len

/-- Universal-state `Machine.IsReplyBounded` fails for `multiSyncSigProtocol` (even at `rounds = 0`,
`cap = 0`, `msgCap = 0`, because `inspectKey` echoes arbitrary unreachable `pks`). -/
theorem not_isReplyBounded_multiSyncSigProtocol (S : WordSignatureScheme) (n rounds : ℕ) [NeZero n]
    (cap msgCap : ℕ → ℕ) :
    ¬ Machine.IsReplyBounded (multiSyncSigProtocol S n rounds cap msgCap) WordInterface.empty
      (WordInterface.protocol (multiSyncSigPartyPort n) (multiSyncSigFullNetPort n)) := by
  rintro ⟨bound, -, hle⟩
  obtain ⟨keys, _⟩ := (sampleHonestKeysBounded S n 0 ∅).eval.support_nonempty
  let i0 : Fin n := ⟨0, NeZero.pos n⟩
  let p : PPTParam n := ⟨0, 0, ∅⟩
  let k0 : MultiBCSid n := ⟨0, i0⟩
  let pk := List.replicate (bound p) false
  let st : MultiSyncSigProtoState S n 0 :=
    (keys, { cap := 1, corrupt := ∅
             sessions := [(k0, { corrupt := ∅, pks := fun _ => some pk })] })
  have h1 := hle p (.inr (.inr (.inr (k0, .inspectKey i0)))) st
    (.inr (.inr (.key (some pk))), st) (by
      rw [multiSyncSigProtocol_handle_eq]
      simp only [multiSyncSigProtocolStep, multiSyncSigNetQFits, multiSyncSigFullNetQEquiv,
        MultiSyncNetState.getSession, syncSigProtocolStep, st, k0, Nat.zero_lt_one, decide_true,
        ↓reduceIte, Cslib.ForMathlib.List.upsertAssoc, ProbOracleComp.lowerWith]
      rfl)
  have h2 := length_inspectKey_some_gt (n := n) pk
  simp only [WordInterface.protocol, WordInterface.sum, WordInterface.net,
    show ((multiSyncSigFullNetPort n).reply (.inr (.inr (.key (some pk))))).length =
      ((syncNetBackPort n).reply (.key (some pk))).length + 2 from rfl, pk,
    List.length_replicate] at h1 h2
  omega

/-- Universal-state `Machine.IsReplyBounded` fails for `jucMultiSyncSigProtocol`. -/
theorem not_isReplyBounded_jucMultiSyncSigProtocol (S : WordSignatureScheme) (m n rounds : ℕ)
    [NeZero m] [NeZero n] (cap msgCap : ℕ → ℕ) :
    ¬ Machine.IsReplyBounded (jucMultiSyncSigProtocol S m n rounds cap msgCap) WordInterface.empty
      (WordInterface.protocol (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigNetPort m n)) := by
  rintro ⟨bound, hpoly, hle⟩
  refine not_isReplyBounded_multiSyncSigProtocol S n rounds (fun k => m * cap k) msgCap
    ⟨bound, hpoly, fun p q s x hx => ?_⟩
  rcases q with ⟨i, k, y⟩ | nq
  · exact hle p (.inl (i, ⟨(jucUnpackSid m k).1, ((jucUnpackSid m k).2, y)⟩)) s x
      ((congrArg (fun z => x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty
        p.replyBound (((multiSyncSigProtocol S n rounds (fun κ => m * cap κ) msgCap p.secParam
          p.corrupted).handle (.inl (i, z))).run s)))
        (show jucPackMultiIn m ⟨(jucUnpackSid m k).1, ((jucUnpackSid m k).2, y)⟩ = (k, y) from
          Prod.ext (jucPackSid_unpack k) rfl)).mpr hx)
  · let e := multiSyncSigFullNetQEquiv n nq
    exact hle p (.inr ⟨(jucUnpackSid m e.1).1, (multiSyncSigFullNetQEquiv n).symm
        ((jucUnpackSid m e.1).2, e.2)⟩) s x
      ((congrArg (fun z => x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty
        p.replyBound (((multiSyncSigProtocol S n rounds (fun κ => m * cap κ) msgCap p.secParam
          p.corrupted).handle (.inr z)).run s)))
        (by simp [jucPackMultiNetQ, jucPackSid_unpack, e])).mpr hx)

/-- Universal-state `Machine.IsReplyBounded` fails for `multiSyncSigSim` when `∃ k, 1 ≤ cap k`. -/
theorem not_isReplyBounded_multiSyncSigSim (S : WordSignatureScheme) (n rounds : ℕ) [NeZero n]
    (cap : ℕ → ℕ) (hcap : ∃ k, 1 ≤ cap k) :
    ¬ Machine.IsReplyBounded (multiSyncSigSim S n rounds cap)
      (WordInterface.net (multiSyncSigIdealNetPort n))
      (WordInterface.net (multiSyncSigRealNetPort n)) := by
  obtain ⟨k, hk⟩ := hcap
  rintro ⟨bound, -, hle⟩
  let i0 : Fin n := ⟨0, NeZero.pos n⟩
  obtain ⟨keys, _⟩ := (sampleHonestKeysBounded S n k {i0}).eval.support_nonempty
  let p : PPTParam n := ⟨k, 0, {i0}⟩
  let k0 : MultiBCSid n := ⟨0, i0⟩
  let pk := List.replicate (bound p) false
  let st : MultiSyncSigSimState S n k :=
    { keys, sessions := [(k0, { corrupt := {i0}, pks := fun _ => some pk })] }
  have h1 := hle p (.inr (.inr (.inr (k0, .inspectKey i0)))) st
    (.inr (.inr (.inr (.key (some pk)))), st) (by
      simp only [multiSyncSigSim, multiSyncSigNetQFits, multiSyncSigFullNetQEquiv,
        MultiSyncSigSimState.getSession, syncSigSim, p, st, k0, Finset.mem_singleton, ↓reduceIte,
        show 0 < cap k by omega, decide_true, ProbOracleComp.lowerWith]
      rfl)
  have h2 := length_inspectKey_some_gt (n := n) pk
  simp only [WordInterface.net,
    show ((multiSyncSigRealNetPort n).reply (.inr (.inr (.inr (.key (some pk)))))).length =
      ((syncNetBackPort n).reply (.key (some pk))).length + 3 from rfl, pk,
    List.length_replicate] at h1 h2
  omega

/-! ### 3. Forwarding multi-hybrid witness and closed non-vacuous examples (`<= 35L` each) -/

/-- Empty unit network `WordPort Unit Unit` used by minimal forwarding hybrids. -/
abbrev unitNetPort : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit

/-- Minimal forwarding `MultiHybridProtocol` routing `(i, req)` to sub-session `req.ssid`. -/
@[expose] def fwdMulti (m n : ℕ) (SubIn SubOut : Type) :
    MultiHybridProtocol m n (SubSessionInput (Fin m) SubIn) SubOut Unit Unit SubIn SubOut :=
  fun _ _ => ⟨PUnit, pure PUnit.unit, fun
    | .inl (i, req) => StateT.lift (ProbOracleComp.query ⟨req.ssid, i, req.input⟩)
    | .inr () => pure ()⟩

private theorem fwdMulti_decode_eq {m n : ℕ} [NeZero m] [NeZero n] {SubIn SubOut : Type}
    (subIn : WordPort SubIn SubOut) (w : List Bool) :
    let pIn := jointSubPartyPort m n subIn
    let u := pIn.query (pIn.queryDecoder.decode w)
    let d := pIn.queryDecoder.decode w
    (WordPort.finDecoder m).decode (undelimit (dropDelimited u)) = d.2.ssid ∧
      delimit (undelimit u) ++ dropDelimited (dropDelimited u) =
        (WordPort.party (n := n) subIn).query (d.1, d.2.input) := by
  dsimp only
  generalize (jointSubPartyPort m n subIn).queryDecoder.decode w = d
  rcases d with ⟨i, ⟨j, y⟩⟩
  have hu : (jointSubPartyPort m n subIn).query (i, ⟨j, y⟩) =
      delimit (encFinEnum (Fin n) i) ++ (delimit (encFinEnum (Fin m) j) ++ subIn.query y) := rfl
  rw [hu, undelimit_delimit_append, dropDelimited_delimit_append, undelimit_delimit_append,
    dropDelimited_delimit_append, (WordPort.finDecoder m).decode_enc]
  exact ⟨rfl, rfl⟩

private theorem fwdMultiStep_isPPT {m n : ℕ} [NeZero m] [NeZero n] {SubIn SubOut : Type}
    (subIn : WordPort SubIn SubOut) :
    let pIn := jointSubPartyPort m n subIn
    let iI := hetMultiPartyInterface (m := m) fun _ : Fin m => WordPort.party (n := n) subIn
    let iE := WordInterface.protocol pIn unitNetPort
    IsOraclePPTOn (Operation := iI.Channel)
      (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits) (encProd encBits encBits)
      (fun (p, req, st) => wordHandle (fwdMulti m n SubIn SubOut) iI iE
        (fun _ _ => punitWordCodec) p req st) := by
  intro pIn iI iE
  let norm (w : List Bool) := pIn.query (pIn.queryDecoder.decode w)
  let HC := PPTParam n × (iE.Channel × List Bool) × List Bool
  let eCall := encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits
  have _ := pIn.queryDecoder.computableInPolyTime.encoding_comp
  have _ : ComputableInPolyTime (WordPort.finDecoder m).decode encBits (encFinite (Fin m)) :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin m)) (encOut := encFinite (Fin m))
      _root_.id).comp (WordPort.finDecoder m).computableInPolyTime
  have hmid : ComputableInPolyTime (fun ((_, r, _) : HC) => r) eCall
      (encProd (encFinite iE.Channel) encBits) := by
    unfold eCall encHandlerCall
    exact (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hw := (ComputableInPolyTime.snd _ _).comp hmid
  have hlim : ComputableInPolyTime (fun ((p, _, _) : HC) => p.replyBound) eCall encUnary := by
    unfold eCall encHandlerCall
    realize_ppt
  have hch0 : ComputableInPolyTime (fun w => (pIn.queryDecoder.decode w).2.ssid) encBits
      (encFinite (Fin m)) := (funext fun w => (fwdMulti_decode_eq (m := m) (n := n) subIn w).1) ▸
    (show ComputableInPolyTime (fun w => (WordPort.finDecoder m).decode (undelimit
      (dropDelimited (norm w)))) encBits (encFinite (Fin m)) by realize_ppt [norm])
  have hreq0 : ComputableInPolyTime (fun w => (WordPort.party (n := n) subIn).query
      ((pIn.queryDecoder.decode w).1, (pIn.queryDecoder.decode w).2.input)) encBits encBits :=
    (funext fun w => (fwdMulti_decode_eq (m := m) (n := n) subIn w).2) ▸
      (show ComputableInPolyTime (fun w => delimit (undelimit (norm w)) ++
        dropDelimited (dropDelimited (norm w))) encBits encBits by realize_ppt [norm])
  refine IsOraclePPTOn.finite_cases (Operation := iI.Channel) (Tag := iE.Channel) (input := eCall)
    (tagEncoding := encFinite iE.Channel) (tag := fun ((_, (ch, _), _) : HC) => ch)
    (branch := fun ch ((p, (_, w), st) : HC) => wordHandle (fwdMulti m n SubIn SubOut) iI iE
      (fun _ _ => punitWordCodec) p (ch, w) st) ((ComputableInPolyTime.fst _ _).comp hmid) ?_
  rintro (⟨⟩ | ⟨⟩)
  · refine ((iI.isOraclePPTOn_lowerWith_query (input := eCall)
      (query := fun ((_, (_, w), _) : HC) => ⟨(pIn.queryDecoder.decode w).2.ssid,
        (pIn.queryDecoder.decode w).1, (pIn.queryDecoder.decode w).2.input⟩)
      (limit := fun (p, _, _) => p.replyBound) (hch0.comp hw) (hreq0.comp hw) hlim).map
      (show ComputableInPolyTime (fun r : List Bool => (r, ([] : List Bool))) encBits
        (encProd encBits encBits) by realize_ppt)).of_eq fun (p, (_, w), _) => by
      have hm := (congrArg (ProbOracleComp.lowerWith iI p.replyBound)
        (map_eq_bind_pure_comp (m := ProbOracleComp _) (fun a : Option SubOut => (a, PUnit.unit))
          (ProbOracleComp.query
            (spec := hetMultiPartySpec m n (fun _ => SubIn) (fun _ => SubOut))
            ⟨(pIn.queryDecoder.decode w).2.ssid, (pIn.queryDecoder.decode w).1,
              (pIn.queryDecoder.decode w).2.input⟩)).symm).trans
        (ProbOracleComp.lowerWith_map _ _ _ _)
      exact (Functor.map_map _ _ _).trans ((Functor.map_map (fun a => (a, PUnit.unit))
        (fun res => (pIn.reply res.1, ([] : List Bool))) _).symm.trans (congrArg _ hm.symm))
  · exact ((ComputableInPolyTime.const (([], []) : List Bool × List Bool)
      (encIn := eCall)).isOraclePPTOn).of_eq fun (_, (_, _), _) => rfl

/-- `SteadyMultiHybrid` witness for `fwdMulti` over `(jointSubPartyPort m n subIn, unitNetPort)`. -/
noncomputable def fwdMultiSteady {m n : ℕ} [NeZero m] [NeZero n] {SubIn SubOut : Type}
    (subIn : WordPort SubIn SubOut) :
    SteadyMultiHybrid (jointSubPartyPort m n subIn) unitNetPort subIn
      (fwdMulti m n SubIn SubOut) :=
  let pIn := jointSubPartyPort m n subIn
  let norm (w : List Bool) := pIn.query (pIn.queryDecoder.decode w)
  ⟨⟨fun _ _ => punitWordCodec, (ComputableInPolyTime.const []).isPPTOn,
      fwdMultiStep_isPPT subIn, by realize_ppt [punitWordCodec], fun _ _ => 0, PolyBounded.const 0,
      fun _ _ _ _ hr => (OracleComp.mem_supportWith_map_iff.mp hr).elim fun _ ⟨_, h⟩ => h ▸ le_rfl⟩,
    fun _ _ _ => le_rfl, fun _ w => (delimit (undelimit (norm w)) ++
      dropDelimited (dropDelimited (norm w))).length + 1, by
      have _ := pIn.queryDecoder.computableInPolyTime.encoding_comp
      realize_ppt [norm], fun _ req _ => by
      rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
      · exact ((OracleComp.IsCostBounded.query (cost := (hetMultiPartyInterface (m := m)
          fun _ : Fin m => WordPort.party (n := n) subIn).requestCost) (Sum.inr _)).bind
          fun _ => .pure _ 0).mono (by
            rw [Nat.add_zero]
            exact (congrArg (fun l => l.length + 1)
              (fwdMulti_decode_eq (m := m) (n := n) subIn w).2.symm).le)
      · exact .pure _ _⟩

private example (S : WordSignatureScheme) (hS : S.EUFCMA) :
    let s := multiSyncSigInPort 2
    let p := jointSubPartyPort 2 2 s
    let net := WordPort.sum p (jointRealNetPort 2 2 unitNetPort s (jucMultiSyncSigNetPort 2 2))
    let F := fMultiSyncSigWord 2 1 (fun _ => 2) (fun _ => 8)
    Computational.EmulatesOn p net (jucMultiSyncSigComposeSource 2 2 p unitNetPort net)
      (jucMultiSyncSigComposeTarget 2 2 1 p unitNetPort (fun _ => 2) (fun _ => 8)
        (fwdMulti 2 2 _ _) net)
      (compose (fwdMulti 2 2 _ _).toJoint
        (jucMultiSyncSigProtocol S 2 2 1 (fun _ => 2) (fun _ => 8)))
      (composeMulti (fwdMulti 2 2 _ _) F.toProtocol) :=
  jucMultiSyncSigCompose_emulatesOn_execCut_admissible _ _ S 1
    (WordPort.computable_partyIndex (subSessionInputPort (WordPort.finDecoder 2) _))
    (fwdMultiSteady _) (.const 2) (.const 8) hS _

private example (S : WordSignatureScheme) :
    let s := multiSyncSigInPort 2
    let p := jointSubPartyPort 2 2 s
    let net := WordPort.sum p (jointRealNetPort 2 2 unitNetPort s (jucMultiSyncSigNetPort 2 2))
    let F := fMultiSyncSigWord 2 1 (fun _ => 1) (fun _ => 4)
    Computational.ConcreteEmulates (Computational.ConcreteProfile.ofRuntime p net
        ((jucMultiSyncSigComposeSource 2 2 p unitNetPort net).andTester
          fun _ C _ => C = ∅ ∨ C = Finset.univ) (fun _ => 1))
      (Computational.ConcreteProfile.ofRuntime p net
        (jucMultiSyncSigComposeTarget 2 2 1 p unitNetPort (fun _ => 1) (fun _ => 4)
          (fwdMulti 2 2 _ _) net) (fun _ => 1))
      (compose (fwdMulti 2 2 _ _).toJoint
        (jucMultiSyncSigProtocol S 2 2 1 (fun _ => 1) (fun _ => 4)))
      (composeMulti (fwdMulti 2 2 _ _) F.toProtocol) (fun _ b => b) (fun _ _ => 0) :=
  jucMultiSyncSigCompose_trivialC_concreteEmulates_runtime _ _ S 1
    (WordPort.computable_partyIndex (subSessionInputPort (WordPort.finDecoder 2) _))
    (fwdMultiSteady _) (.const 1) (.const 4) _ (fun _ => 1) (fun _ => 1) (fun _ => le_rfl)

private example :
    (¬ Machine.IsReplyBounded (fMultiSyncSigWord 2 0 (fun _ => 0) (fun _ => 0)).toProtocol
      WordInterface.empty (WordInterface.protocol (multiSyncSigPartyPort 2)
        (multiSyncSigBackPort 2))) ∧
    (¬ Machine.IsReplyBounded ((fSyncSigWord 2 ⟨0, by omega⟩ 0).multiSessionProtocol (Fin 2))
      WordInterface.empty (WordInterface.protocol (jointSubPartyPort 2 2 (syncSigInPort 2))
        (jointSubBackPort 2 (syncSigBackPort 2)))) :=
  ⟨not_isReplyBounded_fMultiSyncSigWord 2 0 _ _,
    not_isReplyBounded_multiSessionProtocol_fSyncSigWord 2 2 ⟨0, by omega⟩ 0⟩

private example (S : WordSignatureScheme)
    (A : JucMultiSyncSigComposeAdv 3 2 (SubSessionInput (Fin 3) (MultiSyncSigIn 2))
      (SyncSigOut 2 (List Bool)) Unit Unit Unit Unit)
    (Z : Environment 2 (SubSessionInput (Fin 3) (MultiSyncSigIn 2))
      (SyncSigOut 2 (List Bool)) Unit Unit) (draw : Computational.Sampler) (κ : ℕ) :
    let C : Finset (Fin 2) := {⟨1, by omega⟩}
    let F := fMultiSyncSigWord 2 1 (fun _ => 5) (fun _ => 8)
    Game.advantage (Computational.sampled (exec (compose (fwdMulti 3 2 _ _).toJoint
          (jucMultiSyncSigProtocol S 3 2 1 (fun _ => 5) (fun _ => 8))) A C Z) draw κ)
        (Computational.sampled (exec (composeMulti (fwdMulti 3 2 _ _) F.toProtocol)
          (compSim jointDemuxRelay (compSim (hybridSim (jucMultiSyncSigSim S 3 2 1 (fun _ => 5)))
            A)) C Z) draw κ) ≤
      1 * Game.succProbability (S.eufCmaGame (multiSyncSigForger S 2 1 (fun _ => 15) (fun _ => 8)
        C (jucMultiSyncSigLiftEnv 3 (Computational.innerTester (fwdMulti 3 2 _ _).toJoint C A Z))
        draw) κ).eval := by
  simpa only [Finset.card_singleton, Nat.reduceSub, Nat.cast_one] using
    advantage_jucMultiSyncSigCompose_le_eufCma S 1 (fun _ => 5) (fun _ => 8) (fwdMulti 3 2 _ _) A
      ({⟨1, by omega⟩} : Finset (Fin 2)) Z draw κ

end Cslib.Crypto.Protocols.UC
end
