/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.TypedPush
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.SimulatorCert
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Concrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Probability.PMF.Bind

/-!
# Push-Semantics (`UC.TypedPush`) Lift of Plain-Model Joint-State Signatures

Lifts the plain-model results of `JointStateSignature.Composed` into the embedded pull-to-push
bridge `ucTypedPushSystem`: `jucSigPlainProtocol m S`, which runs `m` signature sessions over one
copy of `sigProtocol S`, against `fsig.multiSession (Fin m)` with the simulators
`jucSigPlainDummySim m S` and `compSim (jucSigPlainDummySim m S) A`. The `fsig`-hybrid lift is
`JointStateSignature.TypedPush`. Original library infrastructure; no cited theorem.

## Main results

* **Budgets:** `jucSigPlainDummySim_isExtQueryBounded_iff` (the simulator has exactly the external
  budget `jucSigSimBudget m C` of `jucSigSim m`), `jucSigPlainDummySim_isBounded`,
  `jucSigPlainProtocol_isBounded`, `isQueryBounded_run_jucSigPlain_typedPush`,
  `isExtQueryBounded_compSim_jucSigPlainDummySim`.
* **Concrete bounds:** `eval_run_jucSigPlain_typedPush_eq_of_mem` (exact equality of runs when
  `0 ∈ C`), `jucSigPlain_typedPush_advantage_le_eufCma`,
  `jucSigPlain_typedPush_indistinguishableWithin`, and the joint-state composition
  `jucSigPlain_compose_toJoint_typedPush_advantage_le_eufCma`.
* **`Profile.execCut` and strict PPT:** `jucSigPlain_execCut_dummy_typedPush_close`,
  `jucSigPlain_execCut_typedPush_close`, `jucSigPlain_execCut_typedPush_concrete`,
  `isPPT_exec_jucSigPlain_typedPush_of_cost`.
* **Converse:** `jucSigPlain_typedPush_advantage_jucPlainForgerEnv_eq`,
  `eufCmaOnTagged_of_jucSigPlain_typedPush_dummy`,
  `not_jucSigPlain_typedPush_indistinguishableWithin_dyadic`.
* **Fuel thresholds:** `jucSigPlain_typedPush_ideal_fuel_threshold`,
  `not_jucSigPlain_typedPush_indistinguishableWithin_of_lt_fuel`.

## Scope and model boundary

* **Embedded pull bridge only.** Protocol, adversary, and environment are the pull wrappers
  `ucProtoComp`, `ucAdvComp`, and `ucEnvComp`, not native `PushComponent` or `EnvComponent`
  machines, and no equivalence with the interactive Turing machine models of [CanettiRabin2003] or
  [Canetti2020] is claimed. The model has two parties (`0` signer, `1` verifier), a fixed session
  count `m`, static corruption shared by all sessions, and adversary-scheduled exchanges.
* **Sealed keys.** For `0 ∈ C` the key pair stays inside `sigResource S`: a corrupted signer neither
  learns `sk` nor chooses `pk`. The zero-error statements at `0 ∈ C` hold in that sense only.
* **Assumptions.** `S.EUFCMA` is assumed only by the two `Close` theorems. The concrete bounds are
  stated through the explicit forger `ucForger`, whose signing-query count
  `isQueryBounded_ucForger_innerTester` bounds; no running-time bound is given for it here, so the
  composition theorem is a concrete reduction and not an asymptotic emulation statement.
* **Query bounds and fuel.** Strict polynomial time and `HasPolyRequestCost` do not by themselves
  supply the request-uniform bound `tA`; the bounds and fuels are explicit hypotheses, and in the
  `Profile.execCut` theorems they restrict only the advantage or closeness claim, not the profile
  membership of the simulator and its tests. The `IsPPT` laws transfer along equality of output laws
  and do not run the scheduler on a Turing machine.
* **Converse scope.** The necessity theorem concerns forgers whose signing queries and forgery all
  carry the tag of one session `j`; it does not give untagged or cross-session unforgeability.
* **Fuel tightness.** For `m > 0` and `0 ∉ C`, the ideal fuel `ucPullBridgeFuel bZ 2` is sufficient
  and not claimed minimal, although the per-activation budget `2` is exact over all simulator
  states. That honest runs accept their own signatures is not proved here.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729; [R. Canetti, *Universally Composable Signature, Certification, and
  Authentication*][Canetti2004]; [R. Canetti, *Universally Composable Security*][Canetti2020]:
  context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open _root_.Cslib.Crypto.Protocols.UC.Computational
  (ConcreteProfile RuntimeBudget Sampler innerTester)
open scoped NNReal

/-! ### 1. Exact per-activation budgets and sampling budgets -/

section Budgets
variable (m : ℕ) (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))

attribute [local uc_norm] jucSigSim_handle_pollSign jucSigSim_handle_pollVerify

private theorem isCostBounded_handle_jucSigPlainDummySim {cost : ℕ ⊕ JucIdealQ m → ℕ} {b qS : ℕ}
    (hJ : ∀ q e, OracleComp.IsCostBounded cost (((jucSigSim m κ C).handle q).run e) b)
    (hS : ∀ sk msg, OracleComp.IsCostBounded cost
      (ProbOracleComp.sample (spec := fun _ : JucIdealQ m => RoutedNetR SigOutput SigBackR)
        (S.sign sk msg)) qS)
    (q : JucPlainRoutedQ m) (st : JucPlainSimState) :
    OracleComp.IsCostBounded cost (((jucSigPlainDummySim m S κ C).handle q).run st) (qS + b) := by
  have hb {α : Type} (fq e) (f : JucRoutedR × SigState → α) :
      OracleComp.IsCostBounded cost
        (((jucSigSim m κ C).handle fq).run e >>= fun y => pure (f y)) (qS + b) :=
    (hJ fq e).bind_pure.mono (Nat.le_add_left b qS)
  rcases q with p | jn | p | (_ | _ | _) <;> dsimp only [jucSigPlainDummySim] <;>
    try uc_norm [subReply, signRequest, verifyRequest]
  all_goals dsimp only [StateT.run]
  all_goals try exact hb _ _ _
  · cases st.sigState.pendingSign with
    | none => exact .pure _ _
    | some msg =>
      dsimp only
      split_ifs
      · exact (hS _ msg).bind fun _ => (hJ _ _).bind_pure
      · exact .pure _ _
  · cases st.sigState.pendingVerify with
    | none => exact .pure _ _
    | some _ => exact hb _ _ _

/-- The external-query budget of `jucSigPlainDummySim m S`, over all its states, is exactly that of
`jucSigSim m`. -/
theorem jucSigPlainDummySim_isExtQueryBounded_iff (t : ℕ) :
    (jucSigPlainDummySim m S κ C).IsExtQueryBounded t ↔ jucSigSimBudget m C ≤ t := by
  refine ⟨fun ht => ?_, fun hle q st => ((isCostBounded_handle_jucSigPlainDummySim m S κ C
    (jucSigSim_isBounded m κ C).isExtQueryBounded
    (fun _ _ => ProbOracleComp.IsQueryBounded.sample _) q st).mono ((Nat.zero_add _).trans_le hle))⟩
  by_cases hm : m = 0
  · simp [jucSigSimBudget, hm]
  · let j : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [jucSigSimBudget, hm, h0, ↓reduceIte]
      simpa only [Sum.elim_inr] using (OracleComp.IsCostBounded.liftBind_iff.mp
        (ht (.inl (0, ⟨j, .pollKey⟩)) ⟨{ signerCorrupt := true }, [], [], 0⟩)).1
    · simp only [jucSigSimBudget, hm, h0, ↓reduceIte]
      obtain ⟨h1, hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp
        (ht (.inr (.inl (.key j))) ⟨{ signerCorrupt := false, vk := some [] }, [], [], 0⟩)
      have hk' := hk (.inr (.keyGenPending true))
      simp only [↓reduceIte, sigRoutedCall, h0, fsigOnInput_zero, SigSlots.onSigner, queryNet,
        ProbOracleComp.query] at hk'
      have h2 := (OracleComp.IsCostBounded.liftBind_iff.mp hk').1
      simp only [Sum.elim_inr] at h1 h2
      omega

variable {κ C}
variable {qK qS : ℕ} (hK : (S.keyGen κ).IsQueryBounded qK)
  (hS : ∀ sk msg, (S.sign sk msg).IsQueryBounded qS)
include hK hS

/-- `jucSigPlainDummySim m S` makes at most `max qK (qS + jucSigSimBudget m C)` total calls (samples
and external queries) at init and per activation. -/
theorem jucSigPlainDummySim_isBounded :
    (jucSigPlainDummySim m S κ C).IsBounded (max qK (qS + jucSigSimBudget m C)) := by
  refine ⟨(OracleComp.IsCostBounded.bind_pure hK).mono (le_max_left _ _), fun q st =>
    (isCostBounded_handle_jucSigPlainDummySim m S κ C (jucSigSim_isBounded m κ C).2
      (fun sk msg => Machine.isQueryBounded_sample (hS sk msg)) q st).mono (le_max_right _ _)⟩

omit hK hS in
private theorem isCostBounded_zero_handle_jucSigHybrid (q s) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 1) fun _ => 0)
      (((jucSigHybrid m κ C).handle q).run s) 0 := by
  have hq {α : Type} (p : Fin 2 × SigInput) {k : Option SigOutput → ProbOracleComp _ α}
      (hk : ∀ r, OracleComp.IsCostBounded (Sum.elim (fun _ => 1) fun _ => 0) (k r) 0) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 1) fun _ => 0)
        (ProbOracleComp.query (spec := partySpec 2 SigInput SigOutput) p >>= k) 0 :=
    OracleComp.IsCostBounded.liftBind_iff.mpr ⟨le_rfl, hk⟩
  rcases q with ⟨i, req⟩ | (j | ⟨i, j⟩)
  · exact hq _ fun _ => .pure _ 0
  · refine hq _ fun r => ?_
    dsimp only
    split_ifs
    · exact hq _ fun _ => hq _ fun _ => .pure _ 0
    · exact .pure _ 0
  · refine hq _ fun r => ?_
    dsimp only
    cases ((s.side i).collect r).next i j
    · exact .pure _ 0
    · exact hq _ fun _ => .pure _ 0

/-- `jucSigPlainProtocol m S` makes at most `max qK qS` sampling calls at init and per activation:
only a routed `tickSign` query samples, and `jucSigHybrid m` itself draws no coins. -/
theorem jucSigPlainProtocol_isBounded : (jucSigPlainProtocol m S κ C).IsBounded (max qK qS) := by
  have hP := sigProtocol_isBounded S κ qK qS C hK hS
  let P := corruptRouter C (sigProtocol S κ C)
  let cost : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ → ℕ :=
    Sum.elim (fun _ => 0) fun _ => max qK qS
  have hPh (q) (s : (sigProtocol S κ C).State) :
      OracleComp.IsQueryBounded ((P.handle q).run s) (cost q) := by
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq
    · by_cases hi : i ∈ C <;> simp only [P, corruptRouter, hi, ↓reduceIte] <;> exact .pure _ 0
    · by_cases hi : i ∈ C <;> simp only [P, corruptRouter, routeNet, hi, ↓reduceIte] <;>
        exact .pure _ _
    · exact Eq.mpr (congrArg (OracleComp.IsQueryBounded · (max qK qS))
        (StateT.run_map (Sum.inr : Unit → RoutedNetR SigOutput Unit)
          ((sigProtocol S κ C).handle (.inr nq)) s))
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hP.2 (.inr nq) s))
  have hA (q) (s : (jucSigHybrid m κ C).State) : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 1) cost)
      (((hybridWrap (NQ := RoutedNetQ 2 SigInput SigNetQ) (NR := RoutedNetR SigOutput Unit)
        (jucSigHybrid m κ C)).handle q).run s) (max qK qS) := by
    have hl (q) : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) cost)
        (liftParty (NetQ := RoutedNetQ 2 SigInput SigNetQ) (NetR := RoutedNetR SigOutput Unit)
          (((jucSigHybrid m κ C).handle q).run s)) (max qK qS) :=
      ((isCostBounded_zero_handle_jucSigHybrid m q s).interpret fun
        | .inl _ => .query _ | .inr _ => .query _).mono (Nat.zero_le _)
    rcases q with p | oq | sq
    · exact hl (.inl p)
    · rw [hybridWrap_handle_inr_inl]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hl (.inr oq))
    · exact (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr sq))).bind_pure
  refine ⟨(hP.1.bind fun _ => .pure _ 0).mono (Nat.add_zero _).le, fun q ⟨sA, sP⟩ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.run_interpret (fun r s => ?_) (hA q sA) sP)⟩
  cases r with
  | inl k =>
    exact (OracleComp.isCostBounded_run_lift s).mpr
      (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query k))
  | inr j => exact hPh j s

variable {Q R : Type}
  {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
    (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R}
  {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R} {z : List Bool}

/-- Total sampling-call budgets of `fuel`-step `ucTypedPushSystem` runs of `jucSigPlainProtocol m S`
with `A`, and of `fsig.multiSession (Fin m)` with `compSim (jucSigPlainDummySim m S) A`. -/
theorem isQueryBounded_run_jucSigPlain_typedPush {tA tZ : ℕ} (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    let tS := ucCompSimBound (max qK (qS + jucSigSimBudget m C)) tA
    (run (ucTypedPushSystem (jucSigPlainProtocol m S) A C Z κ) z fuel).IsQueryBounded
        (tA + max qK qS + fuel * max tZ (max tA (max qK qS))) ∧
      (run (ucTypedPushSystem (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigPlainDummySim m S) A) C Z κ) z fuel).IsQueryBounded
        (tS + fuel * max tZ tS) :=
  ⟨isQueryBounded_run_ucTypedPushSystem (jucSigPlainProtocol_isBounded m S hK hS) hA hZ fuel,
    isQueryBounded_run_multiSig_typedPush m (hA.comp (jucSigPlainDummySim_isBounded m S hK hS))
      hZ fuel⟩

end Budgets

/-! ### 2. Concrete EUF-CMA and corrupted-signer lifts, and joint-state composition -/

section Concrete
variable (m : ℕ) (S : WordSignatureScheme) {Q R : Type}

/-- Composing `jucSigPlainDummySim m S` with a `tA`-query adversary makes at most
`tA * jucSigSimBudget m C` external queries per activation. -/
theorem isExtQueryBounded_compSim_jucSigPlainDummySim
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R}
    {κ tA : ℕ} {C : Finset (Fin 2)} (hA : (A κ C).IsExtQueryBounded tA) :
    (compSim (jucSigPlainDummySim m S) A κ C).IsExtQueryBounded (tA * jucSigSimBudget m C) :=
  hA.comp ((jucSigPlainDummySim_isExtQueryBounded_iff m S κ C _).mpr le_rfl)

variable (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
    (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)

/-- Exact `Option Bool` run equality for `(A, compSim (jucSigPlainDummySim m S) A)` whenever the
signer `0` is corrupted, with no assumption on `S`. -/
theorem eval_run_jucSigPlain_typedPush_eq_of_mem {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R) (κ : ℕ) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ C).IsExtQueryBounded tA) (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * jucSigSimBudget m C) ≤ fuel₂) :
    (run (ucTypedPushSystem (jucSigPlainProtocol m S) A C Z κ) z fuel₁).eval =
      (run (ucTypedPushSystem (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigPlainDummySim m S) A) C Z κ) z fuel₂).eval := by
  rw [eval_run_ucTypedPushSystem _ A C Z κ z hZ hA hfuel₁, eval_run_ucTypedPushSystem _ _ C Z κ z
    hZ (isExtQueryBounded_compSim_jucSigPlainDummySim m S hA) hfuel₂,
    eval_exec_jucSigPlain_of_mem m S A h0]

/-- Concrete EUF-CMA bound for sampled typed-push runs at every corruption set `C`, by the forger
of `advantage_jucSigPlain_le_eufCma`; the advantage is `0` when the signer `0` is corrupted. -/
theorem jucSigPlain_typedPush_advantage_le_eufCma (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R) (draw : Sampler)
    {κ tA : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ} (hA : (A κ C).IsExtQueryBounded tA)
    (hsuff : ∀ z ∈ (draw κ).eval.support, ∃ bZ, ProbOracleComp.IsQueryBounded (Z κ z) bZ ∧
      ucPullBridgeFuel bZ tA ≤ fuel₁ κ z ∧
      ucPullBridgeFuel bZ (tA * jucSigSimBudget m C) ≤ fuel₂ κ z) :
    let adv := Game.advantage (ucTypedPushSampled (jucSigPlainProtocol m S) A C Z fuel₁ draw κ)
      (ucTypedPushSampled (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigPlainDummySim m S) A) C Z fuel₂ draw κ)
    ((0 : Fin 2) ∈ C → adv = 0) ∧ adv ≤ Game.succProbability
      (S.eufCmaGame (ucForger S C (innerTester (jucSigHybrid m) C A Z) draw) κ).eval := by
  intro adv
  have hadv : adv = _ := congrArg₂ Game.advantage
    (ucTypedPushSampled_eq_sampled _ A C Z fuel₁ draw hA fun z hz =>
      (hsuff z hz).imp fun _ h => ⟨h.1, h.2.1⟩)
    (ucTypedPushSampled_eq_sampled _ _ C Z fuel₂ draw
      (isExtQueryBounded_compSim_jucSigPlainDummySim m S hA) fun z hz =>
      (hsuff z hz).imp fun _ h => ⟨h.1, h.2.2⟩)
  rw [hadv]
  refine ⟨fun h0 => ?_, advantage_jucSigPlain_le_eufCma m S A C Z draw κ⟩
  rw [show Computational.sampled (UC.exec (jucSigPlainProtocol m S) A C Z) draw κ =
    Computational.sampled (UC.exec (fsig.multiSession (Fin m)).toProtocol
      (compSim (jucSigPlainDummySim m S) A) C Z) draw κ from
    congrArg (PMF.bind _) (funext (eval_exec_jucSigPlain_of_mem m S A h0 Z κ)),
    Game.advantage_self]

/-- Concrete `Game.IndistinguishableWithin` lift: the error `ε κ r` only has to bound the forging
probability of the extracted forger on admitted tests with an honest signer, so `ε = 0` is allowed
when `Within` forces `0 ∈ test.corrupted`. -/
theorem jucSigPlain_typedPush_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R → Prop}
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧ ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * jucSigSimBudget m test.corrupted) ≤ fuel₂ κ test.aux)
    (hε : ∀ κ r test, Within κ r test → (0 : Fin 2) ∉ test.corrupted →
      Game.succProbability (S.eufCmaGame (ucForger S test.corrupted
        (innerTester (jucSigHybrid m) test.corrupted A test.env) fun _ => pure test.aux) κ).eval ≤
        ε κ r) :
    Game.IndistinguishableWithin (ucTypedPushGame (jucSigPlainProtocol m S) A fuel₁)
      (ucTypedPushGame (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigPlainDummySim m S) A) fuel₂) Within ε := fun κ r test hw => by
  obtain ⟨bZ, tA, hZ, hA, hf₁, hf₂⟩ := hsuff κ r test hw
  obtain ⟨hzero, hle⟩ := jucSigPlain_typedPush_advantage_le_eufCma m S A test.corrupted test.env
    (fun _ => pure test.aux) hA (κ := κ) (fuel₁ := fuel₁) (fuel₂ := fuel₂) fun z hz => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp (ProbComp.eval_pure test.aux ▸ hz)
      exact ⟨bZ, hZ, hf₁, hf₂⟩
  simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind] at hzero hle
  by_cases h0 : (0 : Fin 2) ∈ test.corrupted
  · exact (hzero h0).trans_le zero_le
  · exact hle.trans (hε κ r test hw h0)

end Concrete

/-- Concrete plain-model joint-state composition in `ucTypedPushSystem`: replacing `m` independent
copies of `fsig` in any `m`-session hybrid `ρ` by one shared `jucSigPlainProtocol m S` costs at most
the EUF-CMA advantage of the extracted forger, with ideal budget `tA * max 1 (jucSigSimBudget m C)`
and no call bound on `ρ`. -/
theorem jucSigPlain_compose_toJoint_typedPush_advantage_le_eufCma {m : ℕ}
    (S : WordSignatureScheme) {In Out NetQ NetR AdvQ AdvR : Type}
    (ρ : MultiHybridProtocol m 2 In Out NetQ NetR SigInput SigOutput)
    (A : ExecAdversary 2 In Out (NetQ ⊕ JucPlainRoutedQ m) (NetR ⊕ JucPlainRoutedR) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 In Out AdvQ AdvR) (draw : Sampler)
    {κ tA : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ} (hA : (A κ C).IsExtQueryBounded tA)
    (hsuff : ∀ z ∈ (draw κ).eval.support, ∃ bZ, ProbOracleComp.IsQueryBounded (Z κ z) bZ ∧
      ucPullBridgeFuel bZ tA ≤ fuel₁ κ z ∧
      ucPullBridgeFuel bZ (tA * max 1 (jucSigSimBudget m C)) ≤ fuel₂ κ z) :
    let Sim := jointDemux (compSim (hybridSim (jucSigPlainDummySim m S)) A)
    (Sim κ C).IsExtQueryBounded (tA * max 1 (jucSigSimBudget m C)) ∧
      Game.advantage
        (ucTypedPushSampled (UC.compose ρ.toJoint (jucSigPlainProtocol m S)) A C Z fuel₁ draw κ)
        (ucTypedPushSampled (UC.composeMulti ρ fsig.toProtocol) Sim C Z fuel₂ draw κ) ≤
      Game.succProbability (S.eufCmaGame (ucForger S C (absorbHybrid C (jucSigHybrid m)
        (innerTester ρ.toJoint C A Z)) draw) κ).eval := by
  intro Sim
  have hH := hybridSim_isExtQueryBounded (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
    ((jucSigPlainDummySim_isExtQueryBounded_iff m S κ C _).mpr le_rfl)
  rw [Nat.max_comm] at hH
  have hSim : (Sim κ C).IsExtQueryBounded (tA * max 1 (jucSigSimBudget m C)) := fun q =>
    UC.jointDemux_handle_isCostBounded ((hA.comp hH) q)
  refine ⟨hSim, ?_⟩
  rw [ucTypedPushSampled_eq_sampled _ A C Z fuel₁ draw hA fun z hz =>
      (hsuff z hz).imp fun _ h => ⟨h.1, h.2.1⟩,
    ucTypedPushSampled_eq_sampled _ Sim C Z fuel₂ draw hSim fun z hz =>
      (hsuff z hz).imp fun _ h => ⟨h.1, h.2.2⟩]
  have hle := advantage_jucSigPlain_le_eufCma m S (dummyAdversary 2 _ _) C
    (innerTester ρ.toJoint C A Z) draw κ
  have hreal (z) : (UC.exec (UC.compose ρ.toJoint (jucSigPlainProtocol m S)) A C Z κ z).eval =
      (UC.exec (jucSigPlainProtocol m S) (dummyAdversary 2 _ _) C
        (innerTester ρ.toJoint C A Z) κ z).eval := by
    rw [exec_eq_exec_dummy, exec_compose_dummy]
  have hideal (z) : (UC.exec (UC.composeMulti ρ fsig.toProtocol) Sim C Z κ z).eval =
      (UC.exec (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigPlainDummySim m S) (dummyAdversary 2 _ _)) C
        (innerTester ρ.toJoint C A Z) κ z).eval := by
    rw [← exec_compose_toJoint_multiSession, exec_compSim, eval_exec_compose_hybridSim,
      exec_compSim, absorbAdversary_dummy]
  simp only [Computational.sampled, hreal, hideal] at hle ⊢
  simpa only [innerTester, absorbAdversary_dummy] using hle

/-! ### 3. Execution-capped (`Profile.execCut`) and closed strict-PPT lifts -/

section ExecCut
variable (m : ℕ) [NeZero m] (S : WordSignatureScheme)

/-- Asymptotic `Profile.execCut` lift for `(dummyAdversary, jucSigPlainDummySim m S)` under
`S.EUFCMA`, with separate real and ideal fuels. -/
theorem jucSigPlain_execCut_dummy_typedPush_close (hS : S.EUFCMA) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucPlainRoutedQ m) JucPlainRoutedR)
    (hTest : (jucSigPlainExecCutSource m (jucSigPlainNetPort m)).Tests
      (jucPartyPort m) (jucSigPlainNetPort m) (dummyAdversary 2 _ _) C Z) :
    (jucSigExecCutTarget m (jucSigPlainNetPort m)).Eligible
        (jucSigPlainNetPort m) (jucSigPlainDummySim m S) ∧
      (jucSigExecCutTarget m (jucSigPlainNetPort m)).Tests
        (jucPartyPort m) (jucSigPlainNetPort m) (jucSigPlainDummySim m S) C Z ∧
      ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ},
        (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
        (∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuel₁ κ z) →
        (∀ κ z, ucPullBridgeFuel (bZ κ z) (jucSigSimBudget m C) ≤ fuel₂ κ z) →
        UC.Computational.Close (fun κ z => exec (ucTypedPushSystem (jucSigPlainProtocol m S)
            (dummyAdversary 2 _ _) C Z κ) z (fuel₁ κ z))
          (fun κ z => exec (ucTypedPushSystem (fsig.multiSession (Fin m)).toProtocol
            (jucSigPlainDummySim m S) C Z κ) z (fuel₂ κ z)) :=
  have w := jucSigPlain_execCut_dummy_witness m S hS
  ⟨w.eligible, w.carry C Z hTest, fun hZext hfuel₁ hfuel₂ =>
    typedPush_of_close_two_fuel (w.close C Z hTest) hZext
      (fun _ => Machine.isExtQueryBounded_id _)
      (fun κ => (jucSigPlainDummySim_isExtQueryBounded_iff m S κ C _).mpr le_rfl) hfuel₁ hfuel₂⟩

variable {Q R : Type} (control : WordPort Q R)
  {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
    (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R}

/-- Asymptotic `Profile.execCut` lift for eligible `A` and `compSim (jucSigPlainDummySim m S) A`
under `S.EUFCMA`, taking explicit `bZ`, request-uniform `tA`, and separate real and ideal fuels. -/
theorem jucSigPlain_execCut_typedPush_close (hS : S.EUFCMA)
    (hA : (jucSigPlainExecCutSource m control).Eligible control A) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (hTest : (jucSigPlainExecCutSource m control).Tests (jucPartyPort m) control A C Z) :
    (jucSigExecCutTarget m control).Eligible control (compSim (jucSigPlainDummySim m S) A) ∧
      (jucSigExecCutTarget m control).Tests (jucPartyPort m) control
        (compSim (jucSigPlainDummySim m S) A) C Z ∧
      ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
        (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
        (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
        (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
        (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * jucSigSimBudget m C) ≤ fuel₂ κ z) →
        UC.Computational.Close
          (fun κ z => exec (ucTypedPushSystem (jucSigPlainProtocol m S) A C Z κ) z (fuel₁ κ z))
          (fun κ z => exec (ucTypedPushSystem (fsig.multiSession (Fin m)).toProtocol
            (compSim (jucSigPlainDummySim m S) A) C Z κ) z (fuel₂ κ z)) :=
  have w := jucSigPlain_execCut_admissible_witness m S hS control hA
  ⟨w.eligible, w.carry C Z hTest, fun hZext hAext hfuel₁ hfuel₂ =>
    typedPush_of_close_two_fuel (w.close C Z hTest) hZext hAext
      (fun κ => isExtQueryBounded_compSim_jucSigPlainDummySim m S (hAext κ)) hfuel₁ hfuel₂⟩

/-- Concrete `RuntimeBudget` `Profile.execCut` lift for eligible `A` at every corruption set `C`:
the test is carried to `jucSigExecCutTarget` at the same budget, with the bounds of
`jucSigPlain_typedPush_advantage_le_eufCma` on the advantage (no `S.EUFCMA`). -/
theorem jucSigPlain_execCut_typedPush_concrete
    (hA : (jucSigPlainExecCutSource m control).Eligible control A) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R) (draw : Sampler)
    {κ : ℕ} {r : RuntimeBudget} {minCap₁ minCap₂ : ℕ → ℕ} (hmin : minCap₂ κ ≤ minCap₁ κ)
    (hTest : (ConcreteProfile.ofRuntime (jucPartyPort m) control
      (jucSigPlainExecCutSource m control) minCap₁).tester κ r A C Z draw) :
    let Sim := compSim (jucSigPlainDummySim m S) A
    (jucSigExecCutTarget m control).Eligible control Sim ∧
      (ConcreteProfile.ofRuntime (jucPartyPort m) control
        (jucSigExecCutTarget m control) minCap₂).tester κ r Sim C Z draw ∧
      ∀ {tA : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}, (A κ C).IsExtQueryBounded tA →
        (∀ z ∈ (draw κ).eval.support, ∃ bZ, ProbOracleComp.IsQueryBounded (Z κ z) bZ ∧
          ucPullBridgeFuel bZ tA ≤ fuel₁ κ z ∧
          ucPullBridgeFuel bZ (tA * jucSigSimBudget m C) ≤ fuel₂ κ z) →
        let adv := Game.advantage
          (ucTypedPushSampled (jucSigPlainProtocol m S) A C Z fuel₁ draw κ)
          (ucTypedPushSampled (fsig.multiSession (Fin m)).toProtocol Sim C Z fuel₂ draw κ)
        ((0 : Fin 2) ∈ C → adv = 0) ∧ adv ≤ Game.succProbability
          (S.eufCmaGame (ucForger S C (innerTester (jucSigHybrid m) C A Z) draw) κ).eval :=
  ⟨⟨JucPlainInternal.isPPT_compSim_plainDummySim m S hA.2, trivial⟩,
    ⟨execCap_multiSig_compSim_plainDummySim_of_cost m S control hA.1 hA.2.requestCostBounded C
      hTest.1, hmin.trans hTest.2.1, hTest.2.2⟩,
    fun hAext hsuff => jucSigPlain_typedPush_advantage_le_eufCma m S A C Z draw hAext hsuff⟩

/-- Uniform closed strict-PPT output laws for sufficiently fueled real and ideal typed-push runs,
certified via `eval_exec_ucTypedPushSystem` (not a TM running `TypedPush`), without
`SteadyAdversaryAdmissible` or `S.EUFCMA`. -/
theorem isPPT_exec_jucSigPlain_typedPush_of_cost (hA : A.IsPPT (jucSigPlainNetPort m) control)
    (hAcost : AdversaryRequestCostBounded (jucSigPlainNetPort m) control A) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hZ : Z.IsPPT (jucPartyPort m) control)
    (hCost : HasPolyRequestCost (jucPartyPort m) control Z)
    {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZext : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAext : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * jucSigSimBudget m C) ≤ fuel₂ κ z) :
    IsPPT encBool (fun κ z =>
        exec (ucTypedPushSystem (jucSigPlainProtocol m S) A C Z κ) z (fuel₁ κ z)) ∧
      IsPPT encBool (fun κ z => exec (ucTypedPushSystem (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigPlainDummySim m S) A) C Z κ) z (fuel₂ κ z)) :=
  ⟨isPPT_typedPush_of_eq (isPPT_real_exec_jucSigPlain_of_cost m S control hA hAcost C hZ hCost)
      hZext hAext hfuel₁,
    isPPT_typedPush_of_eq (isPPT_ideal_exec_jucSigPlain_of_cost m S control hA hAcost C hZ hCost)
      hZext (fun κ => isExtQueryBounded_compSim_jucSigPlainDummySim m S (hAext κ)) hfuel₂⟩

end ExecCut

/-! ### 4. Converse: tagged unforgeability is necessary -/

section Converse
variable {m : ℕ} (j : Fin m) (S : WordSignatureScheme)
  (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
    (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)

/-- Exact typed-push advantage of `jucPlainForgerEnv m j forger` at `C = ∅`, against every
simulator `sim` (no query or runtime bound) and every ideal fuel `fuel₂`. -/
theorem jucSigPlain_typedPush_advantage_jucPlainForgerEnv_eq (forger : Forger) {κ q fuel₁ : ℕ}
    (fuel₂ : ℕ) (z : List Bool) (hf : ∀ pk, ProbOracleComp.IsQueryBounded (forger κ pk) q)
    (hfuel₁ : ucPullBridgeFuel (4 * q + 9) 1 ≤ fuel₁) :
    Game.advantage
        (exec (ucTypedPushSystem (jucSigPlainProtocol m S) (dummyAdversary 2 _ _) ∅
          (jucPlainForgerEnv m j forger) κ) z fuel₁).eval
        (exec (ucTypedPushSystem (fsig.multiSession (Fin m)).toProtocol sim ∅
          (jucPlainForgerEnv m j forger) κ) z fuel₂).eval =
      Game.succProbability (S.eufCmaGame (tagForger j forger) κ).eval := by
  rw [eval_exec_ucTypedPushSystem _ (dummyAdversary 2 _ _) ∅ _ κ z
      (jucPlainForgerEnv_isQueryBounded m j forger κ q hf z) (Machine.isExtQueryBounded_id _)
      hfuel₁,
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false _ sim ∅ _ κ z
      (eval_exec_multiSig_jucPlainForgerEnv m j sim forger κ z) fuel₂,
    eval_exec_jucSigPlain_jucPlainForgerEnv, Game.advantage_pure_false]

/-- Necessity of session-`j` tagged unforgeability: if `sim` (no query or runtime bound) makes
typed-push dummy-adversary runs close on `jucPlainForgerEnv m j forger` for every oracle-PPT
`forger` with a `pk`-independent signing-query bound, at some ideal fuel, then every oracle-PPT
session-`j` forger succeeds against `S` with negligible probability. -/
theorem eufCmaOnTagged_of_jucSigPlain_typedPush_dummy
    (hclose : ∀ forger : Forger, IsOraclePPT (encProd encBits encBits) forger →
      ∀ qF : ℕ → ℕ, (∀ κ pk, ProbOracleComp.IsQueryBounded (forger κ pk) (qF κ)) →
      ∃ fuel₂ : ℕ → List Bool → ℕ, UC.Computational.Close
        (fun κ z => exec (ucTypedPushSystem (jucSigPlainProtocol m S) (dummyAdversary 2 _ _) ∅
          (jucPlainForgerEnv m j forger) κ) z (ucPullBridgeFuel (4 * qF κ + 9) 1))
        (fun κ z => exec (ucTypedPushSystem (fsig.multiSession (Fin m)).toProtocol sim ∅
          (jucPlainForgerEnv m j forger) κ) z (fuel₂ κ z)))
    {forger : Forger} (hforger : IsOraclePPT (encProd encBits encBits) forger) :
    Negligible fun κ => Game.succProbability (S.eufCmaGame (tagForger j forger) κ).eval := by
  obtain ⟨forger', qF, hppt, hqb, hagree⟩ := exists_uniformQueryBounded_forger S hforger
  obtain ⟨fuel₂, hcl⟩ := hclose forger' hppt qF hqb
  refine negligible_of_le (hcl (fun _ => pure []) (ComputableInPolyTime.const []).isPPTOn)
    fun κ => ?_
  have heval : (S.eufCmaGame (tagForger j forger') κ).eval =
      (S.eufCmaGame (tagForger j forger) κ).eval := by
    simp only [WordSignatureScheme.eufCmaGame, ProbComp.eval_bind]
    exact PMF.bind_congr_on_support _ _ _ fun keys hkeys => by
      simp only [tagForger, hagree κ keys hkeys]
  simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind,
    jucSigPlain_typedPush_advantage_jucPlainForgerEnv_eq j S sim forger' (fuel₂ κ []) []
      (hqb κ) le_rfl, heval, le_rfl]

/-- Typed-push separation for the broken scheme `dyadicBrokenSig S b num`: at real fuel at least
`ucPullBridgeFuel 9 1 = 37` and arbitrary ideal fuel, no simulator achieves an error below
`min (2 ^ b) num / 2 ^ b` on a class admitting `jucPlainForgerEnv m j zeroPairForger` at `C = ∅`. -/
theorem not_jucSigPlain_typedPush_indistinguishableWithin_dyadic {b num κ : ℕ} {Resource : Type*}
    {Within : ℕ → Resource →
      UCTest 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucPlainRoutedQ m) JucPlainRoutedR →
      Prop}
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0} {r : Resource} {z : List Bool}
    (hadmit : Within κ r ⟨∅, jucPlainForgerEnv m j zeroPairForger, z⟩)
    (hfuel₁ : ucPullBridgeFuel 9 1 ≤ fuel₁ κ z)
    (hlt : ε κ r < (min (2 ^ b) num : ℝ≥0) / (2 ^ b : ℝ≥0)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (jucSigPlainProtocol m (dyadicBrokenSig S b num))
          (dummyAdversary 2 _ _) fuel₁)
        (ucTypedPushGame (fsig.multiSession (Fin m)).toProtocol sim fuel₂) Within ε := fun h => by
  have hle := h κ r _ hadmit
  dsimp only [ucTypedPushGame, typedPushGame] at hle
  rw [jucSigPlain_typedPush_advantage_jucPlainForgerEnv_eq j (dyadicBrokenSig S b num) sim
      zeroPairForger (q := 0) (fuel₂ κ z) z (fun _ => .pure _ 0) hfuel₁,
    succProbability_eufCmaGame_tagForger_dyadicBrokenSig] at hle
  exact hle.not_gt hlt

end Converse

/-! ### 5. Fuel thresholds of the ideal run and truncation separation -/

/-- Exact ideal-side fuel thresholds of `repeatPushProbeEnv` against `jucSigPlainDummySim m S`:
`ucPullBridgeFuel bZ 0 = 2 * bZ + 1` on `tickKeyGen`, which the simulator answers alone, and
`ucPullBridgeFuel bZ 1 = 4 * bZ + 1` on every party-routed query `.inl p`. -/
theorem jucSigPlain_typedPush_ideal_fuel_threshold (m : ℕ) (S : WordSignatureScheme)
    (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) (bZ : ℕ) :
    let Si (q : JucPlainRoutedQ m) := ucTypedPushSystem (fsig.multiSession (Fin m)).toProtocol
      (jucSigPlainDummySim m S) C (repeatPushProbeEnv q bZ) κ
    ((∀ f, f < ucPullBridgeFuel bZ 0 →
        (run (Si (.inr (.inr (.inr .tickKeyGen)))) z f).eval = PMF.pure none) ∧
      ∀ f, ucPullBridgeFuel bZ 0 ≤ f →
        (run (Si (.inr (.inr (.inr .tickKeyGen)))) z f).eval = PMF.pure (some true)) ∧
    ∀ p, (∀ f, f < ucPullBridgeFuel bZ 1 → (run (Si (.inl p)) z f).eval = PMF.pure none) ∧
      ∀ f, ucPullBridgeFuel bZ 1 ≤ f → (run (Si (.inl p)) z f).eval = PMF.pure (some true) :=
  ⟨eval_run_repeatPushProbeEnv_of_reply _ _ C _ κ z bZ fun _ => ⟨_, _, rfl⟩, fun p =>
    eval_run_repeatPushProbeEnv_of_forward _ _ C _ κ z bZ (fun _ _ => True)
      (fun _ _ _ _ => trivial) fun _ _ _ => ⟨.inl p, _, rfl, fun _ _ => ⟨_, _, rfl, trivial⟩⟩⟩

/-- Under-fueling the real side (below `ucPullBridgeFuel bZ 1`) or the ideal side (below
`ucPullBridgeFuel bZ (min m 1)`) while the other finishes refutes `ucWithinCalls` with `ε < 1`, for
every scheme `S`. -/
theorem not_jucSigPlain_typedPush_indistinguishableWithin_of_lt_fuel (m : ℕ)
    (S : WordSignatureScheme) {fuel₁ fuel₂ : ℕ → List Bool → ℕ} {ε : ℕ → ℕ → ℝ≥0} {κ bZ : ℕ}
    {z : List Bool}
    (hfuel : (fuel₁ κ z < ucPullBridgeFuel bZ 1 ∧ ucPullBridgeFuel bZ 0 ≤ fuel₂ κ z) ∨
      (ucPullBridgeFuel bZ 1 ≤ fuel₁ κ z ∧ fuel₂ κ z < ucPullBridgeFuel bZ (min m 1)))
    (hε : ε κ bZ < 1) : ¬ Game.IndistinguishableWithin
      (ucTypedPushGame (jucSigPlainProtocol m S) (dummyAdversary 2 _ _) fuel₁)
      (ucTypedPushGame (fsig.multiSession (Fin m)).toProtocol (jucSigPlainDummySim m S) fuel₂)
      ucWithinCalls ε := by
  intro h
  have hcontra (q : JucPlainRoutedQ m) (hsep : Game.advantage
      (typedPushGame (ucTypedPushSystem (jucSigPlainProtocol m S) (dummyAdversary 2 _ _) ∅
        (repeatPushProbeEnv q bZ) κ) z (fuel₁ κ z))
      (typedPushGame (ucTypedPushSystem (fsig.multiSession (Fin m)).toProtocol
        (jucSigPlainDummySim m S) ∅ (repeatPushProbeEnv q bZ) κ) z (fuel₂ κ z)) = 1) : False :=
    hε.not_ge (hsep ▸ h κ bZ ⟨∅, repeatPushProbeEnv q bZ, z⟩
      (repeatPushProbeEnv_isQueryBounded q bZ κ z))
  have hR := fun q => eval_run_repeatPushProbeEnv_dummy (jucSigPlainProtocol m S) ∅ q κ z bZ
  obtain ⟨⟨hTlt, hTge⟩, hP⟩ := jucSigPlain_typedPush_ideal_fuel_threshold m S ∅ κ z bZ
  rcases hfuel with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hcontra _ ((advantage_typedPushGame_of_eval_run_eq_pure ((hR _).1 _ h1)
      (hTge _ h2)).trans rfl)
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact hcontra _ ((advantage_typedPushGame_of_eval_run_eq_pure ((hR _).2 _ h1)
        (hTlt _ (by simpa using h2))).trans rfl)
    · rw [Nat.min_eq_right (Nat.one_le_iff_ne_zero.mpr hm.ne')] at h2
      exact hcontra _ ((advantage_typedPushGame_of_eval_run_eq_pure ((hR _).2 _ h1)
        ((hP (0, ⟨⟨0, hm⟩, .pollKey⟩)).1 _ h2)).trans rfl)

/-! ### 6. Inline closed non-vacuity and boundary witnesses -/

-- Witness 1, for every base scheme `S`: the exact simulator budget at `m = 2` with an honest and a
-- corrupted signer; a closed forging run with advantage exactly `1 / 2` at real fuel `37` against
-- the honest-case simulator at every ideal fuel; and its zero error once the signer is corrupted.
private example (S : WordSignatureScheme) (f₂ : ℕ) :
    let S' := dyadicBrokenSig S 1 1
    let D := dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR
    let Z := jucPlainForgerEnv 2 0 zeroPairForger
    let F := (fsig.multiSession (Fin 2)).toProtocol
    (¬ (jucSigPlainDummySim 2 S' 0 ∅).IsExtQueryBounded 1 ∧
      (jucSigPlainDummySim 2 S' 0 {0}).IsExtQueryBounded 1) ∧
    Game.advantage (exec (ucTypedPushSystem (jucSigPlainProtocol 2 S') D ∅ Z 0) [] 37).eval
      (exec (ucTypedPushSystem F (jucSigPlainDummySim 2 S') ∅ Z 0) [] f₂).eval = 1 / 2 ∧
    (run (ucTypedPushSystem (jucSigPlainProtocol 2 S') D {0} Z 0) [] 37).eval =
      (run (ucTypedPushSystem F (compSim (jucSigPlainDummySim 2 S') D) {0} Z 0) [] 37).eval := by
  intro S' D Z F
  have hf (pk) : ProbOracleComp.IsQueryBounded (zeroPairForger 0 pk) 0 := .pure _ 0
  refine ⟨⟨fun h => ?_, (jucSigPlainDummySim_isExtQueryBounded_iff 2 S' 0 {0} 1).mpr (by decide)⟩,
    ?_, ?_⟩
  · exact absurd ((jucSigPlainDummySim_isExtQueryBounded_iff 2 S' 0 ∅ 1).mp h) (by decide)
  · rw [jucSigPlain_typedPush_advantage_jucPlainForgerEnv_eq 0 S' _ zeroPairForger f₂ [] hf
      (by decide), succProbability_eufCmaGame_tagForger_dyadicBrokenSig]
    norm_num
  · exact eval_run_jucSigPlain_typedPush_eq_of_mem 2 S' D (by decide) Z 0 []
      (jucPlainForgerEnv_isQueryBounded 2 0 zeroPairForger 0 0 hf [])
      (Machine.isExtQueryBounded_id _) (by decide) (by decide)

-- Witness 2: for every EUF-CMA scheme and every `C`, an interacting, input-reading strict-PPT
-- environment at `m = 2` meets the hypotheses of both `Profile.execCut` lifts, the concrete
-- `RuntimeBudget` lift, and the closed `IsPPT` laws.
private example (S : WordSignatureScheme) (hS : S.EUFCMA) (C : Finset (Fin 2)) :
    let P := jucSigPlainNetPort 2
    let D := dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR
    let F := (fsig.multiSession (Fin 2)).toProtocol
    let T := jucSigPlainDummySim 2 S
    let Z : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput
        (JucPlainRoutedQ 2) JucPlainRoutedR := fun _ z => (fun r => decide (P.reply r = z)) <$>
      ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inr (Sum.inr SigNetQ.tickKeyGen))))
    let R f κ z := exec (ucTypedPushSystem (jucSigPlainProtocol 2 S) D C Z κ) z f
    UC.Computational.Close (R 5) (fun κ z => exec (ucTypedPushSystem F T C Z κ) z 7) ∧
      UC.Computational.Close (R 5) (fun κ z => exec (ucTypedPushSystem F (compSim T D) C Z κ) z 7) ∧
      IsPPT encBool (R 5) ∧ ∃ r : RuntimeBudget,
        (ConcreteProfile.ofRuntime (jucPartyPort 2) P (jucSigExecCutTarget 2 P)
          fun _ => 0).tester 0 r (compSim T D) C Z fun _ => pure [true] := by
  intro P D F T Z R
  let iE := WordInterface.exec (jucPartyPort 2) P
  let qp : (Fin 2 × SubSessionInput (Fin 2) SigInput) ⊕ JucPlainRoutedQ 2 :=
    .inr (.inr (.inr (.inr .tickKeyGen)))
  have haux : ComputableInPolyTime EnvParam.aux encEnvParam encBits := by fun_prop
  have hq := iE.isOraclePPTOn_lowerWith_query (input := encEnvParam) (query := fun _ => qp)
    (limit := EnvParam.replyBound) (.const _) (.const _) (by fun_prop)
  have hZ : Z.IsPPT (jucPartyPort 2) P :=
    (hq.map_with (f := fun e w => decide (w = e.aux))
      ((ComputableInPolyTime.snd _ _).decide_eq' (haux.comp (.fst _ _)))).congr fun e _ o s =>
      congrArg (fun p => ProbOracleComp.runWith o p s) <| by
        simp only [Z, qp, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply,
          ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure]
        rfl
  let B0 := iE.requestCost (.inr qp)
  have hZc : HasPolyRequestCost (jucPartyPort 2) P Z := ⟨fun _ => B0, .const _, fun _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)⟩
  have hZe : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) 1 := fun _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  have hf7 : ucPullBridgeFuel 1 (jucSigSimBudget 2 C) ≤ 7 := by
    dsimp only [ucPullBridgeFuel, jucSigSimBudget]
    split_ifs <;> omega
  have hf7' : ucPullBridgeFuel 1 (1 * jucSigSimBudget 2 C) ≤ 7 := (Nat.one_mul _).symm ▸ hf7
  have hD := jucSigPlainExecCutSource_eligible_dummy 2
  have hId := fun _ : ℕ =>
    Machine.isExtQueryBounded_id (netSpec (JucPlainRoutedQ 2) JucPlainRoutedR)
  obtain ⟨sched, _, hle, hrun⟩ := Computational.exists_polyRuntimeSchedule hZ
    (ComputableInPolyTime.const [true]).isPPTOn (fun _ => 0) (.const 0)
  obtain ⟨_, _, hcd⟩ := jucSigPlain_execCut_dummy_typedPush_close 2 S hS C Z ⟨hZ, hZc⟩
  obtain ⟨_, _, hcg⟩ := jucSigPlain_execCut_typedPush_close 2 S P hS hD C Z ⟨hZ, hZc⟩
  obtain ⟨_, ht, _⟩ := jucSigPlain_execCut_typedPush_concrete 2 S P hD C Z (fun _ => pure [true])
    (minCap₁ := fun _ => 0) (minCap₂ := fun _ => 0) le_rfl ⟨hZc, hle 0, hrun 0⟩
  exact ⟨hcd hZe (fun _ _ => by decide) fun _ _ => hf7,
    hcg hZe hId (fun _ _ => by decide) fun _ _ => hf7',
    (isPPT_exec_jucSigPlain_typedPush_of_cost 2 S P hD.1 hD.2.requestCostBounded C hZ hZc hZe hId
      (fuel₁ := fun _ _ => 5) (fuel₂ := fun _ _ => 7) (fun _ _ => by decide)
      fun _ _ => hf7').1, sched 0, ht⟩

end Cslib.Crypto.Protocols.UC.TypedPush
