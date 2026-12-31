/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.PolyTime
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeTwoParty.Budgets
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushThresholds
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Fuel-Timeout Separations and Two-Party Honest Threshold in `UC.TypedPush`

Proves asymmetric initial-state fuel-timeout separations between `randSFE2ProtocolOfBitOT`,
`randSFE2ProtocolOfHCom2`, `randSFE2ProtocolOfHComAnd`, and `fsfeRandPolyTime`, plus a two-party
shared-tape honest completion witness on `fsfeRandPolyTime`. Original library infrastructure
(no hardness assumptions; timeout separations reflect fuel exhaustion, not attacks):

* Full corruption (`repeatPushProbeEnv`): ideal `2 * bZ + 1` vs. real `4 * bZ + 1` for all `bZ`.
* Partial corruption (`pushProbeEnv` on `randSFE2OuterQ .abort`): real `≥ 5` vs. ideal `6`/`7`.
* Honest witness (`randSFE2IdealHonestEnv`, `wIn = wRand = wOut = 1`, `Cset = ∅`): `16` vs. `17`
  (below `ucPullBridgeFuel 6 1 = 25`; end-to-end runs through `hComMulSimWord` /
  `dynStringOTWordSim` are outside this module).

## Main definitions

* `Cslib.Crypto.Protocols.UC.randSFE2IdealHonestEnv`: 6-query two-party honest environment.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFE2OfBitOT_univ_probe_threshold`,
  `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFE2OfHCom2_univ_probe_threshold`,
  `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFE2OfHComAnd_univ_probe_threshold`:
  full-corruption asymmetric fuel thresholds.
* `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFE2OfBitOT_abort_threshold`,
  `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFE2OfHCom2_abort_threshold`,
  `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFE2OfHComAnd_abort_threshold`:
  partial-corruption `.abort` asymmetric fuel thresholds.
* `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_fsfeRandPolyTime_honest_threshold`:
  two-party shared-tape honest completion and exact fuel threshold `16` vs. `17`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability

/-! ### Endpoint-specialized fuel-timeout separations -/

private theorem fsfeRandPolyTime_backdoor_det {wIn wRand wOut : ℕ → ℕ}
    {F : ℕ × List Bool → List Bool} {Cset : Finset (Fin 2)} {κ : ℕ}
    (bq : SFEBackdoor 2)
    (sP : (ucProtoComp (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol κ Cset).State) :
    ∃ r sP', (ucProtoComp (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol κ Cset).handle
      ⟨.netQuery, .inr bq⟩ sP = pure (.emit .netReply r, sP') :=
  ⟨.inr (RandSFEFamilyState.backdoor bq sP).1, (RandSFEFamilyState.backdoor bq sP).2,
    (ucProtoComp_handle_net ..).trans rfl⟩

/-- Full-corruption asymmetric fuel threshold for `randSFE2ProtocolOfBitOT` vs. `fsfeRandPolyTime`:
exact ideal `2 * bZ + 1` vs. exact real `4 * bZ + 1` on `repeatPushProbeEnv q bZ`. -/
theorem eval_run_ucTypedPushSystem_randSFE2OfBitOT_univ_probe_threshold
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (F : ℕ × List Bool → List Bool) (q : RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfBitOTNetQ)
    (bZ κ : ℕ) (z : List Bool) :
    let real := ucTypedPushSystem (randSFE2ProtocolOfBitOT wIn wRand wOut C)
      (dummyAdversary 2 _ _) Finset.univ (repeatPushProbeEnv q bZ) κ
    let ideal := ucTypedPushSystem (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
      (randSFE2SimOfBitOT wIn wRand wOut C) Finset.univ (repeatPushProbeEnv q bZ) κ
    (∀ fuel, fuel < ucPullBridgeFuel bZ 0 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, ucPullBridgeFuel bZ 0 ≤ fuel →
        (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, ucPullBridgeFuel bZ 0 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ < ucPullBridgeFuel bZ 1 then 1 else 0) :=
  eval_run_ucTypedPushSystem_univ_probe_threshold _ _ _ (by
    simpa [randSFE2SimExtBound] using
      isExtQueryBounded_randSFE2SimOfBitOT wIn wRand wOut C κ Finset.univ) q bZ z

/-- Full-corruption asymmetric fuel threshold for `randSFE2ProtocolOfHCom2` vs. `fsfeRandPolyTime`:
exact ideal `2 * bZ + 1` vs. exact real `4 * bZ + 1` on `repeatPushProbeEnv q bZ`. -/
theorem eval_run_ucTypedPushSystem_randSFE2OfHCom2_univ_probe_threshold
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (F : ℕ × List Bool → List Bool) (q : RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfHCom2NetQ)
    (bZ κ : ℕ) (z : List Bool) :
    let real := ucTypedPushSystem (randSFE2ProtocolOfHCom2 wIn wRand wOut C)
      (dummyAdversary 2 _ _) Finset.univ (repeatPushProbeEnv q bZ) κ
    let ideal := ucTypedPushSystem (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
      (randSFE2SimOfHCom2 wIn wRand wOut C) Finset.univ (repeatPushProbeEnv q bZ) κ
    (∀ fuel, fuel < ucPullBridgeFuel bZ 0 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, ucPullBridgeFuel bZ 0 ≤ fuel →
        (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, ucPullBridgeFuel bZ 0 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ < ucPullBridgeFuel bZ 1 then 1 else 0) :=
  eval_run_ucTypedPushSystem_univ_probe_threshold _ _ _ (by
    simpa [randSFE2SimExtBound] using
      isExtQueryBounded_randSFE2SimOfHCom2 wIn wRand wOut C κ Finset.univ) q bZ z

/-- Full-corruption asymmetric fuel threshold for `randSFE2ProtocolOfHComAnd` vs.
`fsfeRandPolyTime`: exact ideal `2 * bZ + 1` vs. exact real `4 * bZ + 1` on
`repeatPushProbeEnv q bZ`. -/
theorem eval_run_ucTypedPushSystem_randSFE2OfHComAnd_univ_probe_threshold
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (F : ℕ × List Bool → List Bool) (q : RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfHComAndNetQ)
    (bZ κ : ℕ) (z : List Bool) :
    let real := ucTypedPushSystem (randSFE2ProtocolOfHComAnd wIn wRand wOut C)
      (dummyAdversary 2 _ _) Finset.univ (repeatPushProbeEnv q bZ) κ
    let ideal := ucTypedPushSystem (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
      (randSFE2SimOfHComAnd wIn wRand wOut C) Finset.univ (repeatPushProbeEnv q bZ) κ
    (∀ fuel, fuel < ucPullBridgeFuel bZ 0 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, ucPullBridgeFuel bZ 0 ≤ fuel →
        (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, ucPullBridgeFuel bZ 0 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ < ucPullBridgeFuel bZ 1 then 1 else 0) :=
  eval_run_ucTypedPushSystem_univ_probe_threshold _ _ _ (by
    simpa [randSFE2SimExtBound] using
      isExtQueryBounded_randSFE2SimOfHComAnd wIn wRand wOut C κ Finset.univ) q bZ z

/-- Partial-corruption `.abort` fuel threshold for `randSFE2ProtocolOfBitOT` vs. `fsfeRandPolyTime`:
ideal times out for `fuel ≤ 6` and completes from `7`, while real completes from `5`. -/
theorem eval_run_ucTypedPushSystem_randSFE2OfBitOT_abort_threshold
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (F : ℕ × List Bool → List Bool)
    {Cset : Finset (Fin 2)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (κ : ℕ) (z : List Bool) :
    let q := randSFE2OuterQ (NQ := HComMulOfBitOTRealQ) .abort
    let real := ucTypedPushSystem (randSFE2ProtocolOfBitOT wIn wRand wOut C)
      (dummyAdversary 2 _ _) Cset (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
      (randSFE2SimOfBitOT wIn wRand wOut C) Cset (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 6 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 7 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 5 ≤ fuel₁ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₂ ≤ 6 then 1 else 0) :=
  eval_run_ucTypedPushSystem_twoQuery_probe_threshold (randSFE2ProtocolOfBitOT wIn wRand wOut C)
    (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol (randSFE2SimOfBitOT wIn wRand wOut C)
    (compSim (randSFEHonestSim 2 wIn wRand) (hybridSim (maliciousGMW2CircuitFamilyDummySimOfBitOT
      (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit 2 wIn wRand wOut C)))) Cset κ z
    (randSFE2OuterQ .abort) (.inr .query) (.inr .abort)
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))))))
    (by
      dsimp only [randSFE2SimOfBitOT, fullCorruptionSim]
      exact ite_eq_right hneU)
    (randSFE2OfBitOT_honest_handle_abort wIn wRand wOut C hne0 hneU)
    (fsfeRandPolyTime_backdoor_det .query) (fsfeRandPolyTime_backdoor_det .abort)

/-- Partial-corruption `.abort` fuel threshold for `randSFE2ProtocolOfHCom2` vs. `fsfeRandPolyTime`:
ideal times out for `fuel ≤ 6` and completes from `7`, while real completes from `5`
(reversing full corruption). -/
theorem eval_run_ucTypedPushSystem_randSFE2OfHCom2_abort_threshold
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (F : ℕ × List Bool → List Bool)
    {Cset : Finset (Fin 2)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (κ : ℕ) (z : List Bool) :
    let q := randSFE2OuterQ (NQ := HComMulOfHCom2RealQ) .abort
    let real := ucTypedPushSystem (randSFE2ProtocolOfHCom2 wIn wRand wOut C)
      (dummyAdversary 2 _ _) Cset (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
      (randSFE2SimOfHCom2 wIn wRand wOut C) Cset (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 6 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 7 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 5 ≤ fuel₁ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₂ ≤ 6 then 1 else 0) :=
  eval_run_ucTypedPushSystem_twoQuery_probe_threshold (randSFE2ProtocolOfHCom2 wIn wRand wOut C)
    (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol (randSFE2SimOfHCom2 wIn wRand wOut C)
    (compSim (randSFEHonestSim 2 wIn wRand) (hybridSim (maliciousGMW2CircuitFamilyDummySimOfHCom2
      (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit 2 wIn wRand wOut C)))) Cset κ z
    (randSFE2OuterQ .abort) (.inr .query) (.inr .abort)
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))))))
    (by
      dsimp only [randSFE2SimOfHCom2, fullCorruptionSim]
      exact ite_eq_right hneU)
    (randSFE2OfHCom2_honest_handle_abort wIn wRand wOut C hne0 hneU)
    (fsfeRandPolyTime_backdoor_det .query) (fsfeRandPolyTime_backdoor_det .abort)

/-- Partial-corruption `.abort` fuel threshold for `randSFE2ProtocolOfHComAnd` vs.
`fsfeRandPolyTime`: ideal times out for `fuel ≤ 6` and completes from `7`, while real completes
from `5` (reversing full corruption). -/
theorem eval_run_ucTypedPushSystem_randSFE2OfHComAnd_abort_threshold
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (F : ℕ × List Bool → List Bool)
    {Cset : Finset (Fin 2)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (κ : ℕ) (z : List Bool) :
    let q := randSFE2OuterQ (NQ := RoutedNetQ 2 HComMulInput HComMulCompNetQ) .abort
    let real := ucTypedPushSystem (randSFE2ProtocolOfHComAnd wIn wRand wOut C)
      (dummyAdversary 2 _ _) Cset (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
      (randSFE2SimOfHComAnd wIn wRand wOut C) Cset (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 6 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 7 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 5 ≤ fuel₁ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₂ ≤ 6 then 1 else 0) :=
  eval_run_ucTypedPushSystem_twoQuery_probe_threshold (randSFE2ProtocolOfHComAnd wIn wRand wOut C)
    (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol (randSFE2SimOfHComAnd wIn wRand wOut C)
    (compSim (randSFEHonestSim 2 wIn wRand) (hybridSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd
      (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit 2 wIn wRand wOut C)))) Cset κ z
    (randSFE2OuterQ .abort) (.inr .query) (.inr .abort)
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))))))
    (by
      dsimp only [randSFE2SimOfHComAnd, fullCorruptionSim]
      exact ite_eq_right hneU)
    (randSFE2OfHComAnd_honest_handle_abort wIn wRand wOut C hne0 hneU)
    (fsfeRandPolyTime_backdoor_det .query) (fsfeRandPolyTime_backdoor_det .abort)

/-! ### Two-party shared-tape honest completion witness on `fsfeRandPolyTime` -/

/-- Six-query two-party honest environment for `fsfeRandPolyTime`: submits `x₀` and `x₁`, delivers
outputs to parties `0` and `1` via the ideal backdoor, polls both parties, and checks `accept`. -/
@[expose] def randSFE2IdealHonestEnv (x₀ x₁ : List Bool)
    (accept : Option (SFEOutput (List Bool)) → Option (SFEOutput (List Bool)) → Bool) :
    Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2)) :=
  fun _ _ => do
    let _ ← queryParty 0 (.input x₀)
    let _ ← queryParty 1 (.input x₁)
    let _ ← queryAdv (.inr (.deliver 0))
    let _ ← queryAdv (.inr (.deliver 1))
    let y₀ ← queryParty 0 .query
    let y₁ ← queryParty 1 .query
    pure (accept y₀ y₁)

/-- **Two-party shared-tape honest completion and exact fuel threshold** on
`fsfeRandPolyTime 2`: for `wIn = wRand = wOut = 1`, `Cset = ∅`, and
`F (_, xs) := let r := xs.getD 0 false ^^ xs.getD 1 false ^^ xs.getD 2 false; [r, r]`,
`randSFE2IdealHonestEnv` checks that both parties receive the same single bit
(`some (.output [u])`, `some (.output [v])`, `u = v`), times out with probability `1` for every
`fuel ≤ 16`, and accepts with probability `1` from `fuel = 17` on (strictly below
`ucPullBridgeFuel 6 1 = 25`), exercising both parties and the uniform 1-bit shared random tape. -/
theorem eval_run_ucTypedPushSystem_fsfeRandPolyTime_honest_threshold
    (b₀ b₁ : Bool) (κ : ℕ) (z : List Bool) :
    let F : ℕ × List Bool → List Bool := fun (_, xs) =>
      let r := xs.getD 0 false ^^ xs.getD 1 false ^^ xs.getD 2 false
      [r, r]
    let Z := randSFE2IdealHonestEnv [b₀] [b₁] fun y₀ y₁ =>
      match y₀, y₁ with
      | some (.output [u]), some (.output [v]) => decide (u = v)
      | _, _ => false
    let sys := ucTypedPushSystem
      (fsfeRandPolyTime 2 (fun _ => 1) (fun _ => 1) (fun _ => 1) F).toProtocol
      (dummyAdversary 2 _ _) ∅ Z κ
    (∀ fuel, fuel ≤ 16 → (TypedPush.run sys z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 17 ≤ fuel → (TypedPush.run sys z fuel).eval = PMF.pure (some true)) ∧
      17 < ucPullBridgeFuel 6 1 := by
  intro F Z sys
  refine ⟨fun _ hf => eval_run_ucTypedPushSystem_dummy_eq_none _ ∅ Z κ z (k := 16)
      (fun _ _ _ _ _ _ => rfl) hf, fun fuel hf => ?_, by decide⟩
  let IdF := fsfeRandPolyTime 2 (fun _ => 1) (fun _ => 1) (fun _ => 1) F
  let mk (inp : Fin 2 → Option (List Bool)) (del : Fin 2 → Bool) (t : List Bool) : IdF.State :=
    { base := { secParam := κ, sfe := { inputs := inp, delivered := del } }, tape := t }
  have ⟨h10, h01⟩ : (1 : Fin 2) ≠ 0 ∧ (0 : Fin 2) ≠ 1 := by decide
  let inpA := Function.update (fun _ : Fin 2 => (none : Option (List Bool))) 0 (some [b₀])
  let inpB := Function.update inpA 1 (some [b₁])
  let delB := Function.update (Function.update (fun _ : Fin 2 => false) 0 true) 1 true
  let sI : IdF.State := mk (fun _ => none) (fun _ => false) [false]
  have hpull : (UC.exec IdF.toProtocol (dummyAdversary 2 _ _) ∅ Z κ z).eval = PMF.pure true := by
    rw [UC.exec, Machine.eval_run_eq_bind_closeEval]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨sA, s0⟩ hms => ?_
    obtain rfl : s0 = sI := by
      simp only [IdF, IdealFunctionality.toProtocol, fsfeRandPolyTime, execMachine, Machine.comp,
        corruptRouter] at hms
      supp_cases hms with ⟨_, _, _, -⟩
      rfl
    have hi0 : ((IdF.onInput 0 (.input [b₀])).run sI).eval =
        PMF.pure (none, mk inpA (fun _ => false) [false]) := by
      simp [IdF, fsfeRandPolyTime, sI, mk, inpA, RandSFEFamilyState.inputWith, SFEState.input,
        SFEFamilyState.submit, SFEState.allSubmitted, StateT.run, Fin.forall_fin_two, h10]
    have hi1 : ((IdF.onInput 1 (.input [b₁])).run (mk inpA (fun _ => false) [false])).eval =
        PMF.map (fun t => (none, mk inpB (fun _ => false) t)) (BitString.uniformBits 1).eval := by
      simp [IdF, fsfeRandPolyTime, mk, inpA, inpB, RandSFEFamilyState.inputWith, SFEState.input,
        SFEFamilyState.submit, SFEState.allSubmitted, StateT.run, Fin.forall_fin_two, h10, h01]
    have hd (j : Fin 2) (del t) : ((IdF.onBackdoor (.deliver j)).run (mk inpB del t)).eval =
        PMF.pure (.ack, mk inpB (Function.update del j true) t) := by
      simp [IdF, fsfeRandPolyTime, mk, inpA, inpB, RandSFEFamilyState.backdoor, SFEState.backdoor,
        SFEFamilyState.backdoor, SFEState.allSubmitted, StateT.run, Fin.forall_fin_two, h01]
    have hq (i : Fin 2) (t) : ((IdF.onInput i .query).run (mk inpB delB t)).eval =
        PMF.pure (some (.output [b₀ != (b₁ != t[0]?.getD false)]), mk inpB delB t) := by
      fin_cases i <;> simp [IdF, fsfeRandPolyTime, mk, inpA, inpB, delB,
        RandSFEFamilyState.inputWith, SFEState.partyOutput, SFEState.eval?, StateT.run,
        Fin.forall_fin_two, h01, polyTimeSFEEval, F, List.ofFn_succ]
    have hqp (i : Fin 2) (x) := closeEval_execMachine_ideal_queryParty (α := Bool) IdF
      (dummyAdversary 2 _ _) κ (Finset.notMem_empty i) x
    have hbd (j : Fin 2) := closeEval_execMachine_ideal_dummyBack (α := Bool) IdF κ ∅ (.deliver j)
    have hstep {α β : Type} {p : PMF α} {v : α} {k : α → PMF β} (hp : p = PMF.pure v) :
        p.bind k = k v := hp ▸ PMF.pure_bind v k
    refine (congrArg (PMF.map Prod.fst) <| (hqp 0 (.input [b₀]) _ sA _).trans <|
      (hstep hi0).trans <| (hqp 1 (.input [b₁]) _ sA _).trans (hi1 ▸ PMF.bind_map ..)).trans ?_
    refine (PMF.map_bind ..).trans (Probability.PMF.bind_eq_pure_of_forall_mem_support fun t _ =>
      (congrArg (PMF.map Prod.fst) ?_).trans (PMF.pure_map Prod.fst (true, sA, mk inpB delB t)))
    exact (hbd 0 _ sA _).trans <| (hstep (hd 0 _ t)).trans <| (hbd 1 _ sA _).trans <|
      (hstep (hd 1 _ t)).trans <| (hqp 0 .query _ sA _).trans <| (hstep (hq 0 t)).trans <|
      (hqp 1 .query _ sA _).trans <| (hstep (hq 1 t)).trans <| (congrArg Machine.closeEval
        (Machine.runFrom_pure _ _ _)).trans <| (Machine.closeEval_pure _).trans <|
          congrArg PMF.pure (Prod.ext (decide_eq_true rfl) rfl)
  have hcost : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 2 * (1 + 1)))) (Z κ z) 16 := by
    dsimp only [Z, randSFE2IdealHonestEnv, queryParty, queryAdv, ProbOracleComp.query]
    exact (OracleComp.IsCostBounded.query _).bind fun _ => (OracleComp.IsCostBounded.query _).bind
      fun _ => (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => (OracleComp.IsCostBounded.query _).bind
          fun _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
  rw [eval_run_ucTypedPushSystem_of_cost _ (dummyAdversary 2 _ _) ∅ Z κ z hcost
    (Machine.isExtQueryBounded_id _) hf, hpull, PMF.pure_map]

end Cslib.Crypto.Protocols.UC
