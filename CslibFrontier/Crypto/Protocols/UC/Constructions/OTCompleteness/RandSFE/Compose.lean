/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.CodeLayout
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Realize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Simulation
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete

/-!
# Composing the Coin-Sharing Protocol with a Deterministic SFE Protocol

Library infrastructure (no cited theorem) shared by the realization modules of this directory. A
protocol `π` with simulator `S` for the deterministic family `xorRandCircuit` composes with
`randSFEHybrid` to a protocol for `fsfeRandCircuitFamily`. Its simulator layers `randSFEHonestSim`
over `S` if some party is honest, and otherwise runs the composed protocol locally
(`fullCorruptionSim`). The coin-sharing step is exact, so the advantage is that of `π` against the
environment that runs `randSFEHybrid`.

## Model boundary

Intermediate infrastructure for `#1212`, `#5285`, and `#10521`: a constant number `n` of parties,
one session, static corruption, and the pull-based uniform strict-PPT word-port model of this
library, not interactive Turing machine UC [Canetti2020]. The execution laws and the call bound hold
for every `n` (including `0`) and every circuit family. The strict-PPT certificates need `n ≥ 1` and
uniform widths, and that of the ideal output also needs a uniform circuit family.

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `eval_exec_randSFECompose_congr`, `eval_exec_randSFECompose_eq`,
  `advantage_randSFECompose_compSim_le`: transfer of execution equalities, exact simulation, and
  advantage bounds from the deterministic protocol.
* `isExtQueryBounded_absorbHybrid_randSFEHybrid`: `randSFEHybrid` adds no external calls.
* `polynomiallyBounded_randSFECap`, `isPPT_randSFEComposeSim`,
  `isPPT_ideal_exec_randSFECompose_of_cost`: polynomial capacity of `xorRandCircuit`, and
  strict-PPT certificates of the composed simulator and of the output of the ideal execution.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 6.3: composition, as
  context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

section Execution

variable {n : ℕ} {wIn wRand wOut : ℕ → ℕ} {NQ NR AdvQ AdvR : Type}

/-- Subroutine protocols that the environment absorbing `randSFEHybrid` cannot distinguish at all
stay indistinguishable below `randSFEHybrid`. -/
theorem eval_exec_randSFECompose_congr
    {π₁ π₂ : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) NQ)
      (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) NR) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool)
    (h : (exec π₁ (dummyAdversary n _ _) Cset
        (absorbHybrid Cset (randSFEHybrid n wRand) (absorbAdversary Cset A Z)) κ z).eval =
      (exec π₂ (dummyAdversary n _ _) Cset
        (absorbHybrid Cset (randSFEHybrid n wRand) (absorbAdversary Cset A Z)) κ z).eval) :
    (exec (compose (randSFEHybrid n wRand) π₁) A Cset Z κ z).eval =
      (exec (compose (randSFEHybrid n wRand) π₂) A Cset Z κ z).eval := by
  rw [exec_eq_exec_dummy, exec_compose_dummy, h, ← exec_compose_dummy, ← exec_eq_exec_dummy]

variable (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  (π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR)
  (S : Adversary n (RoutedNetQ n (SFEInput (List Bool)) NQ)
    (RoutedNetR (SFEOutput (List Bool)) NR)
    (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
    (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)))
  (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) NQ)
    (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) NR) AdvQ AdvR)
  (Cset : Finset (Fin n))
  (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
  (κ : ℕ) (z : List Bool)

/-- If `S` simulates `π` exactly, then the composed simulator is exact. Under full corruption, it is
exact for every `π` and `S`. -/
theorem eval_exec_randSFECompose_eq
    (h : Cset ≠ Finset.univ → (exec π (dummyAdversary n _ _) Cset
        (absorbHybrid Cset (randSFEHybrid n wRand) (absorbAdversary Cset A Z)) κ z).eval =
      (exec (fsfeCircuitFamily n (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C)).toProtocol
        S Cset (absorbHybrid Cset (randSFEHybrid n wRand) (absorbAdversary Cset A Z)) κ z).eval) :
    (exec (compose (randSFEHybrid n wRand) π) A Cset Z κ z).eval =
      (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (fullCorruptionSim (compose (randSFEHybrid n wRand) π)
          (compSim (randSFEHonestSim n wIn wRand) (hybridSim S))) A) Cset Z κ z).eval := by
  by_cases hCset : Cset = Finset.univ
  · subst hCset
    rw [exec_eq_exec_dummy, exec_compSim, eval_exec_fullCorruptionSim_univ]
  · rw [exec_compSim, exec_fullCorruptionSim_of_ne _ _ _ hCset, exec_compSim,
      ← eval_exec_randSFEHonestSim_eq n wIn wRand wOut C hCset, randSFEProtocol,
      ← exec_eq_exec_dummy, eval_exec_compose_hybridSim, ← h hCset, ← exec_compose_dummy,
      ← exec_eq_exec_dummy]

/-- An advantage bound for `π`, against the environment that absorbs `A` and `randSFEHybrid`, bounds
the advantage against the composed protocol. No bound is needed under full corruption, where the
simulator is exact. -/
theorem advantage_randSFECompose_compSim_le {ε : ℝ≥0}
    (h : Cset ≠ Finset.univ → advantage π
      (fsfeCircuitFamily n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)).toProtocol (dummyAdversary n _ _) S Cset
      (absorbHybrid Cset (randSFEHybrid n wRand) (absorbAdversary Cset A Z)) κ z ≤ ε) :
    advantage (compose (randSFEHybrid n wRand) π)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
      (compSim (fullCorruptionSim (compose (randSFEHybrid n wRand) π)
        (compSim (randSFEHonestSim n wIn wRand) (hybridSim S))) A) Cset Z κ z ≤ ε := by
  by_cases hCset : Cset = Finset.univ
  · rw [advantage, eval_exec_randSFECompose_eq C π S A Cset Z κ z fun hne => absurd hCset hne,
      Game.advantage_self]
    exact zero_le
  · refine (le_of_eq ?_).trans (h hCset)
    rw [advantage_compSim, ← advantage_compose, advantage, advantage,
      exec_fullCorruptionSim_of_ne _ _ _ hCset, exec_compSim,
      ← eval_exec_randSFEHonestSim_eq n wIn wRand wOut C hCset,
      ← exec_eq_exec_dummy (randSFEProtocol n wIn wRand wOut C)]
    rfl

end Execution

/-- Absorbing `randSFEHybrid` makes at most one external query per activation (private coins are
uncharged by `ProbOracleComp.IsQueryBounded`), so it preserves external-call bounds verbatim. -/
theorem isExtQueryBounded_absorbHybrid_randSFEHybrid (n : ℕ) (wRand : ℕ → ℕ)
    {NQ NR : Type} (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) NQ))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) NR))}
    {κ q : ℕ} {z : List Bool} (hq : ProbOracleComp.IsQueryBounded (Z κ z) q) :
    ProbOracleComp.IsQueryBounded (absorbHybrid Cset (randSFEHybrid n wRand) Z κ z) q := by
  let P := hybridWrap (NQ := RoutedNetQ n (SFEInput (List Bool)) NQ)
    (NR := RoutedNetR (SFEOutput (List Bool)) NR) (randSFEHybrid n wRand κ Cset)
  have hparty (i : Fin n) (x : SFEInput (List Bool)) (s : P.State) :
      ProbOracleComp.IsQueryBounded ((P.handle (.inl (i, x))).run s) 1 := by
    refine (hybridWrap_handle_inl _ (i, x) s).symm ▸ (?_ : ProbOracleComp.IsQueryBounded
      (((randSFEHybrid n wRand κ Cset).handle (.inl (i, x))).run s) 1).interpret fun
        | .inl _ => OracleComp.IsCostBounded.query _
        | .inr _ => ProbOracleComp.IsQueryBounded.query _
    change ProbOracleComp.IsQueryBounded
      (((randSFEHybrid n wRand κ Cset).handle (.inl (i, x))).run PUnit.unit) 1
    cases x with
    | input v =>
      dsimp only [randSFEHybrid]
      rw [StateT.run_lift]
      exact ((ProbOracleComp.IsQueryBounded.sample _).bind fun r =>
        ProbOracleComp.IsQueryBounded.query (spec := partySpec n _ _)
          (i, SFEInput.input (v ++ r))).bind fun _ => .pure _ 0
    | query =>
      dsimp only [randSFEHybrid]
      rw [StateT.run_lift]
      exact (ProbOracleComp.IsQueryBounded.query (spec := partySpec n _ _)
        (i, SFEInput.query)).bind fun _ => .pure _ 0
  have hM : (routeCorrupt Cset P).IsExtQueryBounded 1 := by
    rintro (⟨i, x⟩ | ⟨i, x⟩ | nq) s
    · refine (routeCorrupt_handle_inl Cset P i x s).symm ▸ ?_
      split_ifs
      · exact .pure _ _
      · exact hparty i x s
    · refine (routeCorrupt_handle_inr_inl Cset P i x s).symm ▸ ?_
      split_ifs
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hparty i x s)
      · exact .pure _ _
    · refine (routeCorrupt_handle_inr_inr Cset P nq s).symm ▸
        (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      rcases nq with ⟨⟩ | sq
      · exact (hybridWrap_handle_inr_inl _ () s).symm ▸
          (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ _)
      · exact (hybridWrap_handle_inr_inr _ sq s).symm ▸
          (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  change ProbOracleComp.IsQueryBounded ((routeCorrupt Cset P).link (Z κ z)) q
  simpa only [Nat.one_mul] using Machine.isExtQueryBounded_link hM hq

section Uniform

variable {n : ℕ} {wIn wRand wOut : ℕ → ℕ}

/-- The wire capacity of `xorRandCircuit` for a uniform circuit family is polynomially bounded. -/
theorem polynomiallyBounded_randSFECap
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    PolynomiallyBounded (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C)) :=
  polynomiallyBounded_gmwCircuitFamilyCap n (hwIn.unary_add' hwRand)
    (computableInPolyTime_xorRandCircuit n hwIn hwRand hC)

/-- The composed simulator is uniform strict PPT if the protocol `π` and its simulator `S` are. -/
theorem isPPT_randSFEComposeSim [NeZero n]
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    {NQ NR : Type} {subNet : WordPort NQ NR}
    {π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR}
    {S : Adversary n (RoutedNetQ n (SFEInput (List Bool)) NQ)
      (RoutedNetR (SFEOutput (List Bool)) NR)
      (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n))}
    (hπ : π.IsPPT (sfeFamilyPartyPort n) subNet)
    (hS : S.IsPPT (sfeFamilyIdealNetPort n) (WordPort.sum (sfeFamilyPartyPort n) subNet)) :
    (fullCorruptionSim (compose (randSFEHybrid n wRand) π)
        (compSim (randSFEHonestSim n wIn wRand) (hybridSim S))).IsPPT
      (sfeFamilyIdealNetPort n)
      (WordPort.sum (sfeFamilyPartyPort n)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
          (WordPort.sum (sfeFamilyPartyPort n) subNet))) :=
  Adversary.IsPPT.fullCorruptionSim
    (Machine.IsPPTFamily.comp_of_replyBounded_subsingleton
      (hS.hybridSim (sfeFamilyPartyPort n) (WordPort.ofDecoder Decoder.unit Decoder.unit))
      (randSFEHonestSim_isPPT n hwIn hwRand) (randSFEHonestSim_isReplyBounded n wIn wRand)
      fun _ _ => inferInstanceAs (Subsingleton PUnit))
    (WordPort.computable_partyIndex sfeFamilyInputPort)
    (randSFEHybrid_isPPT_compose n hwRand hπ)

/-- The output of the untruncated ideal execution with `compSim S A` is a uniform strict-PPT
function of `(1^κ, z)` for every strict-PPT simulator `S` that serves the network `realNet` of `A`.
The adversary is absorbed into the environment and need not be steady. -/
theorem isPPT_ideal_exec_randSFECompose_of_cost [NeZero n]
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {NetQ NetR AdvQ AdvR : Type}
    {realNet : WordPort (RoutedNetQ n (SFEInput (List Bool)) NetQ)
      (RoutedNetR (SFEOutput (List Bool)) NetR)}
    {ctl : WordPort AdvQ AdvR}
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n)
      (RoutedNetQ n (SFEInput (List Bool)) NetQ) (RoutedNetR (SFEOutput (List Bool)) NetR)}
    (hS : S.IsPPT (sfeFamilyIdealNetPort n) realNet)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool)) NetQ NetR AdvQ AdvR}
    (hA : A.IsPPT realNet ctl) (hcostA : AdversaryRequestCostBounded realNet ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (compSim S A) Cset Z κ z) := by
  have hcaps := execCap_fsfeRandCircuitFamily_of_cost C
    (computable_wOut_of_code n hC).polynomiallyBounded hS Cset
    (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort n) realNet ctl hcostA Cset Z hcostZ)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex sfeFamilyInputPort)
    (fsfeRandCircuitFamily_isPPT n C (ComputableInPolyTime.unary_to_binary.comp hwIn) hwRand
      hC).toProtocol
    hS (hZ.absorbAdversary_of_reachable hA Cset
      ((hA.liftAdversary (party := sfeFamilyPartyPort n)).replyCapOn_of_cost Cset Z hcostZ))
    Cset hcaps.1 hcaps.2

end Uniform

end Cslib.Crypto.Protocols.UC
