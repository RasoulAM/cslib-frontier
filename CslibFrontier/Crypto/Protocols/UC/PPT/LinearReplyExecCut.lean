/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.FullCorruption
public import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
public import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-capped UC composition with linear-reply simulators

`Machine.IsPPTFamily.comp_of_requestReply_cost` (generalizing
`Machine.IsPPTFamily.comp_of_linearReply_poly_cost`) composes a strict-PPT caller with a callee
whose replies are polynomial in the parameter and the request, and `fullCorruptionSim` runs a
protocol locally when every party is corrupted. This module carries both constructions to the
execution-capped profile `Computational.Profile.execCut` (`#6043`, `#10521`), including a hybrid
composition theorem.

Linear replies are not closed under `hybridSim`, whose forwarded replies grow with
`PPTParam.replyBound`. The module therefore works with `Machine.IsRequestReplyBounded`, which
contains linear replies and global reply bounds, and proves it closed under corruption routing,
`fullCorruptionSim` and `hybridSim`.

A reply bound of this kind does not cap a whole execution: a tester can feed replies back and double
them. `Computational.Profile.costExecCut` excludes this by bounding the tester's total request cost.
The gated echo of the last section shows that some restriction on testers is needed: it is a
strict-PPT pair with linear replies that `Computational.Profile.execCut` relates and
`Computational.Profile.all` does not.

## Main definitions

* `Machine.IsRequestCostBounded`: call cost of one activation, polynomial in the parameter and the
  request.
* `Computational.Profile.costExecCut`: `Computational.Profile.execCut` for request-cost-bounded
  adversaries and testers.
* `gatedEchoProto`, `echoDoublingEnv`: the separating pair and its doubling tester.

## Main results

* `Computational.Witness.of_dummy_costExecCut`, `isPPT_exec_compSim_of_requestReply`: lifting a
  dummy-adversary witness to every eligible adversary, and the strict-PPT output law of the
  untruncated ideal execution.
* `protocolCap_localSim_univ`, `execCap_fullCorruptionSim_univ_iff`,
  `Computational.Witness.fullCorruptionSim_costExecCut`, `isPPT_exec_fullCorruptionSim_univ`: caps,
  witnesses and output laws for `fullCorruptionSim`.
* `compose_emulatesOn_costExecCut`: single-child UC composition at matched profiles.
* `Computational.ConcreteWitness.of_dummy_costExecCut`,
  `Computational.ConcreteWitness.fullCorruptionSim_costExecCut`: concrete versions.
* `RepliesFitOn.transfer_of_agree`: machines that agree on short replies have the same capped runs.
* `gatedEcho_emulatesOn_execCut`, `not_emulatesOn_all_gatedEcho`: the separation.

These are library constructions for static corruption and the pull-based word-port model, not
statements about interactive Turing machines. Removing the request-cost restrictions is tracked in
`#5293`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: background on UC composition, the
  dummy adversary and static corruption.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability _root_.Turing _root_.Turing.MultiTapeTM
open Computational
open scoped NNReal

/-! ### 1. Request-cost-bounded `Profile.execCut` profiles -/

section Profiles

variable {n : ℕ} {In Out N₁ R₁ N₂ R₂ Q R : Type} {party : WordPort (Fin n × In) (Option Out)}
  {net₁ : WordPort N₁ R₁} {net₂ : WordPort N₂ R₂} {control : WordPort Q R}
  {X : Protocol n In Out N₁ R₁} {F : Protocol n In Out N₂ R₂}
  {D : ExecAdversary n In Out N₂ R₂ (RoutedNetQ n In N₁) (RoutedNetR Out R₁)}
  {A : ExecAdversary n In Out N₁ R₁ Q R} {C : Finset (Fin n)} {Z : Environment n In Out Q R}

/-- `Computational.Profile.execCut` restricted to request-cost-bounded adversaries and testers. The
same profile serves as source and target, so emulations against it chain by
`Computational.EmulatesOn.trans`. -/
@[expose] def Computational.Profile.costExecCut (party : WordPort (Fin n × In) (Option Out))
    (net : WordPort N₁ R₁) (control : WordPort Q R) (F : Protocol n In Out N₁ R₁) :
    Profile n In Out N₁ R₁ Q R :=
  { (Profile.execCut party net control F).andTester
      (fun _ _ Z => HasPolyRequestCost party control Z) with
    adversary := AdversaryRequestCostBounded (WordPort.sum party net) control }

/-- Any strict-PPT protocol admits every eligible adversary and every strict-PPT
request-cost-bounded tester: `Computational.ExecCap` then holds automatically. -/
theorem Computational.Profile.tests_costExecCut_of_isPPT
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hX : X.IsPPT party net₁) (hA : (Profile.costExecCut party net₁ control X).Eligible control A)
    (hZ : Z.IsPPT party control) (hcost : HasPolyRequestCost party control Z) :
    (Profile.costExecCut party net₁ control X).Tests party control A C Z :=
  ⟨hZ, execCap_of_cost party net₁ control hparty hX hA.1 hA.2 C Z hcost, hcost⟩

/-- Composing a request-reply-bounded simulator with any eligible source adversary stays eligible,
with no steadiness assumption on the adversary. -/
theorem Computational.Profile.eligible_costExecCut_compSim
    (hD : (Profile.costExecCut party net₂ (WordPort.sum party net₁) F).Eligible
      (WordPort.sum party net₁) D)
    (hDR : Machine.IsRequestReplyBounded D (WordInterface.net (WordPort.sum party net₂))
      (WordInterface.net (WordPort.sum party net₁)))
    (hA : (Profile.costExecCut party net₁ control X).Eligible control A) :
    (Profile.costExecCut party net₂ control F).Eligible control (compSim D A) :=
  let ⟨budget, hbudget, hsends⟩ := hA.2
  ⟨hA.1.comp_of_requestReply_cost hD.1 hDR budget hbudget fun p req s => hsends p req.2 s,
    AdversaryRequestCostBounded.compSim hD.2 hA.2⟩

/-- The untruncated ideal execution with a composed request-reply-bounded simulator is strict PPT in
`(1^κ, z)`, for every eligible adversary and every request-cost-bounded tester. -/
theorem isPPT_exec_compSim_of_requestReply
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hF : F.IsPPT party net₂)
    (hD : (Profile.costExecCut party net₂ (WordPort.sum party net₁) F).Eligible
      (WordPort.sum party net₁) D)
    (hDR : Machine.IsRequestReplyBounded D (WordInterface.net (WordPort.sum party net₂))
      (WordInterface.net (WordPort.sum party net₁)))
    (hA : (Profile.costExecCut party net₁ control X).Eligible control A)
    (hZ : Z.IsPPT party control) (hcost : HasPolyRequestCost party control Z) :
    IsPPT encBool (fun κ z => exec F (compSim D A) C Z κ z) :=
  let hS := Profile.eligible_costExecCut_compSim hD hDR hA
  isPPT_exec_of_cost hparty hF hS.1 hS.2 C hZ hcost

/-- Lift a dummy-adversary witness through a request-reply-bounded simulator to any eligible
adversary, at matched `Computational.Profile.costExecCut` profiles. All eligibility and tester
transports of `Computational.Witness.of_dummy` are discharged. `X` need not be strict PPT. -/
theorem Computational.Witness.of_dummy_costExecCut
    {tDum : Profile n In Out N₂ R₂ (RoutedNetQ n In N₁) (RoutedNetR Out R₁)}
    (child : Witness party (WordPort.sum party net₁)
      (Profile.costExecCut party net₁ (WordPort.sum party net₁) X) tDum X F
      (dummyAdversary n _ _) D)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hF : F.IsPPT party net₂)
    (hD : (Profile.costExecCut party net₂ (WordPort.sum party net₁) F).Eligible
      (WordPort.sum party net₁) D)
    (hDR : Machine.IsRequestReplyBounded D (WordInterface.net (WordPort.sum party net₂))
      (WordInterface.net (WordPort.sum party net₁)))
    (hA : (Profile.costExecCut party net₁ control X).Eligible control A) :
    Witness party control (Profile.costExecCut party net₁ control X)
      (Profile.costExecCut party net₂ control F) X F A (compSim D A) := by
  have hS := Profile.eligible_costExecCut_compSim hD hDR hA
  refine child.of_dummy hS (fun C Z hz => ?_)
    fun C Z hz _ => Profile.tests_costExecCut_of_isPPT hparty hF hS hz.1 hz.2.2
  obtain ⟨hZ, ⟨hcapA, hcapX⟩, hcost⟩ := hz
  refine ⟨hZ.absorbAdversary_of_reachable hA.1 C hcapA, ⟨adversaryCap_dummy party _ C _, ?_⟩,
    hasPolyRequestCost_absorbAdversary party _ control hA.2 C Z hcost⟩
  simpa only [ProtocolCap, absorbAdversary_dummy] using hcapX

end Profiles

/-! ### 2. Corruption routing and the full-set simulator -/

section FullSet

variable {n : ℕ} {In Out N₁ R₁ N₂ R₂ : Type} {party : WordPort (Fin n × In) (Option Out)}
  {net₁ : WordPort N₁ R₁} {net₂ : WordPort N₂ R₂} {X : Protocol n In Out N₁ R₁}
  {F : Protocol n In Out N₂ R₂}
  {S : ExecAdversary n In Out N₂ R₂ (RoutedNetQ n In N₁) (RoutedNetR Out R₁)}

/-- Static-corruption routing preserves request-polynomial reply bounds: a routed reply is a reply
of `M` to the request without its sum tag, or a constant `none` reply. -/
theorem Machine.IsRequestReplyBounded.routeCorrupt {ιI : Type} {I : ιI → Type}
    {iI : WordInterface I} {M : ℕ → Finset (Fin n) → Machine I (protocolSpec n In Out N₁ R₁)}
    (h : Machine.IsRequestReplyBounded M iI (WordInterface.protocol party net₁)) :
    Machine.IsRequestReplyBounded (fun κ C => UC.routeCorrupt C (M κ C)) iI
      (WordInterface.protocol party (WordPort.sum party net₁)) := by
  obtain ⟨b, hb, hle⟩ := h
  obtain ⟨c, d, hcd⟩ := hb.exists_le
  let maj (p : PPTParam n) (L : ℕ) : ℕ :=
    c * (2 * (encPPTParam n p).length + (L + 1) + 1) ^ d + L + (party.reply none).length
  have hmono (p : PPTParam n) (L : ℕ) : maj p L + 1 ≤ maj p (L + 1) := by
    have : c * (2 * (encPPTParam n p).length + (L + 1) + 1) ^ d ≤
        c * (2 * (encPPTParam n p).length + (L + 1 + 1) + 1) ^ d :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
    dsimp only [maj]
    omega
  have hle' (p : PPTParam n) (w : List Bool) : b p w ≤ 0 + maj p w.length :=
    (growth_le_of_request_le hcd p le_rfl).trans (by
      dsimp only [maj]
      omega)
  have hpL := (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length
  have hwL := (ComputableInPolyTime.snd (encPPTParam n) encBits).polyBounded_length
  refine ⟨fun p w => 0 + maj p (encBits w).length, by growth_poly [hpL, hwL], fun p q s x hx => ?_⟩
  exact (routeCorrupt_step_bounds (M p.secParam p.corrupted) p.corrupted iI p.replyBound party net₁
    (fun _ => 0) (maj p) (hmono p) (Nat.le_add_left _ _) hx
    (fun i y _ r s' hr => ⟨(hle p (.inl (i, y)) s (r, s') hr).trans (hle' p _), Nat.zero_le _⟩)
    fun q _ r s' hr => ⟨(hle p (.inr q) s (r, s') hr).trans (hle' p _), Nat.zero_le _⟩).1

/-- `fullCorruptionSim X S` is request-reply-bounded whenever `X` and `S` are, over any ideal
network port. -/
theorem Machine.IsRequestReplyBounded.fullCorruptionSim
    (hX : Machine.IsRequestReplyBounded X WordInterface.empty (WordInterface.protocol party net₁))
    (hS : Machine.IsRequestReplyBounded S (WordInterface.net (WordPort.sum party net₂))
      (WordInterface.net (WordPort.sum party net₁))) :
    Machine.IsRequestReplyBounded (UC.fullCorruptionSim X S)
      (WordInterface.net (WordPort.sum party net₂))
      (WordInterface.net (WordPort.sum party net₁)) := by
  obtain ⟨bX, hbX, hleX⟩ := hX.routeCorrupt
  obtain ⟨bS, hbS, hleS⟩ := hS
  refine ⟨fun p w => bX p w + bS p w, hbX.add hbS, fun p q => ?_⟩
  unfold UC.fullCorruptionSim
  by_cases hC : p.corrupted = Finset.univ
  · rw [ite_eq_left hC]
    refine fun s x hx => (hleX p (.inr q) s x ?_).trans (Nat.le_add_right _ _)
    dsimp only [localSim, StateT.run] at hx
    rw [ProbOracleComp.lowerWith_sample] at hx
    exact mem_support_lowerWith_empty_of_mem_closeProgram p.replyBound _
      ((congrArg (x ∈ ·) (ProbOracleComp.support_sample _)).mp hx)
  · rw [ite_eq_right hC]
    exact fun s x hx => (hleS p q s x hx).trans (Nat.le_add_left _ _)

/-- `fullCorruptionSim X S` is request-cost-bounded whenever `S` is: `localSim X` makes no call. -/
theorem AdversaryRequestCostBounded.fullCorruptionSim (X : Protocol n In Out N₁ R₁)
    (hS : AdversaryRequestCostBounded (WordPort.sum party net₂) (WordPort.sum party net₁) S) :
    AdversaryRequestCostBounded (WordPort.sum party net₂) (WordPort.sum party net₁)
      (UC.fullCorruptionSim X S) := by
  obtain ⟨b, hb, hsends⟩ := hS
  refine ⟨b, hb, fun p w => ?_⟩
  unfold UC.fullCorruptionSim
  by_cases hC : p.corrupted = Finset.univ
  · rw [ite_eq_left hC]
    exact fun s => (ProbOracleComp.isCostBounded_sample _ _).mono (Nat.zero_le _)
  · rw [ite_eq_right hC]
    exact hsends p w

/-- When every party is corrupted, `localSim X` never reaches the ideal protocol `F`, so
`Computational.ProtocolCap` holds for every `F` and every tester, efficient or not. -/
theorem protocolCap_localSim_univ (X : Protocol n In Out N₁ R₁) (F : Protocol n In Out N₂ R₂)
    (Z : Environment n In Out (RoutedNetQ n In N₁) (RoutedNetR Out R₁)) :
    ProtocolCap party net₂ F (localSim X) Finset.univ Z := by
  refine ⟨fun _ => (party.reply none).length, .const _, fun e _ o sO s₀ _ => ?_⟩
  refine repliesFitOn_of_queriesSatisfy_inv o (Sum.elim (fun _ => True) fun _ => False)
    (fun _ => True) (fun q s t r s' t' hq _ hx => ⟨?_, trivial⟩) _
    (OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _) fun s =>
      (OracleComp.queriesSatisfy_map_iff _ _).mpr
        (queriesSatisfy_liftAdversary_of_inv (localSim X e.secParam Finset.univ) (fun _ => True)
          (fun _ => True) _ (fun _ _ => trivial)
          (fun _ _ _ _ => ⟨ProbOracleComp.QueriesSatisfy.sample _, fun _ _ => trivial⟩)
          (Z e.secParam e.aux) (.of_forall (fun q => by cases q <;> trivial) _) s trivial))
    s₀ trivial sO
  rcases q with ⟨i, x⟩ | q
  · have hy := ProbOracleComp.mem_support_of_mem o hx
    rw [corruptRouter_handle_inl_of_mem _ _ (Finset.mem_univ i), StateT.run_pure,
      ProbOracleComp.lowerWith_pure] at hy
    cases OracleComp.eq_of_mem_supportWith_pure hy
    exact le_rfl
  · exact hq.elim

private theorem replyCapOn_congr {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M M' : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    {C : Finset (Fin n)} (h : ∀ κ, M κ C = M' κ C) (Z : ℕ → List Bool → ProbOracleComp E Bool) :
    ReplyCapOn M iI iE C Z ↔ ReplyCapOn M' iI iE C Z := by
  refine exists_congr fun cap => and_congr_right fun _ => forall_congr' fun e => ?_
  rw [h e.secParam]

/-- At full corruption, `Computational.ExecCap` for `fullCorruptionSim X S` is exactly
`Computational.AdversaryCap` for `localSim X`: no condition on `F` or `S` remains. -/
theorem execCap_fullCorruptionSim_univ_iff (X : Protocol n In Out N₁ R₁)
    (F : Protocol n In Out N₂ R₂)
    (S : ExecAdversary n In Out N₂ R₂ (RoutedNetQ n In N₁) (RoutedNetR Out R₁))
    (control : WordPort (RoutedNetQ n In N₁) (RoutedNetR Out R₁))
    (Z : Environment n In Out (RoutedNetQ n In N₁) (RoutedNetR Out R₁)) :
    ExecCap party net₂ control F (fullCorruptionSim X S) Finset.univ Z ↔
      AdversaryCap party (WordPort.sum party net₂) control (localSim X) Finset.univ Z := by
  have hZ : absorbAdversary Finset.univ (fullCorruptionSim X S) Z =
      absorbAdversary Finset.univ (localSim X : ExecAdversary n In Out N₂ R₂ _ _) Z := by
    funext κ z
    simp only [absorbAdversary, fullCorruptionSim, ↓reduceIte]
  refine (and_iff_left ?_).trans
    (replyCapOn_congr (fun κ => congrArg liftAdversary (ite_eq_left rfl)) Z)
  rw [ProtocolCap, hZ]
  exact protocolCap_localSim_univ X F Z

/-- With an honest party, `Computational.ExecCap` for `fullCorruptionSim X S` is that of `S`. -/
theorem execCap_fullCorruptionSim_iff_of_ne (X : Protocol n In Out N₁ R₁)
    {C : Finset (Fin n)} (hC : C ≠ Finset.univ)
    (control : WordPort (RoutedNetQ n In N₁) (RoutedNetR Out R₁))
    (Z : Environment n In Out (RoutedNetQ n In N₁) (RoutedNetR Out R₁)) :
    ExecCap party net₂ control F (fullCorruptionSim X S) C Z ↔
      ExecCap party net₂ control F S C Z := by
  have hZ : absorbAdversary C (fullCorruptionSim X S) Z = absorbAdversary C S Z := by
    funext κ z
    simp only [absorbAdversary, fullCorruptionSim, hC, ↓reduceIte]
  exact and_congr (replyCapOn_congr (fun κ => congrArg liftAdversary (ite_eq_right hC)) Z)
    (by rw [ProtocolCap, hZ])

/-- Extend a dummy-adversary witness that covers only corruption sets with an honest party to all
corruption sets, at matched `Computational.Profile.costExecCut` profiles. -/
theorem Computational.Witness.fullCorruptionSim_costExecCut
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hX : X.IsPPT party net₁)
    (w : Witness party (WordPort.sum party net₁)
      ((Profile.costExecCut party net₁ (WordPort.sum party net₁) X).andTester
        fun _ C _ => C ≠ Finset.univ)
      (Profile.costExecCut party net₂ (WordPort.sum party net₁) F) X F (dummyAdversary n _ _) S) :
    Witness party (WordPort.sum party net₁)
      (Profile.costExecCut party net₁ (WordPort.sum party net₁) X)
      (Profile.costExecCut party net₂ (WordPort.sum party net₁) F) X F (dummyAdversary n _ _)
      (fullCorruptionSim X S) := by
  refine ⟨⟨w.eligible.1.fullCorruptionSim hparty hX, w.eligible.2.fullCorruptionSim X⟩,
    fun C Z hz => ?_, fun C Z hz => ?_⟩ <;> by_cases hC : C = Finset.univ
  · subst hC
    exact ⟨hz.1, (execCap_fullCorruptionSim_univ_iff X F S _ Z).mpr
      ((hX.localSim _ hparty).liftAdversary.replyCapOn_of_cost _ Z hz.2.2), hz.2.2⟩
  · obtain ⟨hZ, hcap, hcost⟩ := w.carry C Z ⟨hz.1, hz.2, hC⟩
    exact ⟨hZ, (execCap_fullCorruptionSim_iff_of_ne X hC _ Z).mpr hcap, hcost⟩
  · subst hC
    exact .of_eval_eq (eval_exec_fullCorruptionSim_univ X F S Z)
  · rw [exec_fullCorruptionSim_of_ne X F S hC]
    exact w.close C Z ⟨hz.1, hz.2, hC⟩

/-- At full corruption, a source-side `Computational.ProtocolCap` alone makes the untruncated ideal
execution with `fullCorruptionSim X S` strict PPT, even when `F` and `S` are not efficient. -/
theorem isPPT_exec_fullCorruptionSim_univ
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hX : X.IsPPT party net₁) (F : Protocol n In Out N₂ R₂)
    (S : ExecAdversary n In Out N₂ R₂ (RoutedNetQ n In N₁) (RoutedNetR Out R₁))
    {Z : Environment n In Out (RoutedNetQ n In N₁) (RoutedNetR Out R₁)}
    (hZ : Z.IsPPT party (WordPort.sum party net₁))
    (hcap : ProtocolCap party net₁ X (dummyAdversary n _ _) Finset.univ Z) :
    IsPPT encBool (fun κ z => exec F (fullCorruptionSim X S) Finset.univ Z κ z) :=
  (isPPT_exec_of_reachable hparty hX (Adversary.isPPT_dummyAdversary n _) hZ Finset.univ
    (adversaryCap_dummy party _ _ Z) hcap).congr
    fun κ z => eval_exec_fullCorruptionSim_univ X F S Z κ z

end FullSet

/-! ### 3. Hybrid composition with request-reply-bounded simulators -/

section Hybrid

variable {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}

/-- The calls of one activation of `M`, on any query and from any state, cost at most a polynomial
in the encoded parameter and the encoded request. This is the analogue of
`AdversaryRequestCostBounded` for arbitrary interfaces, stated on typed queries. -/
@[expose] def Machine.IsRequestCostBounded (M : ℕ → Finset (Fin n) → Machine I E)
    (iI : WordInterface I) (iE : WordInterface E) : Prop :=
  ∃ budget : PPTParam n → List Bool → ℕ,
    PolyBounded (fun x : PPTParam n × List Bool => (encProd (encPPTParam n) encBits x).length)
      (fun x => budget x.1 x.2) ∧
    ∀ (p : PPTParam n) (q : ιE) (s : (M p.secParam p.corrupted).State),
      OracleComp.IsCostBounded iI.requestCost (((M p.secParam p.corrupted).handle q).run s)
        (budget p (iE.request q))

/-- Linking a request-cost-bounded machine into a caller of polynomial total request cost gives a
program of polynomial total request cost. -/
theorem Machine.IsRequestCostBounded.link {M : ℕ → Finset (Fin n) → Machine I E}
    {iI : WordInterface I} {iE : WordInterface E} (hM : Machine.IsRequestCostBounded M iI iE)
    (C : Finset (Fin n)) {α : Type} {Z : ℕ → List Bool → ProbOracleComp E α}
    (hZ : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded iE.requestCost (Z κ z) (B (κ, z))) :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded iI.requestCost ((M κ C).link (Z κ z)) (B (κ, z)) := by
  obtain ⟨b, hb, hsends⟩ := hM
  obtain ⟨B, hB, hZ⟩ := hZ
  obtain ⟨c, d, hcd⟩ := hb.exists_le
  let K0 := 2 * Nat.card (Finset (Fin n)) + 6
  refine ⟨fun x => B x * (c * (4 * x.1 + K0 + B x) ^ d), by realize_ppt, fun κ z => ?_⟩
  let f (q : ιE) : ℕ := b ⟨κ, 0, C⟩ (iE.request q)
  have hf (q : ιE) (hq : (iE.request q).length ≤ B (κ, z)) :
      f q ≤ c * (4 * κ + K0 + B (κ, z)) ^ d := by
    have hcor := length_encFinite_lt C
    refine (hcd (⟨κ, 0, C⟩, iE.request q)).trans
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ d))
    enc_len [K0, encPPTParam_apply, encPPTParamFields]
  have hcost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) f) (Z κ z)
      (B (κ, z) * (c * (4 * κ + K0 + B (κ, z)) ^ d)) := by
    refine (hZ κ z).mul_of_le_of_queriesSatisfy (queriesSatisfy_of_cost iE (hZ κ z)) ?_
    rintro (_ | q) hq
    · exact Nat.zero_le _
    · exact (hf q hq).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  exact ((ProbOracleComp.isCostBounded_sample _ _).bind fun s =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsCostBounded.run_interpret (fun q s => hsends ⟨κ, 0, C⟩ q s) hcost s)).mono
    (Nat.zero_add _).le

variable {In Out N B J K N₁ R₁ N₂ R₂ : Type} {party : WordPort (Fin n × In) (Option Out)}
  {raw : WordPort N B} {sub : WordPort (Fin n × J) (Option K)}
  {net₁ : WordPort N₁ R₁} {net₂ : WordPort N₂ R₂} {P : HybridProtocol n In Out N B J K}

/-- Routing and wrapping a request-cost-bounded hybrid protocol adds only the cost of the forwarded
subroutine query. -/
theorem Machine.IsRequestCostBounded.routeCorrupt_hybridWrap
    (hP : Machine.IsRequestCostBounded P (WordInterface.net sub)
      (WordInterface.protocol party raw)) (net : WordPort N₁ R₁) :
    Machine.IsRequestCostBounded (fun κ C => routeCorrupt C (hybridWrap (P κ C)))
      (WordInterface.protocol sub net)
      (WordInterface.protocol party (WordPort.sum party (WordPort.sum raw net))) := by
  obtain ⟨b, hb, hsends⟩ := hP
  have htail : ComputableInPolyTime (fun x : PPTParam n × List Bool => (x.1, x.2.tail))
      (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) := by realize_ppt
  have hwL := (ComputableInPolyTime.snd (encPPTParam n) encBits).polyBounded_length
  have hb₁ := hb.comp htail.polyBounded_length
  have hb₂ := hb₁.comp htail.polyBounded_length
  refine ⟨fun p w => b p w + b p w.tail + b p w.tail.tail + (encBits w).length,
    by growth_poly [hb, hb₁, hb₂, hwL], fun p q s => ?_⟩
  have hin (i : Fin n) (x : In) (s : (P p.secParam p.corrupted).State) :=
    isCostBounded_liftParty net (hsends p (.inl (i, x)) s)
  let W := hybridWrap (NQ := N₁) (NR := R₁) (P p.secParam p.corrupted)
  let cost := (WordInterface.protocol sub net).requestCost
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q | q
  · refine (congrArg (OracleComp.IsCostBounded cost · _)
      (routeCorrupt_handle_inl p.corrupted W i x s)).mpr ?_
    split_ifs
    · exact .pure _ _
    · exact (hin i x s).mono
        (show b p (party.query (i, x)) ≤ b p (party.query (i, x)) + _ + _ + _ by omega)
  · refine (congrArg (OracleComp.IsCostBounded cost · _)
      (routeCorrupt_handle_inr_inl p.corrupted W i x s)).mpr ?_
    split_ifs
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr ((hin i x s).mono
        (show b p (party.query (i, x)) ≤ _ + b p (party.query (i, x)) + _ + _ by omega))
    · exact .pure _ _
  · refine (congrArg (OracleComp.IsCostBounded cost · _)
      (routeCorrupt_handle_inr_inr p.corrupted W (.inl q) s)).mpr ?_
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ((congrArg
      (OracleComp.IsCostBounded cost · _) (hybridWrap_handle_inr_inl _ q s)).mpr ?_)
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((isCostBounded_liftParty net (hsends p (.inr q) s)).mono
        (show b p (raw.query q) ≤ _ + _ + b p (raw.query q) + _ by omega))
  · refine (congrArg (OracleComp.IsCostBounded cost · _)
      (routeCorrupt_handle_inr_inr p.corrupted W (.inr q) s)).mpr ?_
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ((congrArg
      (OracleComp.IsCostBounded cost · _) (hybridWrap_handle_inr_inr _ q s)).mpr
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr ((OracleComp.IsCostBounded.query _).mono ?_)))
    change (net.query q).length + 1 ≤ _ + (true :: true :: net.query q).length
    rw [List.length_cons, List.length_cons]
    omega

variable {X : Protocol n J K N₁ R₁} {F : Protocol n J K N₂ R₂}
  {D : ExecAdversary n J K N₂ R₂ (RoutedNetQ n J N₁) (RoutedNetR K R₁)}

/-- Lifting a subroutine simulator through `hybridSim` preserves `AdversaryRequestCostBounded`. -/
theorem AdversaryRequestCostBounded.hybridSim (party : WordPort (Fin n × In) (Option Out))
    (raw : WordPort N B)
    (hD : AdversaryRequestCostBounded (WordPort.sum sub net₂) (WordPort.sum sub net₁) D) :
    AdversaryRequestCostBounded
      (WordPort.sum party (WordPort.sum raw (WordPort.sum sub net₂)))
      (WordPort.sum party (WordPort.sum raw (WordPort.sum sub net₁)))
      (UC.hybridSim (In := In) (Out := Out) (NetQ := N) (NetR := B) D) := by
  obtain ⟨b, hb, hsends⟩ := hD
  let ctrl := WordPort.sum party (WordPort.sum raw (WordPort.sum sub net₁))
  have htail : ComputableInPolyTime (fun x : PPTParam n × List Bool => (x.1, x.2.tail.tail))
      (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) := by realize_ppt
  have hb₂ := hb.comp htail.polyBounded_length
  have hq : PolyBounded (fun x : PPTParam n × List Bool =>
      (encProd (encPPTParam n) encBits x).length)
      fun x => (ctrl.query (ctrl.queryDecoder.decode x.2)).length := by
    have := ctrl.queryDecoder.computableInPolyTime.encoding_comp
    exact (by realize_ppt : ComputableInPolyTime (fun x : PPTParam n × List Bool =>
      ctrl.query (ctrl.queryDecoder.decode x.2)) _ encBits).polyBounded_length
  refine ⟨fun p w => b p w.tail.tail * 3 + ((ctrl.query (ctrl.queryDecoder.decode w)).length + 1),
    by growth_poly [hb₂, hq], fun p w s => ?_⟩
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, u⟩⟩
  case cons.true.cons.true =>
    exact (isCostBounded_liftSubNet party raw (WordPort.sum sub net₂)
      ((hsends p u s).bind fun _ => .pure _ 0)).mono (Nat.le_add_right _ _)
  all_goals
    exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).bind
      fun _ => .pure _ 0).mono (Nat.le_add_left _ _)

/-- Lifting a subroutine simulator through `hybridSim` preserves request-polynomial reply bounds.
The result is not request-linear in the sense of
`Machine.IsPPTFamily.comp_of_linearReply_poly_cost`, since forwarded replies grow with
`PPTParam.replyBound`. -/
theorem Machine.IsRequestReplyBounded.hybridSim (party : WordPort (Fin n × In) (Option Out))
    (raw : WordPort N B)
    (hD : Machine.IsRequestReplyBounded D (WordInterface.net (WordPort.sum sub net₂))
      (WordInterface.net (WordPort.sum sub net₁))) :
    Machine.IsRequestReplyBounded
      (UC.hybridSim (In := In) (Out := Out) (NetQ := N) (NetR := B) D)
      (WordInterface.net (WordPort.sum party (WordPort.sum raw (WordPort.sum sub net₂))))
      (WordInterface.net (WordPort.sum party (WordPort.sum raw (WordPort.sum sub net₁)))) := by
  let D₀ : ExecAdversary n J K N₂ R₂ (RoutedNetQ n J N₁) (RoutedNetR K R₁) := fun κ C =>
    { State := (D κ C).State, init := (D κ C).init, handle := fun _ => pure (.inl none) }
  have hD₀ : Machine.IsReplyBounded D₀ (WordInterface.net (WordPort.sum sub net₂))
      (WordInterface.net (WordPort.sum sub net₁)) :=
    ⟨fun _ => ((WordPort.sum sub net₁).reply (.inl none)).length, .const _, fun p q s x hx => by
      cases OracleComp.eq_of_mem_supportWith_pure (by exact hx)
      exact le_rfl⟩
  obtain ⟨b₀, hb₀, hle₀⟩ := hD₀.hybridSim party raw
  obtain ⟨b, hb, hle⟩ := hD
  let c₀ := ((WordPort.sum sub net₂).reply (.inl none)).length
  have hsub : ComputableInPolyTime (fun x : PPTParam n × List Bool =>
      ((⟨x.1.secParam, x.1.replyBound + c₀, x.1.corrupted⟩ : PPTParam n), x.2.tail.tail))
      (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) := by realize_ppt
  refine ⟨fun p w => b₀ p + (b ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ w.tail.tail + 2),
    (hb₀.comp (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length).add
      ((hb.comp hsub.polyBounded_length).add (.const 2)), fun p q s y hy => ?_⟩
  rcases q with q | q | q
  · exact (hle₀ p (.inl q) s y hy).trans (Nat.le_add_right _ _)
  · exact (hle₀ p (.inr (.inl q)) s y hy).trans (Nat.le_add_right _ _)
  · dsimp only [UC.hybridSim, hybridSimMachine, StateT.run, Functor.map, StateT.map] at hy
    supp_cases hy [liftSubNet, OracleComp.interpret_bind, OracleComp.interpret_pure,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure] with
      ⟨z, hz, rfl⟩
    have hlen := hle ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ q s z
      (support_lowerWith_liftSubNet party raw sub net₂ p.replyBound _ hz)
    exact (Nat.add_le_add_right hlen 2).trans (Nat.le_add_left _ _)

/-- Single-child UC composition at matched `Computational.Profile.costExecCut` profiles. A
dummy-adversary witness for the child `X` against `F` with a request-reply-bounded simulator lifts
through any strict-PPT, request-cost-bounded hybrid protocol `P` to every control port. No global
reply bound or steady certificate is assumed. The only joint efficiency premise is `hPF`. -/
theorem compose_emulatesOn_costExecCut
    {tDum : Profile n J K N₂ R₂ (RoutedNetQ n J N₁) (RoutedNetR K R₁)}
    (child : Witness sub (WordPort.sum sub net₁)
      (Profile.costExecCut sub net₁ (WordPort.sum sub net₁) X) tDum X F (dummyAdversary n _ _) D)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsub : ComputableInPolyTime (fun w => (sub.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hP : P.IsPPT party raw sub)
    (hPcost : Machine.IsRequestCostBounded P (WordInterface.net sub)
      (WordInterface.protocol party raw))
    (hX : X.IsPPT sub net₁)
    (hPF : (compose P F).IsPPT party (WordPort.sum raw (WordPort.sum sub net₂)))
    (hD : (Profile.costExecCut sub net₂ (WordPort.sum sub net₁) F).Eligible
      (WordPort.sum sub net₁) D)
    (hDR : Machine.IsRequestReplyBounded D (WordInterface.net (WordPort.sum sub net₂))
      (WordInterface.net (WordPort.sum sub net₁)))
    {Q R : Type} (control : WordPort Q R) :
    EmulatesOn party control
      (Profile.costExecCut party (WordPort.sum raw (WordPort.sum sub net₁)) control (compose P X))
      (Profile.costExecCut party (WordPort.sum raw (WordPort.sum sub net₂)) control (compose P F))
      (compose P X) (compose P F) := fun A hA => by
  have hS : (Profile.costExecCut party (WordPort.sum raw (WordPort.sum sub net₂)) control
      (compose P F)).Eligible control (compSim (hybridSim D) A) :=
    Profile.eligible_costExecCut_compSim (F := compose P F) (X := compose P X)
      ⟨hD.1.hybridSim party raw, hD.2.hybridSim party raw⟩ (hDR.hybridSim party raw) hA
  refine ⟨_, oneChildWitness P X F D party control sub (WordPort.sum sub net₁) _ _ _ _ child A hS
    (fun C Z hz => ?_)
    fun C Z hz _ => Profile.tests_costExecCut_of_isPPT hparty hPF hS hz.1 hz.2.2⟩
  have hcost := hasPolyRequestCost_absorbAdversary party _ control hA.2 C Z hz.2.2
  obtain ⟨cap, hcap, hfit⟩ := (Machine.IsPPTFamily.routeCorrupt hparty
    (hP.hybridWrap (nq := WordPort.sum sub net₁))).replyCapOn_of_cost C _ hcost
  exact Profile.tests_costExecCut_of_isPPT hsub hX
    ⟨Adversary.isPPT_dummyAdversary n _, adversaryRequestCostBounded_dummyAdversary n _⟩
    ((hz.1.absorbAdversary_of_reachable hA.1 C hz.2.1.1).absorbHybrid_of_reachable hparty hP C cap
      hcap hfit)
    ((hPcost.routeCorrupt_hybridWrap _).link C hcost)

end Hybrid

/-! ### 4. Concrete `PPTEnvBudget` versions -/

section Concrete

open Cslib.Probability.ControlTime (gluePoly)

variable {n : ℕ} {In Out N₁ R₁ N₂ R₂ Q R : Type} {party : WordPort (Fin n × In) (Option Out)}
  {net₁ : WordPort N₁ R₁} {net₂ : WordPort N₂ R₂} {control : WordPort Q R}
  {X : Protocol n In Out N₁ R₁} {F : Protocol n In Out N₂ R₂}
  {D : ExecAdversary n In Out N₂ R₂ (RoutedNetQ n In N₁) (RoutedNetR Out R₁)}
  {A : ExecAdversary n In Out N₁ R₁ Q R}

/-- Concrete form of `Computational.Witness.of_dummy_costExecCut`: given explicit adversary
absorption constants `(c, d)` and `WithinPPTEnv` transfer `habs` for `A` under reply bound `boundA`
(obtainable independently of `child`, `D`, `minCapDum`, `Φ`, and `ε` via
`Computational.WithinPPTEnv.absorbAdversary_of_bound`), the dummy-adversary error `ε` carries over
to `A` at the absorbed `Computational.PPTEnvBudget`. -/
theorem Computational.ConcreteWitness.of_dummy_costExecCut {ResDum : Type*}
    {tDum : ConcreteProfile n In Out N₂ R₂ (RoutedNetQ n In N₁) (RoutedNetR Out R₁) ResDum}
    {minCapDum : ℕ → ℕ} {Φ : ℕ → PPTEnvBudget → ResDum} {ε : ℕ → PPTEnvBudget → ℝ≥0}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hF : F.IsPPT party net₂)
    (hD : (Profile.costExecCut party net₂ (WordPort.sum party net₁) F).Eligible
      (WordPort.sum party net₁) D)
    (hDR : Machine.IsRequestReplyBounded D (WordInterface.net (WordPort.sum party net₂))
      (WordInterface.net (WordPort.sum party net₁)))
    (hA : (Profile.costExecCut party net₁ control X).Eligible control A) (boundA : ℕ → ℕ → ℕ)
    {c d : ℕ}
    (habs : ∀ {κ rcOut : ℕ} (C : Finset (Fin n)) {b : PPTEnvBudget}
      {Z : Environment n In Out Q R} {draw : Sampler},
      boundA κ rcOut ≤ b.replyCap →
      WithinPPTEnv party control κ b Z draw →
      WithinPPTEnv party (WordPort.sum party net₁) κ
        ⟨gluePoly c d (κ + b.queries + b.reqLen + rcOut),
          gluePoly c d (κ + b.queries + b.reqLen + rcOut), rcOut, b.auxLen⟩
        (absorbAdversary C A Z) draw)
    (child : ConcreteWitness (.ofPPTBudget party (WordPort.sum party net₁)
      (Profile.costExecCut party net₁ (WordPort.sum party net₁) X) minCapDum) tDum X F
      (dummyAdversary n _ _) D Φ ε)
    (minCap minCap' targetCap : ℕ → ℕ)
    (htarg : ∀ κ, minCapDum κ ≤ targetCap κ) (hcapA : ∀ κ, boundA κ (targetCap κ) ≤ minCap κ)
    (hmin : ∀ κ, minCap' κ ≤ minCap κ) :
    ConcreteWitness
      (.ofPPTBudget party control (Profile.costExecCut party net₁ control X) minCap)
      (.ofPPTBudget party control (Profile.costExecCut party net₂ control F) minCap')
      X F A (compSim D A) (fun _ r => r)
      (fun κ r => ε κ ⟨gluePoly c d (κ + r.queries + r.reqLen + targetCap κ),
        gluePoly c d (κ + r.queries + r.reqLen + targetCap κ), targetCap κ, r.auxLen⟩) := by
  have hS := Profile.eligible_costExecCut_compSim hD hDR hA
  let Φ_absorb : ℕ → PPTEnvBudget → PPTEnvBudget := fun κ r =>
    ⟨gluePoly c d (κ + r.queries + r.reqLen + targetCap κ),
      gluePoly c d (κ + r.queries + r.reqLen + targetCap κ), targetCap κ, r.auxLen⟩
  refine ConcreteWitness.of_dummy child Φ_absorb (fun _ r => r) hS
    (fun κ _ C Z _ hp => ⟨⟨⟨adversaryCap_dummy party _ C _, ?_⟩,
      hasPolyRequestCost_absorbAdversary party _ control hA.2 C Z hp.1.2⟩,
      htarg κ, habs C ((hcapA κ).trans hp.2.1) hp.2.2⟩)
    (fun κ _ C Z _ hp _ =>
      ⟨⟨execCap_of_cost party net₂ control hparty hF hS.1 hS.2 C Z hp.1.2, hp.1.2⟩,
        (hmin κ).trans hp.2.1, hp.2.2⟩)
  simpa only [ProtocolCap, absorbAdversary_dummy] using hp.1.1.2

/-- Concrete form of `Computational.Witness.fullCorruptionSim_costExecCut`: covering full corruption
costs neither error nor budget. -/
theorem Computational.ConcreteWitness.fullCorruptionSim_costExecCut
    {minCap₁ minCap₂ : ℕ → ℕ} {ε : ℕ → PPTEnvBudget → ℝ≥0}
    (w : ConcreteWitness (.ofPPTBudget party (WordPort.sum party net₁)
        ((Profile.costExecCut party net₁ (WordPort.sum party net₁) X).andTester
          fun _ C _ => C ≠ Finset.univ) minCap₁)
      (.ofPPTBudget party (WordPort.sum party net₁)
        (Profile.costExecCut party net₂ (WordPort.sum party net₁) F) minCap₂)
      X F (dummyAdversary n _ _) D (fun _ r => r) ε)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hX : X.IsPPT party net₁) (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    ConcreteWitness (.ofPPTBudget party (WordPort.sum party net₁)
        (Profile.costExecCut party net₁ (WordPort.sum party net₁) X) minCap₁)
      (.ofPPTBudget party (WordPort.sum party net₁)
        (Profile.costExecCut party net₂ (WordPort.sum party net₁) F) minCap₂)
      X F (dummyAdversary n _ _) (fullCorruptionSim X D) (fun _ r => r) ε := by
  refine ⟨⟨w.eligible.1.fullCorruptionSim hparty hX, w.eligible.2.fullCorruptionSim X⟩,
    fun κ r C Z draw hz => ?_, fun κ r C Z draw hz => ?_⟩ <;> by_cases hC : C = Finset.univ
  · subst hC
    exact ⟨⟨(execCap_fullCorruptionSim_univ_iff X F D _ Z).mpr
      ((hX.localSim _ hparty).liftAdversary.replyCapOn_of_cost _ Z hz.1.2), hz.1.2⟩,
      (hmin κ).trans hz.2.1, hz.2.2⟩
  · obtain ⟨⟨hcap, hcost⟩, hrest⟩ := w.carry κ r C Z draw ⟨⟨hz.1, hC⟩, hz.2⟩
    exact ⟨⟨(execCap_fullCorruptionSim_iff_of_ne X hC _ Z).mpr hcap, hcost⟩, hrest⟩
  · subst hC
    rw [show sampled (exec X (dummyAdversary n _ _) Finset.univ Z) =
      sampled (exec F (fullCorruptionSim X D) Finset.univ Z) from funext fun _ => funext fun κ =>
        congrArg (PMF.bind _) (funext (eval_exec_fullCorruptionSim_univ X F D Z κ)),
      Game.advantage_self]
    exact zero_le
  · rw [exec_fullCorruptionSim_of_ne X F D hC]
    exact w.bound κ r C Z draw ⟨⟨hz.1, hC⟩, hz.2⟩

end Concrete

/-! ### 5. A gated echo separates `Profile.execCut` from uncapped profiles -/

section GatedEcho

variable {n : ℕ}

/-- If a closed machine `M'` agrees with `M`, up to a state map `f`, on every activation whose
replies fit in `L` bits, then a run of `M` that fits in `L` bits is also a run of `M'` that fits in
`L` bits, with the same law. -/
theorem RepliesFitOn.transfer_of_agree {ιE α σ : Type} {E : ιE → Type}
    {M M' : Machine OracleSpec.empty E} {iE : WordInterface E} {b L : ℕ}
    {o : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool)}
    {prog : ProbOracleComp E α} {s : M.State} {t : σ}
    (h : RepliesFitOn M WordInterface.empty iE b L o prog s t) (f : M.State → M'.State)
    (hagree : ∀ q s, (∀ x ∈ (Machine.closeEval ((M.handle q).run s)).support,
      (iE.reply q x.1).length ≤ L) →
        (M'.handle q).run (f s) = Prod.map id f <$> (M.handle q).run s) :
    RepliesFitOn M' WordInterface.empty iE b L o prog (f s) t ∧
      ProbOracleComp.runWith (fun q st => Machine.closeEval ((M'.handle q).run st)) prog (f s) =
        (ProbOracleComp.runWith (fun q st => Machine.closeEval ((M.handle q).run st)) prog s).map
          (Prod.map id f) := by
  induction h with
  | pure a s t => exact ⟨.pure a (f s) t, (PMF.pure_map (Prod.map id f) (a, s)).symm⟩
  | @coin k cont s t _ ih =>
    refine ⟨.coin fun a => (ih a).1, ?_⟩
    rw [show PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ ιE) cont =
      (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) from rfl]
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
      PMF.map_bind, Function.comp_def, (ih _).2]
  | @query q cont s t fits _ ih =>
    have hmem {N : Machine OracleSpec.empty E} {u : N.State} {x : (E q × N.State) × σ} :
        x ∈ (ProbOracleComp.runWith o
          (ProbOracleComp.lowerWith WordInterface.empty b ((N.handle q).run u)) t).support ↔
        ∃ y ∈ (Machine.closeEval ((N.handle q).run u)).support, (y, t) = x := by
      rw [runWith_lowerWith_empty, PMF.mem_support_map_iff]
    have hq := hagree q s fun x hx => fits (x, t) (hmem.mpr ⟨x, hx, rfl⟩)
    have hback {x} (hx : x ∈ (Machine.closeEval ((M'.handle q).run (f s))).support) :
        ∃ y ∈ (Machine.closeEval ((M.handle q).run s)).support, Prod.map id f y = x := by
      rwa [hq, Machine.closeEval_map, PMF.mem_support_map_iff] at hx
    refine ⟨.query (fun x hx => ?_) fun x hx => ?_, ?_⟩
    · obtain ⟨_, hy', rfl⟩ := hmem.mp hx
      obtain ⟨y, hy, rfl⟩ := hback hy'
      exact fits (y, t) (hmem.mpr ⟨y, hy, rfl⟩)
    · obtain ⟨_, hy', rfl⟩ := hmem.mp hx
      obtain ⟨y, hy, rfl⟩ := hback hy'
      exact (ih (y, t) (hmem.mpr ⟨y, hy, rfl⟩)).1
    rw [show PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ιE) cont =
      (ProbOracleComp.query q >>= cont) from rfl]
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hq,
      Machine.closeEval_map, PMF.bind_map, PMF.map_bind]
    exact PMF.bind_congr_on_support _ _ _ fun y hy => (ih (y, t) (hmem.mpr ⟨y, hy, rfl⟩)).2

/-- Party port of `n` parties carrying raw words in both directions. -/
abbrev wordEchoPort {n : ℕ} [NeZero n] : WordPort (Fin n × List Bool) (Option (List Bool)) :=
  WordPort.party ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

/-- Echo `w` behind a `false` tag while `|w| < 2 ^ κ`. On longer words, answer `true :: w` if `loud`
and `[false]` otherwise. -/
@[expose] def gatedEcho (loud : Bool) (κ : ℕ) (w : List Bool) : List Bool :=
  if w.length < 2 ^ κ then false :: w else if loud then true :: w else [false]

/-- Stateless protocol answering every party input with `gatedEcho loud κ`. The variants
`loud = true` and `loud = false` differ only on inputs of length at least `2 ^ κ`. -/
@[expose] def gatedEchoProto (loud : Bool) : Protocol n (List Bool) (List Bool) Unit Unit :=
  fun κ _ =>
    { State := PUnit, init := pure PUnit.unit
      handle := fun q s => match q with
        | .inl (_, w) => pure (some (gatedEcho loud κ w), s)
        | .inr () => pure ((), s) }

variable [NeZero n]

/-- `gatedEchoProto loud` is strict PPT: the gate `|w| < 2 ^ κ` compares `κ` with the binary length
of `|w|`. -/
theorem gatedEchoProto_isPPT (loud : Bool) (net : WordPort Unit Unit) :
    (gatedEchoProto loud).IsPPT (wordEchoPort (n := n)) net := by
  let word (x : PPTParam n × List Bool) : List Bool :=
    ((wordEchoPort (n := n)).queryDecoder.decode x.2).2
  let out (x : PPTParam n × List Bool) : List Bool :=
    encSilentOption encBits (some (gatedEcho loud x.1.secParam (word x)))
  have hout : ComputableInPolyTime out (encProd (encPPTParam n) encBits) encBits := by
    have hw : ComputableInPolyTime word (encProd (encPPTParam n) encBits) encBits :=
      (by polytime : ComputableInPolyTime (fun u => dropDelimited u) encBits encBits).comp
        (.snd (encPPTParam n) encBits)
    have hgate : ComputableInPolyTime (fun x => decide ((word x).length < 2 ^ x.1.secParam))
        (encProd (encPPTParam n) encBits) encBool :=
      .unary_lt_two_pow' (by realize_ppt) (by realize_ppt)
    have hlong : ComputableInPolyTime (fun x => if loud then true :: word x else [false])
        (encProd (encPPTParam n) encBits) encBits := by
      cases loud <;> realize_ppt
    have hecho : ComputableInPolyTime (fun x => gatedEcho loud x.1.secParam (word x))
        (encProd (encPPTParam n) encBits) encBits := by
      unfold gatedEcho
      simpa only [decide_eq_true_eq] using hgate.ite' (f := fun x => false :: word x)
        (by realize_ppt) hlong
    exact ComputableInPolyTime.encoding_comp (output := encSilentOption encBits) (by realize_ppt)
  let Args := encHandlerCall (encPPTParam n) (encFinite (Unit ⊕ Unit)) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam n × ((Unit ⊕ Unit) × List Bool) × List Bool => (x.1, x.2.1.2)) Args
      (encProd (encPPTParam n) encBits) := by realize_ppt [Args, encHandlerCall]
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (IsOraclePPTOn.finite_cases (Operation := WordInterface.empty.Channel)
      (Tag := Unit ⊕ Unit)
      (tag := fun x : PPTParam n × ((Unit ⊕ Unit) × List Bool) × List Bool => x.2.1.1)
      (branch := fun c x => c.elim (fun _ => pure (out (x.1, x.2.1.2), []))
        fun _ => pure (net.reply (), []))
      (by realize_ppt [encHandlerCall]) (by
        rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
        · exact ((hout.comp hreq).prod (.const ([] : List Bool))).isOraclePPTOn
        · exact (ComputableInPolyTime.const (net.reply (), ([] : List Bool))).isOraclePPTOn)).congr
      fun x _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t)
        (by rcases x with ⟨p, ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, w⟩, st⟩ <;> rfl)
    normalize := .const [], growth := fun _ _ => 0, growth_poly := .const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

/-- The replies of `gatedEchoProto loud` are request-linear with factor `1`. -/
theorem gatedEchoProto_requestReplyBounded (loud : Bool) (net : WordPort Unit Unit) :
    Machine.IsRequestReplyBounded (n := n) (gatedEchoProto loud) WordInterface.empty
      (WordInterface.protocol wordEchoPort net) := by
  refine .of_linearReply 1 (.const (2 + (net.reply ()).length)) fun p q s y hy => ?_
  rcases q with ⟨i, w⟩ | ⟨⟩
  · have hq : w.length ≤ (wordEchoPort.query (i, w)).length := by
      change _ ≤ (encProd (encFinEnum (Fin n)) encBits (i, w)).length
      enc_len
    have hw : (gatedEcho loud p.secParam w).length ≤ w.length + 1 := by
      unfold gatedEcho
      split_ifs <;> simp
    cases OracleComp.eq_of_mem_supportWith_pure (a := (some (gatedEcho loud p.secParam w), s)) hy
    change (encSilentOption encBits (some (gatedEcho loud p.secParam w))).length ≤
      1 * (wordEchoPort.query (i, w)).length + _
    enc_len
  · exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)

variable {Q R : Type} {C : Finset (Fin n)}

/-- Party `0` asks for the echo of `w`, drops the tag, and doubles the payload. -/
@[expose] def echoDoubleStep (w : List Bool) :
    ProbOracleComp (execSpec n (List Bool) (List Bool) Q R) (List Bool) :=
  (fun r : Option (List Bool) => (r.getD []).tail ++ (r.getD []).tail) <$>
    ProbOracleComp.query (spec := execSpec n (List Bool) (List Bool) Q R) (.inl (0, w))

/-- Double an echoed payload `κ` times starting from `[true]`, ask once more, and output the tag. -/
@[expose] def echoDoublingEnv (n : ℕ) [NeZero n] (Q R : Type) :
    Environment n (List Bool) (List Bool) Q R := fun κ _ =>
  OracleComp.iterate κ echoDoubleStep [true] >>= fun w =>
    (fun r : Option (List Bool) => (r.getD []).headD false) <$>
      ProbOracleComp.query (spec := execSpec n (List Bool) (List Bool) Q R) (.inl (0, w))

/-- `echoDoublingEnv` is strict PPT: its lowered replies are truncated, so its payload stays
polynomial in the reply bound. -/
theorem echoDoublingEnv_isPPT (control : WordPort Q R) :
    (echoDoublingEnv n Q R).IsPPT wordEchoPort control := by
  let dec (u : List Bool) : List Bool := ((wordEchoPort (n := n)).replyDecoder.decode u).getD []
  let ask (e : EnvParam) (w : List Bool) : FunctionOracleComp (Unit ⊕ Unit) (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool)
        (.inl (), wordEchoPort.query ((0 : Fin n), w))
  have hdec : ComputableInPolyTime dec encBits encBits := by
    have := (wordEchoPort (n := n)).replyDecoder.computableInPolyTime
    polytime
  have hask : IsOraclePPTOn (Operation := Unit ⊕ Unit) (encProd encEnvParam encBits) encBits
      (fun x => ask x.1 x.2) := by
    refine IsOraclePPTOn.query_take (Sum.inl () : Unit ⊕ Unit) ?_ (by polytime)
    exact ComputableInPolyTime.encoding_comp (output := encProd (encFinEnum (Fin n)) encBits)
      ((ComputableInPolyTime.const (0 : Fin n)).prod (.snd encEnvParam encBits))
  have hdbl : ComputableInPolyTime (fun u => (dec u).tail ++ (dec u).tail) encBits encBits := by
    realize_ppt
  obtain ⟨c, d, hcd⟩ := hdbl.polyBounded_length.exists_le
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth (count := EnvParam.secParam)
    (step := fun e w => (fun u => (dec u).tail ++ (dec u).tail) <$> ask e w)
    (growth := fun e => c * (e.replyBound + 1) ^ d) (by fun_prop) (.const [true])
    (hask.map hdbl) (by growth_poly) fun e w _ hnext => by
      obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hv
      exact ((hcd _).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left
        (Nat.add_le_add_right (List.length_take_le _ u) 1) d))).trans (Nat.le_add_left _ _)
  have hhead : ComputableInPolyTime (fun u => (dec u).headD false) encBits encBool := by
    realize_ppt
  refine (hloop.bind_with (second := fun e w => (fun u => (dec u).headD false) <$> ask e w)
    (hask.map hhead)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  let iE := WordInterface.exec (wordEchoPort (n := n)) control
  have hq (w : List Bool) : ProbOracleComp.lowerWith iE e.replyBound (ProbOracleComp.query
      (.inl (0, w))) = (wordEchoPort (n := n)).replyDecoder.decode <$> ask e w := by
    rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query]
    rfl
  have hiter : ProbOracleComp.lowerWith iE e.replyBound
      (OracleComp.iterate e.secParam echoDoubleStep [true]) = OracleComp.iterate e.secParam
        (fun w => (fun u => (dec u).tail ++ (dec u).tail) <$> ask e w) [true] := by
    rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
      OracleComp.interpret_iterate]
    refine congrArg (OracleComp.iterate e.secParam · [true]) (funext fun w => ?_)
    rw [← OracleComp.substitute_eq_interpret]
    change ProbOracleComp.lowerWith iE e.replyBound (echoDoubleStep w) = _
    unfold echoDoubleStep
    rw [ProbOracleComp.lowerWith_map]
    exact (congrArg (Functor.map _) (hq w)).trans (Functor.map_map _ _ _)
  rw [echoDoublingEnv, ProbOracleComp.lowerWith_bind, hiter]
  refine congrArg (_ >>= ·) (funext fun w => ?_)
  rw [ProbOracleComp.lowerWith_map]
  symm
  exact (congrArg (Functor.map _) (hq w)).trans (Functor.map_map _ _ _)

private theorem closeEval_gatedEcho (loud : Bool)
    (A : ExecAdversary n (List Bool) (List Bool) Unit Unit Q R) (h0 : 0 ∉ C) (κ : ℕ)
    (w : List Bool) (s : (execMachine (gatedEchoProto loud) A κ C).State) :
    Machine.closeEval (((execMachine (gatedEchoProto loud) A κ C).handle (.inl (0, w))).run s) =
      PMF.pure (some (gatedEcho loud κ w), s) := by
  rw [execMachine_handle_inl_of_notMem _ _ _ _ h0]
  exact (Machine.closeEval_map _ _).trans
    ((congrArg (PMF.map _) (Machine.closeEval_pure _)).trans (PMF.pure_map _ _))

private theorem runWith_echoDouble {σ : Type} {loud : Bool} {κ : ℕ}
    {o : (q : (Fin n × List Bool) ⊕ Q) →
      StateT σ PMF (execSpec n (List Bool) (List Bool) Q R q)}
    (ho : ∀ w s, o (.inl (0, w)) s = PMF.pure (some (gatedEcho loud κ w), s)) (s : σ) :
    ∀ k ≤ κ, ∃ w, ProbOracleComp.runWith o (OracleComp.iterate k echoDoubleStep [true]) s =
      PMF.pure (w, s) ∧ w.length = 2 ^ k := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨[true], ProbOracleComp.runWith_pure _ _ _, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨w, hw, hl⟩ := ih (Nat.le_of_succ_le hk)
    have hlt : w.length < 2 ^ κ := hl ▸ Nat.pow_lt_pow_right (by norm_num) hk
    refine ⟨w ++ w, ?_, by rw [List.length_append, hl, pow_succ, mul_two]⟩
    rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, hw, PMF.pure_bind]
    unfold echoDoubleStep
    rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ho, PMF.pure_map]
    simp only [gatedEcho, hlt, ↓reduceIte, Prod.map, Option.getD_some, List.tail_cons, id_eq]

/-- `echoDoublingEnv` reads the variant off with certainty when party `0` is honest, whatever the
adversary does. -/
theorem eval_exec_gatedEcho_echoDoublingEnv (loud : Bool)
    (A : ExecAdversary n (List Bool) (List Bool) Unit Unit Q R) (h0 : 0 ∉ C) (κ : ℕ)
    (z : List Bool) :
    (exec (gatedEchoProto loud) A C (echoDoublingEnv n Q R) κ z).eval = PMF.pure loud := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  refine (congrArg (PMF.bind _) (funext fun s => ?_)).trans (PMF.bind_const _ _)
  rw [Machine.closeEval_runFrom]
  obtain ⟨w, hw, hl⟩ := runWith_echoDouble (loud := loud) (κ := κ)
    (o := fun q st => Machine.closeEval
      (((execMachine (gatedEchoProto loud) A κ C).handle q).run st))
    (fun w s => closeEval_gatedEcho loud A h0 κ w s) s κ le_rfl
  have hge : ¬ w.length < 2 ^ κ := by simp [hl]
  rw [echoDoublingEnv, ProbOracleComp.runWith_bind, hw, PMF.pure_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, closeEval_gatedEcho loud A h0,
    PMF.pure_map, PMF.pure_map]
  cases loud <;> simp [gatedEcho, hge]

/-- While party `0` is honest, `echoDoublingEnv` has advantage `1` between the two gated echoes,
whatever the real and ideal adversaries. -/
theorem not_close_gatedEcho (A S : ExecAdversary n (List Bool) (List Bool) Unit Unit Q R)
    (h0 : 0 ∉ C) : ¬ Close (exec (gatedEchoProto true) A C (echoDoublingEnv n Q R))
      (exec (gatedEchoProto false) S C (echoDoublingEnv n Q R)) := fun h => by
  have hneg := h (fun _ => pure []) (ComputableInPolyTime.const []).isPPTOn
  refine not_negligible_const (c := (1 : ℝ≥0)) one_ne_zero (negligible_of_le hneg fun κ => ?_)
  simp [sampled, eval_exec_gatedEcho_echoDoublingEnv _ _ h0, Game.advantage, Game.succProbability]

/-- Over `Computational.Profile.all` no simulator makes the quiet gated echo emulate the loud one,
for any control port and any target profile. -/
theorem not_emulatesOn_all_gatedEcho (net : WordPort Unit Unit) (control : WordPort Q R)
    (t : Profile n (List Bool) (List Bool) Unit Unit Q R) :
    ¬ EmulatesOn wordEchoPort control (Profile.all (WordPort.sum wordEchoPort net)) t
      (gatedEchoProto true) (gatedEchoProto false) := fun h => by
  let A : ExecAdversary n (List Bool) (List Bool) Unit Unit Q R := fun _ _ =>
    { State := PUnit, init := pure PUnit.unit
      handle := fun _ s => pure (control.replyDecoder.decode [], s) }
  have hA : A.IsPPT (WordPort.sum wordEchoPort net) control := ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (ComputableInPolyTime.const
      (control.reply (control.replyDecoder.decode []), ([] : List Bool))).isOraclePPTOn
    normalize := .const [], growth := fun _ _ => 0, growth_poly := .const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩
  obtain ⟨S, w⟩ := h A ⟨hA, trivial⟩
  exact not_close_gatedEcho A S (Finset.notMem_empty 0)
    (w.close ∅ _ ⟨echoDoublingEnv_isPPT control, trivial⟩)

/-- On replies shorter than `2 ^ κ` the routed variants agree, and the quiet one always fits in
`2 ^ κ` bits up to a constant. -/
private theorem corruptRouter_gatedEcho (net : WordPort Unit Unit) (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × List Bool) ⊕ RoutedNetQ n (List Bool) Unit) (s : PUnit) :
    ∃ a a', ((corruptRouter C (gatedEchoProto true κ C)).handle q).run s = pure (a, s) ∧
      ((corruptRouter C (gatedEchoProto false κ C)).handle q).run s = pure (a', s) ∧
      (((WordInterface.exec wordEchoPort (WordPort.sum wordEchoPort net)).reply q a).length
        < 2 ^ κ → a' = a) ∧
      ((WordInterface.exec wordEchoPort (WordPort.sum wordEchoPort net)).reply q a').length ≤
        2 ^ κ + ((net.reply ()).length + 2) := by
  have hpos := Nat.two_pow_pos κ
  have hsame (w : List Bool) (hw : (gatedEcho true κ w).length < 2 ^ κ) :
      gatedEcho false κ w = gatedEcho true κ w := by
    by_cases h : w.length < 2 ^ κ
    · simp [gatedEcho, h]
    · simp only [gatedEcho, h, ↓reduceIte, List.length_cons] at hw
      omega
  have hquiet (w : List Bool) : (gatedEcho false κ w).length ≤ 2 ^ κ := by
    by_cases h : w.length < 2 ^ κ
    · simp [gatedEcho, h]
    · simp only [gatedEcho, h, ↓reduceIte, Bool.false_eq_true, List.length_singleton]
      exact hpos
  rcases q with ⟨i, w⟩ | ⟨i, w⟩ | ⟨⟩
  · by_cases hi : i ∈ C
    · have h (loud : Bool) := congrArg (StateT.run · s)
        (corruptRouter_handle_inl_of_mem C (gatedEchoProto loud κ C) hi w)
      exact ⟨none, none, h true, h false, fun _ => rfl, Nat.zero_le _⟩
    · have h (loud : Bool) := congrArg (StateT.run · s)
        (corruptRouter_handle_inl_of_notMem C (gatedEchoProto loud κ C) hi w)
      refine ⟨some (gatedEcho true κ w), some (gatedEcho false κ w), h true, h false,
        fun h => congrArg some (hsame w (Nat.lt_of_succ_lt h)), ?_⟩
      exact (Nat.succ_le_succ (hquiet w)).trans (by omega)
  · have h (loud : Bool) := routeCorrupt_handle_inr_inl C (gatedEchoProto loud κ C) i w s
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte] at h
      refine ⟨.inl (some (gatedEcho true κ w)), .inl (some (gatedEcho false κ w)), h true, h false,
        fun h => congrArg (Sum.inl ∘ some) (hsame w (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h))), ?_⟩
      exact (Nat.succ_le_succ (Nat.succ_le_succ (hquiet w))).trans (by omega)
    · simp only [hi, ↓reduceIte] at h
      exact ⟨.inl none, .inl none, h true, h false, fun _ => rfl,
        (show 1 ≤ _ by omega)⟩
  · refine ⟨.inr (), .inr (), rfl, rfl, fun _ => rfl, ?_⟩
    change (true :: net.reply ()).length ≤ _
    rw [List.length_cons]
    omega

private theorem gatedEcho_agree (net : WordPort Unit Unit) {κ L : ℕ} (hL : L < 2 ^ κ)
    (C : Finset (Fin n)) (q : (Fin n × List Bool) ⊕ RoutedNetQ n (List Bool) Unit)
    (s : (corruptRouter C (gatedEchoProto true κ C)).State)
    (hfit : ∀ x ∈ (Machine.closeEval
      (((corruptRouter C (gatedEchoProto true κ C)).handle q).run s)).support,
      ((WordInterface.exec wordEchoPort (WordPort.sum wordEchoPort net)).reply q x.1).length ≤ L) :
    ((corruptRouter C (gatedEchoProto false κ C)).handle q).run PUnit.unit =
      Prod.map id (fun _ => PUnit.unit) <$>
        ((corruptRouter C (gatedEchoProto true κ C)).handle q).run s := by
  obtain ⟨a, a', h₁, h₂, hsame, -⟩ := corruptRouter_gatedEcho net κ C q s
  have hmem : (a, s) ∈ (Machine.closeEval
      (((corruptRouter C (gatedEchoProto true κ C)).handle q).run s)).support :=
    (congrArg (fun p => (a, s) ∈ (Machine.closeEval p).support) h₁).mpr
      ((PMF.mem_support_pure_iff _ _).mpr rfl)
  obtain rfl := hsame ((hfit _ hmem).trans_lt hL)
  exact h₂.trans (congrArg (Prod.map id (fun _ => PUnit.unit) <$> ·) h₁).symm

variable {A : ExecAdversary n (List Bool) (List Bool) Unit Unit Q R}
  {Z : Environment n (List Bool) (List Bool) Q R}

/-- A source-side reply cap transfers from the loud to the quiet gated echo: below `2 ^ κ` the runs
coincide, and above it the quiet replies fit up to a constant anyway. -/
theorem protocolCap_gatedEcho_quiet {net : WordPort Unit Unit}
    (h : ProtocolCap wordEchoPort net (gatedEchoProto true) A C Z) :
    ProtocolCap wordEchoPort net (gatedEchoProto false) A C Z := by
  obtain ⟨cap, hcap, hfit⟩ := h
  refine ⟨fun e => cap e + ((net.reply ()).length + 2), by realize_ppt,
    fun e σ o t s hs => ?_⟩
  rcases lt_or_ge (cap e) (2 ^ e.secParam) with hlt | hge
  · exact ((hfit e σ o t s hs).transfer_of_agree
      (M' := corruptRouter C (gatedEchoProto false e.secParam C)) (fun _ => PUnit.unit)
      (gatedEcho_agree net hlt C)).1.mono_cap (Nat.le_add_right _ _)
  · refine repliesFitOn_of_queriesSatisfy_inv o (fun _ => True) (fun _ => True)
      (fun q s t r s' t' _ _ hx => ⟨?_, trivial⟩) _ (.of_forall (fun _ => trivial) _) s trivial t
    obtain ⟨-, a', -, h₂, -, hle⟩ := corruptRouter_gatedEcho net e.secParam C q s
    have hy := ProbOracleComp.mem_support_of_mem o hx
    rw [h₂] at hy
    cases OracleComp.eq_of_mem_supportWith_pure (by exact hy)
    exact hle.trans (Nat.add_le_add_right hge _)

/-- Under a source-side reply cap, the two gated echoes give the same law for all large `κ`. -/
theorem close_gatedEcho {net : WordPort Unit Unit}
    (h : ProtocolCap wordEchoPort net (gatedEchoProto true) A C Z) :
    Close (exec (gatedEchoProto true) A C Z) (exec (gatedEchoProto false) A C Z) := by
  obtain ⟨cap, hcap, hfit⟩ := h
  intro draw hdraw
  obtain ⟨cD, dD, hD⟩ := hdraw.length_le
  obtain ⟨c, d, hcd⟩ := hcap.polyBounded.exists_le
  have hpoly : PolynomiallyBounded fun κ => c * (2 * κ + cD * (κ + 1) ^ dD + 3) ^ d := by fun_prop
  obtain ⟨c', d', hle⟩ := Cslib.polynomiallyBounded_iff_le.mp hpoly
  refine negligible_of_eventually_le (δ := fun _ => 0) (fun _ => by simp) ?_
  filter_upwards [Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c' : ℝ) d'
    (by norm_num : (1 : ℝ) < 2)] with κ hκ
  have hκ' : c' * (κ + 1) ^ d' < 2 ^ κ := by exact_mod_cast hκ
  refine Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz => ?_
  have hz' : z.length ≤ cD * (κ + 1) ^ dD := by
    simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hD κ z hz
  have hL : cap ⟨κ, 0, z⟩ < 2 ^ κ := ((hcd ⟨κ, 0, z⟩).trans (Nat.mul_le_mul_left c
    (Nat.pow_le_pow_left (by enc_len [encEnvParam_apply, encEnvParamFields]) d))).trans_lt
      ((hle κ).trans_lt hκ')
  have heq : (exec (gatedEchoProto true) A C Z κ z).eval =
      (exec (gatedEchoProto false) A C Z κ z).eval := by
    rw [exec_eq_exec_dummy, exec_dummyAdversary, exec_eq_exec_dummy, exec_dummyAdversary,
      Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
    have hrun := (hfit ⟨κ, 0, z⟩ PUnit (fun _ => pure []) PUnit.unit PUnit.unit
      ((PMF.mem_support_pure_iff _ _).mpr rfl)).transfer_of_agree
        (M' := corruptRouter C (gatedEchoProto false κ C)) (fun _ => PUnit.unit)
        (gatedEcho_agree net hL C)
    refine congrArg (PMF.bind (PMF.pure PUnit.unit)) (funext fun s => ?_)
    rw [Machine.closeEval_runFrom]
    exact ((congrArg (PMF.map Prod.fst) ((Machine.closeEval_runFrom _ _ _).trans hrun.2)).trans
      (PMF.map_comp _ _ _)).symm
  rw [heq, Game.advantage_self]

/-- The pair refuted at `Computational.Profile.all` by `not_emulatesOn_all_gatedEcho` does satisfy
`Computational.EmulatesOn` at matched `Computational.Profile.execCut` profiles, for every control
port, with each adversary as its own simulator. -/
theorem gatedEcho_emulatesOn_execCut (net : WordPort Unit Unit) (control : WordPort Q R) :
    EmulatesOn (wordEchoPort (n := n)) control
      (Profile.execCut wordEchoPort net control (gatedEchoProto true))
      (Profile.execCut wordEchoPort net control (gatedEchoProto false))
      (gatedEchoProto true) (gatedEchoProto false) :=
  fun A hA => ⟨A, hA, fun _ _ ⟨hZ, hcapA, hcapX⟩ => ⟨hZ, hcapA, protocolCap_gatedEcho_quiet hcapX⟩,
    fun _ _ hz => close_gatedEcho hz.2.2⟩

/-- `echoDoublingEnv` violates `Computational.ProtocolCap` against the loud gated echo while
party `0` is honest, whatever the adversary: a capped run could not tell the two variants apart. -/
theorem not_protocolCap_gatedEcho (net : WordPort Unit Unit)
    (A : ExecAdversary n (List Bool) (List Bool) Unit Unit Q R) (h0 : 0 ∉ C) :
    ¬ ProtocolCap wordEchoPort net (gatedEchoProto true) A C (echoDoublingEnv n Q R) :=
  fun h => not_close_gatedEcho A A h0 (close_gatedEcho h)

end GatedEcho

/-! ### 6. Boundary and non-vacuity checks -/

variable {n : ℕ} [NeZero n]

/- The loud gated echo has linear replies but no parameter-only reply bound. -/
private example (net : WordPort Unit Unit) :
    ¬ Machine.IsReplyBounded (n := n) (gatedEchoProto true) WordInterface.empty
      (WordInterface.protocol wordEchoPort net) := fun h =>
  not_protocolCap_gatedEcho net (dummyAdversary n _ _) (Finset.notMem_empty 0)
    (ReplyCap.of_global _ _ h.routeCorrupt)

/- The strict-PPT doubling tester has no polynomial request cost, so `costExecCut` rejects it. -/
private example (net : WordPort Unit Unit) :
    ¬ HasPolyRequestCost wordEchoPort (WordPort.sum (wordEchoPort (n := n)) net)
      (echoDoublingEnv n _ _) := fun h =>
  not_protocolCap_gatedEcho net (dummyAdversary n _ _) (Finset.notMem_empty 0)
    (execCap_of_cost wordEchoPort net _ (WordPort.computable_partyIndex _)
      (gatedEchoProto_isPPT true net) (Adversary.isPPT_dummyAdversary n _)
      (adversaryRequestCostBounded_dummyAdversary n _) ∅ _ h).2

/- The premises of the full-corruption and dummy-lift theorems hold together on the loud gated echo,
which has no parameter-only reply bound. -/
private example {Q R : Type} (net : WordPort Unit Unit) (control : WordPort Q R) :
    let p := Profile.costExecCut (wordEchoPort (n := n)) net control (gatedEchoProto true)
    EmulatesOn wordEchoPort control p p (gatedEchoProto true) (gatedEchoProto true) := fun _ hA =>
  have hX := gatedEchoProto_isPPT true net
  have hidx := WordPort.computable_partyIndex _
  have w := Witness.fullCorruptionSim_costExecCut (S := dummyAdversary n _ _) hidx hX
    ⟨⟨Adversary.isPPT_dummyAdversary n _, adversaryRequestCostBounded_dummyAdversary n _⟩,
      fun _ _ hz => ⟨hz.1, hz.2.1⟩, fun _ _ _ => .of_eval_eq fun _ _ => rfl⟩
  ⟨_, w.of_dummy_costExecCut hidx hX w.eligible ((gatedEchoProto_requestReplyBounded true net
    ).fullCorruptionSim (Machine.isReplyBounded_id _).requestReplyBounded) hA⟩

/- An input-reading tester that sends its auxiliary word `z` to party `0` is admitted by
`Profile.Tests` for `Profile.costExecCut` and distinguishes `gatedEchoProto true` from a silent
protocol, refuting `EmulatesOn` under `Profile.costExecCut`. -/
private example :
    let net : WordPort Unit Unit := ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩
    let ctrl := WordPort.sum (wordEchoPort (n := n)) net
    let silent : Protocol n (List Bool) (List Bool) Unit Unit := fun _ _ =>
      { State := PUnit, init := pure PUnit.unit
        handle := fun q s => match q with
          | .inl _ => pure (none, s)
          | .inr () => pure ((), s) }
    let Z : Environment n (List Bool) (List Bool) _ _ := fun _ z =>
      (fun r : Option (List Bool) => (r.getD []).tail.headD false) <$>
        ProbOracleComp.query (spec := execSpec n (List Bool) (List Bool) _ _) (.inl (0, z))
    (Profile.costExecCut wordEchoPort net ctrl (gatedEchoProto true)).Tests
        wordEchoPort ctrl (dummyAdversary n _ _) ∅ Z ∧
      ¬ EmulatesOn wordEchoPort ctrl
        (Profile.costExecCut wordEchoPort net ctrl (gatedEchoProto true))
        (Profile.costExecCut wordEchoPort net ctrl silent)
        (gatedEchoProto true) silent := by
  intro net ctrl silent Z
  have hqEnc : ComputableInPolyTime (fun z : List Bool => wordEchoPort.query ((0 : Fin n), z))
      encBits encBits := .encoding_comp (output := encProd (encFinEnum (Fin n)) encBits)
        ((ComputableInPolyTime.const (0 : Fin n)).prod (by polytime))
  have hcost : HasPolyRequestCost wordEchoPort ctrl Z :=
    ⟨fun x => (wordEchoPort.query ((0 : Fin n), x.2)).length + 1, by realize_ppt,
      fun _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)⟩
  have _ := (wordEchoPort (n := n)).replyDecoder.computableInPolyTime
  have hdec : ComputableInPolyTime
      (fun u => (((wordEchoPort (n := n)).replyDecoder.decode u).getD []).tail.headD false)
      encBits encBool := by realize_ppt
  have hZ : Z.IsPPT wordEchoPort ctrl :=
    ((IsOraclePPTOn.query_take (Sum.inl () : Unit ⊕ Unit) (limit := EnvParam.replyBound)
      (hqEnc.comp (g := EnvParam.aux) (by realize_ppt)) (by realize_ppt)).map hdec).congr
      fun e _ o t => congrArg (fun p => ProbOracleComp.runWith o p t) (by
        dsimp only [Z]
        rw [ProbOracleComp.lowerWith_map, ProbOracleComp.lowerWith, ProbOracleComp.simulate_query,
          WordInterface.lowerQuery, Functor.map_map, Functor.map_map, Functor.map_map]
        rfl)
  have hA : (Profile.costExecCut wordEchoPort net ctrl (gatedEchoProto true)).Eligible ctrl _ :=
    ⟨Adversary.isPPT_dummyAdversary n ctrl, adversaryRequestCostBounded_dummyAdversary n ctrl⟩
  have htest := Profile.tests_costExecCut_of_isPPT (C := ∅) (WordPort.computable_partyIndex _)
    (gatedEchoProto_isPPT true net) hA hZ hcost
  refine ⟨htest, fun hem => ?_⟩
  obtain ⟨S, w⟩ := hem _ hA
  have hrun (P : Protocol n (List Bool) (List Bool) Unit Unit) (B : ExecAdversary n _ _ _ _ _ _)
      (κ : ℕ) (r : Option (List Bool)) (hP : ∀ s, ((P κ ∅).handle (.inl (0, [true]))).run s =
        pure (r, s)) : (exec P B ∅ Z κ [true]).eval = PMF.pure ((r.getD []).tail.headD false) := by
    rw [exec, Machine.eval_run_eq_bind_closeEval]
    refine (congrArg (PMF.bind _) (funext fun s => ?_)).trans (PMF.bind_const _ _)
    simp only [Z, Machine.runFrom_map, Machine.runFrom_query,
      execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty 0), Machine.closeEval_map]
    rw [hP s.2, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map, PMF.pure_map]
    rfl
  have hneg := w.close ∅ Z htest (fun _ => pure [true]) (ComputableInPolyTime.const [true]).isPPTOn
  refine not_negligible_const (c := (1 : ℝ≥0)) one_ne_zero (negligible_of_le hneg fun κ => ?_)
  simp only [sampled, ProbComp.eval_pure, PMF.pure_bind,
    hrun (gatedEchoProto true) _ κ (some (gatedEcho true κ [true])) (fun _ => rfl),
    hrun silent S κ none (fun _ => rfl), gatedEcho]
  split_ifs <;> simp [Game.advantage, Game.succProbability]

/- Stateless hybrid protocol forwarding every party input directly to its subroutine. -/
private def fwdEchoHybrid (n : ℕ) :
    HybridProtocol n (List Bool) (List Bool) Unit Unit (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit, init := pure PUnit.unit
    handle := fun q s => match q with
      | .inl ix => (·, s) <$> ProbOracleComp.query ix
      | .inr () => pure ((), s) }

private theorem fwdEchoHybrid_isPPT (net : WordPort Unit Unit) :
    (fwdEchoHybrid n).IsPPT wordEchoPort net wordEchoPort :=
  let iSub := WordInterface.net (wordEchoPort (n := n))
  ⟨{ codec := fun _ _ => punitWordCodec, init := (ComputableInPolyTime.const []).isPPTOn
     handle := (IsOraclePPTOn.finite_cases (Operation := Unit) (Tag := Unit ⊕ Unit)
       (tag := fun x : PPTParam n × ((Unit ⊕ Unit) × List Bool) × List Bool => x.2.1.1)
       (branch := fun c x => c.elim
         (fun _ => (·, ([] : List Bool)) <$> (iSub.reply (iSub.decodeQuery () x.2.1.2) <$>
           ProbOracleComp.lowerWith iSub x.1.replyBound
             (ProbOracleComp.query (iSub.decodeQuery () x.2.1.2))))
         fun _ => pure (net.reply (), []))
       (by realize_ppt [encHandlerCall]) fun c => match c with
         | .inl () => (iSub.isOraclePPTOn_lowerWith_decodeQuery (.const ())
             (by realize_ppt [encHandlerCall]) (by realize_ppt [encHandlerCall])).map
               (by realize_ppt)
         | .inr () => (ComputableInPolyTime.const (net.reply (), [])).isOraclePPTOn).congr
       fun x _ o t => congrArg (fun p => ProbOracleComp.runWith o p t) (by
         rcases x with ⟨p, ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, w⟩, _⟩
         · change (·, []) <$> (iSub.reply (iSub.decodeQuery () w) <$>
               ProbOracleComp.lowerWith iSub p.replyBound _) =
             (fun r => (iSub.reply (iSub.decodeQuery () w) r.1, [])) <$>
               ProbOracleComp.lowerWith iSub p.replyBound ((·, PUnit.unit) <$> _)
           rw [ProbOracleComp.lowerWith_map, Functor.map_map, Functor.map_map]
         · rfl)
     normalize := .const [], growth := fun _ _ => 0, growth_poly := .const 0
     preserve := fun _ _ _ _ hx => by
       obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
       exact le_rfl }⟩

/- The input-forwarding hybrid protocol satisfies `Machine.IsRequestCostBounded` and instantiates
`compose_emulatesOn_costExecCut` on the gated-echo pair, which has no parameter-only reply bound. -/
private example :
    let net : WordPort Unit Unit := ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩
    let pt := wordEchoPort (n := n)
    let sub := WordPort.sum pt net
    let cnet := WordPort.sum net sub
    Machine.IsRequestCostBounded (fwdEchoHybrid n) (.net pt) (.protocol pt net) ∧
      ∀ {Q R : Type} (control : WordPort Q R), EmulatesOn pt control
        (Profile.costExecCut pt cnet control (compose (fwdEchoHybrid n) (gatedEchoProto true)))
        (Profile.costExecCut pt cnet control (compose (fwdEchoHybrid n) (gatedEchoProto false)))
        (compose (fwdEchoHybrid n) (gatedEchoProto true))
        (compose (fwdEchoHybrid n) (gatedEchoProto false)) := by
  intro net pt sub cnet
  have hPcost : Machine.IsRequestCostBounded (fwdEchoHybrid n) (.net pt) (.protocol pt net) :=
    ⟨fun _ w => (encBits w).length + 1,
      (ComputableInPolyTime.snd (encPPTParam n) encBits).polyBounded_length.add (.const 1),
      fun _ q _ => q.casesOn (fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _))
        fun _ => .pure _ _⟩
  have hP := fwdEchoHybrid_isPPT (n := n) net
  have hidx := WordPort.computable_partyIndex (n := n) ⟨encBits, .bits, encBits, .bits⟩
  have hq {α β : Type} (r : WordPort α β) := (r.queryDecoder.computableInPolyTime.encoding_comp.comp
    (ComputableInPolyTime.snd (encPPTParam n) encBits)).polyBounded_length
  have hPF : (compose (fwdEchoHybrid n) (gatedEchoProto false)).IsPPT pt cnet :=
    (hP.hybridWrap (nq := sub)).comp_of_requestReply_cost
      ((gatedEchoProto_isPPT false net).corruptRouter hidx)
      (gatedEchoProto_requestReplyBounded false net).routeCorrupt
      (fun _ w => (pt.query (pt.queryDecoder.decode w)).length + 1 +
        (cnet.query (cnet.queryDecoder.decode w)).length)
      (((hq pt).add (.const 1)).add (hq cnet)) fun p ⟨ch, w⟩ s => by
        let cost := (WordInterface.protocol pt sub).requestCost
        dsimp only
        rcases ch with _ | _
        · exact (isCostBounded_liftParty sub ((OracleComp.isCostBounded_map_iff _ _ _).mpr
            (.query _))).mono (Nat.le_add_right _ _)
        · change OracleComp.IsCostBounded cost (((hybridWrap (fwdEchoHybrid n _ _)).handle
            (.inr (cnet.queryDecoder.decode w))).run s) _
          rcases cnet.queryDecoder.decode w with ⟨⟩ | sq
          · exact (congrArg (OracleComp.IsCostBounded cost · _)
              (hybridWrap_handle_inr_inl _ () s)).mpr ((OracleComp.isCostBounded_map_iff _ _ _).mpr
                (isCostBounded_liftParty sub (.pure _ _)))
          · exact (congrArg (OracleComp.IsCostBounded cost · _)
              (hybridWrap_handle_inr_inr _ sq s)).mpr
              ((OracleComp.isCostBounded_map_iff _ _ _).mpr
                ((OracleComp.IsCostBounded.query _).mono (Nat.le_add_left _ _)))
  have hD : (Profile.costExecCut pt net sub (gatedEchoProto false)).Eligible sub
      (dummyAdversary n _ _) :=
    ⟨Adversary.isPPT_dummyAdversary n _, adversaryRequestCostBounded_dummyAdversary n _⟩
  exact ⟨hPcost, compose_emulatesOn_costExecCut
    ⟨hD, fun _ _ hz => ⟨hz.1, ⟨hz.2.1.1, protocolCap_gatedEcho_quiet hz.2.1.2⟩, hz.2.2⟩,
      fun _ _ hz => close_gatedEcho hz.2.1.2⟩ hidx hidx hP hPcost (gatedEchoProto_isPPT true net)
    hPF hD (Machine.isReplyBounded_id _).requestReplyBounded⟩

end Cslib.Crypto.Protocols.UC
