/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Realize
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Concrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.NormNum.Prime

/-!
# Statically Typed Push-Semantics (`UC.TypedPush`) Realization of PVW08 Dual-Mode OT

This module lifts `fcrs`-hybrid shifted-key PVW08 1-out-of-2 oblivious transfer
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer.lean`, `Concrete.lean`,
`Realize.lean`) into `UC.TypedPush`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`, `PullBridgeConcrete.lean`,
`Concrete.lean`) via `ucTypedPushSystem` (`#8377`, `#11047`).

## Model and scope

* **Pull-bridge embedding (`ucTypedPushSystem`), not native push or ITM UC:** Results apply to
  `ucTypedPushSystem π A C Z κ` over `PushRole` (`ucWiring`) with explicit external-query budgets
  and scheduler fuel `ucPullBridgeFuel bZ tA := 2 * bZ * (tA + 1) + 1`. Unconstrained native
  `PushComponent` adversaries/environments and Canetti's [Canetti2020] ITM UC are outside scope.
* **Fixed-party static corruption (`C ∈ {∅, {0}, {1}, {0, 1}}`) for `fot Bool`:** When sender
  `0 ∈ C`, security is unconditional (`(F.order (d κ))⁻¹ + 6 / 2 ^ κ` for `C = {0}`, `0` for
  `{0, 1}`). When `0 ∉ C`, concrete TV-distance security reduces to strict-PPT distinguisher
  `pvwDDHDistinguisherSampled` (`+ 6 * (F.order (d κ))⁻¹ + 25 / 2 ^ κ`), yielding asymptotic
  `Computational.Close` from `PrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n))` for strict-PPT
  adversaries (`A.IsPPT pvwOTRealNetPort control`) and `pvwOTSource` testers (without requiring
  `ComputableInPolyTime d encUnary F.encDesc`, which is only needed separately to certify
  `compSim (pvwOTSim F d) A` as strict PPT via `isPPT_compSim_pvwOTSim`).
* **Fuel sharpness:** `abortPVWOTEnv` (`bZ = 4`) exhibits exact threshold `10 < 11 ≤
  ucPullBridgeFuel 4 1 = 17` on `pvwOTProtocol` with `dummyAdversary` (`fuel ≤ 10` times out with
  `Game.advantage = 1` against `fot Bool` with `pvwOTSim F d` directly; `fuel ≥ 11` decides `true`
  with probability `1`).

## Main results
* Budgets: `isBounded_pvwOTProtocol`, `isExtQueryBounded_pvwOTSim`, `isBounded_pvwOTSim`,
  `isQueryBounded_honestPVWOTEnv`, `isQueryBounded_abortPVWOTEnv`,
  `isQueryBounded_run_ucTypedPushSystem_pvwOT`.
* Security & separation: `ucTypedPush_pvwOT_concrete_bound`,
  `ucTypedPush_pvwOT_corruptSender_indistinguishableWithin`, `ucTypedPush_pvwOT_close_of_ddh`,
  `eval_run_ucTypedPushSystem_pvwOT_honest_complete`,
  `eval_run_ucTypedPushSystem_pvwOT_abort_threshold`.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (locator not verified).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

section Budgets

private theorem isQueryBounded_pvwSampleEncPairSampled (F : PrimeOrderGroupFamily)
    (desc : F.Desc) (κ : ℕ) (crs : CRSTriple) (pk : PVWRecvMsg) (msgs : OTMessages Bool) :
    (pvwSampleEncPairSampled F desc κ crs pk msgs).IsQueryBounded
      (4 * (κ + (encNat (F.order desc)).length)) := by
  have h1 := F.sampleNonzeroExp_isQueryBounded κ desc
  unfold pvwSampleEncPairSampled
  exact (h1.bind fun _ => h1.bind fun _ => h1.bind fun _ => h1.bind_pure).mono (by omega)

private theorem isQueryBounded_pvwStep (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (ocrs : Option CRSTriple)
    (q : (Fin 2 × OTInput Bool) ⊕ PVWNetQ) (stRaw : PVWState) :
    (pvwStep F desc κ C ocrs q stRaw).IsQueryBounded
      (4 * (κ + (encNat (F.order desc)).length)) := by
  have hnz := F.toPrimeOrderGroupFamily.sampleNonzeroExp_isQueryBounded κ desc
  have hpair := isQueryBounded_pvwSampleEncPairSampled F.toPrimeOrderGroupFamily desc κ
  rcases q with ⟨_, _ | _ | _⟩ | (_ | _ | _ | _ | _) <;>
    dsimp only [pvwStep] <;>
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_ <;>
    repeat' first
      | exact .pure _ _
      | split
      | exact hnz.bind_pure.mono (by omega)
      | exact (hpair _ _ _).bind_pure

private theorem isCostBounded_sampleOnly_pvwOTHybridAt (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × OTInput Bool) ⊕ PVWNetQ) (stRaw : PVWState) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
      (((pvwOTHybridAt F desc κ C).handle q).run stRaw)
      (4 * (κ + (encNat (F.order desc)).length)) := by
  have hstep' (ocrs) : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
      (ProbOracleComp.sample (spec := partySpec 2 Unit CRSTriple)
        (pvwStep F desc κ C ocrs q stRaw))
      (4 * (κ + (encNat (F.order desc)).length)) :=
    (Machine.isQueryBounded_sample (isQueryBounded_pvwStep F desc κ C ocrs q stRaw)).of_le
      fun x => by cases x <;> simp
  rcases q with ⟨_, _ | _ | _⟩ | (_ | _ | _ | _ | _) <;>
    dsimp only [pvwOTHybridAt, StateT.run] <;>
    try exact hstep' none
  all_goals
    split_ifs
    · exact hstep' none
    · exact (OracleComp.IsCostBounded.query
        (cost := Sum.elim (fun _ => 1) (fun _ => 0)) (Sum.inr _)).bind_zero_left hstep'

/-- Total per-activation sampling budget `4 * (κ + |encNat (F.order (d κ))|)` for
`pvwOTProtocol F d κ C` across every static corruption set `C`. -/
theorem isBounded_pvwOTProtocol (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (pvwOTProtocol F d κ C).IsBounded (4 * (κ + (encNat (F.order (d κ))).length)) := by
  let P := routeCorrupt C ((fcrs 2 (pvwCRS F.toPrimeOrderGroupFamily d)).toProtocol κ C)
  have hP0 : ∀ q s, OracleComp.IsQueryBounded ((P.handle q).run s) 0 := fun q s => by
    rcases q with ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩ | ⟨⟩ <;> simp only [P, routeCorrupt, routeNet, fcrs,
      IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure]
    · split_ifs <;> exact .pure _ _
    · split_ifs
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ _)
      · exact .pure _ _
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ _)
  refine ⟨?_, fun q ⟨sH, sC⟩ => ?_⟩
  · have hexp := F.toPrimeOrderGroupFamily.sampleExp_isQueryBounded κ (d κ)
    have hcrs : (pvwCRS F.toPrimeOrderGroupFamily d κ).IsQueryBounded
        (2 * (κ + (encNat (F.order (d κ))).length)) :=
      (hexp.bind fun _ => hexp.bind_pure).mono (by omega)
    change OracleComp.IsQueryBounded
      (P.init >>= fun s₂ => (pvwOTHybrid F d κ C).init >>= fun s₁ => pure (s₁, s₂))
      (4 * (κ + (encNat (F.order (d κ))).length))
    refine (hcrs.bind fun _ => (OracleComp.IsCostBounded.pure () 0).bind fun _ => .pure _ 0).mono ?_
    omega
  · have hW : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
        (((hybridWrap (NQ := RoutedNetQ 2 Unit Unit) (NR := RoutedNetR CRSTriple CRSTriple)
          (pvwOTHybrid F d κ C)).handle q).run sH)
        (4 * (κ + (encNat (F.order (d κ))).length)) := by
      rcases q with iq | nq | sq
      · exact (isCostBounded_sampleOnly_pvwOTHybridAt F (d κ) κ C (.inl iq) sH).interpret
          fun x => by cases x <;> exact OracleComp.IsCostBounded.query _
      · erw [hybridWrap_handle_inr_inl]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((isCostBounded_sampleOnly_pvwOTHybridAt F (d κ) κ C (.inr nq) sH).interpret
            fun x => by cases x <;> exact OracleComp.IsCostBounded.query _)
      · erw [hybridWrap_handle_inr_inr]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((OracleComp.IsCostBounded.query (Sum.inr _)).mono (Nat.zero_le _))
    have hrun := OracleComp.IsCostBounded.run_interpret
      (ι := ℕ ⊕ (Fin 2 × Unit ⊕ RoutedNetQ 2 Unit Unit))
      (handler := OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) P.handle)
      (cost := Sum.elim (fun _ => 1) (fun _ => 0))
      (cost' := fun (_ : ℕ ⊕ Empty) => 1)
      (fun
        | .inl k, s => by
          simp only [OracleComp.sumHandler, Sum.elim_inl, StateT.run_lift, bind_pure_comp]
          exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query k))
        | .inr j, s => by
          simp only [OracleComp.sumHandler, Sum.elim_inr]
          exact hP0 j s) hW sC
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr hrun

/-- Tight per-activation external-query budget `4` for the PVW08 OT simulator `pvwOTSim F d`. -/
theorem isExtQueryBounded_pvwOTSim (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (pvwOTSim F d κ C).IsExtQueryBounded 4 := fun q s => by
  rcases q with _ | (_ | _ | _ | _ | _) | ⟨_, ⟨⟩⟩ | ⟨⟩ <;>
    dsimp only [pvwOTSim, pvwOTSimAt, StateT.run] <;>
    repeat' first
      | exact .pure _ _
      | split
      | rw [pure_bind]
      | refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
      | refine ProbOracleComp.isCostBounded_query_bind fun _ => ?_

/-- Tight initialization and per-activation total-call budget
`6 * (κ + |encNat (F.order (d κ))|) + 1` for `pvwOTSim F d κ C` (using `F.order (d κ) ≥ 2`, so
`|encNat (F.order (d κ))| ≥ 2` and the corrupt-receiver `4 * L + 4` branch fits inside
`6 * L + 1`). -/
theorem isBounded_pvwOTSim (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (pvwOTSim F d κ C).IsBounded (6 * (κ + (encNat (F.order (d κ))).length) + 1) := by
  set L := κ + (encNat (F.order (d κ))).length
  have hexp : (F.toPrimeOrderGroupFamily.sampleExp κ (d κ)).IsQueryBounded L :=
    F.toPrimeOrderGroupFamily.sampleExp_isQueryBounded κ (d κ)
  have hpair (crs pk msgs) :
      (pvwSampleEncPairSampled F.toPrimeOrderGroupFamily (d κ) κ crs pk msgs).IsQueryBounded
        (4 * L) :=
    isQueryBounded_pvwSampleEncPairSampled F.toPrimeOrderGroupFamily (d κ) κ crs pk msgs
  have hL : 2 ≤ L := by
    have hord : F.order (d κ) < 2 ^ (encNat (F.order (d κ))).length := by
      simpa only [encNat_apply, ← Nat.size_eq_bits_len] using Nat.lt_size_self (F.order (d κ))
    by_contra hlt
    have hpow : 2 ^ (encNat (F.order (d κ))).length ≤ 2 ^ 1 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have htwo := (F.prime_order (d κ)).two_le
    omega
  refine ⟨?_, fun q s => ?_⟩
  · dsimp only [pvwOTSim, pvwOTSimAt]
    split_ifs
    · exact (hexp.bind fun _ => hexp.bind fun _ => hexp.bind_pure).mono (by omega)
    · exact (hexp.bind fun _ => hexp.bind_pure).mono (by omega)
  · have hq {q : RoutedNetQ 2 (OTInput Bool) OTBackdoor}
        {k : RoutedNetR (OTOutput Bool) OTBackdoorReply →
          ProbOracleComp (netSpec (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
            (RoutedNetR (OTOutput Bool) OTBackdoorReply))
            (RoutedNetR (OTOutput Bool) PVWFullNetR × PVWSimState)} {B : ℕ}
        (hk : ∀ r, OracleComp.IsQueryBounded (k r) (B - 1)) (hc : 1 ≤ B) :
        OracleComp.IsQueryBounded (queryNet q >>= k) B :=
      ((OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr q)).bind hk).mono (by omega)
    have hs {α : Type} {sp : ProbComp α}
        {k : α → ProbOracleComp (netSpec (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
            (RoutedNetR (OTOutput Bool) OTBackdoorReply))
            (RoutedNetR (OTOutput Bool) PVWFullNetR × PVWSimState)} {c B : ℕ}
        (hsp : sp.IsQueryBounded c)
        (hk : ∀ x, OracleComp.IsQueryBounded (k x) (B - c)) (hc : c ≤ B) :
        OracleComp.IsQueryBounded (ProbOracleComp.sample sp >>= k) B :=
      ((Machine.isQueryBounded_sample hsp).bind hk).mono (Nat.add_sub_cancel' hc).le
    rcases q with _ | (_ | _ | _ | _ | _) | ⟨_, ⟨⟩⟩ | ⟨⟩ <;>
      dsimp only [pvwOTSim, pvwOTSimAt, StateT.run] <;>
      repeat' first
        | with_reducible_and_instances exact .pure _ _
        | split
        | rw [pure_bind]
        | with_reducible_and_instances refine hq (fun _ => ?_) ?_
        | with_reducible_and_instances refine hs hexp (fun _ => ?_) ?_
        | with_reducible_and_instances refine hs (hpair _ _ _) (fun _ => ?_) ?_
    all_goals omega

private theorem isQueryBounded_pvwQueryBind
    (q : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
    {m : ℕ} {k : PVWExecSpec q → ProbOracleComp PVWExecSpec Bool}
    (hk : ∀ r, OracleComp.IsQueryBounded (k r) m) :
    OracleComp.IsQueryBounded (ProbOracleComp.query q >>= k) (m + 1) := by
  rw [Nat.add_comm]
  exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr q)).bind hk

/-- Exact `7`-call budget for the canonical honest OT environment `honestPVWOTEnv`. -/
theorem isQueryBounded_honestPVWOTEnv (msgs : OTMessages Bool) (b : Bool) (κ : ℕ)
    (z : List Bool) :
    OracleComp.IsQueryBounded (honestPVWOTEnv msgs b κ z) 7 := by
  refine isQueryBounded_pvwQueryBind (.inl (0, .send msgs)) fun _ =>
    isQueryBounded_pvwQueryBind (.inl (1, .choose b)) fun _ =>
    isQueryBounded_pvwQueryBind (.inr (.inr (.inl .readPK))) fun rpk => ?_
  rcases rpk with _ | (_ | _ | _) | _ <;> try exact .pure _ _
  rename_i pk
  rcases pk with _ | pk <;> try exact .pure _ _
  refine isQueryBounded_pvwQueryBind (.inr (.inr (.inl (.deliverPK pk)))) fun _ =>
    isQueryBounded_pvwQueryBind (.inr (.inr (.inl .readCT))) fun rct => ?_
  rcases rct with _ | (_ | ct | _) | _ <;> try exact .pure _ _
  rcases ct with _ | ct <;> try exact .pure _ _
  exact isQueryBounded_pvwQueryBind (.inr (.inr (.inl (.deliverCT ct)))) fun _ =>
    isQueryBounded_pvwQueryBind (.inl (1, .query)) fun _ => .pure _ _

/-- Exact `4`-call budget for the canonical abort OT environment `abortPVWOTEnv`. -/
theorem isQueryBounded_abortPVWOTEnv (msgs : OTMessages Bool) (b : Bool) (κ : ℕ)
    (z : List Bool) :
    OracleComp.IsQueryBounded (abortPVWOTEnv msgs b κ z) 4 :=
  isQueryBounded_pvwQueryBind (.inl (0, .send msgs)) fun _ =>
    isQueryBounded_pvwQueryBind (.inl (1, .choose b)) fun _ =>
    isQueryBounded_pvwQueryBind (.inr (.inr (.inl .abort))) fun _ =>
    isQueryBounded_pvwQueryBind (.inl (1, .query)) fun _ => .pure _ _

end Budgets

section ConcreteAndAsymptotic

/-- Reachable-run sampling budgets for PVW08 OT and `fot Bool` in `ucTypedPushSystem` across all
`fuel₁, fuel₂ : ℕ` (including partial fuel below `ucPullBridgeFuel`). -/
theorem isQueryBounded_run_ucTypedPushSystem_pvwOT (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {Q R : Type}
    (A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (OTInput Bool) (OTOutput Bool) Q R)
    {κ qA qZ : ℕ} {z : List Bool} (hA : (A κ C).IsBounded qA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) (fuel₁ fuel₂ : ℕ) :
    let qP := 4 * (κ + (encNat (F.order (d κ))).length)
    let qS := ucCompSimBound (6 * (κ + (encNat (F.order (d κ))).length) + 1) qA
    (TypedPush.run (ucTypedPushSystem (pvwOTProtocol F d) A C Z κ) z fuel₁).IsQueryBounded
        (qA + qP + fuel₁ * max qZ (max qA qP)) ∧
      (TypedPush.run (ucTypedPushSystem (fot Bool).toProtocol (compSim (pvwOTSim F d) A) C Z κ)
          z fuel₂).IsQueryBounded (qS + fuel₂ * max qZ qS) := by
  refine ⟨isQueryBounded_run_ucTypedPushSystem (isBounded_pvwOTProtocol F d κ C) hA hZ fuel₁, ?_⟩
  have hS : ((compSim (pvwOTSim F d) A) κ C).IsBounded
      (ucCompSimBound (6 * (κ + (encNat (F.order (d κ))).length) + 1) qA) :=
    hA.comp (isBounded_pvwOTSim F d κ C)
  simpa only [Nat.add_zero, Nat.max_zero] using
    isQueryBounded_run_ucTypedPushSystem (fot_isBounded Bool κ C) hS hZ fuel₂

private theorem isExtQueryBounded_compSim_pvwOTSim (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {Q R : Type}
    (A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R)
    (κ : ℕ) (C : Finset (Fin 2)) {tA : ℕ} (hA : (A κ C).IsExtQueryBounded tA) :
    ((compSim (pvwOTSim F d) A) κ C).IsExtQueryBounded (4 * tA) := by
  rw [Nat.mul_comm]
  exact hA.comp (isExtQueryBounded_pvwOTSim F d κ C)

/-- Concrete `UC.TypedPush` zero-timeout completion and unified four-corruption TV-distance / DDH
bound for PVW08 OT under `ucPullBridgeFuel` (`0` for `C = {0, 1}`, `(F.order (d κ))⁻¹ + 6 / 2 ^ κ`
for `C = {0}`, and `ddhAdv(pvwDDHDistinguisherSampled) + 6 * (F.order (d κ))⁻¹ + 25 / 2 ^ κ`
when `0 ∉ C`). -/
theorem ucTypedPush_pvwOT_concrete_bound (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {Q R : Type}
    (A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (OTInput Bool) (OTOutput Bool) Q R)
    (draw : Computational.Sampler) (κ : ℕ) {bZ : List Bool → ℕ} {tA : ℕ}
    {fuel₁ fuel₂ : List Bool → ℕ}
    (hA : (A κ C).IsExtQueryBounded tA)
    (hZ : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hfuel₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ z)
    (hfuel₂ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) (4 * tA) ≤ fuel₂ z) :
    (∀ z ∈ (draw κ).eval.support,
      (TypedPush.run (ucTypedPushSystem (pvwOTProtocol F d) A C Z κ) z (fuel₁ z)).eval none = 0 ∧
      (TypedPush.run (ucTypedPushSystem (fot Bool).toProtocol (compSim (pvwOTSim F d) A) C Z κ)
        z (fuel₂ z)).eval none = 0) ∧
    Game.advantage
      (Computational.sampled
        (fun κ' z => TypedPush.exec (ucTypedPushSystem (pvwOTProtocol F d) A C Z κ') z
          (fuel₁ z)) draw κ)
      (Computational.sampled
        (fun κ' z => TypedPush.exec
          (ucTypedPushSystem (fot Bool).toProtocol (compSim (pvwOTSim F d) A) C Z κ') z
          (fuel₂ z)) draw κ) ≤
      if (0 : Fin 2) ∈ C then
        if (1 : Fin 2) ∈ C then 0 else (F.order (d κ) : ℝ≥0)⁻¹ + (6 : ℝ≥0) / 2 ^ κ
      else
        Game.advantage
          (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
            (pvwDDHDistinguisherSampled F C (absorbAdversary C A Z) draw) κ)
          (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
            (pvwDDHDistinguisherSampled F C (absorbAdversary C A Z) draw) κ) +
        6 * (F.order (d κ) : ℝ≥0)⁻¹ +
        (25 : ℝ≥0) / 2 ^ κ := by
  have hS := isExtQueryBounded_compSim_pvwOTSim F d A κ C hA
  refine ⟨fun z hz => ⟨eval_run_ucTypedPushSystem_none_eq_zero _ A C Z κ z (hZ z hz) hA
      (hfuel₁ z hz), eval_run_ucTypedPushSystem_none_eq_zero _ (compSim (pvwOTSim F d) A) C Z κ z
      (hZ z hz) hS (hfuel₂ z hz)⟩, ?_⟩
  have hr : Computational.sampled
      (fun κ' z => TypedPush.exec (ucTypedPushSystem (pvwOTProtocol F d) A C Z κ') z
        (fuel₁ z)) draw κ =
      (draw κ).eval.bind fun z => (UC.exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C
        (absorbAdversary C A Z) κ z).eval :=
    Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun z hz => by
      rw [eval_exec_ucTypedPushSystem _ A C Z κ z (hZ z hz) hA (hfuel₁ z hz),
        exec_eq_exec_dummy _ A C Z κ z]
  have hi : Computational.sampled
      (fun κ' z => TypedPush.exec
        (ucTypedPushSystem (fot Bool).toProtocol (compSim (pvwOTSim F d) A) C Z κ') z
        (fuel₂ z)) draw κ =
      (draw κ).eval.bind fun z => (UC.exec (fot Bool).toProtocol (pvwOTSim F d) C
        (absorbAdversary C A Z) κ z).eval :=
    Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun z hz => by
      rw [eval_exec_ucTypedPushSystem _ (compSim (pvwOTSim F d) A) C Z κ z (hZ z hz) hS
          (hfuel₂ z hz), exec_compSim _ (pvwOTSim F d) A C Z κ z]
  rw [hr, hi]
  exact advantage_pvwOT_dummy_sampled_le F d C (absorbAdversary C A Z) draw κ

/-- **Unconditional corrupt-sender `UC.TypedPush` security:** whenever `Within` fixes a static
corruption set `C` containing sender `0` and supplies external-query bounds meeting
`ucPullBridgeFuel bZ tA ≤ fuel₁` and `ucPullBridgeFuel bZ (4 * tA) ≤ fuel₂`, `ucTypedPushGame`
realizes `fot Bool` unconditionally with error `0` (`1 ∈ C`) or `(F.order (d κ))⁻¹ + 6 / 2 ^ κ`
(`1 ∉ C`). -/
theorem ucTypedPush_pvwOT_corruptSender_indistinguishableWithin
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) {Q R : Type}
    (A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R)
    (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∈ C) {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 (OTInput Bool) (OTOutput Bool) Q R → Prop}
    (hC : ∀ κ r test, Within κ r test → test.corrupted = C)
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (4 * tA) ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (pvwOTProtocol F d) A fuel₁)
      (ucTypedPushGame (fot Bool).toProtocol (compSim (pvwOTSim F d) A) fuel₂)
      Within
      (fun κ _ => if (1 : Fin 2) ∈ C then 0 else (F.order (d κ) : ℝ≥0)⁻¹ + (6 : ℝ≥0) / 2 ^ κ) := by
  have hpull : Game.IndistinguishableWithin (ucGame (pvwOTProtocol F d) A)
      (ucGame (fot Bool).toProtocol (compSim (pvwOTSim F d) A)) Within
      (fun κ _ => if (1 : Fin 2) ∈ C then 0 else (F.order (d κ) : ℝ≥0)⁻¹ + (6 : ℝ≥0) / 2 ^ κ) := by
    intro κ r test hw
    have hbase := pvwOT_corruptSender_indistinguishableWithin F d h0 A
      (fun _ _ _ => True) κ () (test.env, fun _ => pure test.aux) trivial
    dsimp only [ucGame]
    rw [hC κ r test hw]
    simpa only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind] using hbase
  refine ucTypedPushGame_indistinguishableWithin hpull
    (fun κ r test hw =>
      let ⟨bZ, tA, hZ, hA, hf₁, _⟩ := hsuff κ r test hw
      ⟨bZ, tA, hZ, hA, hf₁⟩)
    fun κ r test hw => let ⟨bZ, tA, hZ, hA, _, hf₂⟩ := hsuff κ r test hw
      ⟨bZ, 4 * tA, hZ, isExtQueryBounded_compSim_pvwOTSim F d A κ test.corrupted hA, hf₂⟩

/-- Asymptotic `Computational.Close` in `UC.TypedPush` for PVW08 OT from
`PrimeOrderGroupFamily.DDH` across all four static corruption patterns under strict-PPT
adversaries (`A.IsPPT pvwOTRealNetPort control`) and `pvwOTSource` testers (strict-PPT `Z`
satisfying `Computational.AdversaryCap`). Does not assume `ComputableInPolyTime d encUnary
F.encDesc`; when that holds, `isPPT_compSim_pvwOTSim` separately certifies
`compSim (pvwOTSim F d) A` as strict PPT. -/
theorem ucTypedPush_pvwOT_close_of_ddh (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {Q R : Type} (control : WordPort Q R)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    {A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R}
    (hA : A.IsPPT pvwOTRealNetPort control)
    (C : Finset (Fin 2)) (Z : Environment 2 (OTInput Bool) (OTOutput Bool) Q R)
    (hZ : (pvwOTSource control).Tests fotBoolPartyPort control A C Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hbZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (htA : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (4 * tA κ) ≤ fuel κ z) :
    Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem (pvwOTProtocol F d) A C Z κ) z (fuel κ z))
      (fun κ z => TypedPush.exec
        (ucTypedPushSystem (fot Bool).toProtocol (compSim (pvwOTSim F d) A) C Z κ) z
        (fuel κ z)) := by
  intro draw hdraw
  rcases hZ with ⟨hZppt, -, hcap⟩
  have hinv := hddh.negligible_inv_order
  have hle (κ : ℕ) := (ucTypedPush_pvwOT_concrete_bound F d A C Z draw κ (htA κ)
    (fun z _ => hbZ κ z)
    (fun z _ => (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1).trans (hfuel κ z))
    (fun z _ => hfuel κ z)).2
  simp only [Computational.sampled] at hle ⊢
  by_cases h0 : (0 : Fin 2) ∈ C
  · by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h0, h1, ↓reduceIte] at hle
      negligible using hle
    · simp only [h0, h1, ↓reduceIte] at hle
      negligible using hle
  · have hD := hddh _ (isPPT_pvwDDHDistinguisherSampled F C
      (hZppt.absorbAdversary_of_reachable hA C hcap) hdraw)
    simp only [h0, ↓reduceIte] at hle
    negligible using hle

end ConcreteAndAsymptotic

section CompletenessAndSharpness

/-- Honest-run completeness in `UC.TypedPush`: at sufficient fuel `ucPullBridgeFuel 7 1 = 29`,
`ucTypedPushSystem (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅ (honestPVWOTEnv msgs b) κ`
decides `true` with probability `1` and zero timeout probability (`ucPullBridgeFuel 7 1 ≤ fuel`). -/
theorem eval_run_ucTypedPushSystem_pvwOT_honest_complete (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (msgs : OTMessages Bool) (b : Bool) (κ : ℕ) (z : List Bool) {fuel : ℕ}
    (hfuel : ucPullBridgeFuel 7 1 ≤ fuel) :
    (TypedPush.run (ucTypedPushSystem (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅
      (honestPVWOTEnv msgs b) κ) z fuel).eval = PMF.pure (some true) := by
  have hZ : ProbOracleComp.IsQueryBounded (honestPVWOTEnv msgs b κ z) 7 :=
    (isQueryBounded_honestPVWOTEnv msgs b κ z).of_le fun q => by cases q <;> simp
  have hA : (dummyAdversary 2 (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
      (RoutedNetR (OTOutput Bool) PVWFullNetR) κ ∅).IsExtQueryBounded 1 :=
    Machine.isExtQueryBounded_id _
  rw [eval_run_ucTypedPushSystem _ _ ∅ _ κ z hZ hA hfuel,
    eval_exec_pvwOT_honest_complete F d msgs b κ z, PMF.pure_map]

private theorem eval_exec_fot_pvwOTSim_abort (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (msgs : OTMessages Bool) (b : Bool) (κ : ℕ) (z : List Bool) :
    (UC.exec (fot Bool).toProtocol (pvwOTSim F d) ∅ (abortPVWOTEnv msgs b) κ z).eval =
      PMF.pure true := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [UC.eval_exec_eq_bind_closeProgram]
  have hrun (sA : PVWSimState) (hrec : sA.recDone = false) :
      (Prod.fst <$> Machine.closeProgram
        ((execMachine (fot Bool).toProtocol (pvwOTSim F d) κ ∅).runFrom
          (abortPVWOTEnv msgs b κ z) (sA, ({} : OTState Bool)))).eval = PMF.pure true := by
    rw [ProbComp.eval_map]
    change (Machine.closeEval _).map Prod.fst = PMF.pure true
    uc_norm [abortPVWOTEnv, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, routeNet, IdealFunctionality.toProtocol, fot, pvwOTSim, pvwOTSimAt,
      protocolSpec, execSpec, partySpec, Finset.notMem_empty, h10, hrec, ↓reduceIte, ite_true,
      ite_false, Option.isNone_none, Option.isSome_some, Bool.false_or, Bool.or_false,
      Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true, OTState.status,
      (by decide : decide False = false), OTState.receiverOutput, sanitizePVWSimState,
      Equiv.prodAssoc_apply]
    dsimp only [StateT.run, protocolSpec, execSpec, partySpec]
    iterate 3
      uc_norm [abortPVWOTEnv, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
        corruptRouter, routeNet, IdealFunctionality.toProtocol, fot, pvwOTSim, pvwOTSimAt,
        protocolSpec, execSpec, partySpec, StateT.run, Finset.notMem_empty, h10, hrec, ↓reduceIte,
        ite_true, ite_false, Option.isNone_none, Option.isSome_some, Bool.false_or, Bool.or_false,
        Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true, Equiv.prodAssoc_apply]
      erw [Equiv.prodAssoc_apply]
    erw [Equiv.prodAssoc_apply]
    simp only [ite_true, decide_true]
  simp only [pvwOTSim, pvwOTSimAt, IdealFunctionality.toProtocol, fot, Finset.notMem_empty,
    not_false_eq_true, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  drop_uniform with _α
  drop_uniform with _y
  exact hrun _ rfl

/-- **Sharp scheduler-fuel threshold and timeout separation on `abortPVWOTEnv` (`C = ∅`):**
`abortPVWOTEnv` (`bZ = 4`) has exact threshold `10 < 11 ≤ ucPullBridgeFuel 4 1 = 17` for
`pvwOTProtocol F d` with `dummyAdversary`: any `fuel ≤ 10` times out (`eval = PMF.pure none`,
`Game.advantage = 1` vs sufficiently fueled `fot Bool` + `pvwOTSim F d` directly), while any
`11 ≤ fuel` decides `true` (`eval = PMF.pure (some true)`, `Game.advantage = 0`). -/
theorem eval_run_ucTypedPushSystem_pvwOT_abort_threshold (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (msgs : OTMessages Bool) (b : Bool) (κ : ℕ) (z : List Bool) :
    (∀ fuel, fuel ≤ 10 →
      (TypedPush.run (ucTypedPushSystem (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅
        (abortPVWOTEnv msgs b) κ) z fuel).eval = PMF.pure none) ∧
    (∀ fuel, 11 ≤ fuel →
      (TypedPush.run (ucTypedPushSystem (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅
        (abortPVWOTEnv msgs b) κ) z fuel).eval = PMF.pure (some true)) ∧
    (∀ fuel fuel₂, fuel ≤ 10 → ucPullBridgeFuel 4 4 ≤ fuel₂ →
      Game.advantage
        (TypedPush.exec (ucTypedPushSystem (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅
          (abortPVWOTEnv msgs b) κ) z fuel).eval
        (TypedPush.exec (ucTypedPushSystem (fot Bool).toProtocol (pvwOTSim F d) ∅
          (abortPVWOTEnv msgs b) κ) z fuel₂).eval = 1) ∧
    (∀ fuel fuel₂, 11 ≤ fuel → ucPullBridgeFuel 4 4 ≤ fuel₂ →
      Game.advantage
        (TypedPush.exec (ucTypedPushSystem (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅
          (abortPVWOTEnv msgs b) κ) z fuel).eval
        (TypedPush.exec (ucTypedPushSystem (fot Bool).toProtocol (pvwOTSim F d) ∅
          (abortPVWOTEnv msgs b) κ) z fuel₂).eval = 0) := by
  have hle10 (fuel) (hf : fuel ≤ 10) := eval_run_ucTypedPushSystem_dummy_eq_none
    (pvwOTProtocol F d) ∅ (abortPVWOTEnv msgs b) κ z (k := 10) (fun _ _ _ _ => rfl) hf
  have hcost : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 2 * (1 + 1))))
      (abortPVWOTEnv msgs b κ z) 10 :=
    ProbOracleComp.isCostBounded_query_bind fun _ =>
      ProbOracleComp.isCostBounded_query_bind fun _ =>
        ProbOracleComp.isCostBounded_query_bind fun _ =>
          ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0
  have hge11 (fuel) (hf : 11 ≤ fuel) :
      (TypedPush.run (ucTypedPushSystem (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅
        (abortPVWOTEnv msgs b) κ) z fuel).eval = PMF.pure (some true) := by
    rw [eval_run_ucTypedPushSystem_of_cost _ (dummyAdversary 2 _ _) ∅ _ κ z hcost
        (Machine.isExtQueryBounded_id _) hf,
      eval_exec_pvwOT_abort_complete F d msgs b κ z, PMF.pure_map]
  have hideal (fuel₂) (hf₂ : ucPullBridgeFuel 4 4 ≤ fuel₂) :
      (TypedPush.exec (ucTypedPushSystem (fot Bool).toProtocol (pvwOTSim F d) ∅
        (abortPVWOTEnv msgs b) κ) z fuel₂).eval = PMF.pure true := by
    have hZ : ProbOracleComp.IsQueryBounded (abortPVWOTEnv msgs b κ z) 4 :=
      (isQueryBounded_abortPVWOTEnv msgs b κ z).of_le fun q => by cases q <;> simp
    rw [eval_exec_ucTypedPushSystem _ _ ∅ _ κ z hZ (isExtQueryBounded_pvwOTSim F d κ ∅) hf₂,
      eval_exec_fot_pvwOTSim_abort F d msgs b κ z]
  refine ⟨hle10, hge11, fun fuel fuel₂ hf hf₂ => ?_, fun fuel fuel₂ hf hf₂ => ?_⟩
  · rw [TypedPush.eval_exec, hle10 fuel hf, PMF.pure_map, Option.getD_none, hideal fuel₂ hf₂,
      Game.advantage_comm, Game.advantage_pure_false, Game.succProbability]
    simp
  · rw [TypedPush.eval_exec, hge11 fuel hf, PMF.pure_map, hideal fuel₂ hf₂]
    exact Game.advantage_self _

end CompletenessAndSharpness

section Examples

private noncomputable def d23 : schnorrDecodableGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private example :
    (∀ C : Finset (Fin 2),
      (pvwOTProtocol schnorrDecodableGroups (fun _ => d23) 1 C).IsBounded 20 ∧
      (pvwOTSim schnorrDecodableGroups (fun _ => d23) 1 C).IsExtQueryBounded 4 ∧
      (pvwOTSim schnorrDecodableGroups (fun _ => d23) 1 C).IsBounded 31) ∧
    (TypedPush.run (ucTypedPushSystem (pvwOTProtocol schnorrDecodableGroups (fun _ => d23))
      (dummyAdversary 2 _ _) ∅ (honestPVWOTEnv ⟨false, true⟩ true) 1) []
      (ucPullBridgeFuel 7 1)).eval = PMF.pure (some true) ∧
    Game.IndistinguishableWithin
      (ucTypedPushGame (pvwOTProtocol schnorrDecodableGroups (fun _ => d23))
        (dummyAdversary 2 _ _) (fun _ _ => ucPullBridgeFuel 4 1))
      (ucTypedPushGame (fot Bool).toProtocol
        (compSim (pvwOTSim schnorrDecodableGroups (fun _ => d23)) (dummyAdversary 2 _ _))
        (fun _ _ => ucPullBridgeFuel 4 4))
      (fun κ (_ : Unit) test => test.corrupted = {0} ∧
        ProbOracleComp.IsQueryBounded (test.env κ test.aux) 4)
      (fun κ _ => (11 : ℝ≥0)⁻¹ + (6 : ℝ≥0) / 2 ^ κ) := by
  have hL : (encNat (schnorrDecodableGroups.order d23)).length = 4 := by decide
  refine ⟨fun C => ?_, eval_run_ucTypedPushSystem_pvwOT_honest_complete _ _ ⟨false, true⟩ true 1 []
      le_rfl,
    ucTypedPush_pvwOT_corruptSender_indistinguishableWithin _ _ _ {0} (by decide)
      (fun _ _ _ h => h.1)
      fun _ _ _ h => ⟨4, 1, h.2, Machine.isExtQueryBounded_id _, le_rfl, le_rfl⟩⟩
  · have hp := isBounded_pvwOTProtocol schnorrDecodableGroups (fun _ => d23) 1 C
    have hs := isBounded_pvwOTSim schnorrDecodableGroups (fun _ => d23) 1 C
    rw [hL] at hp hs
    exact ⟨hp, isExtQueryBounded_pvwOTSim _ _ 1 C, hs⟩

private example :
    (TypedPush.run (ucTypedPushSystem (pvwOTProtocol schnorrDecodableGroups (fun _ => d23))
      (dummyAdversary 2 _ _) ∅ (abortPVWOTEnv ⟨false, true⟩ true) 1) [] 10).eval = PMF.pure none ∧
    Game.advantage
      (TypedPush.exec (ucTypedPushSystem (pvwOTProtocol schnorrDecodableGroups (fun _ => d23))
        (dummyAdversary 2 _ _) ∅ (abortPVWOTEnv ⟨false, true⟩ true) 1) [] 10).eval
      (TypedPush.exec (ucTypedPushSystem (fot Bool).toProtocol
        (pvwOTSim schnorrDecodableGroups (fun _ => d23)) ∅ (abortPVWOTEnv ⟨false, true⟩ true) 1)
        [] (ucPullBridgeFuel 4 4)).eval = 1 ∧
    Game.advantage
      (TypedPush.exec (ucTypedPushSystem (pvwOTProtocol schnorrDecodableGroups (fun _ => d23))
        (dummyAdversary 2 _ _) ∅ (abortPVWOTEnv ⟨false, true⟩ true) 1) []
        (ucPullBridgeFuel 4 1)).eval
      (TypedPush.exec (ucTypedPushSystem (fot Bool).toProtocol
        (pvwOTSim schnorrDecodableGroups (fun _ => d23)) ∅ (abortPVWOTEnv ⟨false, true⟩ true) 1)
        [] (ucPullBridgeFuel 4 4)).eval = 0 := by
  obtain ⟨hle10, _, hadv1, hadv0⟩ := eval_run_ucTypedPushSystem_pvwOT_abort_threshold
    schnorrDecodableGroups (fun _ => d23) ⟨false, true⟩ true 1 []
  exact ⟨hle10 10 le_rfl, hadv1 10 (ucPullBridgeFuel 4 4) le_rfl le_rfl,
    hadv0 (ucPullBridgeFuel 4 1) (ucPullBridgeFuel 4 4) (by simp [ucPullBridgeFuel]) le_rfl⟩

end Examples

end Cslib.Crypto.Protocols.UC
