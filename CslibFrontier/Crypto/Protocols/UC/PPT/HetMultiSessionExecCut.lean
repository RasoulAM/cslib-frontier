/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.MultiSessionConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetSingleSlot
public import CslibFrontier.Crypto.Protocols.UC.PPT.ReplyCaps
public import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.HetMultiSession.Execution
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSessionSim
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-capped (`Profile.execCut`) heterogeneous multi-session UC composition

Library infrastructure (no cited theorem) toward #6043 and #10521 (related scope: #5293, #5285,
#11047): lifts fixed-arity heterogeneous multi-session UC composition (`composeHetFamily`,
`hetMultiHybridSim`, and `singleSlotSim`) to `Computational.Profile.execCut` and
`ConcreteProfile.ofRuntime` for every `m : ℕ` (including `m = 0`), with `ProtocolCap`,
`AdversaryCap`, and `ExecCap` transfer, an untruncated closed `IsPPT encBool` output law, and sharp
echo-doubling separations.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hetOuterNetPort`, `Cslib.Crypto.Protocols.UC.hetComposeExecCutTarget`,
  `Cslib.Crypto.Protocols.UC.hetComposeExecCutSource`,
  `Cslib.Crypto.Protocols.UC.hetComposeExecCutRuntimeSource`: routed outer network port and matched
  `Profile.execCut` / `RuntimeBudget` profiles.
* `Cslib.Crypto.Protocols.UC.hetComposeReplyCap`: explicit reply-cap formula for
  `corruptRouter C (composeHetFamily ρ σ κ C)`.
* `Cslib.Crypto.Protocols.UC.hetEchoDoubleAdv`, `Cslib.Crypto.Protocols.UC.hetEchoFeedbackEnv`,
  `Cslib.Crypto.Protocols.UC.hetEchoDoubleProto`, `Cslib.Crypto.Protocols.UC.hetSlot0EchoEnv`:
  strict-PPT echo-doubling fixtures for control-port and slot-0 separations (#10521).

## Main results

* **Dummy admission:** `hetComposeExecCutSource_eligible_dummy`,
  `hetComposeExecCutRuntimeSource_adversary_dummy`.
* **Reply caps and execution-cap transfer:** `repliesWithin_composeHetFamily`,
  `repliesWithin_hetMultiHybridSim`, `Machine.IsReplyBounded.composeHetFamily`,
  `Machine.IsReplyBounded.hetMultiHybridSim`, `Machine.IsReplyBounded.singleSlotSim`,
  `execCap_composeHetFamily_compSim`.
* **Concrete, asymptotic, and closed execution:**
  `composeHetFamily_execCut_concreteWitness_runtime`, `composeHetFamily_execCut_dummyWitness`,
  `composeHetFamily_execCut_witness`, `composeHetFamily_execCut_emulatesOn`,
  `composeHetFamily_singleSlot_execCut_witness`, `isPPT_exec_composeHetFamily_of_replyBounded`.
* **Sharp #10521 separations:** `hetCompose_echoDoubling_separation`, `hetEchoDoubleProto_isPPT`,
  `hetSlot0EchoEnv_isPPT`, `hetSlot0Echo_repliesFitOn_iff`,
  `hetCompose_slot0_protocolCap_separation`.

## Model boundary

Pull-based, fixed-`n`-party, fixed-`Fin m`-session (depth-1, not dynamic spawning),
static-corruption, uniform strict-PPT word-port UC model. `Computational.Close` quantifies over
uniform strict-PPT auxiliary-input samplers (`IsPPTOn encUnary encBits`), not non-uniform advice;
no equivalence to Canetti's ITM UC theorem ([Canetti2020], Theorem 22, Section 6.3) is claimed.
`hetComposeExecCutSource` retains `AdversaryRequestCostBounded` (#5293) and the composition
theorems assume global `Machine.IsReplyBounded` on components (two-slot `slot1Sim` and
non-reply-bounded steady composition are left outside this module).
`hetComposeExecCutRuntimeSource` fixes explicit adversary call and reply-cap schedules (#5285).

## References

* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018], ASIACRYPT 2018, pp. 222–249.
* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), pp. 28:1–28:94,
  2020, Sections 6.1–6.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability _root_.Turing _root_.Turing.MultiTapeTM Computational
open scoped NNReal

/-! ### 1. Matched `Profile.execCut` and `RuntimeBudget` profiles -/

section Profiles
variable {m n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
  {SubIn SubOut NQ NR NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
  (subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
  (nq₁ : (j : Fin m) → WordPort (NQ₁ j) (NR₁ j)) (nq₂ : (j : Fin m) → WordPort (NQ₂ j) (NR₂ j))
  (control : WordPort AdvQ AdvR)
  (X : Protocol n In Out (HetMultiNetQ m NetQ fun j => RoutedNetQ n (SubIn j) (NQ₁ j))
    (NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR₁ j))))
  (F : Protocol n In Out (HetMultiNetQ m NetQ fun j => RoutedNetQ n (SubIn j) (NQ₂ j))
    (NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR₂ j))))

/-- Full routed outer network port for a heterogeneous `Fin m` composition. -/
noncomputable abbrev hetOuterNetPort (nq : (j : Fin m) → WordPort (NQ j) (NR j)) :
    WordPort (RoutedNetQ n In (HetMultiNetQ m NetQ fun j => RoutedNetQ n (SubIn j) (NQ j)))
      (RoutedNetR Out (NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR j)))) :=
  WordPort.sum party (WordPort.hetMultiNet net fun j => WordPort.sum (subParty j) (nq j))

/-- Execution-capped target profile (`Profile.execCut`) for a composed endpoint `F`. -/
@[expose] noncomputable def hetComposeExecCutTarget :
    Profile n In Out (HetMultiNetQ m NetQ fun j => RoutedNetQ n (SubIn j) (NQ₂ j))
      (NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR₂ j))) AdvQ AdvR :=
  Profile.execCut party (net.hetMultiNet fun j => (subParty j).sum (nq₂ j)) control F

/-- Execution-capped source profile: `Profile.execCut` plus `AdversaryRequestCostBounded`. -/
@[expose] noncomputable def hetComposeExecCutSource :
    Profile n In Out (HetMultiNetQ m NetQ fun j => RoutedNetQ n (SubIn j) (NQ₁ j))
      (NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR₁ j))) AdvQ AdvR :=
  { Profile.execCut party (net.hetMultiNet fun j => (subParty j).sum (nq₁ j)) control X with
    adversary := AdversaryRequestCostBounded (hetOuterNetPort party net subParty nq₁) control }

/-- `RuntimeBudget` source profile with explicit adversary call and reply-cap schedules. -/
@[expose] noncomputable def hetComposeExecCutRuntimeSource (qA netCap minCap : ℕ → ℕ) :
    ConcreteProfile n In Out (HetMultiNetQ m NetQ fun j => RoutedNetQ n (SubIn j) (NQ₁ j))
      (NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR₁ j))) AdvQ AdvR RuntimeBudget :=
  ConcreteProfile.ofRuntime party control
    { hetComposeExecCutSource party net subParty nq₁ control X with
      adversary := fun A =>
        AdversaryRequestCostBounded (hetOuterNetPort party net subParty nq₁) control A ∧
          (∀ κ C, (A κ C).IsBounded (qA κ)) ∧
          Machine.RepliesWithin A (WordInterface.net (hetOuterNetPort party net subParty nq₁))
            (WordInterface.net control) netCap minCap } minCap

/-- `dummyAdversary` is unconditionally eligible in `hetComposeExecCutSource`. -/
theorem hetComposeExecCutSource_eligible_dummy :
    let o := hetOuterNetPort party net subParty nq₁
    (hetComposeExecCutSource party net subParty nq₁ o X).Eligible o (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, adversaryRequestCostBounded_dummyAdversary n _⟩

/-- `dummyAdversary` enters `hetComposeExecCutRuntimeSource` when `1 ≤ qA`, `netCap ≤ minCap`. -/
theorem hetComposeExecCutRuntimeSource_adversary_dummy {qA netCap minCap : ℕ → ℕ}
    (hqA : ∀ κ, 1 ≤ qA κ) (hcap : ∀ κ, netCap κ ≤ minCap κ) :
    let outer := hetOuterNetPort party net subParty nq₁
    (hetComposeExecCutRuntimeSource party net subParty nq₁ outer X qA netCap minCap).adversary
      (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, adversaryRequestCostBounded_dummyAdversary n _,
    fun κ C => (dummyAdversary_polyBounded n _ _ κ C).mono (by simpa using hqA κ),
    (Machine.repliesWithin_id _ netCap).mono hcap⟩
end Profiles

/-! ### 2. Reply-cap, strict-PPT, and `ExecCap` transfer -/

private theorem length_hetTag_le {m : ℕ} (j : Fin m) (u : List Bool) :
    (true :: encProd (encFinite (Fin m)) encBits (j, u)).length ≤ u.length + 2 * m := by
  have hj : (encFinite (Fin m) j).length < m := (length_encFinite_lt j).trans_eq (Nat.card_fin m)
  enc_len

private theorem length_subNone_le {m n : ℕ} {SubIn SubOut : Fin m → Type}
    (subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j))) (j : Fin m) :
    ((subParty j).reply none).length ≤ ∑ i : Fin m, ((subParty i).reply none).length :=
  Finset.single_le_sum (f := fun i => ((subParty i).reply none).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

private theorem mem_supportWith_of_lowerWith {ιI α : Type} {I : ιI → Type}
    {iI : WordInterface I} {b c : ℕ}
    (hle : ∀ q (w : List Bool), (iI.reply q (iI.decodeReply q (w.take b))).length ≤ c)
    {p : ProbOracleComp I α} {x : α}
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b p)) :
    x ∈ OracleComp.supportWith (iI.fittingReplies c) p := by
  rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate, OracleComp.support,
    OracleComp.supportWith_substitute] at hx
  refine OracleComp.supportWith_mono (fun | .inl _ => Set.subset_univ _ | .inr q => fun r hr => ?_)
    _ hx
  have hr' : r ∈ OracleComp.support (ProbOracleComp.lowerWith iI b (ProbOracleComp.query q)) := by
    rwa [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query]
  obtain ⟨w, hw, rfl⟩ := iI.exists_word_of_mem_support_lowerWith_query b q hr'
  have h := hle q w
  rwa [List.take_of_length_le hw] at h

private theorem mem_support_lowerWith_of_fittingReplies {ιI α : Type} {I : ιI → Type}
    {iI : WordInterface I} {b : ℕ} {p : ProbOracleComp I α} {x : α}
    (hx : x ∈ OracleComp.supportWith (iI.fittingReplies b) p) :
    x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b p) := by
  rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate, OracleComp.support,
    OracleComp.supportWith_substitute]
  refine OracleComp.supportWith_mono (fun
    | .inl k => fun r _ => by
      change r ∈ OracleComp.support (ProbOracleComp.sample (ProbComp.unifFin k))
      simp [PMF.uniformOfFintype_apply]
    | .inr q => fun r hr => by
      have h := iI.mem_support_lowerWith_query q r b hr
      rwa [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query] at h) _ hx

private theorem exists_poly_reply_shift {n : ℕ} {ιI : Type} {I : ιI → Type}
    (iI : WordInterface I) (K : ℕ) :
    ∃ c : PPTParam n → ℕ, PolyBounded (fun p => (encPPTParam n p).length) c ∧
      PolyBounded (fun p => (encPPTParam n p).length)
        (fun p => (encPPTParam n ⟨p.secParam, c p, p.corrupted⟩).length) ∧ (∀ p, K ≤ c p) ∧
      (∀ p q (w : List Bool),
        (iI.reply q (iI.decodeReply q (w.take p.replyBound))).length ≤ c p) := by
  obtain ⟨bIn, hbIn, hleIn⟩ := iI.exists_polyBounded_reply_take (n := n)
  obtain ⟨cI, dI, hcdI⟩ := hbIn.exists_le
  let c (p : PPTParam n) := cI * ((encPPTParam n p).length + 1) ^ dI + K
  have hc : ComputableInPolyTime c (encPPTParam n) encUnary := by polytime
  have hsh : ComputableInPolyTime (fun p : PPTParam n =>
      (⟨p.secParam, c p, p.corrupted⟩ : PPTParam n)) (encPPTParam n) (encPPTParam n) := by fun_prop
  exact ⟨c, hc.polyBounded, hsh.polyBounded_length, fun _ => Nat.le_add_left K _,
    fun p q w => ((hleIn p q w).trans (hcdI p)).trans (Nat.le_add_right _ K)⟩

private theorem isReplyBounded_parFinDep {m n : ℕ} {ι : Fin m → Type} {E : (j : Fin m) → ι j → Type}
    {M : (j : Fin m) → ℕ → Finset (Fin n) → Machine OracleSpec.empty (E j)}
    {iE : (j : Fin m) → WordInterface (E j)}
    (hM : ∀ j, Machine.IsReplyBounded (M j) WordInterface.empty (iE j)) :
    Machine.IsReplyBounded (fun κ C => SSP.parFinDep fun j => M j κ C)
      WordInterface.empty (SSP.depSessionInterface iE) := by
  choose b hb hle using hM
  refine ⟨fun p => ∑ j : Fin m, b j p, PolyBounded.sum Finset.univ fun j _ => hb j,
    fun p ⟨j, e⟩ s x hx => ?_⟩
  change x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
    ((fun y => (y.1, Function.update s j y.2)) <$>
      ((M j p.secParam p.corrupted).handle e).run (s j))) at hx
  rw [ProbOracleComp.lowerWith_map] at hx
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
  exact (hle j p e (s j) y hy).trans
    (Finset.single_le_sum (f := fun i => b i p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

private theorem execMachine_isPPT_of_replyBounded_cost {n : ℕ} {I O NQ NR Q R : Type}
    {subP : WordPort (Fin n × I) (Option O)} {nqP : WordPort NQ NR} {ctrl : WordPort Q R}
    {P : Protocol n I O NQ NR} {T : ExecAdversary n I O NQ NR Q R}
    (hidx : ComputableInPolyTime (fun w => (subP.queryDecoder.decode w).1)
      encBits (encFinite (Fin n))) (hP : P.IsPPT subP nqP)
    (hPR : Machine.IsReplyBounded P WordInterface.empty (WordInterface.protocol subP nqP))
    (hT : T.IsPPT (subP.sum nqP) ctrl)
    (hTcost : AdversaryRequestCostBounded (subP.sum nqP) ctrl T) :
    Machine.IsPPTFamily (fun κ C => execMachine P T κ C) WordInterface.empty
      (WordInterface.exec subP ctrl) := by
  obtain ⟨b, hb, hsends⟩ := hTcost
  have hp : ComputableInPolyTime (fun x : PPTParam n × List Bool =>
      (subP.query (subP.queryDecoder.decode x.2)).length + 1)
      (encProd (encPPTParam n) encBits) encUnary := by
    have := subP.queryDecoder.computableInPolyTime.encoding_comp
    realize_ppt
  refine (hT.liftAdversary (party := subP)).comp_of_replyBounded_cost (hP.routeCorrupt hidx)
    hPR.routeCorrupt (fun p w => b p w + ((subP.query (subP.queryDecoder.decode w)).length + 1))
    (hb.add hp.polyBounded) fun p req s => ?_
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · exact ((OracleComp.IsCostBounded.query
      (cost := (WordInterface.protocol subP (subP.sum nqP)).requestCost)
      (Sum.inr (.inl (subP.queryDecoder.decode w)))).bind fun _ => .pure _ 0).mono
        (Nat.le_add_left _ _)
  · exact (isCostBounded_liftRightProgram (WordInterface.net subP)
      (WordInterface.net (subP.sum nqP)) (hsends p w s)).mono (Nat.le_add_right _ _)

section FinM
variable {m n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
  {SubIn SubOut NQ NR NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
  {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j))}
  {nq : (j : Fin m) → WordPort (NQ j) (NR j)}
  {nq₁ : (j : Fin m) → WordPort (NQ₁ j) (NR₁ j)} {nq₂ : (j : Fin m) → WordPort (NQ₂ j) (NR₂ j)}
  {control : WordPort AdvQ AdvR} {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
  {σ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j)}
  {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
  {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
  {S : (j : Fin m) → Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j))
    (RoutedNetR (SubOut j) (NR₁ j)) (RoutedNetQ n (SubIn j) (NQ₂ j))
    (RoutedNetR (SubOut j) (NR₂ j))}
  {A : ExecAdversary n In Out (HetMultiNetQ m NetQ fun j => RoutedNetQ n (SubIn j) (NQ₁ j))
    (NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR₁ j))) AdvQ AdvR}
  {Aσ : ExecAdversary n In Out (HetMultiNetQ m NetQ fun j => RoutedNetQ n (SubIn j) (NQ j))
    (NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR j))) AdvQ AdvR}
  {C : Finset (Fin n)} {Z : Environment n In Out AdvQ AdvR}
  {Z₁ : Environment n In Out
    (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
    (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₁ i))))}
  (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
    encBits (encFinite (Fin n)))
  (hsubParty : ∀ j, ComputableInPolyTime (fun w => ((subParty j).queryDecoder.decode w).1)
    encBits (encFinite (Fin n))) (hρ : ρ.IsPPT party net subParty)
  (hρR : Machine.IsReplyBounded ρ (hetMultiPartyInterface subParty)
    (WordInterface.protocol party net)) (hσ : ∀ j, (σ j).IsPPT (subParty j) (nq j))
  (hσR : ∀ j, Machine.IsReplyBounded (σ j) WordInterface.empty
    (WordInterface.protocol (subParty j) (nq j)))
  (hπR : ∀ j, Machine.IsReplyBounded (π j) WordInterface.empty
    (WordInterface.protocol (subParty j) (nq₁ j)))
  (hφR : ∀ j, Machine.IsReplyBounded (φ j) WordInterface.empty
    (WordInterface.protocol (subParty j) (nq₂ j)))
  (hS : ∀ j, (S j).IsPPT ((subParty j).sum (nq₂ j)) ((subParty j).sum (nq₁ j)))
  (hSR : ∀ j, Machine.IsReplyBounded (S j) (WordInterface.net ((subParty j).sum (nq₂ j)))
    (WordInterface.net ((subParty j).sum (nq₁ j))))

/-- Explicit reply cap for `corruptRouter C (composeHetFamily ρ σ κ C)` (every `m : ℕ`). -/
@[expose] def hetComposeReplyCap (party : WordPort (Fin n × In) (Option Out))
    (subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (ρCap subCap : ℕ → ℕ) (κ : ℕ) : ℕ :=
  ρCap κ + subCap κ + (∑ j : Fin m, ((subParty j).reply none).length) +
    (party.reply none).length + 2 * m + 3

private theorem repliesWithin_hetWrap (subNet : (j : Fin m) → WordPort (NQ j) (NR j))
    {inCap ρCap : ℕ → ℕ} (hρW : Machine.RepliesWithin ρ (hetMultiPartyInterface subParty)
      (WordInterface.protocol party net) inCap ρCap) : Machine.RepliesWithin
      (fun κ C => pkgMultiHybridWrap (fun j r => (⟨j, r⟩ : (i : Fin m) × NR i)) (ρ κ C))
      (SSP.depSessionInterface fun j => WordInterface.exec (subParty j) (subNet j))
      (WordInterface.protocol party (net.hetMultiNet subNet)) inCap
      (fun κ => ρCap κ + inCap κ + 2 * m + 1) := by
  let sess := SSP.depSessionInterface fun j => WordInterface.exec (subParty j) (subNet j)
  have hlift {α : Type} (prog : ProbOracleComp (hetMultiPartySpec m n SubIn SubOut) α) (b : ℕ)
      {x : α} (hx : x ∈ OracleComp.supportWith (sess.fittingReplies b) (liftHetMultiParty prog)) :
      x ∈ OracleComp.supportWith ((hetMultiPartyInterface subParty).fittingReplies b) prog :=
    mem_supportWith_fittingReplies_of_interpret (fun c r hr =>
      (Set.ext_iff.mp (ProbOracleComp.supportWith_query (sess.fittingReplies b)
        ⟨c.session, Sum.inl (c.party, c.input)⟩) r).mp hr) hx
  intro κ C q s x hx
  dsimp only
  rcases q with qp | (oq | ⟨j, sq⟩)
  · exact (hρW κ C (.inl qp) s x (hlift _ _ hx)).trans (by omega)
  · have hx' := hlift ((Sum.inl <$> (ρ κ C).handle (.inr oq)).run s) (inCap κ) hx
    have hm := StateT.run_map (m := ProbOracleComp (hetMultiPartySpec m n SubIn SubOut))
      (Sum.inl (β := (i : Fin m) × NR i)) ((ρ κ C).handle (.inr oq)) s
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp (hm ▸ hx')
    exact (Nat.succ_le_succ (hρW κ C (.inr oq) s y hy)).trans (by omega)
  · dsimp only [pkgMultiHybridWrap, StateT.lift, StateT.run] at hx
    supp_cases hx [ProbOracleComp.supportWith_query] with ⟨_, ⟨r', hr', rfl⟩, rfl⟩
    have htag := length_hetTag_le j ((subNet j).reply r')
    have hr'' : ((subNet j).reply r').length ≤ inCap κ := hr'
    change (true :: encProd (encFinite (Fin m)) encBits (j, (subNet j).reply r')).length ≤ _
    omega

include hρR in
private theorem isReplyBounded_hetWrap (subNet : (j : Fin m) → WordPort (NQ j) (NR j)) :
    Machine.IsReplyBounded
      (fun κ C => pkgMultiHybridWrap (fun j r => (⟨j, r⟩ : (i : Fin m) × NR i)) (ρ κ C))
      (SSP.depSessionInterface fun j => WordInterface.exec (subParty j) (subNet j))
      (WordInterface.protocol party (net.hetMultiNet subNet)) := by
  let iIn := SSP.depSessionInterface fun j => WordInterface.exec (subParty j) (subNet j)
  obtain ⟨c, hc, hsh, _, hle⟩ := exists_poly_reply_shift (n := n) iIn 0
  obtain ⟨bρ, hbρ, hleρ⟩ := hρR
  have hbc := hbρ.comp hsh
  exact ⟨fun p => bρ ⟨p.secParam, c p, p.corrupted⟩ + c p + 2 * m + 1,
    by growth_poly [hbc, hc], fun p q s x hx =>
      repliesWithin_hetWrap subNet (ρ := fun _ _ => ρ p.secParam p.corrupted)
        (inCap := fun _ => c p) (ρCap := fun _ => bρ ⟨p.secParam, c p, p.corrupted⟩)
        (fun _ _ q' s' y hy => hleρ ⟨p.secParam, c p, p.corrupted⟩ q' s' y
          (mem_support_lowerWith_of_fittingReplies hy))
        p.secParam p.corrupted q s x (mem_supportWith_of_lowerWith (hle p) hx)⟩

/-- Numeric reply cap for `composeHetFamily ρ σ` from caps on `ρ` and each session `σ j`. -/
theorem repliesWithin_composeHetFamily {ρCap subCap : ℕ → ℕ}
    (hρW : Machine.RepliesWithin ρ (hetMultiPartyInterface subParty)
      (WordInterface.protocol party net)
      (fun κ => subCap κ + (∑ j : Fin m, ((subParty j).reply none).length) + 1) ρCap)
    (hσW : ∀ j, Machine.RepliesWithin (σ j) WordInterface.empty
      (WordInterface.protocol (subParty j) (nq j)) (fun _ => 0) subCap) :
    Machine.RepliesWithin (composeHetFamily ρ σ) WordInterface.empty
      (WordInterface.protocol party (net.hetMultiNet fun j => (subParty j).sum (nq j)))
      (fun _ => 0) (fun κ => ρCap κ + subCap κ +
        (∑ j : Fin m, ((subParty j).reply none).length) + 2 * m + 2) := by
  let subNet := fun j => (subParty j).sum (nq j)
  have hsess : Machine.RepliesWithin (fun κ C => hetSessionRouter C fun j => σ j κ C)
      WordInterface.empty (SSP.depSessionInterface fun j => WordInterface.exec (subParty j)
        (subNet j)) (fun _ => 0)
      (fun κ => subCap κ + (∑ j : Fin m, ((subParty j).reply none).length) + 1) := by
    intro κ C ⟨j, e⟩ s x hx
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp (by exact hx)
    have hnone := length_subNone_le subParty j
    refine ((hσW j).routeCorrupt κ C e (s j) y hy).trans ?_
    dsimp only
    omega
  exact ((repliesWithin_hetWrap subNet hρW).comp hsess).mono fun _ => by omega

/-- Numeric reply cap for `hetMultiHybridSim S` (`2 * m + 1` framing bits over `simCap`). -/
theorem repliesWithin_hetMultiHybridSim {inCap simCap : ℕ → ℕ}
    (hSW : ∀ j, Machine.RepliesWithin (S j) (WordInterface.net ((subParty j).sum (nq₂ j)))
      (WordInterface.net ((subParty j).sum (nq₁ j))) inCap simCap)
    (hin : ∀ κ, (party.reply none).length +
      (∑ j : Fin m, ((subParty j).reply none).length) + 1 ≤ inCap κ) : Machine.RepliesWithin
      (hetMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
      (WordInterface.net (hetOuterNetPort party net subParty nq₂))
      (WordInterface.net (hetOuterNetPort party net subParty nq₁))
      inCap (fun κ => max (inCap κ) (simCap κ + 2 * m + 1)) := by
  rw [hetMultiHybridSim_eq_pkg]
  intro κ C q s x hx
  have hpass {q'} (hy : x ∈ OracleComp.supportWith
      ((WordInterface.net (hetOuterNetPort party net subParty nq₂)).fittingReplies (inCap κ))
      (outerReply <$> ProbOracleComp.query (spec := PkgNetSpec n In Out NetQ NetR SubIn NQ₂
        ((i : Fin m) × RoutedNetR (SubOut i) (NR₂ i))) q' >>= fun r => pure (r, s))) :
      ((hetOuterNetPort party net subParty nq₁).reply x.1).length ≤ inCap κ := by
    supp_cases hy [ProbOracleComp.supportWith_query] with ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    match r with
    | .inl _ | .inr (.inl _) => exact hr
    | .inr (.inr _) =>
      exact (Nat.add_le_add_right (Nat.le_add_right _ _) 1).trans (hin κ)
  match q with
  | .inl _ | .inr (.outer _) => exact (hpass hx).trans (le_max_left _ _)
  | .inr (.sub j sq) =>
    have hnone : (false :: (subParty j).reply none).length ≤ inCap κ :=
      (Nat.add_le_add_right ((length_subNone_le subParty j).trans (Nat.le_add_left _ _)) 1).trans
        (hin κ)
    have hy := mem_supportWith_fittingReplies_of_interpret
      (iI := WordInterface.net ((subParty j).sum (nq₂ j))) (b := inCap κ) (fun _ r hr => by
        obtain ⟨r', hr', rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
        rw [ProbOracleComp.supportWith_query] at hr'
        match r' with
        | .inl _ | .inr (.inl _) => exact hnone
        | .inr (.inr ⟨i, ri⟩) =>
          dsimp only [pkgSubReply, hetReplyPkg]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceDIte]
            refine le_trans ?_ hr'
            change (((subParty i).sum (nq₂ i)).reply ri).length ≤
              (true :: true :: encProd (encFinite (Fin m)) encBits
                (i, ((subParty i).sum (nq₂ i)).reply ri)).length
            enc_len
          · simp only [hij, ↓reduceDIte]
            exact hnone) hx
    obtain ⟨y, hy', rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    have htag := length_hetTag_le j (((subParty j).sum (nq₁ j)).reply y.1)
    have hsy : (((subParty j).sum (nq₁ j)).reply y.1).length ≤ simCap κ := hSW j κ C sq (s j) y hy'
    refine le_trans ?_ (le_max_right _ _)
    change (true :: true :: encProd (encFinite (Fin m)) encBits
      (j, ((subParty j).sum (nq₁ j)).reply y.1)).length ≤ _
    simp only [List.length_cons] at htag ⊢
    omega

/-- `composeHetFamily` preserves `Machine.IsReplyBounded` for every fixed arity `m : ℕ`. -/
theorem Machine.IsReplyBounded.composeHetFamily
    (hρR : Machine.IsReplyBounded ρ (hetMultiPartyInterface subParty)
      (WordInterface.protocol party net))
    (hσR : ∀ j, Machine.IsReplyBounded (σ j) WordInterface.empty
      (WordInterface.protocol (subParty j) (nq j))) :
    Machine.IsReplyBounded (UC.composeHetFamily ρ σ) WordInterface.empty
      (WordInterface.protocol party (net.hetMultiNet fun j => (subParty j).sum (nq j))) :=
  (isReplyBounded_hetWrap hρR fun j => (subParty j).sum (nq j)).comp
    (isReplyBounded_parFinDep fun j => (hσR j).routeCorrupt)

/-- `hetMultiHybridSim` preserves `Machine.IsReplyBounded` for every fixed arity `m : ℕ`. -/
theorem Machine.IsReplyBounded.hetMultiHybridSim
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (hSR : ∀ j, Machine.IsReplyBounded (S j) (WordInterface.net ((subParty j).sum (nq₂ j)))
      (WordInterface.net ((subParty j).sum (nq₁ j)))) : Machine.IsReplyBounded
      (UC.hetMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
      (WordInterface.net (hetOuterNetPort party net subParty nq₂))
      (WordInterface.net (hetOuterNetPort party net subParty nq₁)) := by
  let K := (party.reply none).length + (∑ j : Fin m, ((subParty j).reply none).length) + 1
  obtain ⟨c, hc, hsh, hK, hle⟩ := exists_poly_reply_shift (n := n)
    (WordInterface.net (hetOuterNetPort party net subParty nq₂)) K
  choose bS hbS hleS using hSR
  let sh (p : PPTParam n) : PPTParam n := ⟨p.secParam, c p, p.corrupted⟩
  have hsum := PolyBounded.sum Finset.univ fun j _ => (hbS j).comp hsh
  refine ⟨fun p => c p + (∑ j : Fin m, bS j (sh p)) + 2 * m + 1,
    by growth_poly [hc, hsum], fun p q s x hx => ?_⟩
  have hsim := repliesWithin_hetMultiHybridSim (party := party) (net := net)
    (S := fun j _ _ => S j p.secParam p.corrupted) (inCap := fun _ => c p)
    (simCap := fun _ => ∑ j : Fin m, bS j (sh p)) (fun j _ _ q' s' y hy => (hleS j (sh p) q' s' y
      (mem_support_lowerWith_of_fittingReplies hy)).trans
      (Finset.single_le_sum (f := fun i => bS i (sh p)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j))) (fun _ => hK p) p.secParam p.corrupted q
  have heq : UC.hetMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (fun j _ _ => S j p.secParam p.corrupted) p.secParam p.corrupted =
      UC.hetMultiHybridSim S p.secParam p.corrupted := by
    rw [hetMultiHybridSim_eq_pkg, hetMultiHybridSim_eq_pkg]
    rfl
  rw [heq] at hsim
  dsimp only
  exact (hsim s x (mem_supportWith_of_lowerWith (hle p) hx)).trans (max_le (by omega) (by omega))

include hρR hφR hSR in
/-- Transfers `AdversaryCap` on `A` to ideal `ExecCap` for `compSim (hetMultiHybridSim S) A`. -/
theorem execCap_composeHetFamily_compSim
    (hcapA : AdversaryCap party (hetOuterNetPort party net subParty nq₁) control A C Z) :
    ExecCap party (net.hetMultiNet fun j => (subParty j).sum (nq₂ j)) control
      (composeHetFamily ρ φ) (compSim (hetMultiHybridSim S) A) C Z :=
  ⟨adversaryCap_compSim (Machine.IsReplyBounded.hetMultiHybridSim party net hSR) hcapA,
    ReplyCap.of_global _ C (hρR.composeHetFamily hφR).routeCorrupt⟩

/-! ### 3. Concrete `RuntimeBudget` composition into `Profile.execCut` -/

section ConcreteRuntime
variable {qρ qπ qφ qD qA ρCap subCap simCap netCap minCap₁ minCap₂ : ℕ → ℕ}
  {ε : Fin m → ℕ → ℕ → ℝ≥0}
  (hρ_q : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) (hπ_q : ∀ j κ C, (π j κ C).IsBounded (qπ κ))
  (hφ_q : ∀ j κ C, (φ j κ C).IsBounded (qφ κ)) (hS_q : ∀ j κ C, (S j κ C).IsBounded (qD κ))
  (hρW : Machine.RepliesWithin ρ (hetMultiPartyInterface subParty)
    (WordInterface.protocol party net)
    (fun κ => subCap κ + (∑ j : Fin m, ((subParty j).reply none).length) + 1) ρCap)
  (hπW : ∀ j, Machine.RepliesWithin (π j) WordInterface.empty
    (WordInterface.protocol (subParty j) (nq₁ j)) (fun _ => 0) subCap)
  (hφW : ∀ j, Machine.RepliesWithin (φ j) WordInterface.empty
    (WordInterface.protocol (subParty j) (nq₂ j)) (fun _ => 0) subCap)
  (hSW : ∀ j, Machine.RepliesWithin (S j) (WordInterface.net ((subParty j).sum (nq₂ j)))
    (WordInterface.net ((subParty j).sum (nq₁ j)))
    (hetComposeReplyCap party subParty ρCap subCap) simCap)
  (hnet : ∀ κ, max (hetComposeReplyCap party subParty ρCap subCap κ)
    (simCap κ + 2 * m + 1) ≤ netCap κ)
  (hexec : ∀ κ, hetComposeReplyCap party subParty ρCap subCap κ ≤ minCap₁ κ)
  (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
  (hsingle : ∀ j, Game.IndistinguishableWithin (ucDummyGame (π j)) (ucGame (φ j) (S j))
    ucWithinCalls (ε j))
include hρR hφR hS hSR hρ_q hπ_q hφ_q hS_q hρW hπW hφW hSW hnet hexec hmin hsingle

/-- Concrete `RuntimeBudget` witness into `hetComposeExecCutTarget` (#6043, #10521, #11047). -/
theorem composeHetFamily_execCut_concreteWitness_runtime
    (hA : (hetComposeExecCutRuntimeSource party net subParty nq₁ control
      (composeHetFamily ρ π) qA netCap minCap₁).adversary A) : ConcreteWitness
      (hetComposeExecCutRuntimeSource party net subParty nq₁ control
        (composeHetFamily ρ π) qA netCap minCap₁) (ConcreteProfile.ofRuntime party control
        (hetComposeExecCutTarget party net subParty nq₂ control (composeHetFamily ρ φ)) minCap₂)
      (composeHetFamily ρ π) (composeHetFamily ρ φ) A (compSim (hetMultiHybridSim S) A)
      (fun _ b => b) (fun κ b => ∑ j : Fin m, ε j κ (ucSessionHopBound m
        (ucAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ) (qπ κ) (qφ κ) (qD κ))) := by
  rcases hA with ⟨hAppt, ⟨bA, hbA, hsA⟩, hAq, hArep⟩
  obtain ⟨hSD, hInd⟩ := composeHetFamily_dummy_indistinguishableWithin hρ_q hπ_q hφ_q hS_q hsingle
  have hDR := Machine.IsReplyBounded.hetMultiHybridSim party net hSR
  have hsimW := (repliesWithin_hetMultiHybridSim (party := party) (net := net) hSW fun κ => by
    dsimp only [hetComposeReplyCap]
    omega).mono hnet
  have hrc (κ : ℕ) : ρCap κ + subCap κ + (∑ j : Fin m, ((subParty j).reply none).length) +
      2 * m + 2 + (party.reply none).length + 1 ≤ hetComposeReplyCap party subParty ρCap subCap κ :=
    by
      dsimp only [hetComposeReplyCap]
      omega
  exact ConcreteWitness.of_ucWithinCalls_runtime (compSim_indistinguishableWithin hSD hInd A hAq).2
    ⟨hAppt.comp_of_replyBounded_cost (Adversary.IsPPT.hetMultiHybridSim party net subParty nq₁ nq₂
      hS) hDR bA hbA (fun p req s => hsA p req.2 s), trivial⟩ (fun κ _ _ _ _ ⟨hcapA, _⟩ hle _ =>
      ⟨execCap_composeHetFamily_compSim hρR hφR hSR hcapA, (hmin κ).trans hle⟩)
    (fun κ C _ _ => execReplyBoundedOn_of_repliesWithin
      ((repliesWithin_composeHetFamily hρW hπW).routeCorrupt.mono fun κ =>
        (hrc κ).trans (le_min ((le_max_left _ _).trans (hnet κ)) (hexec κ))) hArep κ C)
    (fun κ C _ _ => execReplyBoundedOn_of_repliesWithin
      ((repliesWithin_composeHetFamily hρW hφW).routeCorrupt.mono fun κ =>
        (hrc κ).trans (le_min le_rfl (hexec κ))) (hArep.comp hsimW) κ C)
end ConcreteRuntime

/-! ### 4. Asymptotic `Profile.execCut` composition and closed output laws -/

private theorem close_composeHetFamily_of_hops (hhop : ∀ j : Fin m,
      Close (exec (π j) (dummyAdversary n _ _) C (hetSessionHopEnv C ρ π φ S Z₁ j))
        (exec (φ j) (S j) C (hetSessionHopEnv C ρ π φ S Z₁ j))) :
    Close (exec (composeHetFamily ρ π) (dummyAdversary n _ _) C Z₁)
      (exec (composeHetFamily ρ φ) (hetMultiHybridSim S) C Z₁) := by
  have hpar := Close.parFinDep (real := fun j κ => corruptRouter C (π j κ C))
    (ideal := fun j κ => execMachine (φ j) (S j) κ C) (A := absorbHetMultiHybrid C ρ Z₁) fun j =>
    (Close.of_eval_eq fun κ z => by rw [exec_dummyAdversary, hetSessionHopEnv_apply]).trans
      ((hhop j).trans (Close.of_eval_eq fun κ z => by simp only [exec, hetSessionHopEnv_apply]))
  exact (Close.of_eval_eq fun κ z => by rw [exec_composeHetFamily_dummy, hetSessionRouter]).trans
    (hpar.trans (Close.of_eval_eq fun κ z =>
      (eval_exec_composeHetFamily_hetMultiHybridSim ρ φ S C Z₁ κ z).symm))

private theorem lift_dummyWitness_hetExecCut
    {X : Protocol n In Out (HetMultiNetQ m NetQ fun j => RoutedNetQ n (SubIn j) (NQ₁ j))
      (NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR₁ j)))}
    {F : Protocol n In Out (HetMultiNetQ m NetQ fun j => RoutedNetQ n (SubIn j) (NQ₂ j))
      (NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR₂ j)))}
    {D : ExecAdversary n In Out (HetMultiNetQ m NetQ fun j => RoutedNetQ n (SubIn j) (NQ₂ j))
      (NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR₂ j)))
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun j => RoutedNetQ n (SubIn j) (NQ₁ j)))
      (RoutedNetR Out (NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR₁ j))))}
    (hDR : Machine.IsReplyBounded D (WordInterface.net (hetOuterNetPort party net subParty nq₂))
      (WordInterface.net (hetOuterNetPort party net subParty nq₁)))
    (hdum : Witness party (hetOuterNetPort party net subParty nq₁)
      (hetComposeExecCutSource party net subParty nq₁ (hetOuterNetPort party net subParty nq₁) X)
      (hetComposeExecCutTarget party net subParty nq₂ (hetOuterNetPort party net subParty nq₁) F)
      X F (dummyAdversary n _ _) D)
    (hA : (hetComposeExecCutSource party net subParty nq₁ control X).Eligible control A) :
    Witness party control (hetComposeExecCutSource party net subParty nq₁ control X)
      (hetComposeExecCutTarget party net subParty nq₂ control F) X F A (compSim D A) :=
  let ⟨hAppt, b, hb, hs⟩ := hA
  hdum.of_dummy ⟨hAppt.comp_of_replyBounded_cost hdum.eligible.1 hDR b hb
      (fun p req s => hs p req.2 s), trivial⟩
    (fun C _ ⟨hZ, hcapA, hcapX⟩ => ⟨hZ.absorbAdversary_of_reachable hAppt C hcapA,
      adversaryCap_dummy party _ C _,
      by simpa only [ProtocolCap, absorbAdversary_dummy] using hcapX⟩)
    (fun _ _ ⟨hZ, hcapA, _⟩ ⟨_, _, hcapF⟩ => ⟨hZ, adversaryCap_compSim hDR hcapA,
      by simpa only [ProtocolCap, absorbAdversary_compSim] using hcapF⟩)

section CompReplyBounded
variable (hπ : ∀ j : Fin m, 0 < j.val → (π j).IsPPT (subParty j) (nq₁ j))
  (hφ : ∀ j : Fin m, j.val + 1 < m → (φ j).IsPPT (subParty j) (nq₂ j))
  (hScost : ∀ j : Fin m, j.val + 1 < m →
    AdversaryRequestCostBounded ((subParty j).sum (nq₂ j)) ((subParty j).sum (nq₁ j)) (S j))
  (hsingle : ∀ j C (D : Environment n (SubIn j) (SubOut j)
      (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))),
    (Profile.execCut (subParty j) (nq₁ j) ((subParty j).sum (nq₁ j)) (π j)).Tests
      (subParty j) ((subParty j).sum (nq₁ j)) (dummyAdversary n _ _) C D →
    Close (exec (π j) (dummyAdversary n _ _) C D) (exec (φ j) (S j) C D))
include hparty hsubParty hρ hρR hπR hφR hS hSR hπ hφ hScost hsingle

/-- Computational dummy-adversary `Profile.execCut` witness for `composeHetFamily` from pure
component premises (`hπ` only for `0 < j.val`; `hφ`, `hScost` only for `j.val + 1 < m`). -/
theorem composeHetFamily_execCut_dummyWitness :
    let outer₁ := hetOuterNetPort party net subParty nq₁
    Witness party outer₁
      (hetComposeExecCutSource party net subParty nq₁ outer₁ (composeHetFamily ρ π))
      (hetComposeExecCutTarget party net subParty nq₂ outer₁ (composeHetFamily ρ φ))
      (composeHetFamily ρ π) (composeHetFamily ρ φ) (dummyAdversary n _ _) (hetMultiHybridSim S) :=
  ⟨⟨Adversary.IsPPT.hetMultiHybridSim party net subParty nq₁ nq₂ hS, trivial⟩,
    fun C Z ⟨hZ, _⟩ => ⟨hZ, ReplyCap.of_global Z C
        ((Machine.IsReplyBounded.hetMultiHybridSim party net hSR).liftRight
          (iL := WordInterface.net party)),
      ReplyCap.of_global _ C (hρR.composeHetFamily hφR).routeCorrupt⟩,
    fun C _ ⟨hZ, _⟩ => close_composeHetFamily_of_hops fun j₀ =>
      hsingle j₀ C _ ⟨hZ.hetSessionHopEnv C j₀ hparty (fun k _ => hsubParty k) hρ hρR
        (fun k hk => hπ k (Nat.lt_of_le_of_lt (Nat.zero_le _) hk)) (fun k _ => hπR k)
        (fun k hk => (execMachine_isPPT_of_replyBounded_cost (hsubParty k)
          (hφ k (Nat.lt_of_le_of_lt hk j₀.isLt)) (hφR k) (hS k)
          (hScost k (Nat.lt_of_le_of_lt hk j₀.isLt))).toPackage C)
        (fun k _ => (((hSR k).liftRight (iL := WordInterface.net (subParty k))).comp
          (hφR k).routeCorrupt).toPackage C),
        adversaryCap_dummy (subParty j₀) _ C _, ReplyCap.of_global _ C (hπR j₀).routeCorrupt⟩⟩

/-- Computational general-adversary `Profile.execCut` witness for `composeHetFamily` (#5293). -/
theorem composeHetFamily_execCut_witness
    (hA : (hetComposeExecCutSource party net subParty nq₁ control
      (composeHetFamily ρ π)).Eligible control A) : Witness party control
      (hetComposeExecCutSource party net subParty nq₁ control (composeHetFamily ρ π))
      (hetComposeExecCutTarget party net subParty nq₂ control (composeHetFamily ρ φ))
      (composeHetFamily ρ π) (composeHetFamily ρ φ) A (compSim (hetMultiHybridSim S) A) :=
  lift_dummyWitness_hetExecCut (Machine.IsReplyBounded.hetMultiHybridSim party net hSR)
    (composeHetFamily_execCut_dummyWitness hparty hsubParty hρ hρR hπR hφR hS hSR
      hπ hφ hScost hsingle) hA

/-- Computational asymptotic `Profile.execCut` emulation for `composeHetFamily` (every `m : ℕ`). -/
theorem composeHetFamily_execCut_emulatesOn (control : WordPort AdvQ AdvR) :
    EmulatesOn party control
      (hetComposeExecCutSource party net subParty nq₁ control (composeHetFamily ρ π))
      (hetComposeExecCutTarget party net subParty nq₂ control (composeHetFamily ρ φ))
      (composeHetFamily ρ π) (composeHetFamily ρ φ) :=
  fun _ hA => ⟨_, composeHetFamily_execCut_witness hparty hsubParty hρ hρR hπR hφR hS hSR
    hπ hφ hScost hsingle hA⟩
end CompReplyBounded

include hparty hsubParty hρ hρR hσ hσR in
/-- Untruncated closed `IsPPT encBool` output law for `composeHetFamily ρ σ` from reply-bounded
components and `AdversaryCap`, with no `requestCost` budget on `ρ`. -/
theorem isPPT_exec_composeHetFamily_of_replyBounded
    (hA : Aσ.IsPPT (hetOuterNetPort party net subParty nq) control) (hZ : Z.IsPPT party control)
    (hcapA : AdversaryCap party (hetOuterNetPort party net subParty nq) control Aσ C Z) :
    IsPPT encBool (fun κ z => exec (composeHetFamily ρ σ) Aσ C Z κ z) := by
  obtain ⟨cρ⟩ := hρ
  let subNet := fun j => (subParty j).sum (nq j)
  let Z' := absorbHetMultiHybrid C ρ (absorbAdversary C Aσ Z)
  have hAbs : IsOraclePPTOn encEnvParam encBool fun e => ProbOracleComp.lowerWith
      (SSP.depSessionInterface fun j => WordInterface.protocol (subParty j) (subNet j))
      e.replyBound (Z' e.secParam e.aux) :=
    Machine.isOraclePPTOn_lowerWith_link (hZ.absorbAdversary_of_reachable hA C hcapA)
      (Machine.IsPPTFamily.routeCorrupt hparty ⟨cρ.hetMultiHybridWrap subNet⟩)
      (isReplyBounded_hetWrap hρR subNet).routeCorrupt C
  exact (Machine.isPPT_run (Z := Z') hAbs ⟨parFinDepCert fun j => (hσ j).some.routeCorrupt
    (hsubParty j)⟩ (isReplyBounded_parFinDep fun j => (hσR j).routeCorrupt) C).congr fun κ z => by
      rw [exec_eq_exec_dummy, exec_composeHetFamily_dummy, hetSessionRouter]
      rfl
end FinM

/-! ### 5. Single-slot (`Fin (m + 1)`) `Profile.execCut` lift -/

section SingleSlot
variable {m n : ℕ} {In Out NetQ NetR NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ AdvQ AdvR : Type}
  {SubIn SubOut : Fin (m + 1) → Type} {TailNQ TailNR : Fin m → Type}
  {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {subParty : (j : Fin (m + 1)) → WordPort (Fin n × SubIn j) (Option (SubOut j))}
  {back₁₀ : WordPort NQ₁₀ NR₁₀} {back₂₀ : WordPort NQ₂₀ NR₂₀}
  {tailBack : (e : Fin m) → WordPort (TailNQ e) (TailNR e)} {control : WordPort AdvQ AdvR}
  {S₀ : Adversary n (RoutedNetQ n (SubIn 0) NQ₁₀) (RoutedNetR (SubOut 0) NR₁₀)
    (RoutedNetQ n (SubIn 0) NQ₂₀) (RoutedNetR (SubOut 0) NR₂₀)}

/-- `singleSlotSim` preserves `Machine.IsReplyBounded` for every tail arity `m : ℕ`. -/
theorem Machine.IsReplyBounded.singleSlotSim
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (tailBack : (e : Fin m) → WordPort (TailNQ e) (TailNR e))
    (hS₀ : Machine.IsReplyBounded S₀ (WordInterface.net ((subParty 0).sum back₂₀))
      (WordInterface.net ((subParty 0).sum back₁₀))) : Machine.IsReplyBounded
      (UC.singleSlotSim (TailNQ := TailNQ) (TailNR := TailNR) In Out NetQ NetR S₀)
      (WordInterface.net (hetOuterNetPort party net subParty (singleSlotPort back₂₀ tailBack)))
      (WordInterface.net (hetOuterNetPort party net subParty
        (singleSlotPort back₁₀ tailBack))) := by
  let Sfam := singleSlotSimFamily (TailNQ := TailNQ) (TailNR := TailNR) S₀
  have hfam : Machine.IsReplyBounded
      (pkgMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (hetReplyPkg (m + 1) SubOut (Fin.cases NR₁₀ TailNR))
        (hetReplyPkg (m + 1) SubOut (Fin.cases NR₂₀ TailNR)) Sfam)
      (WordInterface.net (hetOuterNetPort party net subParty (singleSlotPort back₂₀ tailBack)))
      (WordInterface.net (hetOuterNetPort party net subParty
        (singleSlotPort back₁₀ tailBack))) := by
    rw [← hetMultiHybridSim_eq_pkg]
    exact Machine.IsReplyBounded.hetMultiHybridSim party net
      (Fin.cases hS₀ fun _ => Machine.isReplyBounded_id _)
  refine hfam.of_map_state (fun _ _ s => Fin.cons s (fun _ => PUnit.unit)) fun κ C q s => ?_
  let rep : (S₀ κ C).State → (j : Fin (m + 1)) → (Sfam j κ C).State :=
    fun t => Fin.cons t (fun _ => PUnit.unit)
  match q with
  | .inl _ | .inr (.outer _) =>
    exact ((StateT.run_lift _ _).trans (bind_pure_comp _ _)).trans ((Functor.map_map _ _ _).trans
      (Functor.map_map (fun r => (outerReply r, s)) (Prod.map _root_.id rep) _).symm)
  | .inr (.sub j sq) =>
    cases j using Fin.cases with
    | zero =>
      have hupd (s' : (Sfam 0 κ C).State) : Function.update (rep s) 0 s' = rep s' :=
        funext (Fin.cases (Function.update_self 0 s' (rep s)) fun e =>
          Function.update_of_ne (Fin.succ_ne_zero e) s' (rep s))
      refine (OracleComp.interpret_map _ _ _).trans (Eq.symm ?_)
      refine (congrArg (Prod.map _root_.id rep <$> ·) (OracleComp.interpret_map _ _ _)).trans
        ((Functor.map_map _ _ _).trans ?_)
      exact congr (congrArg Functor.map (funext fun x => Prod.ext rfl (hupd x.2).symm))
        (congrArg (OracleComp.interpret · _) (funext fun
          | .inl _ => rfl
          | .inr _ => congrArg (· <$> _) (funext fun r => by rcases r with _ | (_ | _) <;> rfl)))
    | succ e =>
      have hdm : ((dummyAdversary n _ (RoutedNetR (SubOut e.succ) (TailNR e)) κ C).handle
          sq).run PUnit.unit = (fun r => (r, PUnit.unit)) <$> ProbOracleComp.query sq :=
        (StateT.run_lift _ _).trans (bind_pure_comp _ _)
      refine (OracleComp.interpret_map _ _ _).trans ((congrArg (_ <$> ·)
        ((congrArg (OracleComp.interpret _) hdm).trans ((OracleComp.interpret_map _ _ _).trans
          (congrArg (_ <$> ·) (ProbOracleComp.interpret_query _ _ sq))))).trans ?_)
      exact (Functor.map_map _ _ _).trans ((Functor.map_map _ _ _).trans
        ((Functor.map_map _ _ _).trans (congrArg (· <$> _) (funext fun r =>
          Prod.ext (by rcases r with _ | (_ | _) <;> rfl)
            (Function.update_eq_self e.succ (rep s)).symm))).symm)

/-- Single-slot (`0` of `m + 1`) `Profile.execCut` witness via `singleSlotSim`: needs no `IsPPT`
on `π₀` or `φ₀` and no `AdversaryRequestCostBounded` on `S₀`. -/
theorem composeHetFamily_singleSlot_execCut_witness
    {ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut}
    {π₀ : Protocol n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀}
    {φ₀ : Protocol n (SubIn 0) (SubOut 0) NQ₂₀ NR₂₀}
    {tail : (e : Fin m) → Protocol n (SubIn e.succ) (SubOut e.succ) (TailNQ e) (TailNR e)}
    {A : ExecAdversary n In Out
      (HetMultiNetQ (m + 1) NetQ fun j => RoutedNetQ n (SubIn j) (Fin.cases NQ₁₀ TailNQ j))
      (NetR ⊕ ((j : Fin (m + 1)) × RoutedNetR (SubOut j) (Fin.cases NR₁₀ TailNR j))) AdvQ AdvR}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n))) (htailParty : ∀ e : Fin m, ComputableInPolyTime
      (fun w => ((subParty e.succ).queryDecoder.decode w).1) encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party net subParty)
    (hρR : Machine.IsReplyBounded ρ (hetMultiPartyInterface subParty)
      (WordInterface.protocol party net)) (hπ₀R : Machine.IsReplyBounded π₀ WordInterface.empty
      (WordInterface.protocol (subParty 0) back₁₀))
    (hφ₀R : Machine.IsReplyBounded φ₀ WordInterface.empty
      (WordInterface.protocol (subParty 0) back₂₀))
    (htail : ∀ e, (tail e).IsPPT (subParty e.succ) (tailBack e))
    (htailR : ∀ e, Machine.IsReplyBounded (tail e) WordInterface.empty
      (WordInterface.protocol (subParty e.succ) (tailBack e)))
    (hS₀ : S₀.IsPPT ((subParty 0).sum back₂₀) ((subParty 0).sum back₁₀))
    (hS₀R : Machine.IsReplyBounded S₀ (WordInterface.net ((subParty 0).sum back₂₀))
      (WordInterface.net ((subParty 0).sum back₁₀)))
    (hsingle₀ : ∀ C (D : Environment n (SubIn 0) (SubOut 0)
        (RoutedNetQ n (SubIn 0) NQ₁₀) (RoutedNetR (SubOut 0) NR₁₀)),
      (Profile.execCut (subParty 0) back₁₀ ((subParty 0).sum back₁₀) π₀).Tests
        (subParty 0) ((subParty 0).sum back₁₀) (dummyAdversary n _ _) C D →
      Close (exec π₀ (dummyAdversary n _ _) C D) (exec φ₀ S₀ C D))
    (hA : (hetComposeExecCutSource party net subParty (singleSlotPort back₁₀ tailBack) control
      (composeHetFamily ρ (singleSlotProto π₀ tail))).Eligible control A) : Witness party control
      (hetComposeExecCutSource party net subParty (singleSlotPort back₁₀ tailBack) control
        (composeHetFamily ρ (singleSlotProto π₀ tail)))
      (hetComposeExecCutTarget party net subParty (singleSlotPort back₂₀ tailBack) control
        (composeHetFamily ρ (singleSlotProto φ₀ tail)))
      (composeHetFamily ρ (singleSlotProto π₀ tail)) (composeHetFamily ρ (singleSlotProto φ₀ tail))
      A (compSim (singleSlotSim In Out NetQ NetR S₀) A) := by
  let nq₁ := singleSlotPort back₁₀ tailBack
  let π := singleSlotProto π₀ tail
  let φ := singleSlotProto φ₀ tail
  let Sf := singleSlotSimFamily (TailNQ := TailNQ) (TailNR := TailNR) S₀
  have hDR := hS₀R.singleSlotSim party net tailBack
  have hφR : ∀ j, Machine.IsReplyBounded (φ j) WordInterface.empty
      (WordInterface.protocol (subParty j) (singleSlotPort back₂₀ tailBack j)) :=
    Fin.cases hφ₀R htailR
  refine lift_dummyWitness_hetExecCut hDR
    ⟨⟨hS₀.singleSlotSim party net subParty back₁₀ back₂₀ tailBack, trivial⟩, fun C Z ⟨hZ, _⟩ => ⟨hZ,
        ReplyCap.of_global Z C (hDR.liftRight (iL := WordInterface.net party)),
        ReplyCap.of_global _ C (hρR.composeHetFamily hφR).routeCorrupt⟩, fun C Z ⟨hZ, _⟩ => ?_⟩ hA
  refine (close_composeHetFamily_of_hops (ρ := ρ) (π := π) (φ := φ) (S := Sf) (C := C) (Z₁ := Z)
    fun j => ?_).trans (Close.of_eval_eq fun κ z =>
      congrArg ProbComp.eval (exec_singleSlotSim_eq _ S₀ C Z κ z).symm)
  cases j using Fin.cases with
  | succ _ => exact Close.of_eval_eq fun _ _ => rfl
  | zero =>
    have hD : (hetSessionHopEnv C ρ π φ Sf Z 0).IsPPT (subParty 0) ((subParty 0).sum (nq₁ 0)) :=
      Environment.IsPPT.hetSessionHopEnv C (ρ := ρ) (π := π) (φ := φ) (S := Sf) (nq₁ := nq₁) 0
        hparty (fun k => Fin.cases (fun h => absurd h (lt_irrefl _)) (fun e _ => htailParty e) k)
        hZ hρ hρR (fun k => Fin.cases (fun h => absurd h (lt_irrefl _)) (fun e _ => htail e) k)
        (fun k => Fin.cases (fun h => absurd h (lt_irrefl _)) (fun e _ => htailR e) k)
        (fun _ h => absurd h (Fin.not_lt_zero _)) (fun _ h => absurd h (Fin.not_lt_zero _))
    exact hsingle₀ C _ ⟨hD, adversaryCap_dummy (subParty 0) _ C _,
      ReplyCap.of_global _ C hπ₀R.routeCorrupt⟩
end SingleSlot

/-! ### 6. Sharp #10521 echo-doubling and non-reply-bounded separations -/

section EchoSeparations
private theorem isPPTFamily_punit_pure {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (iI : WordInterface I) (iE : WordInterface E) (h : (q : ιE) → E q)
    (f : iE.Channel → List Bool → List Bool)
    (hf : ∀ ch, ComputableInPolyTime (f ch) encBits encBits)
    (hrep : ∀ ch w, iE.reply (iE.decodeQuery ch w) (h (iE.decodeQuery ch w)) = f ch w) :
    Machine.IsPPTFamily (n := n)
      (fun _ _ => (⟨PUnit, pure PUnit.unit, fun q => pure (h q)⟩ : Machine I E)) iI iE := by
  let eArg := encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits
  have hfc : ComputableInPolyTime (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool =>
      (f (Prod.fst x.2).1 (Prod.fst x.2).2, ([] : List Bool))) eArg (encProd encBits encBits) :=
    ComputableInPolyTime.finite_cases (tagEncoding := encFinite iE.Channel)
      (tag := fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => (Prod.fst x.2).1)
      (branch := fun ch (x : PPTParam n × (iE.Channel × List Bool) × List Bool) =>
        (f ch (Prod.fst x.2).2, ([] : List Bool)))
      (by realize_ppt [eArg, encHandlerCall]) fun ch => by
        have := hf ch
        realize_ppt [eArg, encHandlerCall]
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => by
      simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, punitWordCodec]
      rfl
    handle := hfc.isOraclePPTOn.congr fun ⟨_, ⟨ch, w⟩, _⟩ _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        simp only [wordHandle, StateT.run_pure, ProbOracleComp.lowerWith_pure, map_pure, hrep,
          punitWordCodec]
        rfl)
    normalize := ComputableInPolyTime.const ([] : List Bool)
    growth := fun _ _ => 0, growth_poly := .const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact Nat.zero_le _ }⟩

private theorem isPPT_echoEnv {n : ℕ} {In Out Q R : Type}
    (party : WordPort (Fin n × In) (Option Out)) (ctrl : WordPort Q R)
    (mkQ : List Bool → Q) (getR : R → List Bool) (mkReq getRep : List Bool → List Bool)
    (hreq : ComputableInPolyTime mkReq encBits encBits)
    (hrep : ComputableInPolyTime getRep encBits encBits)
    (hlen : ∀ u, (getRep u).length ≤ u.length) (hq : ∀ w, ctrl.query (mkQ w) = mkReq w)
    (hr : ∀ v, getR (ctrl.replyDecoder.decode v) = getRep v) :
    Environment.IsPPT (fun κ _ => OracleComp.iterate (κ + 1) (fun w => getR <$>
      ProbOracleComp.query (spec := execSpec n In Out Q R) (.inr (mkQ w))) [true] >>=
        fun _ => pure true) party ctrl := by
  let st (e : EnvParam) (w : List Bool) := getRep <$> (List.take e.replyBound <$>
    ProbOracleComp.query (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool)
      (.inr (), mkReq w))
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hstep : IsOraclePPTOn (Operation := Unit ⊕ Unit) (encProd encEnvParam encBits) encBits
      (fun p => st p.1 p.2) :=
    (IsOraclePPTOn.query_take (Sum.inr () : Unit ⊕ Unit)
      (hreq.comp (.snd encEnvParam encBits)) (by polytime)).map hrep
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth (Operation := Unit ⊕ Unit)
    (stateEncoding := encBits) (step := st) (count := fun e : EnvParam => e.secParam + 1)
    (by fun_prop) (.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length) fun e w _ hnext => by
      supp_cases hnext [st] with ⟨_, ⟨u, _, rfl⟩, rfl⟩
      exact ((hlen _).trans (List.length_take_le e.replyBound u)).trans (Nat.le_add_left _ w.length)
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
    map_eq_bind_pure_comp, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
    OracleComp.interpret_iterate]
  refine congrArg (· >>= fun _ => pure true) (congrArg (OracleComp.iterate _ · [true])
    (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate, ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, Functor.map_map, Functor.map_map]
  exact congr (congrArg Functor.map (funext fun u => (hr (List.take e.replyBound u)).symm))
    (congrArg (fun q => ProbOracleComp.query
      (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool) (Sum.inr (), q)) (hq w).symm)

private theorem echoLoop_repliesFitOn_iff {ιI ιE State : Type} {I : ιI → Type} {E : ιE → Type}
    {M : Machine I E} {iI : WordInterface I} {iE : WordInterface E} {b L c : ℕ}
    {o : iI.Channel × List Bool → StateT State PMF (List Bool)}
    (qOf : List Bool → ιE) (toBits : ∀ w, E (qOf w) → List Bool)
    (ofBits : ∀ w, List Bool → E (qOf w)) (hto : ∀ w u, toBits w (ofBits w u) = u)
    (hlen : ∀ w u, (iE.reply (qOf w) (ofBits w u)).length = u.length + c)
    (hM : ∀ w s, ∃ s', (M.handle (qOf w)).run s = pure (ofBits w (w ++ w), s'))
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State) (sO : State) :
    RepliesFitOn M iI iE b L o (OracleComp.iterate k (fun u => toBits u <$>
      ProbOracleComp.query (qOf u)) w >>= fun _ => pure true) s sO ↔ 2 ^ k * w.length + c ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    obtain ⟨s', hs'⟩ := hM w s
    rw [OracleComp.iterate_succ_bind, bind_assoc, bind_map_left]
    have hrun : ProbOracleComp.runWith o
        (ProbOracleComp.lowerWith iI b ((M.handle (qOf w)).run s)) sO =
        PMF.pure ((ofBits w (w ++ w), s'), sO) := by
      rw [hs', ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
    have hstep : RepliesFitOn M iI iE b L o (ProbOracleComp.query (qOf w) >>= fun r =>
          OracleComp.iterate k (fun u => toBits u <$> ProbOracleComp.query (qOf u)) (toBits w r) >>=
            fun _ => pure true) s sO ↔ (w ++ w).length + c ≤ L ∧ RepliesFitOn M iI iE b L o
          (OracleComp.iterate k (fun u => toBits u <$> ProbOracleComp.query (qOf u)) (w ++ w) >>=
            fun _ => pure true) s' sO :=
      ⟨fun h => by
          cases h with | query fits next =>
            have hm : ((ofBits w (w ++ w), s'), sO) ∈ _ :=
              hrun.symm ▸ (PMF.mem_support_pure_iff _ _).mpr rfl
            exact ⟨hlen w (w ++ w) ▸ fits _ hm,
              by simpa only [PFunctor.FreeM.pure_bind, hto] using next _ hm⟩,
        fun ⟨h1, h2⟩ => .query (fun _ hx => by
            rw [hrun, PMF.mem_support_pure_iff] at hx
            exact hx ▸ (hlen w (w ++ w)).le.trans h1)
          (fun _ hx => by
            rw [hrun, PMF.mem_support_pure_iff] at hx
            subst hx
            simpa only [PFunctor.FreeM.pure_bind, hto] using h2)⟩
    rw [hstep]
    rcases k.eq_zero_or_pos with rfl | hk'
    · simp only [OracleComp.iterate_zero, pure_bind, List.length_append, Nat.zero_add, pow_one,
        two_mul, and_iff_left_iff_imp]
      exact fun _ => .pure true s' sO
    · rw [ih hk' (w ++ w) s', List.length_append, ← two_mul, ← mul_assoc, ← pow_succ,
        and_iff_right_iff_imp]
      exact fun hbig => (Nat.add_le_add_right (Nat.mul_le_mul_right w.length
        (by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) k.succ_pos))
          c).trans hbig

private theorem not_computable_ge_two_pow {cap : EnvParam → ℕ}
    (hcap : ComputableInPolyTime cap encEnvParam encUnary)
    (hge : ∀ κ : ℕ, 2 ^ (κ + 1) ≤ cap ⟨κ, 0, []⟩) : False := by
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  have h2 : 2 ^ κ * 2 ≤ cap ⟨κ, 0, []⟩ := pow_succ 2 κ ▸ hge κ
  omega

/-- Stateless adversary doubling every control-port bitstring with zero network calls (#10521). -/
@[expose] def hetEchoDoubleAdv (n : ℕ) (NQ NR : Type) : Adversary n (List Bool) (List Bool) NQ NR :=
  fun _ _ => ⟨PUnit, pure PUnit.unit, fun w => pure (w ++ w)⟩

/-- Feedback environment feeding `[true]` back through the control port `κ + 1` times (#10521). -/
@[expose] def hetEchoFeedbackEnv (n : ℕ) (In Out : Type) :
    Environment n In Out (List Bool) (List Bool) := fun κ _ =>
  OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query (spec := execSpec n In Out (List Bool) (List Bool)) (.inr w))
    [true] >>= fun _ => pure true

/-- Sharp #10521 control-port separation: `Profile.all` admits `(hetEchoDoubleAdv,
hetEchoFeedbackEnv)`, while `hetComposeExecCutSource` and `hetComposeExecCutTarget` reject it. -/
theorem hetCompose_echoDoubling_separation {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (nq₁ : (j : Fin m) → WordPort (NQ₁ j) (NR₁ j)) (nq₂ : (j : Fin m) → WordPort (NQ₂ j) (NR₂ j))
    (X : Protocol n In Out (HetMultiNetQ m NetQ fun j => RoutedNetQ n (SubIn j) (NQ₁ j))
      (NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR₁ j))))
    (F : Protocol n In Out (HetMultiNetQ m NetQ fun j => RoutedNetQ n (SubIn j) (NQ₂ j))
      (NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR₂ j))))
    (S : (j : Fin m) → Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j))
      (RoutedNetR (SubOut j) (NR₁ j)) (RoutedNetQ n (SubIn j) (NQ₂ j))
      (RoutedNetR (SubOut j) (NR₂ j))) (C : Finset (Fin n)) :
    let bits := WordPort.ofDecoder Decoder.bits Decoder.bits
    let outer₁ := hetOuterNetPort party net subParty nq₁
    let A := hetEchoDoubleAdv n
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun j => RoutedNetQ n (SubIn j) (NQ₁ j)))
      (RoutedNetR Out (NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR₁ j))))
    let Z := hetEchoFeedbackEnv n In Out
    (hetComposeExecCutSource party net subParty nq₁ bits X).Eligible bits A ∧
      (Profile.all outer₁).Tests party bits A C Z ∧
      ¬ (hetComposeExecCutSource party net subParty nq₁ bits X).Tests party bits A C Z ∧
      ¬ (hetComposeExecCutTarget party net subParty nq₂ bits F).Tests party bits
          (compSim (hetMultiHybridSim S) A) C Z := by
  intro bits outer₁ A Z
  have hno {Q R : Type} (np : WordPort Q R) (T : Adversary n (List Bool) (List Bool) Q R)
      (hT : ∀ κ w s, ∃ s', ((T κ C).handle w).run s = pure (w ++ w, s')) :
      ¬ AdversaryCap party np bits T C Z := fun ⟨cap, hcap, hreach⟩ =>
    not_computable_ge_two_pow hcap fun κ => by
      obtain ⟨s₀, hs₀⟩ := (T κ C).init.eval.support_nonempty
      have hiff := echoLoop_repliesFitOn_iff (M := liftAdversary (In := In) (Out := Out) (T κ C))
        (iI := WordInterface.exec party np) (iE := WordInterface.exec party bits) (b := 0)
        (L := cap ⟨κ, 0, []⟩) (c := 0) (o := fun _ => (pure [] : StateT PUnit PMF (List Bool)))
        (fun w => .inr w) (fun _ r => r) (fun _ r => r) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun w st => let ⟨s', hs'⟩ := hT κ w st
          ⟨s', by
          change Machine.liftRightProgram (partySpec n In Out) (((T κ C).handle w).run st) = _
          rw [hs', Machine.liftRightProgram_pure]
          rfl⟩) (κ + 1) κ.succ_pos [true] s₀ PUnit.unit
      simpa only [List.length_singleton, mul_one, add_zero] using hiff.mp
        (by simpa only [Z, hetEchoFeedbackEnv, id_map'] using
          hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  have hZ := isPPT_echoEnv party bits id id id id .id' .id' (fun _ => le_rfl) (fun _ => rfl)
    (fun _ => rfl)
  simp only [id_map, id_eq] at hZ
  refine ⟨⟨isPPTFamily_punit_pure _ _ (fun w => w ++ w) (fun _ w => w ++ w)
      (fun _ => by realize_ppt) (fun _ _ => rfl),
      ⟨fun _ _ => 0, .const 0, fun _ _ _ => .pure _ 0⟩⟩, ⟨hZ, trivial⟩,
    fun ⟨_, hc, _⟩ => hno outer₁ A (fun _ _ _ => ⟨.unit, rfl⟩) hc,
    fun ⟨_, hc, _⟩ => hno (hetOuterNetPort party net subParty nq₂)
      (compSim (hetMultiHybridSim S) A) (fun κ w ⟨st, sl⟩ => ⟨(.unit, sl),
        Machine.comp_handle_of_pure (A κ C) (hetMultiHybridSim S κ C)
          (show ((A κ C).handle w).run st = pure (w ++ w, PUnit.unit) from rfl) sl⟩) hc⟩

/-- Stateless protocol returning `none` on party calls and doubling every network word (#10521). -/
@[expose] def hetEchoDoubleProto (n : ℕ) (In Out : Type) :
    Protocol n In Out (List Bool) (List Bool) := fun _ _ =>
  ⟨PUnit, pure PUnit.unit, fun q => pure (match q with | .inl _ => none | .inr w => w ++ w)⟩

/-- `hetEchoDoubleProto` is strict PPT over any party port and the raw bitstring network port. -/
theorem hetEchoDoubleProto_isPPT {n : ℕ} {In Out : Type}
    (party : WordPort (Fin n × In) (Option Out)) :
    (hetEchoDoubleProto n In Out).IsPPT party (WordPort.ofDecoder Decoder.bits Decoder.bits) :=
  isPPTFamily_punit_pure WordInterface.empty
    (WordInterface.protocol party (WordPort.ofDecoder Decoder.bits Decoder.bits))
    (fun | .inl _ => none | .inr w => w ++ w)
    (fun | .inl () => fun _ => party.reply none | .inr () => fun w => w ++ w)
    (fun | .inl () => .const _ | .inr () => by realize_ppt) fun | .inl (), _ | .inr (), _ => rfl

/-- Environment echoing `[true]` through slot `0`'s bitstring backdoor `κ + 1` times (#10521). -/
@[expose] def hetSlot0EchoEnv {m : ℕ} (n : ℕ) (In Out NetQ NetR : Type)
    (SubIn SubOut : Fin (m + 1) → Type) (TailNQ TailNR : Fin m → Type) : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ fun j =>
        RoutedNetQ n (SubIn j) (Fin.cases (List Bool) TailNQ j)))
      (RoutedNetR Out (NetR ⊕ ((j : Fin (m + 1)) ×
        RoutedNetR (SubOut j) (Fin.cases (List Bool) TailNR j)))) := fun κ _ =>
  OracleComp.iterate (κ + 1)
    (fun w => (fun r => match singleSlotSub0ReplyBack r with | .inr u => u | .inl _ => []) <$>
      ProbOracleComp.query (spec := execSpec n In Out _ _) (.inr (.inr (.sub 0 (.inr w)))))
    [true] >>= fun _ => pure true

section Slot0Echo
variable {m n : ℕ} {In Out NetQ NetR : Type}
  {SubIn SubOut : Fin (m + 1) → Type} {TailNQ TailNR : Fin m → Type}
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
  (subParty : (j : Fin (m + 1)) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
  (tailBack : (e : Fin m) → WordPort (TailNQ e) (TailNR e))
  (ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut)
  (tail : (e : Fin m) → Protocol n (SubIn e.succ) (SubOut e.succ) (TailNQ e) (TailNR e))

/-- `hetSlot0EchoEnv` is strict PPT for every tail arity `m : ℕ` and arbitrary ports. -/
theorem hetSlot0EchoEnv_isPPT :
    (hetSlot0EchoEnv n In Out NetQ NetR SubIn SubOut TailNQ TailNR).IsPPT party
      (hetOuterNetPort party net subParty
        (singleSlotPort (WordPort.ofDecoder Decoder.bits Decoder.bits) tailBack)) := by
  let o := hetOuterNetPort party net subParty
    (singleSlotPort (WordPort.ofDecoder Decoder.bits Decoder.bits) tailBack)
  let mkReq (w : List Bool) : List Bool :=
    true :: true :: encProd (encFinite (Fin (m + 1))) encBits ((0 : Fin (m + 1)), true :: w)
  let getRep (v : List Bool) : List Bool :=
    if v.headD false && v.tail.headD false &&
        ((Decoder.finite (Fin (m + 1))).decode (undelimit v.tail.tail) == (0 : Fin (m + 1))) &&
        (dropDelimited v.tail.tail).headD false then (dropDelimited v.tail.tail).tail else []
  refine isPPT_echoEnv party o (fun w => .inr (.sub 0 (.inr w)))
    (fun r => match singleSlotSub0ReplyBack r with | .inr u => u | .inl _ => [])
    mkReq getRep (by realize_ppt [mkReq]) (by realize_ppt [getRep]) (fun u => ?_)
    (fun _ => rfl) fun v => ?_
  · dsimp only [getRep]
    split_ifs
    · have := Cslib.Encoding.length_dropDelimited_le u.tail.tail
      simp only [List.length_tail] at this ⊢
      omega
    · exact Nat.zero_le _
  · dsimp only [o, hetOuterNetPort, getRep]
    rw [decodeReply_sum_hetMultiNet]
    cases v.headD false <;> cases v.tail.headD false <;>
      simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
        singleSlotSub0ReplyBack, hetReplyPkg]
    cases (Decoder.finite (Fin (m + 1))).decode (undelimit v.tail.tail) using Fin.cases with
    | zero =>
      simp only [beq_self_eq_true, Bool.true_and, ↓reduceDIte, WordPort.sum, Decoder.sum,
        singleSlotPort, Fin.cases_zero, WordPort.ofDecoder, Decoder.bits]
      cases (dropDelimited v.tail.tail).headD false <;> rfl
    | succ e =>
      simp only [beq_false_of_ne (Fin.succ_ne_zero e), Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, Fin.succ_ne_zero, ↓reduceDIte]

/-- Exact reply-cap threshold for `hetSlot0EchoEnv` with `hetEchoDoubleProto` at slot `0`. -/
theorem hetSlot0Echo_repliesFitOn_iff {State : Type} (κ b L : ℕ) (C : Finset (Fin n))
    (z : List Bool) (o : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (s : (corruptRouter C (composeHetFamily ρ
      (singleSlotProto (hetEchoDoubleProto n (SubIn 0) (SubOut 0)) tail) κ C)).State) (sO : State) :
    RepliesFitOn (corruptRouter C (composeHetFamily ρ
        (singleSlotProto (hetEchoDoubleProto n (SubIn 0) (SubOut 0)) tail) κ C))
      WordInterface.empty (WordInterface.exec party (hetOuterNetPort party net subParty
        (singleSlotPort (WordPort.ofDecoder Decoder.bits Decoder.bits) tailBack)))
      b L o (hetSlot0EchoEnv n In Out NetQ NetR SubIn SubOut TailNQ TailNR κ z) s sO ↔
      2 ^ (κ + 1) + (2 * (encFinite (Fin (m + 1)) 0).length + 4) ≤ L := by
  let σ := singleSlotProto (hetEchoDoubleProto n (SubIn 0) (SubOut 0)) tail
  simpa only [hetSlot0EchoEnv, List.length_singleton, mul_one] using
    echoLoop_repliesFitOn_iff (M := corruptRouter C (composeHetFamily ρ σ κ C))
      (iI := WordInterface.empty) (iE := WordInterface.exec party (hetOuterNetPort party net
        subParty (singleSlotPort (WordPort.ofDecoder Decoder.bits Decoder.bits) tailBack)))
      (b := b) (L := L) (c := 2 * (encFinite (Fin (m + 1)) 0).length + 4) (o := o)
      (fun w => .inr (.inr (.sub 0 (.inr w))))
      (fun _ r => match singleSlotSub0ReplyBack r with | .inr u => u | .inl _ => [])
      (fun _ u => .inr (.inr ⟨(0 : Fin (m + 1)), .inr u⟩)) (fun _ _ => rfl) (fun _ u => by
        change (true :: true :: encProd (encFinite (Fin (m + 1))) encBits
          ((0 : Fin (m + 1)), true :: u)).length = _
        enc_len)
      (fun w ⟨st, sl⟩ => ⟨(st, Function.update sl 0 (sl 0)), by
        rw [corruptRouter_handle_inr_inr]
        refine (congrArg ((fun y => (Sum.inr y.1, y.2)) <$> ·)
          (pkgComposeHetFamily_handle_sub_run
            (hetReplyPkg (m + 1) SubOut (Fin.cases (List Bool) TailNR))
            ρ σ κ C 0 (.inr w) st sl)).trans ?_
        have h0 : ((corruptRouter C (hetEchoDoubleProto n (SubIn 0) (SubOut 0) κ C)).handle
            (.inr (.inr w))).run (sl 0) = pure (.inr (w ++ w), sl 0) := by
          rw [corruptRouter_handle_inr_inr]
          rfl
        exact (congrArg _ (congrArg _ h0)).trans rfl⟩) (κ + 1) κ.succ_pos [true] s sO

/-- Sharp #10521 slot-0 `ProtocolCap` separation: `hetEchoDoubleProto` at slot `0` preserves
`Profile.withAdversaryCap` on `dummyAdversary` yet breaks `ProtocolCap` and `IsReplyBounded`. -/
theorem hetCompose_slot0_protocolCap_separation (C : Finset (Fin n)) :
    let nq := singleSlotPort (WordPort.ofDecoder Decoder.bits Decoder.bits) tailBack
    let outer := hetOuterNetPort party net subParty nq
    let P := composeHetFamily ρ (singleSlotProto (hetEchoDoubleProto n (SubIn 0) (SubOut 0)) tail)
    let D := dummyAdversary n
      (RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ fun j =>
        RoutedNetQ n (SubIn j) (Fin.cases (List Bool) TailNQ j)))
      (RoutedNetR Out (NetR ⊕ ((j : Fin (m + 1)) ×
        RoutedNetR (SubOut j) (Fin.cases (List Bool) TailNR j))))
    let Z := hetSlot0EchoEnv n In Out NetQ NetR SubIn SubOut TailNQ TailNR
    (hetComposeExecCutSource party net subParty nq outer P).Eligible outer D ∧
      ((Profile.all outer).withAdversaryCap party outer).Tests party outer D C Z ∧
      ¬ ProtocolCap party (net.hetMultiNet fun j => (subParty j).sum (nq j)) P D C Z ∧
      ¬ (hetComposeExecCutSource party net subParty nq outer P).Tests party outer D C Z ∧
      ¬ (hetComposeExecCutTarget party net subParty nq outer P).Tests party outer D C Z ∧
      ¬ Machine.IsReplyBounded P WordInterface.empty
          (WordInterface.protocol party (net.hetMultiNet fun j => (subParty j).sum (nq j))) := by
  intro nq outer P D Z
  have hno : ¬ ProtocolCap party (net.hetMultiNet fun j => (subParty j).sum (nq j)) P D C Z := by
    rintro ⟨cap, hcap, hreach⟩
    refine not_computable_ge_two_pow hcap fun κ => ?_
    obtain ⟨s₀, hs₀⟩ := (corruptRouter C (P κ C)).init.eval.support_nonempty
    have hfit := hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) .unit s₀ hs₀
    rw [absorbAdversary_dummy] at hfit
    exact (Nat.le_add_right _ _).trans ((hetSlot0Echo_repliesFitOn_iff party net subParty tailBack
      ρ tail κ 0 (cap ⟨κ, 0, []⟩) C [] (fun _ => pure []) s₀ PUnit.unit).mp hfit)
  exact ⟨hetComposeExecCutSource_eligible_dummy party net subParty nq P,
    ⟨hetSlot0EchoEnv_isPPT party net subParty tailBack, trivial,
      adversaryCap_dummy party outer C Z⟩, hno, fun ⟨_, _, hp⟩ => hno hp, fun ⟨_, _, hp⟩ => hno hp,
    fun hR => hno (ReplyCap.of_global _ C hR.routeCorrupt)⟩
end Slot0Echo
end EchoSeparations

/-! ### 7. Inline boundary, non-vacuity, and separation witnesses -/

section BoundaryWitnesses
private abbrev bwBits := WordPort.ofDecoder Decoder.bits Decoder.bits
private abbrev bwUnit := WordPort.ofDecoder Decoder.unit Decoder.unit
private abbrev bwSubOut : Fin 2 → Type := Fin.cases Unit (fun _ => Bool)
private noncomputable abbrev bwSub0 : WordPort (Fin 1 × Unit) (Option Unit) :=
  WordPort.ofDecoder ((Decoder.finite (Fin 1)).pair Decoder.unit) Decoder.unit.option
private noncomputable abbrev bwSubParty :
    (j : Fin 2) → WordPort (Fin 1 × Unit) (Option (bwSubOut j)) :=
  Fin.cases bwSub0 (fun _ => unitPartyPort)
private def bwSilent {ιI : Type} {I : ιI → Type} {O : Type} :
    ℕ → Finset (Fin 1) → Machine I (protocolSpec 1 Unit O Unit Unit) := fun _ _ =>
  ⟨PUnit, pure PUnit.unit, fun q => pure (match q with | .inl _ => none | .inr _ => ())⟩
private abbrev bwRho : HetMultiHybridProtocol 2 1 Unit Bool Unit Unit (fun _ => Unit) bwSubOut :=
  bwSilent
private abbrev bwSigF : (j : Fin 2) → Protocol 1 Unit (bwSubOut j)
    (Fin.cases Unit (fun _ : Fin 1 => Unit) j) (Fin.cases Unit (fun _ : Fin 1 => Unit) j) :=
  singleSlotProto (SubIn := fun _ => Unit) (SubOut := bwSubOut) (bwSilent (O := Unit))
    (fun _ : Fin 1 => bwSilent (O := Bool))
private abbrev bwNqF := singleSlotPort (m := 1) bwUnit (fun _ => bwUnit)
private theorem bwSigF_rb : ∀ j : Fin 2, Machine.IsReplyBounded (bwSigF j) WordInterface.empty
    (WordInterface.protocol (bwSubParty j) (bwNqF j)) :=
  Fin.cases (Machine.isReplyBounded_protocol_of_finite _ WordInterface.empty bwSub0 bwUnit)
    (fun _ => Machine.isReplyBounded_protocol_of_finite _ WordInterface.empty unitPartyPort bwUnit)

-- Boundary `m = 0`: `EmulatesOn` and closed `IsPPT encBool` with zero sessions.
private example (C : Finset (Fin 1)) :
    let sp : (j : Fin 0) → WordPort (Fin 1 × Fin.elim0 j) (Option (Fin.elim0 j)) := fun j => j.elim0
    let nq : (j : Fin 0) → WordPort (Fin.elim0 j) (Fin.elim0 j) := fun j => j.elim0
    let P := composeHetFamily (bwSilent : HetMultiHybridProtocol 0 1 Unit Bool Unit Unit
      Fin.elim0 Fin.elim0) (fun j => j.elim0)
    EmulatesOn unitPartyPort bwBits (hetComposeExecCutSource unitPartyPort bwUnit sp nq bwBits P)
        (hetComposeExecCutTarget unitPartyPort bwUnit sp nq bwBits P) P P ∧
      IsPPT encBool (fun κ z => exec P (dummyAdversary 1 _ _) C (fun _ _ => pure true) κ z) := by
  intro sp nq P
  have hidx : ComputableInPolyTime (fun w => (unitPartyPort.queryDecoder.decode w).1)
      encBits (encFinite (Fin 1)) := by
    rw [show (fun w => (unitPartyPort.queryDecoder.decode w).1) = fun _ => 0 from
      funext fun _ => Subsingleton.elim _ _]
    exact .const 0
  have hρ := isPPTFamily_punit_pure (n := 1) (hetMultiPartyInterface sp)
    (WordInterface.protocol unitPartyPort bwUnit) (fun | .inl _ => none | .inr _ => ())
    (fun | .inl () => fun _ => unitPartyPort.reply none | .inr () => fun _ => bwUnit.reply ())
    (fun | .inl () | .inr () => .const _) (fun | .inl (), _ | .inr (), _ => rfl)
  have hρR := Machine.isReplyBounded_protocol_of_finite (bwSilent (O := Bool))
    (hetMultiPartyInterface sp) unitPartyPort bwUnit
  have hZ : Environment.IsPPT (fun _ _ => pure true : Environment 1 Unit Bool _ _) unitPartyPort
      (hetOuterNetPort unitPartyPort bwUnit sp nq) :=
    (ComputableInPolyTime.const true).isOraclePPTOn.congr fun _ _ _ _ => rfl
  exact ⟨composeHetFamily_execCut_emulatesOn (S := fun j => j.elim0) hidx (fun j => j.elim0)
      hρ hρR (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) bwBits,
    isPPT_exec_composeHetFamily_of_replyBounded hidx (fun j => j.elim0) hρ hρR (fun j => j.elim0)
      (fun j => j.elim0) (Adversary.isPPT_dummyAdversary 1 _) hZ
      (adversaryCap_dummy unitPartyPort _ C _)⟩

-- Heterogeneous `m = 2`: sharp slot-0 threshold (`T` vs `T - 1`) and `ExecCap` half-independence.
private example (κ : ℕ) :
    let tail : (e : Fin 1) → Protocol 1 Unit (bwSubOut e.succ) Unit Unit := fun _ => bwSilent
    let Pfin := composeHetFamily bwRho bwSigF
    let Pecho := composeHetFamily bwRho (singleSlotProto (SubOut := bwSubOut)
      (hetEchoDoubleProto 1 Unit Unit) tail)
    let oF := hetOuterNetPort unitPartyPort bwUnit bwSubParty bwNqF
    let oE := hetOuterNetPort unitPartyPort bwUnit bwSubParty
      (singleSlotPort (m := 1) bwBits (fun _ => bwUnit))
    let Z0 := hetSlot0EchoEnv 1 Unit Bool Unit Unit (fun _ => Unit) bwSubOut
      (fun _ => Unit) (fun _ => Unit)
    let T := 2 ^ (κ + 1) + (2 * (encFinite (Fin (1 + 1)) 0).length + 4)
    ProtocolCap unitPartyPort (bwUnit.hetMultiNet fun j => (bwSubParty j).sum (bwNqF j))
        Pfin (hetEchoDoubleAdv 1 _ _) {0} (hetEchoFeedbackEnv 1 Unit Bool) ∧
      ¬ AdversaryCap unitPartyPort oF bwBits (hetEchoDoubleAdv 1 _ _) {0}
          (hetEchoFeedbackEnv 1 Unit Bool) ∧
      ∀ s, RepliesFitOn (corruptRouter ∅ (Pecho κ ∅)) WordInterface.empty
          (WordInterface.exec unitPartyPort oE) 0 T (fun _ => pure []) (Z0 κ []) s PUnit.unit ∧
        ¬ RepliesFitOn (corruptRouter ∅ (Pecho κ ∅)) WordInterface.empty
          (WordInterface.exec unitPartyPort oE) 0 (T - 1) (fun _ => pure [])
          (Z0 κ []) s PUnit.unit := by
  intro tail Pfin Pecho oF oE Z0 T
  have hρR := Machine.isReplyBounded_protocol_of_finite bwRho (hetMultiPartyInterface bwSubParty)
    unitPartyPort bwUnit
  have hpc : ProtocolCap unitPartyPort (bwUnit.hetMultiNet fun j => (bwSubParty j).sum (bwNqF j))
      Pfin (hetEchoDoubleAdv 1 _ _) {0} (hetEchoFeedbackEnv 1 Unit Bool) :=
    ReplyCap.of_global _ {0} (hρR.composeHetFamily bwSigF_rb).routeCorrupt
  rcases hetCompose_echoDoubling_separation unitPartyPort bwUnit bwSubParty bwNqF bwNqF Pfin Pfin
    (fun _ => dummyAdversary 1 _ _) {0} with ⟨_, ⟨hZ, _⟩, hno, _⟩
  have ht (L s) := hetSlot0Echo_repliesFitOn_iff unitPartyPort bwUnit bwSubParty (fun _ => bwUnit)
    bwRho tail κ 0 L ∅ [] (fun _ => pure []) s PUnit.unit
  exact ⟨hpc, fun ha => hno ⟨hZ, ha, hpc⟩, fun s => ⟨(ht T s).mpr le_rfl, fun h =>
    Nat.not_le_of_lt (Nat.sub_lt (Nat.add_pos_right _ (Nat.succ_pos _)) Nat.one_pos)
      ((ht (T - 1) s).mp h)⟩⟩

-- Heterogeneous `m = 2` `RuntimeBudget` non-vacuity under scaling sampler `k ↦ pure (encUnary k)`.
private example (C : Finset (Fin 1)) :
    let outer := hetOuterNetPort unitPartyPort bwUnit bwSubParty bwNqF
    ∃ fl : ℕ → ℕ, ∃ b : ℕ → RuntimeBudget, RuntimeBudget.IsPolynomial b ∧ ∀ κ,
      (ConcreteProfile.ofRuntime unitPartyPort outer (hetComposeExecCutTarget unitPartyPort bwUnit
        bwSubParty bwNqF outer (composeHetFamily bwRho bwSigF)) fl).tester κ (b κ)
        (compSim (hetMultiHybridSim fun _ => dummyAdversary 1 _ _) (dummyAdversary 1 _ _)) C
        (fun _ _ => pure true) (fun k => pure (encUnary k)) := by
  intro outer
  have hρR := Machine.isReplyBounded_protocol_of_finite bwRho (hetMultiPartyInterface bwSubParty)
    unitPartyPort bwUnit
  obtain ⟨f0, hf0, h0W⟩ := (bwSigF_rb 0).exists_repliesWithin (.const 0)
  obtain ⟨f1, hf1, h1W⟩ := (bwSigF_rb 1).exists_repliesWithin (.const 0)
  obtain ⟨rC, hrC, hρW⟩ := hρR.exists_repliesWithin (((hf0.add hf1).add (.const _)).add (.const 1))
  have hσW : ∀ j : Fin 2, Machine.RepliesWithin (bwSigF j) WordInterface.empty
      (WordInterface.protocol (bwSubParty j) (bwNqF j)) (fun _ => 0) (fun κ => f0 κ + f1 κ) :=
    Fin.cases (h0W.mono fun _ => Nat.le_add_right _ _)
      (fun _ => h1W.mono fun _ => Nat.le_add_left _ _)
  let cC := hetComposeReplyCap unitPartyPort bwSubParty rC (fun κ => f0 κ + f1 κ)
  have hcP : PolynomiallyBounded cC :=
    ((((hrC.add (hf0.add hf1)).add (.const _)).add (.const _)).add (.const _)).add (.const 3)
  have hσb : ∀ j κ S, (bwSigF j κ S).IsBounded 0 := fun j _ _ => by
    cases j using Fin.cases <;>
      exact ⟨.pure _ 0, fun | .inl _, _ => .pure _ 0 | .inr _, _ => .pure _ 0⟩
  have hw := composeHetFamily_execCut_concreteWitness_runtime (qD := fun _ => 1) (qA := fun _ => 1)
    (ε := fun _ _ _ => 0) hρR bwSigF_rb (fun _ => Adversary.isPPT_dummyAdversary 1 _)
    (fun _ => Machine.isReplyBounded_id _)
    (fun _ _ => ⟨.pure _ 0, fun | .inl _, _ => .pure _ 0 | .inr _, _ => .pure _ 0⟩) hσb hσb
    (fun _ κ S => (dummyAdversary_polyBounded 1 _ _ κ S).mono (by simp)) hρW hσW hσW
    (fun _ => Machine.repliesWithin_id _ cC) (fun _ => max_le (Nat.le_add_right _ 5) le_rfl)
    (fun _ => Nat.le_add_right _ 5) (fun _ => le_rfl)
    (fun _ _ _ _ _ => by simp [ucDummyGame, ucGame])
    (hetComposeExecCutRuntimeSource_adversary_dummy unitPartyPort bwUnit bwSubParty bwNqF _
      (fun _ => le_rfl) fun _ => le_rfl)
  have hZ : Environment.IsPPT (fun _ _ => pure true : Environment 1 Unit Bool _ _) unitPartyPort
      outer := (ComputableInPolyTime.const true).isOraclePPTOn.congr fun _ _ _ _ => rfl
  obtain ⟨b, hbp, hrc, hwr⟩ := exists_polyRuntimeSchedule hZ
    (show ComputableInPolyTime (fun k : ℕ => encUnary k) encUnary encBits by polytime).isPPTOn
    (fun κ => cC κ + 5) (hcP.add (.const 5))
  exact ⟨_, b, hbp, fun κ => hw.carry κ (b κ) C _ _ ⟨⟨adversaryCap_dummy unitPartyPort outer C _,
    ReplyCap.of_global _ C (hρR.composeHetFamily bwSigF_rb).routeCorrupt⟩, hrc κ, hwr κ⟩⟩
end BoundaryWitnesses

end Cslib.Crypto.Protocols.UC
