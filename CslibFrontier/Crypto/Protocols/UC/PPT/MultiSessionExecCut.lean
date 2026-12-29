/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.MultiSessionConcrete
public import CslibFrontier.Crypto.Protocols.UC.MultiSessionPorts
public import CslibFrontier.Crypto.Protocols.UC.PPT.ExecCutShared
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
public import CslibFrontier.Crypto.Protocols.UC.PPT.ReplyCaps
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.HetMultiSession.Execution
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.MultiSessionSim
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyAdversary
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Languages.Probabilistic.ZeroCoin
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution-capped homogeneous multi-session UC composition (`Profile.execCut`)

Lifts fixed-arity homogeneous-interface `m`-session UC composition (`composeFamily`,
`composeMulti`, `multiHybridSim`, and `absorbMultiHybrid` over `WordPort.multiNet`) to
`Computational.Profile.execCut` for every fixed `m : ℕ`, including `m = 0` (#6043, #10521).

All declarations are original library infrastructure in the fixed-`n`-party, fixed-`Fin m`-session
(depth-1), static-corruption, pull-based, uniform strict-PPT word-port UC model, with uniform
strict-PPT auxiliary-input samplers in `Computational.Close`. No equivalence to Canetti's ITM UC
theorem ([Canetti2020], Theorem 22) is claimed. `multiComposeExecCutSource` retains
`AdversaryRequestCostBounded` (#5293, without steadiness or `PolyBounded` clauses) and the
composition theorems assume global `Machine.IsReplyBounded` on components (non-reply-bounded
`SteadyAdversaryAdmissible` composition is left to a follow-up leaf).
`multiComposeExecCutRuntimeSource` fixes explicit adversary call and reply-cap schedules (#5285).

## Main definitions

* `Cslib.Crypto.Protocols.UC.multiOuterNetPort`,
  `Cslib.Crypto.Protocols.UC.multiSessionHopEnv`: routed network port and single-hop environment.
* `Cslib.Crypto.Protocols.UC.multiComposeExecCutTarget`,
  `Cslib.Crypto.Protocols.UC.multiComposeExecCutSource`,
  `Cslib.Crypto.Protocols.UC.multiComposeExecCutRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.multiComposeExecCutRuntimeTarget`: asymptotic and `RuntimeBudget`
  `Profile.execCut` profiles for `composeFamily` (and `composeMulti`).

## Main results

* Admission: `Cslib.Crypto.Protocols.UC.multiComposeExecCutSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.multiComposeExecCutRuntimeSource_adversary_dummy`.
* Reply-bound, PPT, and cap transfer:
  `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.multiHybridWrap`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.composeFamily`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.multiHybridSim`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_multiHybridSim_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_composeFamily_compSim_of_replyBounded`.
* Hop reductions and composition: `Cslib.Crypto.Protocols.UC.absorbMultiHybrid_isPPT_of_reachable`,
  `Cslib.Crypto.Protocols.UC.multiSessionHopEnv_isPPT_of_replyBounded`,
  `Cslib.Crypto.Protocols.UC.composeFamily_execCut_witness_of_dummy`,
  `Cslib.Crypto.Protocols.UC.composeFamily_execCut_concreteWitness_runtime`,
  `Cslib.Crypto.Protocols.UC.composeFamily_execCut_emulatesOn_of_calls`,
  `Cslib.Crypto.Protocols.UC.composeFamily_execCut_dummyWitness`,
  `Cslib.Crypto.Protocols.UC.composeFamily_execCut_emulatesOn`,
  `Cslib.Crypto.Protocols.UC.composeFamily_zero_boundedEmulation`.
* Closed output laws: `Cslib.Crypto.Protocols.UC.isPPT_exec_composeFamily_of_cuts`,
  `Cslib.Crypto.Protocols.UC.isPPT_exec_composeFamily_of_replyBounded`.
* Sharp separations: `Cslib.Crypto.Protocols.UC.multiCompose_adversaryCap_echoDoubling_separation`,
  `Cslib.Crypto.Protocols.UC.multiCompose_protocolCap_echoDoubling_separation`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 6.1–6.3.
* [C. Brzuska et al., *State Separation for Code-Based Game-Playing Proofs*][BrzuskaDFKK2018].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], §§3.1, 3.11.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Computational
open scoped NNReal

/-! ### Ports, hop environment, `Profile.execCut` profiles, and dummy admission -/

section Profiles

variable {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR NQ₁ NR₁ NQ₂ NR₂ Q R : Type}
  (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
  (sub : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR)
  (control : WordPort Q R) (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
  (σ : Fin m → Protocol n SubIn SubOut NQ NR)

/-- Full routed network port for `composeFamily` over `WordPort.multiNet` (all `m : ℕ`). -/
abbrev multiOuterNetPort (m : ℕ) :
    WordPort (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR)) :=
  WordPort.sum party (WordPort.multiNet m raw (WordPort.sum sub subNet))

/-- Single-hop reduction environment for session `j₀ : Fin m` of untagged `composeFamily`. -/
@[expose] def multiSessionHopEnv (C : Finset (Fin n))
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (π : Fin m → Protocol n SubIn SubOut NQ₁ NR₁) (φ : Fin m → Protocol n SubIn SubOut NQ₂ NR₂)
    (S : (j : Fin m) → Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (Z : Environment n In Out (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))) (j₀ : Fin m) :
    Environment n SubIn SubOut (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁) :=
  fun κ z => SSP.hybridDistinguisherDep (fun j => corruptRouter C (π j κ C))
    (fun j => execMachine (φ j) (S j) κ C) (absorbMultiHybrid C ρ Z κ z) j₀

/-- Canonical `Profile.execCut` profile for `composeFamily ρ σ` over `WordPort.multiNet`. -/
@[expose] def multiComposeExecCutTarget :
    Profile n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) Q R :=
  Profile.execCut party (WordPort.multiNet m raw (WordPort.sum sub subNet)) control
    (composeFamily ρ σ)

/-- Execution-capped source profile restricting adversaries to `AdversaryRequestCostBounded`. -/
@[expose] def multiComposeExecCutSource :
    Profile n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) Q R :=
  { multiComposeExecCutTarget party raw sub subNet control ρ σ with
    adversary := AdversaryRequestCostBounded (multiOuterNetPort party raw sub subNet m) control }

/-- `RuntimeBudget` `Profile.execCut` source profile with schedules `qA`, `netCap`, `minCap`. -/
@[expose] def multiComposeExecCutRuntimeSource (qA netCap minCap : ℕ → ℕ) :
    ConcreteProfile n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) Q R RuntimeBudget :=
  let net := multiOuterNetPort party raw sub subNet m
  ConcreteProfile.ofRuntime party control
    { multiComposeExecCutTarget party raw sub subNet control ρ σ with
      adversary := fun A => AdversaryRequestCostBounded net control A ∧
        (∀ κ C, (A κ C).IsBounded (qA κ)) ∧
        Machine.RepliesWithin A (WordInterface.net net) (WordInterface.net control) netCap minCap }
    minCap

/-- `RuntimeBudget`-indexed `Profile.execCut` target profile with simulator call schedule `qS`. -/
@[expose] def multiComposeExecCutRuntimeTarget (qS minCap : ℕ → ℕ) :
    ConcreteProfile n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) Q R RuntimeBudget :=
  ConcreteProfile.ofRuntime party control
    { multiComposeExecCutTarget party raw sub subNet control ρ σ with
      adversary := fun S => ∀ κ C, (S κ C).IsBounded (qS κ) } minCap

/-- `dummyAdversary` is unconditionally eligible in `multiComposeExecCutSource`. -/
theorem multiComposeExecCutSource_eligible_dummy :
    (multiComposeExecCutSource party raw sub subNet (multiOuterNetPort party raw sub subNet m)
      ρ σ).Eligible (multiOuterNetPort party raw sub subNet m) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, adversaryRequestCostBounded_dummyAdversary n _⟩

/-- `dummyAdversary` is admitted when `1 ≤ qA κ` and `netCap κ ≤ minCap κ`. -/
theorem multiComposeExecCutRuntimeSource_adversary_dummy {qA netCap minCap : ℕ → ℕ}
    (hq : ∀ κ, 1 ≤ qA κ) (hcap : ∀ κ, netCap κ ≤ minCap κ) :
    (multiComposeExecCutRuntimeSource party raw sub subNet
      (multiOuterNetPort party raw sub subNet m) ρ σ qA netCap minCap).adversary
      (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, adversaryRequestCostBounded_dummyAdversary n _,
    fun κ C => (by simpa only [Polynomial.eval_one] using
      dummyAdversary_polyBounded n _ _ κ C : (dummyAdversary n _ _ κ C).IsBounded 1).mono (hq κ),
    (Machine.repliesWithin_id _ netCap).mono hcap⟩

end Profiles

/-! ### Reply-bound, strict-PPT, cap, and request-cost closure -/

section Core

variable {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR NQ₁ NR₁ NQ₂ NR₂ Q R : Type}
  {party : WordPort (Fin n × In) (Option Out)} {raw : WordPort NetQ NetR}
  {sub : WordPort (Fin n × SubIn) (Option SubOut)}
  {subNet : WordPort NQ NR} {subNet₁ : WordPort NQ₁ NR₁} {subNet₂ : WordPort NQ₂ NR₂}
  {control : WordPort Q R} {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
  {σ : Fin m → Protocol n SubIn SubOut NQ NR}
  {π : Fin m → Protocol n SubIn SubOut NQ₁ NR₁} {φ : Fin m → Protocol n SubIn SubOut NQ₂ NR₂}
  {S : (j : Fin m) → Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
    (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
  {A : ExecAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
    (NetR ⊕ RoutedNetR SubOut NR) Q R}
  {A₁ : ExecAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ₁))
    (NetR ⊕ RoutedNetR SubOut NR₁) Q R}
  {Z₀ : Environment n In Out (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ)))
    (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))}
  {Z₁ : Environment n In Out (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ₁)))
    (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))}
  {pf : Fin m → Profile n SubIn SubOut NQ₂ NR₂
    (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)}
  {C : Finset (Fin n)} {Z : Environment n In Out Q R}
  (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
    encBits (encFinite (Fin n)))
  (hρ : ρ.IsPPT party raw (fun _ => sub))
  (hρR : Machine.IsReplyBounded ρ (hetMultiPartyInterface fun _ : Fin m => sub)
    (WordInterface.protocol party raw))
  (hσ : ∀ j, (σ j).IsPPT sub subNet)
  (hσR : ∀ j, Machine.IsReplyBounded (σ j) WordInterface.empty
    (WordInterface.protocol sub subNet))
  (hπ : ∀ j : Fin m, 0 < j.val → (π j).IsPPT sub subNet₁)
  (hπR : ∀ j, Machine.IsReplyBounded (π j) WordInterface.empty
    (WordInterface.protocol sub subNet₁))
  (hφ : ∀ j : Fin m, j.val + 1 < m → (φ j).IsPPT sub subNet₂)
  (hφR : ∀ j, Machine.IsReplyBounded (φ j) WordInterface.empty
    (WordInterface.protocol sub subNet₂))
  (hS : ∀ j, (S j).IsPPT (WordPort.sum sub subNet₂) (WordPort.sum sub subNet₁))
  (hSR : ∀ j, Machine.IsReplyBounded (S j) (WordInterface.net (WordPort.sum sub subNet₂))
    (WordInterface.net (WordPort.sum sub subNet₁)))

private theorem support_lowerWith_liftMultiParty {α : Type} (b : ℕ)
    (prog : ProbOracleComp (multiPartySpec m n SubIn SubOut) α) :
    OracleComp.support (ProbOracleComp.lowerWith
      (SSP.depSessionInterface fun _ : Fin m => WordInterface.exec sub subNet) b
      (liftMultiParty (NQ := NQ) (NR := NR) prog)) ⊆
      OracleComp.support (ProbOracleComp.lowerWith
        (hetMultiPartyInterface fun _ : Fin m => sub) b prog) := by
  induction prog using ProbOracleComp.induction with
  | pure _ => simp [liftMultiParty_pure]
  | sample_bind _ _ ih =>
    rw [liftMultiParty, liftHetMultiParty_bind, liftHetMultiParty_sample,
      ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_bind,
      ProbOracleComp.lowerWith_sample, ProbOracleComp.lowerWith_sample]
    intro x hx
    obtain ⟨u, hu, hxu⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
    exact OracleComp.mem_supportWith_bind_iff.mpr ⟨u, hu, ih u hxu⟩
  | query_bind c _ ih =>
    have hq : liftHetMultiParty (NQ := fun _ : Fin m => NQ) (NR := fun _ : Fin m => NR)
        (ProbOracleComp.query c) = ProbOracleComp.query
          (spec := hetSessionSpec n (fun _ => SubIn) (fun _ => SubOut)
            (fun _ => NQ) (fun _ => NR)) ⟨c.session, .inl (c.party, c.input)⟩ :=
      liftHetMultiParty_query_inr c
    rw [liftMultiParty, liftHetMultiParty_bind, ProbOracleComp.lowerWith_bind,
      ProbOracleComp.lowerWith_bind]
    intro x hx
    obtain ⟨r, hr, hxr⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
    have hr' := Eq.mp (congrArg (fun t => r ∈ OracleComp.support
      (ProbOracleComp.lowerWith (SSP.depSessionInterface fun _ : Fin m =>
        WordInterface.exec sub subNet) b t)) hq) hr
    obtain ⟨u, hu, rfl⟩ := WordInterface.exists_word_of_mem_support_lowerWith_query _ b _ hr'
    refine OracleComp.mem_supportWith_bind_iff.mpr ⟨_, ?_, ih _ hxr⟩
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      Functor.map_map]
    refine OracleComp.mem_supportWith_map_iff.mpr
      ⟨u, by simp [ProbOracleComp.supportWith_query], ?_⟩
    rw [List.take_of_length_le hu]
    rfl

private theorem support_lowerWith_liftPkgMultiSubNet {α : Type} (j : Fin m) (b : ℕ)
    (prog : ProbOracleComp (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)) α) :
    OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (multiOuterNetPort party raw sub subNet m)) b
      (liftPkgMultiSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (multiReplyPkg m SubOut NR) j prog)) ⊆
      OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (WordPort.sum sub subNet))
        (b + ((WordPort.sum sub subNet).reply (.inl none)).length) prog) := by
  let sp := netSpec (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ)))
    (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))
  let h : RoutedNetQ n SubIn NQ → ProbOracleComp sp (RoutedNetR SubOut NR) :=
    fun q => pkgSubReply (multiReplyPkg m SubOut NR) j <$>
      ProbOracleComp.query (spec := sp) (.inr (.sub j q))
  have hsim : liftPkgMultiSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (multiReplyPkg m SubOut NR) j prog = ProbOracleComp.simulate h prog :=
    (OracleComp.substitute_eq_interpret _ prog).symm
  rw [hsim, ProbOracleComp.lowerWith, ProbOracleComp.lowerWith, ProbOracleComp.simulate_simulate,
    ProbOracleComp.simulate, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
    OracleComp.substitute_eq_interpret, OracleComp.support, OracleComp.support,
    OracleComp.supportWith_interpret, OracleComp.supportWith_interpret]
  refine OracleComp.supportWith_mono (fun | .inl _ => subset_rfl | .inr q => ?_) prog
  intro v hv
  simp only [h, OracleComp.sumHandler, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
    WordInterface.lowerQuery, Functor.map_map, OracleComp.mem_supportWith_map_iff,
    ProbOracleComp.supportWith_query, Set.mem_univ, true_and] at hv ⊢
  obtain ⟨w, rfl⟩ := hv
  refine ⟨(subNetPortMap party raw sub subNet).replyMap () (List.take b w), ?_⟩
  rw [List.take_of_length_le (subNetPortMap_reply_fit party raw sub subNet b () w)]
  refine ((subNetPortMap party raw sub subNet).decodeReply_replyMap q (List.take b w)).trans ?_
  rcases List.take b w with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> rfl

include hρR in
/-- `multiHybridWrap` preserves `Machine.IsReplyBounded` over `WordPort.multiNet` (all `m`). -/
theorem Machine.IsReplyBounded.multiHybridWrap (subNet : WordPort NQ NR) :
    Machine.IsReplyBounded (fun κ C => UC.multiHybridWrap (NQ := NQ) (NR := NR) (ρ κ C))
      (SSP.depSessionInterface fun _ : Fin m => WordInterface.exec sub subNet)
      (WordInterface.protocol party (WordPort.multiNet m raw subNet)) := by
  let iIn := SSP.depSessionInterface fun _ : Fin m => WordInterface.exec sub subNet
  obtain ⟨bρ, hbρ, hleρ⟩ := hρR
  obtain ⟨bIn, hbIn, hleIn⟩ := iIn.exists_polyBounded_reply_take (n := n)
  refine ⟨fun p => bρ p + bIn p + 1, by growth_poly [hbρ, hbIn],
    fun p q (s : (ρ p.secParam p.corrupted).State) x hx => ?_⟩
  have hlm : ∀ {α β : Type} (f : α → β)
      (t : ProbOracleComp (SSP.depSessionSpec fun _ : Fin m => execSpec n SubIn SubOut NQ NR) α)
      (z : β), z ∈ OracleComp.support (ProbOracleComp.lowerWith iIn p.replyBound (f <$> t)) →
      ∃ y ∈ OracleComp.support (ProbOracleComp.lowerWith iIn p.replyBound t), f y = z := by
    intro _ _ _ _ _ hz
    rw [ProbOracleComp.lowerWith_map] at hz
    exact OracleComp.mem_supportWith_map_iff.mp hz
  rcases q with pq | (oq | ⟨j, sq⟩)
  · exact (hleρ p (.inl pq) s x (support_lowerWith_liftMultiParty _ _ hx)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  · obtain ⟨y, hy, rfl⟩ := hlm _ _ x (Eq.mp (congrArg (fun t => x ∈ OracleComp.support
        (ProbOracleComp.lowerWith iIn p.replyBound t))
        (multiHybridWrap_handle_inr_outer (NQ := NQ) (NR := NR) (ρ p.secParam p.corrupted) oq s))
      hx)
    exact Nat.succ_le_succ ((hleρ p (.inr oq) s y
      (support_lowerWith_liftMultiParty _ _ hy)).trans (Nat.le_add_right _ _))
  · obtain ⟨r, hr, rfl⟩ := hlm _ _ x (Eq.mp (congrArg (fun t => x ∈ OracleComp.support
        (ProbOracleComp.lowerWith iIn p.replyBound t))
        (multiHybridWrap_handle_inr_sub (NR := NR) (ρ p.secParam p.corrupted) j sq s)) hx)
    obtain ⟨u, hu, rfl⟩ := iIn.exists_word_of_mem_support_lowerWith_query p.replyBound _ hr
    have h1 := hleIn p ⟨j, .inr sq⟩ u
    rw [List.take_of_length_le hu] at h1
    exact Nat.succ_le_succ (h1.trans (Nat.le_add_left _ _))

include hρR hσR in
/-- `composeFamily` preserves `Machine.IsReplyBounded` over `WordPort.multiNet` (all `m`). -/
theorem Machine.IsReplyBounded.composeFamily :
    Machine.IsReplyBounded (UC.composeFamily ρ σ) WordInterface.empty
      (WordInterface.protocol party (WordPort.multiNet m raw (WordPort.sum sub subNet))) :=
  (hρR.multiHybridWrap (WordPort.sum sub subNet)).comp
    (Machine.IsReplyBounded.parFinDep fun j => (hσR j).routeCorrupt)

include hSR in
/-- `multiHybridSim` preserves `Machine.IsReplyBounded` over `WordPort.multiNet` (all `m`). -/
theorem Machine.IsReplyBounded.multiHybridSim
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR) :
    Machine.IsReplyBounded
      (UC.multiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
      (WordInterface.net (multiOuterNetPort party raw sub subNet₂ m))
      (WordInterface.net (multiOuterNetPort party raw sub subNet₁ m)) := by
  let c₀ := ((WordPort.sum sub subNet₂).reply (.inl none)).length
  let net₂ := multiOuterNetPort party raw sub subNet₂ m
  choose bS hbS hleS using hSR
  obtain ⟨bOut, hbOut, hleOut⟩ := (WordInterface.net net₂).exists_polyBounded_reply_take (n := n)
  have hshift : ComputableInPolyTime (fun p : PPTParam n => p.withCap (p.replyBound + c₀))
      (encPPTParam n) (encPPTParam n) := by realize_ppt [PPTParam.withCap]
  have hsum := PolyBounded.sum (Finset.univ : Finset (Fin m)) fun j _ =>
    (hbS j).comp hshift.polyBounded_length
  refine ⟨fun p => (∑ j : Fin m, bS j (p.withCap (p.replyBound + c₀))) + 2 +
      (bOut p + ((party.reply none).length + 1)), by growth_poly [hsum, hbOut],
    fun p q (s : ∀ j, (S j p.secParam p.corrupted).State) y hy => ?_⟩
  have hpass : ∀ q₂, y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net net₂)
      p.replyBound ((StateT.lift (outerReply <$> ProbOracleComp.query q₂)).run s)) →
      ((multiOuterNetPort party raw sub subNet₁ m).reply y.1).length ≤
        bOut p + ((party.reply none).length + 1) := fun q₂ hq => by
    rw [StateT.run_lift_map, ProbOracleComp.lowerWith_map] at hq
    obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hq
    obtain ⟨u, hu, rfl⟩ := (WordInterface.net net₂).exists_word_of_mem_support_lowerWith_query
      p.replyBound q₂ hr
    have h1 := hleOut p q₂ u
    rw [List.take_of_length_le hu] at h1
    have hout : ∀ r : RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂),
        ((multiOuterNetPort party raw sub subNet₁ m).reply
          (outerReply (OuterR₁ := RoutedNetR SubOut NR₁) r)).length ≤
          (net₂.reply r).length + ((party.reply none).length + 1) := fun
      | .inl _ | .inr (.inl _) => Nat.le_add_right _ _
      | .inr (.inr _) => Nat.le_add_left _ _
    exact (hout _).trans (Nat.add_le_add_right h1 _)
  rcases q with pq | (oq | ⟨j, sq⟩)
  · exact (hpass (.inl pq) hy).trans (Nat.le_add_left _ _)
  · exact (hpass (.inr (.outer oq)) hy).trans (Nat.le_add_left _ _)
  · dsimp only [UC.multiHybridSim, pkgMultiHybridSim, pkgMultiHybridSimMachine, StateT.run] at hy
    have hz := support_lowerWith_liftPkgMultiSubNet (party := party) (raw := raw) (sub := sub)
      (subNet := subNet₂) j p.replyBound _ hy
    rw [ProbOracleComp.lowerWith_map] at hz
    obtain ⟨z, hz', rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
    have h1 := (hleS j (p.withCap (p.replyBound + c₀)) sq (s j) z hz').trans
      (Finset.single_le_sum (f := fun k : Fin m => bS k (p.withCap (p.replyBound + c₀)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    exact (Nat.add_le_add_right h1 2).trans (Nat.le_add_right _ _)

include hρ in
private theorem isPPT_multiHybridWrap (subNet : WordPort NQ NR) :
    Machine.IsPPTFamily (fun κ C => multiHybridWrap (NQ := NQ) (NR := NR) (ρ κ C))
      (SSP.depSessionInterface fun _ : Fin m => WordInterface.exec sub subNet)
      (WordInterface.protocol party (WordPort.multiNet m raw subNet)) :=
  let ⟨cert⟩ := hρ
  ⟨multiHybridWrapCert subNet (WordPort.multiNet m raw subNet) cert (fun _ => rfl) (fun _ => rfl)
    (WordPort.multiNet_decode m raw subNet)⟩

include hS hSR in
/-- Strict-PPT closure of `compSim (multiHybridSim S) A₁` for reply-bounded `S j`. -/
theorem isPPT_compSim_multiHybridSim_of_cost
    (hA : A₁.IsPPT (multiOuterNetPort party raw sub subNet₁ m) control)
    (hAcost : AdversaryRequestCostBounded (multiOuterNetPort party raw sub subNet₁ m) control A₁) :
    (compSim (multiHybridSim S) A₁).IsPPT (multiOuterNetPort party raw sub subNet₂ m) control :=
  let ⟨b, hb, hs⟩ := hAcost
  hA.comp_of_replyBounded_cost (Adversary.IsPPT.multiHybridSim party raw hS)
    (Machine.IsReplyBounded.multiHybridSim hSR party raw) b hb fun p req s => hs p req.2 s

include hρR hφR hSR in
/-- Transfer `AdversaryCap` on `A₁` into ideal-side `ExecCap` under global reply bounds. -/
theorem execCap_composeFamily_compSim_of_replyBounded
    (hcapA : AdversaryCap party (multiOuterNetPort party raw sub subNet₁ m) control A₁ C Z) :
    ExecCap party (WordPort.multiNet m raw (WordPort.sum sub subNet₂)) control
      (composeFamily ρ φ) (compSim (multiHybridSim S) A₁) C Z :=
  ⟨adversaryCap_compSim (Machine.IsReplyBounded.multiHybridSim hSR party raw) hcapA,
    ReplyCap.of_global _ C (hρR.composeFamily hφR).routeCorrupt⟩

/-! ### Strict-PPT hop reductions and hybrid closeness -/

include hparty hρ in
/-- Absorbing a strict-PPT `ρ` preserves strict PPT under a reachable `ReplyCap`. -/
theorem absorbMultiHybrid_isPPT_of_reachable (C : Finset (Fin n))
    (hZ : Z₀.IsPPT party (multiOuterNetPort party raw sub subNet m))
    (hcap : ReplyCap (fun κ set => routeCorrupt set (multiHybridWrap (ρ κ set)))
      (SSP.depSessionInterface fun _ : Fin m => WordInterface.exec sub (WordPort.sum sub subNet))
      party (multiOuterNetPort party raw sub subNet m) C Z₀) :
    SSP.Distinguisher.IsPPT (absorbMultiHybrid C ρ Z₀)
      (SSP.depSessionInterface fun _ : Fin m =>
        WordInterface.exec sub (WordPort.sum sub subNet)) :=
  let ⟨cap, hcapP, hfit⟩ := hcap
  Machine.isOraclePPTOn_lowerWith_link_of_reachable hZ
    ((isPPT_multiHybridWrap hρ (WordPort.sum sub subNet)).routeCorrupt hparty) C cap hcapP hfit

include hparty hρ hρR in
/-- Strict-PPT witness for `multiSessionHopEnv` under global reply bounds (only `j ≠ j₀`), with
subroutine party-index extraction needed only when some session follows `j₀`. -/
theorem multiSessionHopEnv_isPPT_of_replyBounded (C : Finset (Fin n)) (j₀ : Fin m)
    (hsub : j₀.val + 1 < m → ComputableInPolyTime (fun w => (sub.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hZ : Z₁.IsPPT party (multiOuterNetPort party raw sub subNet₁ m))
    (hπ' : ∀ j, j₀ < j → (π j).IsPPT sub subNet₁)
    (hπR' : ∀ j, j₀ < j → Machine.IsReplyBounded (π j) WordInterface.empty
      (WordInterface.protocol sub subNet₁))
    (hφS : ∀ j, j < j₀ → SSP.Package.IsPPT (fun κ => execMachine (φ j) (S j) κ C)
      WordInterface.empty (WordInterface.exec sub (WordPort.sum sub subNet₁)))
    (hφSR : ∀ j, j < j₀ → SSP.Package.IsReplyBounded (fun κ => execMachine (φ j) (S j) κ C)
      WordInterface.empty (WordInterface.exec sub (WordPort.sum sub subNet₁))) :
    (multiSessionHopEnv C ρ π φ S Z₁ j₀).IsPPT sub (WordPort.sum sub subNet₁) :=
  SSP.isPPT_hybridDistinguisherDep
    (iE := fun _ : Fin m => WordInterface.exec sub (WordPort.sum sub subNet₁)) j₀
    (fun j hj => ((hπ' j hj).corruptRouter
      (hsub (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj) j.isLt))).toPackage C)
    (fun j hj => (hπR' j hj).routeCorrupt.toPackage C) hφS hφSR
    (absorbMultiHybrid_isPPT_of_reachable hparty hρ C hZ
      (ReplyCap.of_global Z₁ C (hρR.multiHybridWrap (WordPort.sum sub subNet₁)).routeCorrupt))

private theorem close_composeFamily_dummy_of_hops
    (h : ∀ j : Fin m, Close
      (exec (π j) (dummyAdversary n _ _) C (multiSessionHopEnv C ρ π φ S Z₁ j))
      (exec (φ j) (S j) C (multiSessionHopEnv C ρ π φ S Z₁ j))) :
    Close (exec (composeFamily ρ π) (dummyAdversary n _ _) C Z₁)
      (exec (composeFamily ρ φ) (multiHybridSim S) C Z₁) :=
  (Close.of_eval_eq fun _ _ => by
      rw [exec_composeFamily_dummy]
      rfl).trans
    ((Close.parFinDep (real := fun j κ => corruptRouter C (π j κ C))
      (ideal := fun j κ => execMachine (φ j) (S j) κ C)
      (A := absorbMultiHybrid C ρ Z₁) fun j =>
        (Close.of_eval_eq fun _ _ => by
          rw [exec_dummyAdversary]
          rfl).trans (h j)).trans
      (Close.of_eval_eq fun _ _ => by rw [eval_exec_composeFamily_multiHybridSim]))

/-! ### Concrete and asymptotic `Profile.execCut` composition -/

include hSR in
/-- Lift a `Profile.execCut` dummy witness to any `multiComposeExecCutSource`-eligible `A₁`. -/
theorem composeFamily_execCut_witness_of_dummy
    (w : Witness party (multiOuterNetPort party raw sub subNet₁ m)
      (multiComposeExecCutTarget party raw sub subNet₁
        (multiOuterNetPort party raw sub subNet₁ m) ρ π)
      (multiComposeExecCutTarget party raw sub subNet₂
        (multiOuterNetPort party raw sub subNet₁ m) ρ φ)
      (composeFamily ρ π) (composeFamily ρ φ) (dummyAdversary n _ _) (multiHybridSim S))
    (hA : (multiComposeExecCutSource party raw sub subNet₁ control ρ π).Eligible control A₁) :
    Witness party control (multiComposeExecCutSource party raw sub subNet₁ control ρ π)
      (multiComposeExecCutTarget party raw sub subNet₂ control ρ φ)
      (composeFamily ρ π) (composeFamily ρ φ) A₁ (compSim (multiHybridSim S) A₁) :=
  let ⟨b, hb, hs⟩ := hA.2
  have hDR := Machine.IsReplyBounded.multiHybridSim hSR party raw
  w.of_dummy_execCut hDR hA.1 (hA.1.comp_of_replyBounded_cost w.eligible.1 hDR b hb
    fun p req s => hs p req.2 s) (fun _ _ h => h) fun _ _ h => h

section Runtime

variable {qρ qπ qφ qD : ℕ → ℕ} {ε : Fin m → ℕ → ℕ → ℝ≥0}
  (hρB : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) (hπB : ∀ j κ C, (π j κ C).IsBounded (qπ κ))
  (hφB : ∀ j κ C, (φ j κ C).IsBounded (qφ κ)) (hSB : ∀ j κ C, (S j κ C).IsBounded (qD κ))
  (hInd : ∀ j, Game.IndistinguishableWithin (ucDummyGame (π j)) (ucGame (φ j) (S j))
    ucWithinCalls (ε j))

include hρR hπR hφR hS hSR hρB hπB hφB hSB hInd in
/-- Concrete `RuntimeBudget` `Profile.execCut` witness lifting
`composeFamily_indistinguishableWithin`, with one `PolynomiallyBounded` `netCap` fixed upfront. -/
theorem composeFamily_execCut_concreteWitness_runtime :
    ∃ netCap : ℕ → ℕ, PolynomiallyBounded netCap ∧
      ∀ {Q R : Type} (control : WordPort Q R) (qA minCap : ℕ → ℕ),
        (∀ κ, netCap κ ≤ minCap κ) → ∀ A,
        (multiComposeExecCutRuntimeSource party raw sub subNet₁ control ρ π qA netCap
          minCap).adversary A →
        ConcreteWitness
          (multiComposeExecCutRuntimeSource party raw sub subNet₁ control ρ π qA netCap minCap)
          (multiComposeExecCutRuntimeTarget party raw sub subNet₂ control ρ φ
            (fun κ => ucCompSimBound (ucMultiSimBound m (qD κ)) (qA κ)) minCap)
          (composeFamily ρ π) (composeFamily ρ φ) A (compSim (multiHybridSim S) A) (fun _ b => b)
          (fun κ b => ∑ j : Fin m, ε j κ (ucSessionHopBound m
            (ucAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ) (qπ κ) (qφ κ) (qD κ))) := by
  obtain ⟨rC, hrP, hrW⟩ := (hρR.composeFamily hπR).routeCorrupt.exists_repliesWithin (.const 0)
  obtain ⟨iC, hiP, hiW⟩ := (hρR.composeFamily hφR).routeCorrupt.exists_repliesWithin (.const 0)
  obtain ⟨sC, hsP, hsW⟩ :=
    (Machine.IsReplyBounded.multiHybridSim hSR party raw).exists_repliesWithin hiP
  let netCap (κ : ℕ) := rC κ + iC κ + sC κ
  refine ⟨netCap, (hrP.add hiP).add hsP, fun control qA minCap hmin A ⟨hAP, hAc, hAB, hAw⟩ => ?_⟩
  obtain ⟨hSimB, hComp⟩ := composeFamily_indistinguishableWithin hρB hπB hφB hSB hInd A hAB
  have hrLe : ∀ κ, rC κ ≤ netCap κ := fun _ => (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hiLe : ∀ κ, iC κ ≤ netCap κ := fun _ => (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  exact ConcreteWitness.of_ucWithinCalls_runtime hComp
    ⟨isPPT_compSim_multiHybridSim_of_cost hS hSR hAP hAc, hSimB⟩
    (fun _ _ _ _ _ hpT hcap _ =>
      ⟨execCap_composeFamily_compSim_of_replyBounded hρR hφR hSR hpT.1, hcap⟩)
    (fun κ C _ _ => execReplyBoundedOn_of_repliesWithin
      (hrW.mono fun k => le_min (hrLe k) ((hrLe k).trans (hmin k))) hAw κ C)
    (fun κ C _ _ => execReplyBoundedOn_of_repliesWithin
      (hiW.mono fun k => le_min le_rfl ((hiLe k).trans (hmin k)))
      (hAw.comp (hsW.mono fun _ => Nat.le_add_left _ _)) κ C)

include hρR hπR hφR hS hSR hρB hπB hφB hSB hInd in
/-- Asymptotic `Profile.execCut` `EmulatesOn` recovered from call-bounded `ucWithinCalls`
subroutine bounds (dropping `PolyBounded` and `RepliesWithin` on `A` and `Z`). -/
theorem composeFamily_execCut_emulatesOn_of_calls (control : WordPort Q R)
    (hqρ : PolynomiallyBounded qρ) (hqπ : PolynomiallyBounded qπ)
    (hqφ : PolynomiallyBounded qφ) (hqD : PolynomiallyBounded qD)
    (hneg : ∀ j (q : ℕ → ℕ), PolynomiallyBounded q → Negligible (fun κ => ε j κ (q κ))) :
    EmulatesOn party control (multiComposeExecCutSource party raw sub subNet₁ control ρ π)
      (multiComposeExecCutTarget party raw sub subNet₂ control ρ φ)
      (composeFamily ρ π) (composeFamily ρ φ) := by
  obtain ⟨nc, hncP, hcw⟩ := composeFamily_execCut_concreteWitness_runtime
    hρR hπR hφR hS hSR hρB hπB hφB hSB hInd
  let ctrl := multiOuterNetPort party raw sub subNet₁ m
  have hw0 := (hcw ctrl (fun _ => 1) nc (fun _ => le_rfl) (dummyAdversary n _ _)
    (multiComposeExecCutRuntimeSource_adversary_dummy party raw sub subNet₁ ρ π
      (fun _ => le_rfl) (fun _ => le_rfl))).toWitness_runtime hncP fun budget hbp => by
    obtain ⟨_, _, hst⟩ := hbp.env_poly
    have hq : PolynomiallyBounded (fun κ => ucSessionHopBound m
        (ucAbsorbBound (2 * (budget κ).env.steps) 1) (qρ κ) (qπ κ) (qφ κ) (qD κ)) := by
      dsimp only [ucSessionHopBound, ucSessionUnitBound, ucAbsorbBound]
      fun_prop
    rw [← Finset.sum_fn]
    exact Negligible.sum Finset.univ fun j _ => hneg j _ hq
  have hw : Witness party ctrl (multiComposeExecCutTarget party raw sub subNet₁ ctrl ρ π)
      (multiComposeExecCutTarget party raw sub subNet₂ ctrl ρ φ)
      (composeFamily ρ π) (composeFamily ρ φ) (dummyAdversary n _ _) (multiHybridSim S) :=
    ⟨⟨Adversary.IsPPT.multiHybridSim party raw hS, trivial⟩,
      fun C Z hz => ⟨hz.1, ReplyCap.of_global Z C
          ((Machine.IsReplyBounded.multiHybridSim hSR party raw).liftRight
            (iL := WordInterface.net party)),
        ReplyCap.of_global _ C (hρR.composeFamily hφR).routeCorrupt⟩,
      fun C Z hz => (hw0.close C Z hz).trans (Close.of_eval_eq fun _ _ => by
        rw [exec_compSim, absorbAdversary_dummy])⟩
  exact fun _ hA => ⟨_, composeFamily_execCut_witness_of_dummy hSR hw hA⟩

end Runtime

include hparty hρ hρR hπ hπR hφ hφR hS hSR in
/-- Asymptotic `Profile.execCut` dummy witness for `composeFamily` (all `m`, incl. `m = 0`), needing
`IsPPT` on `π j` only for `0 < j.val`, `IsPPT`/`AdversaryRequestCostBounded` on `φ j`/`S j` only
for `j.val + 1 < m`, and subroutine party-index extraction only for `1 < m`. -/
theorem composeFamily_execCut_dummyWitness
    (hsub : 1 < m → ComputableInPolyTime (fun w => (sub.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hScost : ∀ j : Fin m, j.val + 1 < m →
      AdversaryRequestCostBounded (WordPort.sum sub subNet₂) (WordPort.sum sub subNet₁) (S j))
    (child : ∀ j, Witness sub (WordPort.sum sub subNet₁)
      (Profile.execCut sub subNet₁ (WordPort.sum sub subNet₁) (π j))
      (pf j) (π j) (φ j) (dummyAdversary n _ _) (S j)) :
    let ctrl := multiOuterNetPort party raw sub subNet₁ m
    Witness party ctrl (multiComposeExecCutTarget party raw sub subNet₁ ctrl ρ π)
      (multiComposeExecCutTarget party raw sub subNet₂ ctrl ρ φ)
      (composeFamily ρ π) (composeFamily ρ φ) (dummyAdversary n _ _) (multiHybridSim S) := by
  refine ⟨⟨Adversary.IsPPT.multiHybridSim party raw hS, trivial⟩,
    fun C Z hz => ⟨hz.1, ReplyCap.of_global Z C
        ((Machine.IsReplyBounded.multiHybridSim hSR party raw).liftRight
          (iL := WordInterface.net party)),
      ReplyCap.of_global _ C (hρR.composeFamily hφR).routeCorrupt⟩,
    fun C Z hz => close_composeFamily_dummy_of_hops fun j => (child j).close C _ ?_⟩
  exact ⟨multiSessionHopEnv_isPPT_of_replyBounded hparty hρ hρR C j
      (fun hj => hsub (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le _)) hj)) hz.1
      (fun k hk => hπ k (Nat.lt_of_le_of_lt (Nat.zero_le _) hk)) (fun k _ => hπR k)
      (fun k hk =>
        have hkm : k.val + 1 < m := lt_of_le_of_lt hk j.isLt
        (isPPT_execMachine_of_replyBounded_cost
          (hsub (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le _)) hkm)) (hφ k hkm) (hφR k)
          (hS k) (hScost k hkm)).toPackage C)
      (fun k _ => (((hSR k).liftRight (iL := WordInterface.net sub)).comp
        (hφR k).routeCorrupt).toPackage C),
    adversaryCap_dummy sub _ C _, ReplyCap.of_global _ C (hπR j).routeCorrupt⟩

include hparty hρ hρR hπ hπR hφ hφR in
/-- Asymptotic computational `Profile.execCut` `EmulatesOn` for `composeFamily` (all `m`), needing
subroutine party-index extraction only for `1 < m`. -/
theorem composeFamily_execCut_emulatesOn (control : WordPort Q R)
    (hsub : 1 < m → ComputableInPolyTime (fun w => (sub.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hpfNet : ∀ j, (pf j).network = WordPort.sum sub subNet₂)
    (hpfSim : ∀ j D, (pf j).Eligible (WordPort.sum sub subNet₁) D →
      Machine.IsReplyBounded D (WordInterface.net (WordPort.sum sub subNet₂))
        (WordInterface.net (WordPort.sum sub subNet₁)) ∧
      (j.val + 1 < m →
        AdversaryRequestCostBounded (WordPort.sum sub subNet₂) (WordPort.sum sub subNet₁) D))
    (child : ∀ j, EmulatesOn sub (WordPort.sum sub subNet₁)
      (Profile.execCut sub subNet₁ (WordPort.sum sub subNet₁) (π j)) (pf j) (π j) (φ j)) :
    EmulatesOn party control (multiComposeExecCutSource party raw sub subNet₁ control ρ π)
      (multiComposeExecCutTarget party raw sub subNet₂ control ρ φ)
      (composeFamily ρ π) (composeFamily ρ φ) := by
  choose S hS using fun j => child j (dummyAdversary n _ _)
    ⟨Adversary.isPPT_dummyAdversary n _, trivial⟩
  have hSR := fun j => (hpfSim j (S j) (hS j).eligible).1
  have hw := composeFamily_execCut_dummyWitness hparty hρ hρR hπ hπR hφ hφR
    (fun j => hpfNet j ▸ (hS j).eligible.1) hSR hsub
    (fun j => (hpfSim j (S j) (hS j).eligible).2) hS
  exact fun _ hA => ⟨_, composeFamily_execCut_witness_of_dummy hSR hw hA⟩

private theorem exists_of_mem_closeEval_run_map {σ α β : Type} (f : α → β)
    (p : StateT σ (ProbOracleComp OracleSpec.empty) α) {s : σ} {x : β × σ}
    (hx : x ∈ (Machine.closeEval ((f <$> p).run s)).support) :
    ∃ y ∈ (Machine.closeEval (p.run s)).support, x = (f y.1, y.2) := by
  rw [StateT.run_map] at hx
  obtain ⟨y, hy, rfl⟩ := Machine.mem_support_closeEval_map.mp hx
  exact ⟨y, hy, rfl⟩

/-- At `m = 0` the source `ProtocolCap` under the dummy adversary transports with the same cap to
the target under `multiHybridSim`: the simulator relays every query, and `composeFamily` never
returns a session reply. No reply bound on `ρ₀` is needed. -/
private theorem protocolCap_composeFamily_zero {subNet₁ : WordPort NQ₁ NR₁}
    {subNet₂ : WordPort NQ₂ NR₂} {ρ₀ : MultiHybridProtocol 0 n In Out NetQ NetR SubIn SubOut}
    {π₀ : Fin 0 → Protocol n SubIn SubOut NQ₁ NR₁} {φ₀ : Fin 0 → Protocol n SubIn SubOut NQ₂ NR₂}
    {S₀ : (j : Fin 0) → Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {Z : Environment n In Out (RoutedNetQ n In (MultiNetQ 0 NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))}
    (h : ProtocolCap party (WordPort.multiNet 0 raw (WordPort.sum sub subNet₁))
      (composeFamily ρ₀ π₀) (dummyAdversary n _ _) C Z) :
    ProtocolCap party (WordPort.multiNet 0 raw (WordPort.sum sub subNet₂))
      (composeFamily ρ₀ φ₀) (multiHybridSim S₀) C Z := by
  refine h.of_relay (fun Z' κ => ?_) fun κ q u => ?_
  · rw [eval_exec_composeFamily_multiHybridSim, exec_composeFamily_dummy]
    exact congrArg (fun M => ((SSP.parFinDep M).run (absorbMultiHybrid C ρ₀ Z' κ [])).eval)
      (funext fun j => j.elim0)
  · let P := composeFamily ρ₀ φ₀ κ C
    have hlen (x : RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) (hx : ∀ r, x ≠ .inr (.inr r)) :
        ((multiOuterNetPort party raw sub subNet₂ 0).reply x).length ≤
          ((multiOuterNetPort party raw sub subNet₁ 0).reply (outerReply x)).length :=
      match x, hx with
      | .inl _, _ | .inr (.inl _), _ => le_rfl
      | .inr (.inr r), hne => absurd rfl (hne r)
    rcases q with ⟨i, a⟩ | (oq | ⟨j, _⟩)
    · refine ⟨.inl (i, a), outerReply, StateT.run_lift_map _ _ _,
        fun s x hx => hlen _ fun r hr => ?_⟩
      by_cases hi : i ∈ C
      · rw [corruptRouter_handle_inr_inl_of_mem C _ hi] at hx
        obtain ⟨_, _, rfl⟩ := exists_of_mem_closeEval_run_map _ _ hx
        cases hr
      · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi] at hx
        cases Machine.mem_support_closeEval_pure.mp hx
        cases hr
    · refine ⟨.inr (.outer oq), outerReply, StateT.run_lift_map _ _ _,
        fun s x hx => hlen _ fun r hr => ?_⟩
      obtain ⟨y, hy, rfl⟩ := exists_of_mem_closeEval_run_map _ (P.handle (.inr (.outer oq))) hx
      have hrun := pkgComposeHetFamily_handle_outer_run (multiReplyPkg 0 SubOut NR₂) ρ₀ φ₀ κ C oq
        s.1 s.2
      obtain ⟨_, _, rfl⟩ := Machine.mem_support_closeEval_map.mp (hrun ▸ hy)
      cases hr
    · exact j.elim0

include hparty in
/-- Zero-session (`m = 0`) boundary: strict-PPT `ρ₀` gives unrestricted `BoundedEmulation` for
arbitrary `Fin 0` families. Neither a reply bound on `ρ₀` nor subroutine party-index extraction is
needed: the source `ProtocolCap` already admitted by `Profile.execCut` transports to the target. -/
theorem composeFamily_zero_boundedEmulation
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂) (control : WordPort Q R)
    {ρ₀ : MultiHybridProtocol 0 n In Out NetQ NetR SubIn SubOut}
    (π₀ : Fin 0 → Protocol n SubIn SubOut NQ₁ NR₁)
    (φ₀ : Fin 0 → Protocol n SubIn SubOut NQ₂ NR₂)
    (hρ₀ : ρ₀.IsPPT party raw (fun _ => sub)) :
    BoundedEmulation party control (WordPort.multiNet 0 raw (WordPort.sum sub subNet₁))
      (WordPort.multiNet 0 raw (WordPort.sum sub subNet₂))
      (composeFamily ρ₀ π₀) (composeFamily ρ₀ φ₀) := by
  have hp : ∀ {XQ XR : Type} (sn : WordPort XQ XR) (τ : Fin 0 → Protocol n SubIn SubOut XQ XR),
      (composeFamily ρ₀ τ).IsPPT party (WordPort.multiNet 0 raw (WordPort.sum sub sn)) :=
    fun sn _ => (isPPT_multiHybridWrap hρ₀ (WordPort.sum sub sn)).comp_of_replyBounded_subsingleton
      ⟨parFinDepCert fun j => j.elim0⟩ (Machine.IsReplyBounded.parFinDep fun j => j.elim0)
      fun _ _ => ⟨fun _ _ => funext fun j => j.elim0⟩
  let S₀ : (j : Fin 0) → Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) := fun j => j.elim0
  have hS₀R := Machine.IsReplyBounded.multiHybridSim (S := S₀) (sub := sub) (subNet₁ := subNet₁)
    (subNet₂ := subNet₂) (fun j => j.elim0) party raw
  have hS₀P := Adversary.IsPPT.multiHybridSim (S := S₀) (sub := sub) (subNet₁ := subNet₁)
    (subNet₂ := subNet₂) party raw fun j => j.elim0
  let ctrl := multiOuterNetPort party raw sub subNet₁ 0
  have hw : Witness party ctrl (multiComposeExecCutTarget party raw sub subNet₁ ctrl ρ₀ π₀)
      (multiComposeExecCutTarget party raw sub subNet₂ ctrl ρ₀ φ₀)
      (composeFamily ρ₀ π₀) (composeFamily ρ₀ φ₀) (dummyAdversary n _ _) (multiHybridSim S₀) :=
    ⟨⟨hS₀P, trivial⟩, fun C Z hz => ⟨hz.1,
        ReplyCap.of_global Z C (hS₀R.liftRight (iL := WordInterface.net party)),
        protocolCap_composeFamily_zero hz.2.2⟩,
      fun _ _ _ => close_composeFamily_dummy_of_hops fun j => j.elim0⟩
  exact ⟨hparty, hp subNet₁ π₀, hp subNet₂ φ₀, fun _ hA => ⟨_, hw.of_dummy_execCut hS₀R hA.1
    (hA.1.comp_of_replyBounded_subsingleton hS₀P hS₀R
      fun _ _ => ⟨fun _ _ => funext fun j => j.elim0⟩) (fun _ _ h => h) fun _ _ h => h⟩⟩

/-! ### Untruncated closed strict-PPT output laws -/

include hparty hρ hσ in
/-- Untruncated `exec (composeFamily ρ σ) A C Z` is closed strict PPT from reachable cuts on `A`,
`ρ`, and `sessionRouter`, without a `Machine.comp` certificate or `Machine.IsReplyBounded`.
Subroutine party-index extraction is needed only for `0 < m`. -/
theorem isPPT_exec_composeFamily_of_cuts
    (hsub : 0 < m → ComputableInPolyTime (fun w => (sub.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hA : A.IsPPT (multiOuterNetPort party raw sub subNet m) control) (hZ : Z.IsPPT party control)
    (capA : AdversaryCap party (multiOuterNetPort party raw sub subNet m) control A C Z)
    (capP : ReplyCap (fun κ set => routeCorrupt set (multiHybridWrap (ρ κ set)))
      (SSP.depSessionInterface fun _ : Fin m => WordInterface.exec sub (WordPort.sum sub subNet))
      party (multiOuterNetPort party raw sub subNet m) C (absorbAdversary C A Z))
    (capS : ReplyCapOn (fun κ set => sessionRouter set fun j => σ j κ set) WordInterface.empty
      (SSP.depSessionInterface fun _ : Fin m => WordInterface.exec sub (WordPort.sum sub subNet))
      C (absorbMultiHybrid C ρ (absorbAdversary C A Z))) :
    IsPPT encBool (fun κ z => exec (composeFamily ρ σ) A C Z κ z) :=
  (Machine.isPPT_run_of_reachable
    (absorbMultiHybrid_isPPT_of_reachable hparty hρ C (hZ.absorbAdversary_of_reachable hA C capA)
      capP)
    ⟨parFinDepCert fun j => Classical.choice ((hσ j).corruptRouter (hsub j.pos))⟩ C capS).congr
    fun _ _ => by
      rw [exec_eq_exec_dummy, exec_composeFamily_dummy]
      rfl

include hparty hρ hρR hσ hσR in
/-- Untruncated `exec (composeFamily ρ σ) A C Z` is strict PPT under reply bounds and a cap. -/
theorem isPPT_exec_composeFamily_of_replyBounded
    (hsub : 0 < m → ComputableInPolyTime (fun w => (sub.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hA : A.IsPPT (multiOuterNetPort party raw sub subNet m) control) (hZ : Z.IsPPT party control)
    (capA : AdversaryCap party (multiOuterNetPort party raw sub subNet m) control A C Z) :
    IsPPT encBool (fun κ z => exec (composeFamily ρ σ) A C Z κ z) :=
  isPPT_exec_composeFamily_of_cuts hparty hρ hσ hsub hA hZ capA
    (ReplyCap.of_global _ C (hρR.multiHybridWrap (WordPort.sum sub subNet)).routeCorrupt)
    (ReplyCapOn.of_global _ C
      (Machine.IsReplyBounded.parFinDep fun j => (hσR j).routeCorrupt))

end Core

/-! ### Sharp echo-doubling and non-reply-bounded separations (`#10521`) -/

section Separations

variable {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
  (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
  (sub : WordPort (Fin n × SubIn) (Option SubOut))
  (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)

/-- Sharp `AdversaryCap` echo-doubling separation (`#10521`): for every `m, n` (including `m = 0`),
a `SteadyAdversaryAdmissible` non-reply-bounded `A` and strict-PPT `Z` pass `Profile.all` with exact
threshold `2 ^ (κ + 1) ≤ L`, yet fail `AdversaryCap` and both `execCut` profiles. -/
theorem multiCompose_adversaryCap_echoDoubling_separation (subNet : WordPort NQ NR)
    (σ : Fin m → Protocol n SubIn SubOut NQ NR) (C : Finset (Fin n)) :
    let bits := WordPort.ofDecoder Decoder.bits Decoder.bits
    let net := multiOuterNetPort party raw sub subNet m
    ∃ (A : ExecAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
        (NetR ⊕ RoutedNetR SubOut NR) (List Bool) (List Bool))
      (Z : Environment n In Out (List Bool) (List Bool)),
      (multiComposeExecCutSource party raw sub subNet bits ρ σ).Eligible bits A ∧
      SteadyAdversaryAdmissible net bits A ∧
      ¬ Machine.IsReplyBounded A (WordInterface.net net) (WordInterface.net bits) ∧
      (Profile.all net).Tests party bits A C Z ∧
      (∀ κ b L (State : Type)
        (o : (WordInterface.exec party net).Channel × List Bool → StateT State PMF (List Bool))
        (sO : State) (s0 : (A κ C).State),
        RepliesFitOn (liftAdversary (A κ C)) (WordInterface.exec party net)
          (WordInterface.exec party bits) b L o (Z κ []) s0 sO ↔ 2 ^ (κ + 1) ≤ L) ∧
      ¬ AdversaryCap party net bits A C Z ∧
      ¬ (multiComposeExecCutTarget party raw sub subNet bits ρ σ).Tests party bits A C Z ∧
      ¬ (multiComposeExecCutSource party raw sub subNet bits ρ σ).Tests party bits A C Z := by
  intro bits net
  let A : ExecAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) (List Bool) (List Bool) := hetEchoDoubleAdv n _ _
  let Z := hetEchoFeedbackEnv n In Out
  have hAst : SteadyAdversaryAdmissible net bits A :=
    SteadyAdversaryAdmissible.of_decoder Decoder.unit (.const ())
      ((by realize_ppt [bits, WordPort.ofDecoder] :
        ComputableInPolyTime (fun x : (PPTParam n × Unit) × List Bool => (x.2 ++ x.2, ()))
          (encProd (encProd (encPPTParam n) encUnit) bits.query)
          (encProd bits.reply encUnit)).isOraclePPTOn.of_eq fun _ => rfl)
      0 0 (fun _ _ _ _ y hy => by
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
        exact Nat.le_add_right _ _) (fun _ _ _ _ => .pure _ _)
  have hT (κ w s) : ∃ s', ((A κ C).handle w).run s = pure (w ++ w, s') := ⟨s, rfl⟩
  have hnotCap : ¬ AdversaryCap party net bits A C Z :=
    not_adversaryCap_hetEchoFeedbackEnv party net hT
  exact ⟨A, Z, ⟨hetEchoDoubleAdv_isPPT net, hAst.requestCostBounded⟩, hAst,
    fun hR => hnotCap (ReplyCap.of_global Z C (hR.liftRight (iL := WordInterface.net party))),
    ⟨hetEchoFeedbackEnv_isPPT party, trivial⟩,
    fun κ b L _ o sO s0 => hetEchoFeedbackEnv_repliesFitOn_iff party net (hT κ) b L [] o s0 sO,
    hnotCap, fun ⟨_, hA, _⟩ => hnotCap hA, fun ⟨_, hA, _⟩ => hnotCap hA⟩

variable (σb : Fin m → Protocol n SubIn SubOut (List Bool) (List Bool)) (j₀ : Fin m)
  (C : Finset (Fin n))

private theorem corruptRouter_composeFamily_echo_sub
    (hσ : σb j₀ = hetEchoDoubleProto n SubIn SubOut) (κ : ℕ) (u : List Bool)
    (sρ : (ρ κ C).State) (sσ : ∀ j : Fin m, (σb j κ C).State) :
    ((corruptRouter C (composeFamily ρ σb κ C)).handle (.inr (.inr (.sub j₀ (.inr u))))).run
      (sρ, sσ) = pure (.inr (.inr (.inr (u ++ u))), (sρ, sσ)) := by
  have hsub : ∀ t : (σb j₀ κ C).State,
      ((corruptRouter C (σb j₀ κ C)).handle (.inr (.inr u))).run t = pure (.inr (u ++ u), t) := by
    rw [hσ]
    exact fun ⟨⟩ => rfl
  refine (StateT.run_map Sum.inr
    ((composeFamily ρ σb κ C).handle (.inr (.sub j₀ (.inr u)))) (sρ, sσ)).trans
    ((congrArg (_ <$> ·) (pkgComposeHetFamily_handle_sub_run
      (multiReplyPkg m SubOut (List Bool)) ρ σb κ C j₀ (.inr u) sρ sσ)).trans ?_)
  refine (congrArg (fun t => _ <$> (_ <$> t)) (hsub (sσ j₀))).trans
    ((congrArg (_ <$> ·) (map_pure _ _)).trans ((map_pure _ _).trans ?_))
  let r : RoutedNetR Out (NetR ⊕ RoutedNetR SubOut (List Bool)) := .inr (.inr (.inr (u ++ u)))
  exact congrArg (fun f => (pure (r, (sρ, f)) : ProbOracleComp OracleSpec.empty _))
    (Function.update_eq_self j₀ sσ)

/-- Sharp `ProtocolCap` echo-doubling separation (`#10521`): a strict-PPT non-reply-bounded slot
`j₀` passes `Profile.withAdversaryCap` with exact threshold `2 ^ (κ + 1) + 3 ≤ L`, yet fails
`ProtocolCap`, `Machine.IsReplyBounded`, `multiComposeExecCutTarget`, and reflexive `Witness`. -/
theorem multiCompose_protocolCap_echoDoubling_separation :
    let bits := WordPort.ofDecoder Decoder.bits Decoder.bits
    let ctrl := multiOuterNetPort party raw sub bits m
    ∃ (πe : Protocol n SubIn SubOut (List Bool) (List Bool))
      (Z : Environment n In Out
        (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn (List Bool))))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut (List Bool)))),
      let σ' := Function.update σb j₀ πe
      πe.IsPPT sub bits ∧
      ¬ Machine.IsReplyBounded πe WordInterface.empty (WordInterface.protocol sub bits) ∧
      ((Profile.all ctrl).withAdversaryCap party ctrl).Tests party ctrl (dummyAdversary n _ _) C Z ∧
      (∀ κ b L (State : Type)
        (o : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)) (sO : State)
        (s0 : (corruptRouter C (composeFamily ρ σ' κ C)).State),
        RepliesFitOn (corruptRouter C (composeFamily ρ σ' κ C)) WordInterface.empty
          (WordInterface.exec party ctrl) b L o
          (absorbAdversary C (dummyAdversary n _ _) Z κ []) s0 sO ↔ 2 ^ (κ + 1) + 3 ≤ L) ∧
      ¬ ProtocolCap party (WordPort.multiNet m raw (WordPort.sum sub bits))
        (composeFamily ρ σ') (dummyAdversary n _ _) C Z ∧
      ¬ Machine.IsReplyBounded (composeFamily ρ σ') WordInterface.empty
        (WordInterface.protocol party (WordPort.multiNet m raw (WordPort.sum sub bits))) ∧
      ¬ (multiComposeExecCutTarget party raw sub bits ctrl ρ σ').Tests
        party ctrl (dummyAdversary n _ _) C Z ∧
      ¬ Witness party ctrl ((Profile.all ctrl).withAdversaryCap party ctrl)
        (multiComposeExecCutTarget party raw sub bits ctrl ρ σ') (composeFamily ρ σ')
        (composeFamily ρ σ') (dummyAdversary n _ _) (dummyAdversary n _ _) := by
  intro bits ctrl
  let πe := hetEchoDoubleProto n SubIn SubOut
  let mkQ (u : List Bool) : RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn (List Bool))) :=
    .inr (.sub j₀ (.inr u))
  let getR : RoutedNetR Out (NetR ⊕ RoutedNetR SubOut (List Bool)) → List Bool
    | .inr (.inr (.inr v)) => v | _ => []
  let decW (w : List Bool) : List Bool :=
    if w.headD false && w.tail.headD false && w.tail.tail.headD false then w.tail.tail.tail else []
  let Z : Environment n In Out _ _ :=
    fun κ _ => OracleComp.iterate (κ + 1) (fun u => getR <$>
      ProbOracleComp.query (spec := execSpec n In Out _ _) (.inr (mkQ u))) [true] >>=
        fun _ => pure true
  have htag : ComputableInPolyTime (fun _ : List Bool => delimit (encFinEnum (Fin m) j₀))
      encBits encBits := .const _
  have hZ : Z.IsPPT party ctrl := isPPT_echoEnv party ctrl mkQ getR
    (fun u => true :: true :: (delimit (encFinEnum (Fin m) j₀) ++ (true :: u))) decW
    (by realize_ppt) (by realize_ppt [decW]) (fun w => by
      dsimp only [decW]
      split_ifs <;> simp only [List.length_tail, List.length_nil] <;> omega)
    (fun _ => rfl) fun w => by rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩ <;> rfl
  let σ' := Function.update σb j₀ πe
  have hiff : ∀ κ b L (State : Type)
      (o : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)) (sO : State)
      (s0 : (corruptRouter C (composeFamily ρ σ' κ C)).State),
      RepliesFitOn (corruptRouter C (composeFamily ρ σ' κ C)) WordInterface.empty
        (WordInterface.exec party ctrl) b L o
        (absorbAdversary C (dummyAdversary n _ _) Z κ []) s0 sO ↔ 2 ^ (κ + 1) + 3 ≤ L := by
    intro κ b L _ o sO s
    rw [absorbAdversary_dummy]
    simpa only [List.length_singleton, Nat.mul_one] using
      repliesFitOn_echo_iff (M := corruptRouter C (composeFamily ρ σ' κ C))
        (iE := WordInterface.exec party ctrl) (c := 3) (o := o) (fun u => .inr (mkQ u))
        (fun _ r => getR r) (fun _ u => .inr (.inr (.inr u))) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun u ⟨sρ, sσ⟩ => ⟨(sρ, sσ), corruptRouter_composeFamily_echo_sub ρ σ' j₀ C
          (Function.update_self j₀ _ σb) κ u sρ sσ⟩) (κ + 1) κ.succ_pos [true] s sO
  have hnotP : ¬ ProtocolCap party (WordPort.multiNet m raw (WordPort.sum sub bits))
      (composeFamily ρ σ') (dummyAdversary n _ _) C Z :=
    not_replyCapOn_of_echo (fun cw _ => cw.1.elim) fun κ L s0 h =>
      (Nat.le_add_right _ 3).trans ((hiff κ 0 L Unit _ () s0).mp h)
  have hZok : ((Profile.all ctrl).withAdversaryCap party ctrl).Tests
      party ctrl (dummyAdversary n _ _) C Z := ⟨hZ, trivial, adversaryCap_dummy party ctrl C Z⟩
  exact ⟨πe, Z, hetEchoDoubleProto_isPPT sub, hetEchoDoubleProto_not_isReplyBounded sub,
    hZok, hiff, hnotP, fun hR => hnotP (ReplyCap.of_global _ C hR.routeCorrupt),
    fun ⟨_, _, hP⟩ => hnotP hP, fun w => hnotP (w.carry C Z hZok).2.2⟩

end Separations

/-! ### Inline boundary, non-vacuity, and separation witnesses -/

section Examples

/-- `m = 0` boundary: `BoundedEmulation` and closed `IsPPT encBool` hold while `AdversaryCap` fails
at `2 ^ (κ + 1) - 1` with `ProtocolCap` intact. -/
private example (κ : ℕ) :
    let uP := WordPort.ofDecoder Decoder.unit Decoder.unit
    let bits := WordPort.ofDecoder Decoder.bits Decoder.bits
    let net := multiOuterNetPort unitPartyPort uP unitPartyPort bits 0
    let ρ0 : MultiHybridProtocol 0 1 Unit Bool Unit Unit Unit Bool :=
      fun _ _ => ⟨PUnit, pure PUnit.unit, fun q =>
        pure (match q with | .inl _ => none | .inr _ => ())⟩
    let π0 : Fin 0 → Protocol 1 Unit Bool (List Bool) (List Bool) := Fin.elim0
    let φ0 : Fin 0 → Protocol 1 Unit Bool Unit Unit := Fin.elim0
    BoundedEmulation unitPartyPort bits (WordPort.multiNet 0 uP (unitPartyPort.sum bits))
      (WordPort.multiNet 0 uP (unitPartyPort.sum uP))
      (composeFamily ρ0 π0) (composeFamily ρ0 φ0) ∧
    IsPPT encBool (fun k z =>
      exec (composeFamily ρ0 π0) (dummyAdversary 1 _ _) ∅ askOnceEnv k z) ∧
    ∃ A Z, A.IsPPT net bits ∧ (Profile.all net).Tests unitPartyPort bits A ∅ Z ∧
      ProtocolCap unitPartyPort (WordPort.multiNet 0 uP (unitPartyPort.sum bits))
        (composeFamily ρ0 π0) A ∅ Z ∧
      ¬ AdversaryCap unitPartyPort net bits A ∅ Z ∧
      ∀ s0, ¬ RepliesFitOn (liftAdversary (A κ ∅)) (WordInterface.exec unitPartyPort net)
        (WordInterface.exec unitPartyPort bits) 0 (2 ^ (κ + 1) - 1)
        (fun _ _ => PMF.pure ([], ())) (Z κ []) s0 () := by
  intro uP bits net ρ0 π0 φ0
  have hidx := WordPort.computable_partyIndex (n := 1) unitBoolPort
  have hρP : ρ0.IsPPT unitPartyPort uP (fun _ => unitPartyPort) :=
    Machine.isPPTFamily_punit_pure (hetMultiPartyInterface fun _ : Fin 0 => unitPartyPort)
      (WordInterface.protocol unitPartyPort uP) (fun | .inl _ => none | .inr _ => ())
      (fun | .inl () => fun _ => unitPartyPort.reply none | .inr () => fun _ => uP.reply ())
      (fun | .inl () | .inr () => .const _) fun | .inl (), _ | .inr (), _ => rfl
  have hρR := Machine.isReplyBounded_protocol_of_finite ρ0
    (hetMultiPartyInterface fun _ : Fin 0 => unitPartyPort) unitPartyPort uP
  obtain ⟨A, Z, hA, _, _, hZ, hiff, hnotA, _, _⟩ :=
    multiCompose_adversaryCap_echoDoubling_separation unitPartyPort uP unitPartyPort ρ0 bits π0 ∅
  refine ⟨composeFamily_zero_boundedEmulation hidx bits uP bits π0 φ0 hρP,
    isPPT_exec_composeFamily_of_replyBounded hidx hρP hρR (fun j => j.elim0)
      (fun j => j.elim0) (fun _ => hidx) (Adversary.isPPT_dummyAdversary 1 net)
      (isPPT_askOnceEnv net)
      (adversaryCap_dummy unitPartyPort net ∅ _),
    A, Z, hA.1, hZ, ReplyCap.of_global _ ∅
      (hρR.composeFamily (σ := π0) (subNet := bits) fun j => j.elim0).routeCorrupt,
    hnotA, fun s0 hf => ?_⟩
  have hle := (hiff κ 0 (2 ^ (κ + 1) - 1) Unit _ () s0).mp hf
  have hpos : 1 ≤ 2 ^ (κ + 1) := Nat.one_le_two_pow
  omega

/-- Concrete `RuntimeBudget` non-vacuity and sharp `m * ε` factor refutation on `orMultiHybrid`. -/
private example (m : ℕ) {c : ℝ≥0} (hc : c < m) :
    let uP := WordPort.ofDecoder Decoder.unit Decoder.unit
    let ctrl := multiOuterNetPort unitPartyPort uP unitPartyPort uP m
    ∃ (L : ℕ) (nc : ℕ → ℕ),
      let src := multiComposeExecCutRuntimeSource unitPartyPort uP unitPartyPort uP ctrl
        (orMultiHybrid m) (fun _ => bernInitProto L) (fun _ => 1) nc nc
      let tgt := multiComposeExecCutRuntimeTarget unitPartyPort uP unitPartyPort uP ctrl
        (orMultiHybrid m) (fun _ => falseInitProto)
        (fun _ => ucCompSimBound (ucMultiSimBound m 1) 1) nc
      ConcreteEmulates src tgt (composeMulti (orMultiHybrid m) (bernInitProto L))
        (composeMulti (orMultiHybrid m) falseInitProto) (fun _ b => b)
        (fun _ _ => (m : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L)) ∧
      ∀ S, ¬ ConcreteWitness src tgt (composeMulti (orMultiHybrid m) (bernInitProto L))
        (composeMulti (orMultiHybrid m) falseInitProto) (dummyAdversary 1 _ _) S
        (fun _ b => b) (fun _ _ => c * ((1 : ℝ≥0) / 2 ^ L)) := by
  intro uP ctrl
  obtain ⟨L, hL⟩ := NNReal.exists_mul_one_div_two_pow_lt_one_sub_pow hc
  have hρR := Machine.isReplyBounded_protocol_of_finite (orMultiHybrid m)
    (hetMultiPartyInterface fun _ : Fin m => unitPartyPort) unitPartyPort uP
  have hπR := Machine.isReplyBounded_protocol_of_finite (bernInitProto (In := Unit) (NQ := Unit) L)
    WordInterface.empty unitPartyPort uP
  have hφR := Machine.isReplyBounded_protocol_of_finite (falseInitProto (In := Unit) (NQ := Unit))
    WordInterface.empty unitPartyPort uP
  have hDB : ∀ κ C, (dummyAdversary 1 (RoutedNetQ 1 Unit Unit)
      (RoutedNetR Bool Unit) κ C).IsBounded 1 := fun κ C => by
    simpa only [Polynomial.eval_one] using dummyAdversary_polyBounded 1 _ _ κ C
  obtain ⟨nc, hncP, hW⟩ := composeFamily_execCut_concreteWitness_runtime
    hρR (fun _ => hπR) (fun _ => hφR) (fun _ => Adversary.isPPT_dummyAdversary 1 _)
    (fun _ => Machine.isReplyBounded_id _) (orMultiHybrid_isBounded m)
    (fun _ => bernInitProto_isBounded L) (fun _ => falseInitProto_isBounded) (fun _ => hDB)
    (fun _ => bernInitProto_dummy_indistinguishableWithin L)
  refine ⟨L, nc, fun A hA => ⟨compSim (multiHybridSim fun _ => dummyAdversary 1 _ _) A, ?_⟩,
    fun S => ?_⟩
  · simpa only [composeMulti, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
      hW ctrl (fun _ => 1) nc (fun _ => le_rfl) A hA
  · obtain ⟨bd, _, hcap, hrun⟩ := exists_polyRuntimeSchedule (isPPT_askOnceEnv ctrl)
      (ComputableInPolyTime.const ([] : List Bool)).isPPTOn nc hncP
    refine ConcreteWitness.not_of_lt 0 (bd 0) ∅ askOnceEnv (fun _ => pure [])
      ⟨⟨adversaryCap_dummy unitPartyPort ctrl ∅ _,
        ReplyCap.of_global _ ∅ (hρR.composeFamily fun _ => hπR).routeCorrupt⟩, hcap 0, hrun 0⟩ ?_
    simp only [sampled, ProbComp.eval_pure, PMF.pure_bind]
    exact lt_of_lt_of_eq hL (advantage_composeMulti_bernInit_eq m L S 0).symm

/-- Broken-protocol refutation (`m = 1`): `multiComposeExecCutSource` separates `bernInitProto 0`
from `falseInitProto`, and at `m = 2` (any `C`) slot-1 `ProtocolCap` fails at `2 ^ (κ + 1) + 2`. -/
private example (C : Finset (Fin 1)) (κ : ℕ) :
    let uP := WordPort.ofDecoder Decoder.unit Decoder.unit
    let bits := WordPort.ofDecoder Decoder.bits Decoder.bits
    let c1 := multiOuterNetPort unitPartyPort uP unitPartyPort uP 1
    let c2 := multiOuterNetPort unitPartyPort uP unitPartyPort bits 2
    let σ2 : Fin 2 → Protocol 1 Unit Bool (List Bool) (List Bool) :=
      fun _ => hetEchoDoubleProto 1 Unit Bool
    ¬ EmulatesOn unitPartyPort c1
      (multiComposeExecCutSource unitPartyPort uP unitPartyPort uP c1
        (orMultiHybrid 1) (fun _ => bernInitProto 0))
      (multiComposeExecCutTarget unitPartyPort uP unitPartyPort uP c1
        (orMultiHybrid 1) (fun _ => falseInitProto))
      (composeMulti (orMultiHybrid 1) (bernInitProto 0))
      (composeMulti (orMultiHybrid 1) falseInitProto) ∧
    ∃ πe Z, πe.IsPPT unitPartyPort bits ∧
      ((Profile.all c2).withAdversaryCap unitPartyPort c2).Tests
        unitPartyPort c2 (dummyAdversary 1 _ _) C Z ∧
      ∀ s0, ¬ RepliesFitOn
        (corruptRouter C (composeFamily (orMultiHybrid 2) (Function.update σ2 1 πe) κ C))
        WordInterface.empty (WordInterface.exec unitPartyPort c2) 0 (2 ^ (κ + 1) + 2)
        (fun cw _ => cw.1.elim) (absorbAdversary C (dummyAdversary 1 _ _) Z κ []) s0 () := by
  intro uP bits c1 c2 σ2
  refine ⟨fun hEm => ?_, ?_⟩
  · obtain ⟨S, w⟩ := hEm (dummyAdversary 1 _ _)
      (multiComposeExecCutSource_eligible_dummy unitPartyPort uP unitPartyPort uP _ _)
    have hρR := Machine.isReplyBounded_protocol_of_finite (orMultiHybrid 1)
      (hetMultiPartyInterface fun _ : Fin 1 => unitPartyPort) unitPartyPort uP
    have hπR := Machine.isReplyBounded_protocol_of_finite
      (bernInitProto (In := Unit) (NQ := Unit) 0) WordInterface.empty unitPartyPort uP
    have hneg := w.close ∅ askOnceEnv ⟨isPPT_askOnceEnv c1,
      adversaryCap_dummy unitPartyPort c1 ∅ _,
      ReplyCap.of_global _ ∅ (hρR.composeFamily fun _ => hπR).routeCorrupt⟩
      (fun _ => pure []) (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    have h1 : ∀ k, Game.advantage
        (sampled (exec (composeMulti (orMultiHybrid 1) (bernInitProto 0))
          (dummyAdversary 1 _ _) ∅ askOnceEnv) (fun _ => pure []) k)
        (sampled (exec (composeMulti (orMultiHybrid 1) falseInitProto)
          S ∅ askOnceEnv) (fun _ => pure []) k) = 1 := fun k => by
      simpa [sampled, ucDummyGame, ucGame] using advantage_composeMulti_bernInit_eq 1 0 S k
    exact not_negligible_const one_ne_zero (by simpa only [h1] using hneg)
  · obtain ⟨πe, Z, hπe, _, hZok, hiff, _, _, _, _⟩ :=
      multiCompose_protocolCap_echoDoubling_separation
        unitPartyPort uP unitPartyPort (orMultiHybrid 2) σ2 1 C
    exact ⟨πe, Z, hπe, hZok, fun s0 hf => by
      have := (hiff κ 0 (2 ^ (κ + 1) + 2) Unit (fun cw _ => cw.1.elim) () s0).mp hf
      omega⟩

end Examples

end Cslib.Crypto.Protocols.UC

end
