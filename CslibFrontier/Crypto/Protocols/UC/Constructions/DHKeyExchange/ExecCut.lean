/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.ClosedExecPPT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Realize
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Corrupted
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.SimBounds
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped Target Hardening (`Profile.execCut`) for UC Diffie–Hellman Key Exchange

Hardens both single-session (`DHKeyExchange.Realize`) and multi-session
(`DHKeyExchange.MultiSession` and `DHKeyExchange.MultiSession.Concrete`) Diffie–Hellman key
exchange against `Computational.ExecCap` (`#10521`) while minimizing adversary and simulator
hypotheses (`#5293`).

The existing target profiles `dhTarget`, `dhMultiTarget`, and `dhMultiConcreteTarget` wrap
`Computational.Profile.all`, imposing no `Computational.AdversaryCap` or `Computational.ProtocolCap`
on the untruncated execution `exec`. An echo-doubling simulator/environment pair on an unbounded
control port is therefore accepted by those uncapped profiles even though its replies grow
exponentially in `κ`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.dhExecCutSource`, `Cslib.Crypto.Protocols.UC.dhExecCutTarget`,
  `Cslib.Crypto.Protocols.UC.dhCorruptExecCutRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.dhExecCutRuntimeTarget`: single-session execution-capped asymptotic and
  corrupted `RuntimeBudget` source/target profiles.
* `Cslib.Crypto.Protocols.UC.dhMultiExecCutSource`,
  `Cslib.Crypto.Protocols.UC.dhMultiExecCutTarget`,
  `Cslib.Crypto.Protocols.UC.dhMultiCorruptExecCutRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.dhMultiExecCutRuntimeTarget`,
  `Cslib.Crypto.Protocols.UC.dhMultiExecCutFullConcreteSource`: multi-session execution-capped
  asymptotic, corrupted `RuntimeBudget`, and `FullRuntimeBudget` source/target profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.protocolCap_fkeGroup`,
  `Cslib.Crypto.Protocols.UC.execCap_fkeGroup_of_cost`,
  `Cslib.Crypto.Protocols.UC.protocolCap_fkeGroupMulti`,
  `Cslib.Crypto.Protocols.UC.execCap_fkeGroupMulti_of_cost`: ideal-side `ProtocolCap` (unconditional
  under `IsPPTOn encUnary F.encDesc gen` alone) and `ExecCap` (without `AdversaryRequestCostBounded`
  or steadiness on `S`).
* `Cslib.Crypto.Protocols.UC.execCap_dhReal_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_dhMultiReal_of_cost`: real-side `ExecCap` under strict PPT and
  `AdversaryRequestCostBounded` alone (no `SteadyAdversaryAdmissible`, `DhAdversaryAdmissible`, or
  `DhMultiAdversaryAdmissible`).
* `Cslib.Crypto.Protocols.UC.dh_execCut_dummy_witness_of_ddh`,
  `Cslib.Crypto.Protocols.UC.dh_execCut_witness_of_ddh`,
  `Cslib.Crypto.Protocols.UC.dh_emulatesOn_execCut_admissible_of_ddh`,
  `Cslib.Crypto.Protocols.UC.dh_corrupt_execCut_dummy_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.dh_corrupt_execCut_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.dh_corrupt_execCut_concreteEmulates_admissible`: single-session
  `Profile.execCut` asymptotic and concrete witnesses and emulation.
* `Cslib.Crypto.Protocols.UC.dhMulti_execCut_dummy_witness_of_ddh`,
  `Cslib.Crypto.Protocols.UC.dhMulti_execCut_witness_of_ddh`,
  `Cslib.Crypto.Protocols.UC.dhMulti_emulatesOn_execCut_admissible_of_ddh`,
  `Cslib.Crypto.Protocols.UC.dhMulti_corrupt_execCut_dummy_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.dhMulti_corrupt_execCut_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.dhMulti_corrupt_execCut_concreteEmulates_admissible`,
  `Cslib.Crypto.Protocols.UC.not_dhMulti_execCut_concreteEmulates_of_check`: multi-session
  `Profile.execCut` asymptotic, corrupted `RuntimeBudget` concrete emulation, and `7`-query
  `FullRuntimeBudget` separation.
* `Cslib.Crypto.Protocols.UC.isPPT_real_exec_dh_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_dh_corrupt_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_dhMulti_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_dhMulti_corrupt_execCut`: uniform closed strict-PPT
  execution laws for real (`∀ C`, needing only `AdversaryRequestCostBounded` on `A`) and corrupted
  ideal (nonempty corruption) executions.

## Model boundary

All statements live in this library's static-corruption, pull-based, uniform strict-PPT word-port UC
model; no equivalence with ITM UC [Canetti2020] is claimed. Notice that at `C = ∅`, `fkeGroup` and
`fkeGroupMulti` sample `uniformKey` via exact `ProbComp.uniform (ZMod (F.order d))`, whose
prime-order residue laws are non-dyadic, so ideal execution at `C = ∅` is not realized by a
fair-coin `MultiTapePTM` even though `ExecCap` holds across all `C : Finset (Fin 2)`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Execution-capped source, target, and concrete profiles -/

section Profiles

/-- Single-session execution-capped source profile for `dhReal`. Retains `DhAdversaryAdmissible`
from `dhSource` on adversaries and constrains testers to `HasPolyRequestCost` (`#10521`, `#5293`).
-/
@[expose] def dhExecCutSource (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR :=
  { dhSource F descDecoder control with
    tester := fun _ _ Z => HasPolyRequestCost (keGroupPartyPort F descDecoder) control Z }

/-- Single-session `Computational.Profile.execCut` target profile for `(fkeGroup F gen).toProtocol`
(`#10521`). -/
@[expose] noncomputable def dhExecCutTarget (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc)
    (gen : ℕ → ProbComp F.Desc) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 KeGroupInput (F.Desc ⊕ List Bool) KeBackdoor (KeGroupStatus F)
      AdvQ AdvR :=
  Computational.Profile.execCut (keGroupPartyPort F descDecoder)
    (keBackdoorPort F descDecoder) control (fkeGroup F gen).toProtocol

/-- Single-session corrupted (`C.Nonempty`) `RuntimeBudget` concrete source profile over
`dhExecCutSource`. -/
@[expose] def dhCorruptExecCutRuntimeSource (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F)
      AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (keGroupPartyPort F descDecoder) control
    ((dhExecCutSource F descDecoder control).andTester fun _ C _ => C.Nonempty) minCap

/-- Single-session `RuntimeBudget` concrete target profile wrapping `dhExecCutTarget`. -/
@[expose] noncomputable def dhExecCutRuntimeTarget (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) (minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 2 KeGroupInput (F.Desc ⊕ List Bool) KeBackdoor (KeGroupStatus F)
      AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (keGroupPartyPort F descDecoder) control
    (dhExecCutTarget F descDecoder gen control) minCap

/-- Multi-session execution-capped source profile for `dhMultiReal`. Retains
`DhMultiAdversaryAdmissible` (`SteadyAdversaryAdmissible`) and restricts testers to
`HasPolyRequestCost` (`#10521`, `#11047`). -/
@[expose] def dhMultiExecCutSource (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR :=
  { dhMultiSource F descDecoder sidDecoder control with
    tester := fun _ _ Z =>
      HasPolyRequestCost (keGroupMultiPartyPort F descDecoder sidDecoder) control Z }

/-- Multi-session `Computational.Profile.execCut` target profile for
`(fkeGroupMulti F gen SID).toProtocol` (`#10521`). -/
@[expose] noncomputable def dhMultiExecCutTarget (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) AdvQ AdvR :=
  Computational.Profile.execCut (keGroupMultiPartyPort F descDecoder sidDecoder)
    (keMultiBackdoorPort F descDecoder sidDecoder) control (fkeGroupMulti F gen SID).toProtocol

/-- Multi-session corrupted (`C.Nonempty`) `RuntimeBudget` concrete source profile over
`dhMultiExecCutSource`. -/
@[expose] def dhMultiCorruptExecCutRuntimeSource (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (keGroupMultiPartyPort F descDecoder sidDecoder) control
    ((dhMultiExecCutSource F descDecoder sidDecoder control).andTester fun _ C _ => C.Nonempty)
    minCap

/-- Multi-session `RuntimeBudget` concrete target profile wrapping `dhMultiExecCutTarget`. -/
@[expose] noncomputable def dhMultiExecCutRuntimeTarget (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) (minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (keGroupMultiPartyPort F descDecoder sidDecoder) control
    (dhMultiExecCutTarget F descDecoder sidDecoder gen control) minCap

/-- Multi-session `FullRuntimeBudget` concrete source profile pairing `dhMultiConcreteSource` with
`HasPolyRequestCost` on environments. -/
@[expose] def dhMultiExecCutFullConcreteSource (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (descBits elemBits minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR Computational.FullRuntimeBudget :=
  let base := dhMultiConcreteSource F descDecoder sidDecoder control descBits elemBits minCap
  { base with
    tester := fun κ b A C Z draw =>
      base.tester κ b A C Z draw ∧
        HasPolyRequestCost (keGroupMultiPartyPort F descDecoder sidDecoder) control Z }

end Profiles

/-! ### 2. Shared generator, key-validity, and duplex-slot invariant helpers -/

private def KeValid (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (ke : KeState) : Prop :=
  ∀ k, ke.key = some k → k ∈ Set.range (F.encode d)

private theorem keValid_input (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (i : Fin 2)
    {ke : KeState} (hke : KeValid F d ke) :
    KeValid F d (KeState.input i ke).2 := by
  intro k hk
  have hkey : (ke.setReq i).key = ke.key := by fin_cases i <;> rfl
  exact hke k (hkey ▸ hk)

private theorem keValid_backdoor (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (q : KeBackdoor) {ke : KeState} (hke : KeValid F d ke) :
    KeValid F d (KeState.backdoor (fun _ w => F.isElem (d, w)) q ke).2 := by
  intro k hk
  cases q with
  | status => exact hke k hk
  | deliver j =>
    dsimp only [KeState.backdoor] at hk
    split_ifs at hk
    · have hj : ((KeState.setOut ke j).key) = some k := hk
      have heq : (KeState.setOut ke j).key = ke.key := by fin_cases j <;> rfl
      exact hke k (heq ▸ hj)
    · exact hke k hk
  | setKey w =>
    dsimp only [KeState.backdoor] at hk
    split_ifs at hk with hcond
    · obtain rfl := Option.some.inj hk
      exact (F.isElem_eq_true_iff d w).mp (Bool.and_eq_true_iff.mp hcond).2
    · exact hke k hk

private theorem keValid_uniformKey (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {k : List Bool} (hk : k ∈ (uniformKey F d).eval.support) :
    k ∈ Set.range (F.encode d) := by
  supp_cases hk [uniformKey] with ⟨c, -, rfl⟩
  exact ⟨c • F.generator d, rfl⟩

private def DuplexGood (B : ℕ) (ax : DuplexState) : Prop :=
  ∀ i : Fin 2, ∀ m, (ax.get i).msg = some m → m.length ≤ B

private theorem duplexGood_send {B : ℕ} (i : Fin 2) (m : List Bool) {ax : DuplexState}
    (hax : DuplexGood B ax) (hm : m.length ≤ B) :
    DuplexGood B (ax.set i ((ax.get i).submit (fun _ => true) m)) := by
  intro j m' hm'
  by_cases hji : j = i
  · subst hji
    simp only [DuplexState.get_set_self, AuthSlot.submit] at hm'
    split_ifs at hm' with hnone
    · cases hm0 : (ax.get j).msg with
      | none => exact (Option.some.inj hm') ▸ hm
      | some _ => simp [hm0] at hnone
    · exact hax j m' hm'
  · rw [DuplexState.get_set_of_ne _ hji] at hm'
    exact hax j m' hm'

private theorem duplexGood_routed {B : ℕ} (C : Finset (Fin 2))
    (a : RoutedNetQ 2 AuthInput DuplexBackdoor) {ax : DuplexState} (hax : DuplexGood B ax)
    (ha : ∀ i m, a = .inl (i, .send m) → m.length ≤ B) :
    (duplexNetPort.reply (DuplexState.routed (fun _ _ => true) C a ax).1).length ≤ B + 2 ∧
      DuplexGood B (DuplexState.routed (fun _ _ => true) C a ax).2 := by
  have hro := duplexRouted_step_bounds C B a ha ax
  have hs0 : (encSilentOption encBits ax.slot0.msg).length ≤ B + 1 := by
    cases h0 : ax.slot0.msg with
    | none => simp [encSilentOption]
    | some m => exact Nat.succ_le_succ (hax 0 m h0)
  have hs1 : (encSilentOption encBits ax.slot1.msg).length ≤ B + 1 := by
    cases h1 : ax.slot1.msg with
    | none => simp [encSilentOption]
    | some m => exact Nat.succ_le_succ (hax 1 m h1)
  refine ⟨hro.2.2.trans (Nat.succ_le_succ (max_le hs0 hs1)), fun j m hm => ?_⟩
  rcases hro.2.1 j with hc | ⟨m', hm', hmm⟩
  · exact hax j m (hc ▸ hm)
  · exact (Option.some.inj (hm'.symm.trans hm)) ▸ hmm

/-! ### 3. Premise-minimal ideal and real `Computational.ExecCap` theorems -/

section ExecutionCaps

private theorem deriveKey_length_le {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {e : ℕ} {w : List Bool} {B : ℕ}
    (helemB : ∀ x : F.Carrier d, (F.encode d x).length ≤ B) :
    match deriveKey F d e w with | some k => k.length ≤ B | none => True := by
  rw [deriveKey_eq_decode]
  cases F.decode d w
  · trivial
  · exact helemB _

private theorem fkeGroup_party_step_good (F : DecodablePrimeOrderGroupFamily)
    {descCap : ℕ → ℕ} {κ : ℕ} (i : Fin 2) (x : KeGroupInput) (s : KeGroupState F)
    (hds : (F.encDesc s.desc).length ≤ descCap κ) (hkv : KeValid F s.desc s.ke) :
    let res := KeGroupState.input i x s
    (match res.1 with
      | none => True
      | some (.inl d) => d = s.desc
      | some (.inr k) => k ∈ Set.range (F.encode s.desc)) ∧
      ((F.encDesc res.2.desc).length ≤ descCap κ ∧ KeValid F res.2.desc res.2.ke) := by
  cases x with
  | params => exact ⟨rfl, hds, hkv⟩
  | key =>
    refine ⟨?_, hds, keValid_input F s.desc i hkv⟩
    dsimp only [KeGroupState.input, KeState.input]
    have hkey : (s.ke.setReq i).key = s.ke.key := by fin_cases i <;> rfl
    split_ifs
    · rcases hke : s.ke.key with _ | k
      · simp [hkey ▸ hke]
      · simpa [hkey ▸ hke] using hkv k hke
    · trivial

private theorem fkeGroup_party_reply_bound (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (descCap elemCap : ℕ → ℕ) (κ : ℕ)
    (hds : ∀ s : KeGroupState F, (F.encDesc s.desc).length ≤ descCap κ →
      ∀ x : F.Carrier s.desc, (F.encode s.desc x).length ≤ elemCap κ)
    (i : Fin 2) (x : KeGroupInput) (s : KeGroupState F)
    (hds0 : (F.encDesc s.desc).length ≤ descCap κ) (hkv : KeValid F s.desc s.ke) :
    ((keGroupPartyPort F descDecoder).reply (KeGroupState.input i x s).1).length ≤
        descCap κ + elemCap κ + 2 ∧
      (F.encDesc (KeGroupState.input i x s).2.desc).length ≤ descCap κ ∧
      KeValid F (KeGroupState.input i x s).2.desc (KeGroupState.input i x s).2.ke := by
  obtain ⟨hr, hinv'⟩ := fkeGroup_party_step_good F i x s hds0 hkv
  refine ⟨?_, hinv'⟩
  rcases hres : (KeGroupState.input i x s).1 with _ | (d | k) <;> simp only [hres] at hr
  · enc_len [keGroupPartyPort_reply]
  · subst hr
    enc_len [keGroupPartyPort_reply]
  · obtain ⟨x', rfl⟩ := hr
    have := hds s hds0 x'
    enc_len [keGroupPartyPort_reply]

/-- Unconditional ideal-side `Computational.ProtocolCap` for `(fkeGroup F gen).toProtocol`: requires
only `IsPPTOn encUnary F.encDesc gen`, with no `S.IsPPT`, `AdversaryRequestCostBounded S`, or
environment cost assumption (`#10521`). -/
theorem protocolCap_fkeGroup (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    (gen : ℕ → ProbComp F.Desc) (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type}
    (S : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) KeBackdoor (KeGroupStatus F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR) :
    Computational.ProtocolCap (keGroupPartyPort F descDecoder) (keBackdoorPort F descDecoder)
      (fkeGroup F gen).toProtocol S C Z := by
  let party := keGroupPartyPort F descDecoder
  let back := keBackdoorPort F descDecoder
  obtain ⟨descCap, elemCap, _, _, _, _, hgenB, helemB, _⟩ := exists_genBounds_of_isPPTOn F hgen
  refine ⟨fun e => 2 * descCap e.secParam + elemCap e.secParam + 8, by realize_ppt,
    fun e _ o sO s₀ hs₀ => ?_⟩
  refine RepliesFitOn.of_inv (corruptRouter C ((fkeGroup F gen).toProtocol e.secParam C))
    WordInterface.empty (WordInterface.exec party (WordPort.sum party back))
    e.replyBound (2 * descCap e.secParam + elemCap e.secParam + 8)
    (fun s : KeGroupState F =>
      (F.encDesc s.desc).length ≤ descCap e.secParam ∧ KeValid F s.desc s.ke)
    ?_ o (absorbAdversary C S Z e.secParam e.aux) s₀ ?_ sO
  · rintro q (s : KeGroupState F) ⟨r, s'⟩ ⟨hds, hkv⟩ hy
    dsimp only [corruptRouter, fkeGroup, IdealFunctionality.toProtocol, routeNet, StateT.run,
      Functor.map, StateT.map, Pure.pure, StateT.pure] at hy
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
    · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hy <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
      · exact ⟨by enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, party,
          WordPort.sum, keGroupPartyPort_reply], hds, hkv⟩
      · have hb := fkeGroup_party_reply_bound F descDecoder descCap elemCap e.secParam
          (fun s hs => helemB e.secParam s.desc hs) i x s hds hkv
        have hlen := hb.1
        dsimp only [KeGroupState.input] at hlen
        exact ⟨by enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, party,
          WordPort.sum], hb.2⟩
    · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hy
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hy)
        have hb := fkeGroup_party_reply_bound F descDecoder descCap elemCap e.secParam
          (fun s hs => helemB e.secParam s.desc hs) i x s hds hkv
        have hlen := hb.1
        dsimp only [KeGroupState.input] at hlen
        exact ⟨by enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, party, back,
          WordPort.sum], hb.2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
        exact ⟨by enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, party, back,
          WordPort.sum, keGroupPartyPort_reply], hds, hkv⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hy)
      exact ⟨by enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, party, back,
        WordPort.sum, keBackdoorPort_reply, encKeGroupStatus_apply, encKeGroupStatusFields], hds,
        keValid_backdoor F s.desc bq hkv⟩
  · simp only [corruptRouter, fkeGroup, IdealFunctionality.toProtocol, StateT.run,
      ProbComp.eval_bind] at hs₀
    split_ifs at hs₀
    · supp_cases hs₀ with ⟨d, hd, k, hk, rfl⟩
      exact ⟨hgenB e.secParam d hd, fun k' hk' => (Option.some.inj hk') ▸ keValid_uniformKey F d hk⟩
    · supp_cases hs₀ with ⟨d, hd, rfl⟩
      exact ⟨hgenB e.secParam d hd, fun _ hk => by simp at hk⟩

/-- Full ideal-side `Computational.ExecCap` for `(fkeGroup F gen).toProtocol`: requires only `hgen`,
`S.IsPPT`, and `HasPolyRequestCost` on `Z` (no `AdversaryRequestCostBounded` or steadiness on `S`,
`#10521`). -/
theorem execCap_fkeGroup_of_cost (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {S : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) KeBackdoor (KeGroupStatus F) AdvQ AdvR}
    (hS : S.IsPPT (dhIdealNetPort F descDecoder) control) (C : Finset (Fin 2))
    (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR)
    (hcost : HasPolyRequestCost (keGroupPartyPort F descDecoder) control Z) :
    Computational.ExecCap (keGroupPartyPort F descDecoder) (keBackdoorPort F descDecoder) control
      (fkeGroup F gen).toProtocol S C Z :=
  ⟨(hS.liftAdversary (party := keGroupPartyPort F descDecoder)).replyCapOn_of_cost C Z hcost,
    protocolCap_fkeGroup F descDecoder gen hgen S C Z⟩

private theorem keGroupMultiState_input_good (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] (i : Fin 2) (req : SubSessionInput SID KeGroupInput)
    {s y1 : KeGroupMultiState F SID} {r : Option (F.Desc ⊕ List Bool)}
    (hs : ∀ sid ke, assocGet s.sessions sid = some ke → KeValid F s.desc ke)
    (hy : (r, y1) ∈ OracleComp.support (KeGroupMultiState.input i req s)) :
    y1.desc = s.desc ∧
      (∀ sid ke, assocGet y1.sessions sid = some ke → KeValid F s.desc ke) ∧
      (match r with
        | none => True
        | some (.inl d) => d = s.desc
        | some (.inr k) => k ∈ Set.range (F.encode s.desc)) := by
  cases hinp : req.input with
  | params =>
    simp only [KeGroupMultiState.input, hinp] at hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hy)
    exact ⟨rfl, hs, rfl⟩
  | key =>
    simp only [KeGroupMultiState.input, hinp] at hy
    have hke0 : KeValid F s.desc ((assocGet s.sessions req.ssid).getD s.emptySession) := by
      cases hget : assocGet s.sessions req.ssid with
      | none => exact fun _ h => by simp [KeGroupMultiState.emptySession] at h
      | some ke => exact hs req.ssid ke hget
    supp_cases hy with ⟨ke1, hke1, heq⟩
    obtain ⟨hr_eq, hy_eq⟩ := heq
    subst hy_eq
    have hkv1 : KeValid F s.desc ke1 := by
      dsimp only [KeGroupMultiState.resolveKey] at hke1
      split_ifs at hke1
      · supp_cases hke1 with ⟨k, hk, rfl⟩
        exact fun k' hk' => by
          supp_cases hk [uniformKey] with ⟨c, -, rfl⟩
          exact (Option.some.inj hk') ▸ ⟨c • F.generator s.desc, rfl⟩
      · exact (OracleComp.eq_of_mem_supportWith_pure hke1).symm ▸ hke0
    refine ⟨rfl, fun sid ke hget => ?_, ?_⟩
    · by_cases hsid : sid = req.ssid
      · subst hsid
        rw [assocGet_assocSet_self] at hget
        exact Option.some.inj hget ▸ keValid_input F s.desc i hkv1
      · rw [assocGet_assocSet_ne _ hsid] at hget
        exact hs sid ke hget
    · dsimp only [KeState.input, Functor.map] at hr_eq
      have hkey : (ke1.setReq i).key = ke1.key := by fin_cases i <;> rfl
      split_ifs at hr_eq with hout
      · rcases hk : ke1.key with _ | k <;> rw [hkey, hk] at hr_eq
        · rw [Option.map_none] at hr_eq
          subst hr_eq
          trivial
        · rw [Option.map_some] at hr_eq
          subst hr_eq
          exact hkv1 k hk
      · subst hr_eq
        trivial

private theorem keGroupMultiState_party_cap (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (descCap elemCap : ℕ → ℕ) (κ : ℕ)
    (helemB : ∀ d, (F.encDesc d).length ≤ descCap κ →
      ∀ x : F.Carrier d, (F.encode d x).length ≤ elemCap κ)
    (i : Fin 2) (req : SubSessionInput SID KeGroupInput) {s s' : KeGroupMultiState F SID}
    {r : Option (F.Desc ⊕ List Bool)}
    (hds : (F.encDesc s.desc).length ≤ descCap κ)
    (hkv : ∀ sid ke, assocGet s.sessions sid = some ke → KeValid F s.desc ke)
    (hy : (r, s') ∈ OracleComp.support (KeGroupMultiState.input i req s)) :
    ((keGroupMultiPartyPort F descDecoder sidDecoder).reply r).length ≤
        descCap κ + elemCap κ + 2 ∧
      (F.encDesc s'.desc).length ≤ descCap κ ∧
      ∀ sid ke, assocGet s'.sessions sid = some ke → KeValid F s'.desc ke := by
  obtain ⟨hd', hkv', hkr⟩ := keGroupMultiState_input_good F i req hkv hy
  refine ⟨?_, hd'.symm ▸ hds, fun sid ke hget => hd'.symm ▸ hkv' sid ke hget⟩
  rcases r with _ | (d | k)
  · enc_len [keGroupMultiPartyPort_reply, keGroupPartyPort_reply]
  · obtain rfl : d = s.desc := hkr
    enc_len [keGroupMultiPartyPort_reply, keGroupPartyPort_reply]
  · obtain ⟨x', rfl⟩ := hkr
    have := helemB s.desc hds x'
    enc_len [keGroupMultiPartyPort_reply, keGroupPartyPort_reply]

/-- Unconditional ideal-side `Computational.ProtocolCap` for `(fkeGroupMulti F gen SID).toProtocol`:
requires only `IsPPTOn encUnary F.encDesc gen` (`#10521`). -/
theorem protocolCap_fkeGroupMulti (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type}
    (S : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR) :
    Computational.ProtocolCap (keGroupMultiPartyPort F descDecoder sidDecoder)
      (keMultiBackdoorPort F descDecoder sidDecoder)
      (fkeGroupMulti F gen SID).toProtocol S C Z := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let back := keMultiBackdoorPort F descDecoder sidDecoder
  obtain ⟨descCap, elemCap, _, _, _, _, hgenB, helemB, _⟩ := exists_genBounds_of_isPPTOn F hgen
  refine ⟨fun e => 2 * descCap e.secParam + elemCap e.secParam + 8, by realize_ppt,
    fun e _ o sO s₀ hs₀ => RepliesFitOn.of_inv _ _ _ _ _ (fun s : KeGroupMultiState F SID =>
      (F.encDesc s.desc).length ≤ descCap e.secParam ∧
        ∀ sid ke, assocGet s.sessions sid = some ke → KeValid F s.desc ke) ?_ _ _ s₀ ?_ sO⟩
  · rintro q (s : KeGroupMultiState F SID) ⟨r, (s' : KeGroupMultiState F SID)⟩ ⟨hds, hkv⟩ hy
    dsimp only [corruptRouter, fkeGroupMulti, IdealFunctionality.toProtocol, routeNet] at hy
    rcases q with ⟨i, req⟩ | (⟨i, req⟩ | bq)
    · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte, StateT.run] at hy
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
        exact ⟨by enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, party,
          WordPort.sum, keGroupMultiPartyPort_reply, keGroupPartyPort_reply], hds, hkv⟩
      · obtain ⟨_, hd', hc2⟩ := keGroupMultiState_party_cap F descDecoder sidDecoder descCap
          elemCap e.secParam (helemB e.secParam) i req hds hkv (ProbComp.support_eval _ ▸
            ProbOracleComp.support_sample _ ▸ ProbOracleComp.support_lowerWith_subset _ _ _ hy)
        exact ⟨by enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, party,
          WordPort.sum], hd', hc2⟩
    · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte, Functor.map, StateT.map, StateT.run,
        ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] at hy
      · supp_cases hy with ⟨⟨r0, _⟩, hm, rfl, rfl⟩
        obtain ⟨_, hd', hc2⟩ := keGroupMultiState_party_cap F descDecoder sidDecoder descCap
          elemCap e.secParam (helemB e.secParam) i req hds hkv (ProbComp.support_eval _ ▸
            ProbOracleComp.support_sample _ ▸ ProbOracleComp.support_lowerWith_subset _ _ _ hm)
        exact ⟨by enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, party, back,
          WordPort.sum], hd', hc2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
        exact ⟨by enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, party, back,
          WordPort.sum, keGroupMultiPartyPort_reply, keGroupPartyPort_reply], hds, hkv⟩
    · simp only [StateT.run, Functor.map, StateT.map, ProbOracleComp.sample_pure,
        ProbOracleComp.lowerWith_bind] at hy
      supp_cases hy with ⟨⟨r0, s0⟩, hm, hr⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hm)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hr)
      have hlen (bq' : KeMultiBackdoor SID) : ((WordInterface.exec party
          (WordPort.sum party back)).reply (.inr (.inr bq'))
          (Sum.inr (KeGroupMultiState.backdoor F bq' s).1)).length ≤
          2 * descCap e.secParam + elemCap e.secParam + 8 := by
        rcases bq' with ⟨⟩ | b <;> enc_len [WordInterface.exec, WordInterface.sum,
          WordInterface.net, party, back, WordPort.sum, keMultiBackdoorPort_reply,
          keBackdoorPort_reply, encKeGroupStatus_apply, encKeGroupStatusFields,
          KeGroupMultiState.backdoor]
      rcases bq with ⟨⟩ | b
      · exact ⟨hlen (.inl ()), hds, hkv⟩
      · refine ⟨hlen (.inr b), hds, fun sid ke hget => ?_⟩
        by_cases hsid : sid = b.ssid
        · subst hsid
          obtain rfl := Option.some.inj (assocGet_assocSet_self s.sessions b.ssid _ ▸ hget)
          exact keValid_backdoor F s.desc b.query fun k hk =>
            match hg0 : assocGet s.sessions b.ssid with
            | none => by simp [hg0, KeGroupMultiState.emptySession] at hk
            | some ke0 => hkv b.ssid ke0 hg0 k (by simpa [hg0] using hk)
        · exact hkv sid ke (assocGet_assocSet_ne s.sessions hsid _ ▸ hget)
  · simp only [corruptRouter, fkeGroupMulti, IdealFunctionality.toProtocol, StateT.run,
      ProbComp.eval_bind, ProbComp.eval_pure] at hs₀
    supp_cases hs₀ with ⟨d, hd, rfl⟩
    exact ⟨hgenB e.secParam d hd, fun _ _ h => by simp at h⟩

/-- Full ideal-side `Computational.ExecCap` for `(fkeGroupMulti F gen SID).toProtocol`: requires
only `hgen`, `S.IsPPT`, and `HasPolyRequestCost` on `Z` (`#10521`). -/
theorem execCap_fkeGroupMulti_of_cost (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {S : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) AdvQ AdvR}
    (hS : S.IsPPT (dhMultiIdealNetPort F descDecoder sidDecoder) control) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (hcost : HasPolyRequestCost (keGroupMultiPartyPort F descDecoder sidDecoder) control Z) :
    Computational.ExecCap (keGroupMultiPartyPort F descDecoder sidDecoder)
      (keMultiBackdoorPort F descDecoder sidDecoder) control
      (fkeGroupMulti F gen SID).toProtocol S C Z :=
  ⟨(hS.liftAdversary (party := keGroupMultiPartyPort F descDecoder sidDecoder)).replyCapOn_of_cost
      C Z hcost,
    protocolCap_fkeGroupMulti F descDecoder sidDecoder gen hgen S C Z⟩

private theorem dh_keyStep_core (F : DecodablePrimeOrderGroupFamily) {E B : ℕ}
    (d : F.Desc) (i : Fin 2) (e : ℕ) (started : Bool) (ax : DuplexState)
    (helemB : ∀ x : F.Carrier d, (F.encode d x).length ≤ E) (hEB : E ≤ B)
    (hax : DuplexGood B ax) :
    let ax' := if !started then ax.set i ((ax.get i).submit (fun _ => true)
      (shareWord F d e)) else ax
    (encSilentOption (encSum F.encDesc encBits)
      (Sum.inr <$> (ax'.get (1 - i)).read.bind (deriveKey F d e))).length ≤ B + 4 ∧
      DuplexGood B ax' := by
  have hd1 : DuplexGood B (if !started then ax.set i ((ax.get i).submit (fun _ => true)
      (shareWord F d e)) else ax) := by
    split_ifs
    · exact duplexGood_send i _ hax (shareWord_eq_encode F d e ▸ (helemB _).trans hEB)
    · exact hax
  refine ⟨?_, hd1⟩
  rcases hr : ((if !started then ax.set i ((ax.get i).submit (fun _ => true)
      (shareWord F d e)) else ax).get (1 - i)).read with _ | w
  · simp only [Option.bind_none, Functor.map, Option.map_none, encSilentOption_none,
      List.length_nil]
    omega
  · have hdw := deriveKey_length_le (d := d) (e := e) (w := w) helemB
    cases hd : deriveKey F d e w with
    | none =>
      simp only [Option.bind_some, hd, Functor.map, Option.map_none, encSilentOption_none,
        List.length_nil]
      omega
    | some k =>
      simp only [hd] at hdw
      have hdw' := hdw.trans hEB
      simp only [Option.bind_some, hd, Functor.map, Option.map_some, encOption_some, encBits_apply,
        encSum_inr, List.length_cons]
      omega

private theorem dhReal_duplex_cap (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (C : Finset (Fin 2)) (M : ℕ)
    (a : RoutedNetQ 2 AuthInput DuplexBackdoor) (s2 : DuplexState) (hax : DuplexGood M s2)
    (hreq : ((WordInterface.exec (keGroupPartyPort F descDecoder)
      (dhRealNetPort F descDecoder)).request (.inr (.inr (.inr a)))).length < M) :
    (duplexNetPort.reply (DuplexState.routed (fun _ _ => true) C a s2).1).length ≤ M + 2 ∧
      DuplexGood M (DuplexState.routed (fun _ _ => true) C a s2).2 :=
  duplexGood_routed C a hax fun j m hm => by
    subst hm
    have hm0 : m.length ≤
        ((dhRealNetPort F descDecoder).query (.inr (.inr (.inl (j, .send m))))).length := by
      enc_len [dhRealNetPort, WordPort.sum, dhRawNetPort_query, duplexNetPort,
        duplexPartyPort_query, WordPort.party, authInputPort_query, length_encAuthInput_send]
    exact hm0.trans (Nat.le_of_lt hreq)

private theorem protocolCap_dhReal_of_cost (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR}
    (hAcost : AdversaryRequestCostBounded (dhRealNetPort F descDecoder) control A)
    (C : Finset (Fin 2)) (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR)
    (hcost : HasPolyRequestCost (keGroupPartyPort F descDecoder) control Z) :
    Computational.ProtocolCap (keGroupPartyPort F descDecoder) (dhRawNetPort F descDecoder)
      (dhReal F gen) A C Z := by
  let party := keGroupPartyPort F descDecoder
  let realNet := dhRealNetPort F descDecoder
  obtain ⟨descCap, elemCap, _, _, _, _, hgenB, helemB, _⟩ := exists_genBounds_of_isPPTOn F hgen
  obtain ⟨B, _, hZ'⟩ := hasPolyRequestCost_absorbAdversary party realNet control hAcost C Z hcost
  refine ⟨fun e => descCap e.secParam + elemCap e.secParam + B (e.secParam, e.aux) + 12,
    by realize_ppt, fun e _ o sO s₀ hs₀ => repliesFitOn_of_cost_inv (B := B
      (e.secParam, e.aux)) (fun s : DhState F × DuplexState =>
        (F.encDesc s.1.desc).length ≤ descCap e.secParam ∧
          DuplexGood (B (e.secParam, e.aux) + elemCap e.secParam) s.2)
      ?_ o _ (hZ' e.secParam e.aux) s₀ ?_ sO⟩
  · rintro q ⟨s1 : DhState F, s2 : DuplexState⟩ ⟨r, s'⟩ ⟨hds, hax⟩ hreq hy
    dsimp only at hds hax
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (⟨⟩ | a))
    · by_cases hi : i ∈ C
      · dsimp only [dhRealMachine] at hy
        rw [corruptRouter_handle_inl_of_mem C _ hi] at hy
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
        exact ⟨by enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, party,
          WordPort.sum, keGroupPartyPort_reply], hds, hax⟩
      · cases x
        · rw [dhRealMachine_handle_params F gen e.secParam C hi s1 s2] at hy
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
          exact ⟨by enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, party,
            WordPort.sum, keGroupPartyPort_reply], hds, hax⟩
        · rw [dhRealMachine_handle_key F gen e.secParam C hi s1 s2] at hy
          obtain ⟨hrep, hax'⟩ := dh_keyStep_core F s1.desc i (s1.exps.get i) (s1.started i) s2
            (helemB e.secParam s1.desc hds) (Nat.le_add_left _ _) hax
          have hds' : (dhRealKeyStep F i s1 s2).2.1.desc = s1.desc := by
            dsimp only [dhRealKeyStep, DhState.setStarted]
            split_ifs <;> rfl
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
          change (encSilentOption (encSum F.encDesc encBits) _).length ≤ _ at hrep
          exact ⟨by enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, party,
            WordPort.sum, keGroupPartyPort_reply, dhRealKeyStep], hds'.symm ▸ hds, hax'⟩
    · rw [dhRealMachine_handle_inr_inl F gen e.secParam C i x s1 s2] at hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
      exact ⟨by enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, party, realNet,
        WordPort.sum, keGroupPartyPort_reply], hds, hax⟩
    · rw [dhRealMachine_handle_net_params F gen e.secParam C s1 s2] at hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
      exact ⟨by enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, party, realNet,
        WordPort.sum, dhRawNetPort_reply], hds, hax⟩
    · rw [dhRealMachine_handle_net_duplex F gen e.secParam C a s1 s2] at hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
      obtain ⟨hrep, hax'⟩ := dhReal_duplex_cap F descDecoder C (B (e.secParam, e.aux) +
        elemCap e.secParam) a s2 hax (Nat.lt_of_lt_of_le hreq (Nat.le_add_right _ _))
      change ((encSum duplexPartyPort.reply duplexBackdoorPort.reply) _).length ≤ _ at hrep
      exact ⟨by enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, party, realNet,
        WordPort.sum, dhRawNetPort_reply], hds, hax'⟩
  · simp only [corruptRouter, dhReal, compose, hybridWrap, dhProtocol, fauthDuplex,
      IdealFunctionality.toProtocol, Machine.comp, StateT.run, ProbComp.eval_bind,
      ProbComp.eval_pure, bind_assoc, pure_bind] at hs₀
    supp_cases hs₀ with ⟨d, hd, _, -, _, -, rfl⟩
    exact ⟨hgenB e.secParam d hd, fun i _ hm => by fin_cases i <;> simp [DuplexState.get] at hm⟩

/-- Real-side `Computational.ExecCap` for `dhReal F gen`: requires only `hgen`, `hA : A.IsPPT`,
`hAcost : AdversaryRequestCostBounded` (no `SteadyAdversaryAdmissible` or
`DhAdversaryAdmissible`), and `hcost : HasPolyRequestCost` (`#10521`, `#5293`). -/
theorem execCap_dhReal_of_cost (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR}
    (hA : A.IsPPT (dhRealNetPort F descDecoder) control)
    (hAcost : AdversaryRequestCostBounded (dhRealNetPort F descDecoder) control A)
    (C : Finset (Fin 2)) (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR)
    (hcost : HasPolyRequestCost (keGroupPartyPort F descDecoder) control Z) :
    Computational.ExecCap (keGroupPartyPort F descDecoder) (dhRawNetPort F descDecoder) control
      (dhReal F gen) A C Z :=
  ⟨(hA.liftAdversary (party := keGroupPartyPort F descDecoder)).replyCapOn_of_cost C Z hcost,
    protocolCap_dhReal_of_cost F descDecoder gen hgen hAcost C Z hcost⟩

private theorem dhMultiReal_duplex_cap (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc) (C : Finset (Fin 2))
    (M L κ lim : ℕ)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (s1 : DhMultiState F SID) (s2 : SID → Option DuplexState)
    (r : Option (F.Desc ⊕ List Bool) ⊕ DhNetR F)
    (s' : DhMultiState F SID × (SID → Option DuplexState))
    (hax : ∀ sid, DuplexGood M ((s2 sid).getD { secParam := κ }))
    (hreq : ((WordInterface.exec (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)).request (.inr (.inr (.inr a)))).length < M)
    (hML : M + 6 ≤ L)
    (hy : (r, s') ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim
      (((dhMultiRealMachine F gen SID κ C).handle (.inr (.inr (.inr a)))).run (s1, s2)))) :
    ((dhMultiRealNetPort F descDecoder sidDecoder).reply r).length ≤ L ∧
      s'.1 = s1 ∧ ∀ sid, DuplexGood M ((s'.2 sid).getD { secParam := κ }) := by
  have hm := (congrArg (fun p : PMF _ => (r, s') ∈ p.support)
    (dhMultiRealMachine_handle_inr_inr_inr F gen κ C a s1 s2)).mp
    (mem_closeEval_of_mem_lowerWith_empty hy)
  have htail (sid0 : SID) (a0 : RoutedNetQ 2 AuthInput DuplexBackdoor)
      (ha0 : ∀ j m, a0 = .inl (j, .send m) → m.length ≤ M)
      (hp : (r, s') ∈ (PMF.pure (.inr (.inr (DuplexState.routed (fun _ _ => true) C a0
        ((s2 sid0).getD { secParam := κ })).1), (s1, Function.update s2 sid0
        (some (DuplexState.routed (fun _ _ => true) C a0
          ((s2 sid0).getD { secParam := κ })).2)))).support) :
      ((dhMultiRealNetPort F descDecoder sidDecoder).reply r).length ≤ L ∧
        s'.1 = s1 ∧ ∀ sid, DuplexGood M ((s'.2 sid).getD { secParam := κ }) := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hp)
    obtain ⟨hrep, hax'⟩ := duplexGood_routed C a0 (hax sid0) ha0
    rw [dhMultiRealNetPort, WordPort.sum, encSum_inr, dhMultiRawNetPort_reply, encSum_inr,
      duplexMultiNetPort_reply, List.length_cons, List.length_cons]
    refine ⟨(Nat.add_le_add_right (Nat.add_le_add_right hrep 1) 1).trans (by omega), rfl,
      fun sid => ?_⟩
    by_cases hsid : sid = sid0
    · subst hsid
      simp only [Function.update, ↓reduceDIte]
      exact hax'
    · exact (congrArg (fun x => DuplexGood M (x.getD { secParam := κ }))
        (Function.update_of_ne hsid _ s2)).mpr (hax sid)
  rcases a with ⟨i, ⟨sid0, x0⟩⟩ | ⟨sid0, b0⟩ <;> dsimp only at hm
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hm
    · exact htail sid0 (.inl (i, x0)) (fun j m hm' => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj hm')
        exact (length_routed_send_and_sid_le F descDecoder sidDecoder
          (.inl (i, ⟨sid0, .send m⟩))).2.trans (Nat.le_of_lt hreq)) hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)
      exact ⟨by enc_len [dhMultiRealNetPort, WordPort.sum, dhMultiRawNetPort_reply,
        duplexMultiNetPort_reply, duplexMultiPartyPort_reply, duplexPartyPort_reply], rfl, hax⟩
  · exact htail sid0 (.inr b0) (fun _ _ h => by cases h) hm

private theorem protocolCap_dhMultiReal_of_cost (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR}
    (hAcost : AdversaryRequestCostBounded (dhMultiRealNetPort F descDecoder sidDecoder) control A)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (hcost : HasPolyRequestCost (keGroupMultiPartyPort F descDecoder sidDecoder) control Z) :
    Computational.ProtocolCap (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRawNetPort F descDecoder sidDecoder) (dhMultiReal F gen SID) A C Z := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let realNet := dhMultiRealNetPort F descDecoder sidDecoder
  obtain ⟨descCap, elemCap, _, _, _, _, hgenB, helemB, _⟩ := exists_genBounds_of_isPPTOn F hgen
  obtain ⟨B, _, hZ'⟩ := hasPolyRequestCost_absorbAdversary party realNet control hAcost C Z hcost
  refine ⟨fun e => descCap e.secParam + elemCap e.secParam + B (e.secParam, e.aux) + 12,
    by realize_ppt, fun e _ o sO s₀ hs₀ => repliesFitOn_of_cost_inv (B := B
      (e.secParam, e.aux)) (fun s : DhMultiState F SID × (SID → Option DuplexState) =>
        (F.encDesc s.1.desc).length ≤ descCap e.secParam ∧
          ∀ sid, DuplexGood (B (e.secParam, e.aux) + elemCap e.secParam)
            ((s.2 sid).getD { secParam := e.secParam })) ?_ o _ (hZ' e.secParam e.aux) s₀ ?_ sO⟩
  · rintro q ⟨s1 : DhMultiState F SID, s2 : SID → Option DuplexState⟩ ⟨r, s'⟩ ⟨hds, hax⟩ hreq hy
    dsimp only at hds hax
    rcases q with ⟨i, req⟩ | (⟨i, req⟩ | (⟨⟩ | a))
    · by_cases hi : i ∈ C
      · rw [corruptRouter_handle_inl_of_mem C _ hi] at hy
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
        exact ⟨by enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, party,
          WordPort.sum, keGroupMultiPartyPort_reply, keGroupPartyPort_reply], hds, hax⟩
      · rcases req with ⟨sid, ⟨⟩ | ⟨⟩⟩
        · rw [dhMultiRealMachine_handle_inl_params F gen e.secParam C hi sid ⟨s1, s2⟩] at hy
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
          exact ⟨by enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, party,
            WordPort.sum, keGroupMultiPartyPort_reply, keGroupPartyPort_reply], hds, hax⟩
        · have hm := mem_closeEval_of_mem_lowerWith_empty hy
          rw [dhMultiRealMachine_handle_inl_key F gen e.secParam C hi sid s1 s2] at hm
          supp_cases hm with ⟨e0, -, heq⟩
          obtain ⟨hrep, hkg2⟩ := dh_keyStep_core F s1.desc i (e0.get i)
            (((assocGet s1.sessions sid).getD {}).started i) ((s2 sid).getD
              { secParam := e.secParam }) (helemB e.secParam s1.desc hds) (Nat.le_add_left _ _)
            (hax sid)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          dsimp only [WordInterface.exec, WordInterface.sum, WordInterface.net, party,
            WordPort.sum, keGroupMultiPartyPort_reply, keGroupPartyPort_reply, dhMultiRealKeyStep]
          refine ⟨hrep.trans (by omega), hds, fun u => ?_⟩
          by_cases hsid : u = sid
          · simpa [Function.update, dhMultiRealKeyStep, fauthDuplex, hsid] using hkg2
          · simpa [Function.update, fauthDuplex, hsid] using hax u
    · rw [dhMultiRealMachine_handle_inr_inl F gen e.secParam C i req s1 s2] at hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
      exact ⟨by enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, party, realNet,
        WordPort.sum, keGroupMultiPartyPort_reply, keGroupPartyPort_reply], hds, hax⟩
    · rw [dhMultiRealMachine_handle_inr_inr_inl F gen e.secParam C ⟨s1, s2⟩] at hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
      exact ⟨by enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, party, realNet,
        WordPort.sum, dhMultiRawNetPort_reply], hds, hax⟩
    · obtain ⟨hrep, hds', hax'⟩ := dhMultiReal_duplex_cap F descDecoder sidDecoder gen C
        (B (e.secParam, e.aux) + elemCap e.secParam)
        (descCap e.secParam + elemCap e.secParam + B (e.secParam, e.aux) + 12)
        e.secParam e.replyBound a s1 s2 r s' hax (Nat.lt_of_lt_of_le hreq (Nat.le_add_right _ _))
        (by omega) hy
      exact ⟨hrep, hds'.symm ▸ hds, hax'⟩
  · simp only [corruptRouter, dhMultiReal, compose, dhMultiProtocol, hybridWrap,
      IdealFunctionality.multiSessionProtocol, Machine.comp, StateT.run, ProbComp.eval_bind,
      ProbComp.eval_pure, bind_assoc, pure_bind] at hs₀
    supp_cases hs₀ with ⟨d, hd, rfl⟩
    exact ⟨hgenB e.secParam d hd, fun _ i _ hm =>
      by fin_cases i <;> simp [Option.getD, DuplexState.get] at hm⟩

/-- Real-side `Computational.ExecCap` for `dhMultiReal F gen SID`: requires only `hgen`,
`hA : A.IsPPT`, `hAcost : AdversaryRequestCostBounded` (no `SteadyAdversaryAdmissible` or
`DhMultiAdversaryAdmissible`), and `hcost : HasPolyRequestCost` (`#10521`, `#5293`). -/
theorem execCap_dhMultiReal_of_cost (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR}
    (hA : A.IsPPT (dhMultiRealNetPort F descDecoder sidDecoder) control)
    (hAcost : AdversaryRequestCostBounded (dhMultiRealNetPort F descDecoder sidDecoder) control A)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (hcost : HasPolyRequestCost (keGroupMultiPartyPort F descDecoder sidDecoder) control Z) :
    Computational.ExecCap (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRawNetPort F descDecoder sidDecoder) control (dhMultiReal F gen SID) A C Z :=
  ⟨(hA.liftAdversary (party := keGroupMultiPartyPort F descDecoder sidDecoder)).replyCapOn_of_cost
      C Z hcost,
    protocolCap_dhMultiReal_of_cost F descDecoder sidDecoder gen hgen hAcost C Z hcost⟩

end ExecutionCaps

/-! ### 4. `Profile.execCut` asymptotic and concrete witnesses and emulation -/

section Emulation

/-- Single-session `Profile.execCut`-hardened witness for `dummyAdversary` and `dhSim F` under
`DDH` and `hgen` (`#10521`). -/
theorem dh_execCut_dummy_witness_of_ddh (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)) :
    Computational.Witness (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder)
      (dhExecCutSource F descDecoder (dhRealNetPort F descDecoder))
      (dhExecCutTarget F descDecoder gen (dhRealNetPort F descDecoder))
      (dhReal F gen) (fkeGroup F gen).toProtocol
      (dummyAdversary 2 DhRealQ (DhRealR F)) (dhSim F) where
  eligible := ⟨isPPT_dhSim F descDecoder, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fkeGroup_of_cost F descDecoder gen hgen
    (isPPT_dhSim F descDecoder) C Z hZ.2⟩
  close C Z hZ := (dhDummyWitness_of_ddh F descDecoder gen hddh).close C Z
    ⟨hZ.1, (dhSource_tests_dummy F descDecoder C hZ.1).2⟩

/-- Single-session `Profile.execCut`-hardened witness for any `dhExecCutSource`-eligible adversary
`A` and `compSim (dhSim F) A` under `DDH` and `hgen` (`#10521`, `#5293`). -/
theorem dh_execCut_witness_of_ddh (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval))
    (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR)
    (hA : (dhExecCutSource F descDecoder control).Eligible control A) :
    Computational.Witness (keGroupPartyPort F descDecoder) control
      (dhExecCutSource F descDecoder control) (dhExecCutTarget F descDecoder gen control)
      (dhReal F gen) (fkeGroup F gen).toProtocol A (compSim (dhSim F) A) where
  eligible := ⟨isPPT_compSim_dhSim F descDecoder hA.2, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fkeGroup_of_cost F descDecoder gen hgen
    (isPPT_compSim_dhSim F descDecoder hA.2) C Z hZ.2⟩
  close C Z hZ := (dhWitness_of_ddh F descDecoder gen control hddh A hA).close C Z
    ⟨hZ.1, (hA.1.liftAdversary (party := keGroupPartyPort F descDecoder)).replyCapOn_of_cost C Z
      hZ.2⟩

/-- Single-session `Profile.execCut`-hardened computational UC emulation under `DDH` and `hgen`
(`#10521`, `#5293`). -/
theorem dh_emulatesOn_execCut_admissible_of_ddh (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)) :
    Computational.EmulatesOn (keGroupPartyPort F descDecoder) control
      (dhExecCutSource F descDecoder control) (dhExecCutTarget F descDecoder gen control)
      (dhReal F gen) (fkeGroup F gen).toProtocol :=
  fun A hA =>
    ⟨compSim (dhSim F) A, dh_execCut_witness_of_ddh F descDecoder gen hgen control hddh A hA⟩

/-- Single-session unconditional `0`-error corrupted (`C.Nonempty`) `RuntimeBudget` concrete witness
for `dummyAdversary` and `dhSim F` into `dhExecCutRuntimeTarget` (`#10521`). -/
theorem dh_corrupt_execCut_dummy_concreteWitness (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {minCap₁ minCap₂ : ℕ → ℕ}
    (hcap : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    Computational.ConcreteWitness
      (dhCorruptExecCutRuntimeSource F descDecoder (dhRealNetPort F descDecoder) minCap₁)
      (dhExecCutRuntimeTarget F descDecoder gen (dhRealNetPort F descDecoder) minCap₂)
      (dhReal F gen) (fkeGroup F gen).toProtocol
      (dummyAdversary 2 DhRealQ (DhRealR F)) (dhSim F) (fun _ b => b) (fun _ _ => 0) where
  eligible := ⟨isPPT_dhSim F descDecoder, trivial⟩
  carry κ _ C Z _ hT := ⟨execCap_fkeGroup_of_cost F descDecoder gen hgen
    (isPPT_dhSim F descDecoder) C Z hT.1.1, (hcap κ).trans hT.2.1, hT.2.2⟩
  bound κ _ C Z draw hT := by
    have heq :
        Computational.sampled (exec (dhReal F gen)
          (dummyAdversary 2 DhRealQ (DhRealR F)) C Z) draw κ =
        Computational.sampled (exec (fkeGroup F gen).toProtocol (dhSim F) C Z) draw κ := by
      unfold Computational.sampled
      congr 1
      funext aux
      simpa only [exec_compSim, absorbAdversary_dummy] using
        eval_exec_dh_eq_of_nonempty F gen (dummyAdversary 2 DhRealQ (DhRealR F)) hT.1.2 Z κ aux
    rw [heq, Game.advantage_self]

/-- Single-session unconditional `0`-error corrupted (`C.Nonempty`) `RuntimeBudget` concrete witness
for `dhExecCutSource`-eligible `A` and `compSim (dhSim F) A` into `dhExecCutRuntimeTarget`. -/
theorem dh_corrupt_execCut_concreteWitness (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {minCap₁ minCap₂ : ℕ → ℕ} (hcap : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR)
    (hA : (dhExecCutSource F descDecoder control).Eligible control A) :
    Computational.ConcreteWitness
      (dhCorruptExecCutRuntimeSource F descDecoder control minCap₁)
      (dhExecCutRuntimeTarget F descDecoder gen control minCap₂)
      (dhReal F gen) (fkeGroup F gen).toProtocol A (compSim (dhSim F) A)
      (fun _ b => b) (fun _ _ => 0) where
  eligible := ⟨isPPT_compSim_dhSim F descDecoder hA.2, trivial⟩
  carry κ _ C Z _ hT := ⟨execCap_fkeGroup_of_cost F descDecoder gen hgen
    (isPPT_compSim_dhSim F descDecoder hA.2) C Z hT.1.1, (hcap κ).trans hT.2.1, hT.2.2⟩
  bound κ _ C Z draw hT := by
    have heq :
        Computational.sampled (exec (dhReal F gen) A C Z) draw κ =
        Computational.sampled
          (exec (fkeGroup F gen).toProtocol (compSim (dhSim F) A) C Z) draw κ := by
      unfold Computational.sampled
      congr 1
      funext aux
      exact eval_exec_dh_eq_of_nonempty F gen A hT.1.2 Z κ aux
    rw [heq, Game.advantage_self]

/-- Single-session unconditional `0`-error corrupted (`C.Nonempty`) `ConcreteEmulates` over
`RuntimeBudget` into `dhExecCutRuntimeTarget`. -/
theorem dh_corrupt_execCut_concreteEmulates_admissible (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {minCap₁ minCap₂ : ℕ → ℕ} (hcap : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    Computational.ConcreteEmulates
      (dhCorruptExecCutRuntimeSource F descDecoder control minCap₁)
      (dhExecCutRuntimeTarget F descDecoder gen control minCap₂)
      (dhReal F gen) (fkeGroup F gen).toProtocol (fun _ b => b) (fun _ _ => 0) :=
  fun A hA => ⟨compSim (dhSim F) A,
    dh_corrupt_execCut_concreteWitness F descDecoder gen hgen control hcap A hA⟩

/-- Multi-session `Profile.execCut`-hardened witness for `dummyAdversary` and `dhMultiSim F SID`
under `DDH` and `hgen` (`#10521`, `#11047`). -/
theorem dhMulti_execCut_dummy_witness_of_ddh (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)) :
    Computational.Witness (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)
      (dhMultiExecCutSource F descDecoder sidDecoder (dhMultiRealNetPort F descDecoder sidDecoder))
      (dhMultiExecCutTarget F descDecoder sidDecoder gen
        (dhMultiRealNetPort F descDecoder sidDecoder))
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
      (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) (dhMultiSim F SID) where
  eligible := ⟨isPPT_dhMultiSim F descDecoder sidDecoder, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fkeGroupMulti_of_cost F descDecoder sidDecoder gen hgen
    (isPPT_dhMultiSim F descDecoder sidDecoder) C Z hZ.2⟩
  close C Z hZ := (dhMultiDummyWitness_of_ddh F descDecoder sidDecoder gen hgen hddh).close C Z
    ⟨hZ.1, (dhMultiSource_tests_dummy F descDecoder sidDecoder C hZ.1).2⟩

/-- Multi-session `Profile.execCut`-hardened witness for any `dhMultiExecCutSource`-eligible
adversary `A` and `compSim (dhMultiSim F SID) A` under `DDH` and `hgen` (`#10521`, `#11047`). -/
theorem dhMulti_execCut_witness_of_ddh (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval))
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (hA : (dhMultiExecCutSource F descDecoder sidDecoder control).Eligible control A) :
    Computational.Witness (keGroupMultiPartyPort F descDecoder sidDecoder) control
      (dhMultiExecCutSource F descDecoder sidDecoder control)
      (dhMultiExecCutTarget F descDecoder sidDecoder gen control)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
      A (compSim (dhMultiSim F SID) A) where
  eligible := ⟨isPPT_compSim_dhMultiSim F descDecoder sidDecoder hA.2, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fkeGroupMulti_of_cost F descDecoder sidDecoder gen hgen
    (isPPT_compSim_dhMultiSim F descDecoder sidDecoder hA.2) C Z hZ.2⟩
  close C Z hZ :=
    (dhMultiWitness_of_ddh F descDecoder sidDecoder gen hgen control hddh A hA).close C Z
      ⟨hZ.1, (hA.1.liftAdversary
        (party := keGroupMultiPartyPort F descDecoder sidDecoder)).replyCapOn_of_cost
        C Z hZ.2⟩

/-- Multi-session `Profile.execCut`-hardened computational UC emulation under `DDH` and `hgen`
(`#10521`, `#11047`). -/
theorem dhMulti_emulatesOn_execCut_admissible_of_ddh (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)) :
    Computational.EmulatesOn (keGroupMultiPartyPort F descDecoder sidDecoder) control
      (dhMultiExecCutSource F descDecoder sidDecoder control)
      (dhMultiExecCutTarget F descDecoder sidDecoder gen control)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol :=
  fun A hA => ⟨compSim (dhMultiSim F SID) A,
    dhMulti_execCut_witness_of_ddh F descDecoder sidDecoder gen hgen control hddh A hA⟩

/-- Multi-session unconditional `0`-error corrupted (`C.Nonempty`) `RuntimeBudget` concrete witness
for `dummyAdversary` and `dhMultiSim F SID` into `dhMultiExecCutRuntimeTarget` (`#10521`). -/
theorem dhMulti_corrupt_execCut_dummy_concreteWitness (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {minCap₁ minCap₂ : ℕ → ℕ}
    (hcap : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    Computational.ConcreteWitness
      (dhMultiCorruptExecCutRuntimeSource F descDecoder sidDecoder
        (dhMultiRealNetPort F descDecoder sidDecoder) minCap₁)
      (dhMultiExecCutRuntimeTarget F descDecoder sidDecoder gen
        (dhMultiRealNetPort F descDecoder sidDecoder) minCap₂)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
      (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) (dhMultiSim F SID)
      (fun _ b => b) (fun _ _ => 0) where
  eligible := ⟨isPPT_dhMultiSim F descDecoder sidDecoder, trivial⟩
  carry κ _ C Z _ hT := ⟨execCap_fkeGroupMulti_of_cost F descDecoder sidDecoder gen hgen
    (isPPT_dhMultiSim F descDecoder sidDecoder) C Z hT.1.1, (hcap κ).trans hT.2.1, hT.2.2⟩
  bound κ _ C Z draw hT := by
    have heq :
        Computational.sampled (exec (dhMultiReal F gen SID)
          (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) C Z) draw κ =
        Computational.sampled
          (exec (fkeGroupMulti F gen SID).toProtocol (dhMultiSim F SID) C Z) draw κ := by
      unfold Computational.sampled
      congr 1
      funext aux
      simpa only [exec_compSim, absorbAdversary_dummy] using
        eval_exec_dhMulti_eq_of_nonempty F gen C hT.1.2
          (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) Z κ aux
    rw [heq, Game.advantage_self]

/-- Multi-session unconditional `0`-error corrupted (`C.Nonempty`) `RuntimeBudget` concrete witness
for `dhMultiExecCutSource`-eligible `A` and `compSim (dhMultiSim F SID) A` into
`dhMultiExecCutRuntimeTarget`. -/
theorem dhMulti_corrupt_execCut_concreteWitness (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {minCap₁ minCap₂ : ℕ → ℕ} (hcap : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (hA : (dhMultiExecCutSource F descDecoder sidDecoder control).Eligible control A) :
    Computational.ConcreteWitness
      (dhMultiCorruptExecCutRuntimeSource F descDecoder sidDecoder control minCap₁)
      (dhMultiExecCutRuntimeTarget F descDecoder sidDecoder gen control minCap₂)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol A
      (compSim (dhMultiSim F SID) A) (fun _ b => b) (fun _ _ => 0) where
  eligible := ⟨isPPT_compSim_dhMultiSim F descDecoder sidDecoder hA.2, trivial⟩
  carry κ _ C Z _ hT := ⟨execCap_fkeGroupMulti_of_cost F descDecoder sidDecoder gen hgen
    (isPPT_compSim_dhMultiSim F descDecoder sidDecoder hA.2) C Z hT.1.1,
    (hcap κ).trans hT.2.1, hT.2.2⟩
  bound κ _ C Z draw hT := by
    have heq :
        Computational.sampled (exec (dhMultiReal F gen SID) A C Z) draw κ =
        Computational.sampled
          (exec (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A) C Z)
          draw κ := by
      unfold Computational.sampled
      congr 1
      funext aux
      exact eval_exec_dhMulti_eq_of_nonempty F gen C hT.1.2 A Z κ aux
    rw [heq, Game.advantage_self]

/-- Multi-session unconditional `0`-error corrupted (`C.Nonempty`) `ConcreteEmulates` over
`RuntimeBudget` into `dhMultiExecCutRuntimeTarget`. -/
theorem dhMulti_corrupt_execCut_concreteEmulates_admissible (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {minCap₁ minCap₂ : ℕ → ℕ} (hcap : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    Computational.ConcreteEmulates
      (dhMultiCorruptExecCutRuntimeSource F descDecoder sidDecoder control minCap₁)
      (dhMultiExecCutRuntimeTarget F descDecoder sidDecoder gen control minCap₂)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun A hA => ⟨compSim (dhMultiSim F SID) A,
    dhMulti_corrupt_execCut_concreteWitness F descDecoder sidDecoder gen hgen control hcap A hA⟩

/-- Explicit `7`-call `dhMultiKeyCheckEnv` has a constant polynomial-time
`WordInterface.requestCost` bound whenever `(encSID sid₀).length` is fixed. -/
theorem hasPolyRequestCost_dhMultiKeyCheckEnv (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (sid₀ : SID)
    (check : F.Desc → List Bool → List Bool → List Bool → Bool) :
    HasPolyRequestCost (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder) (dhMultiKeyCheckEnv F SID sid₀ check) := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let rPort := dhMultiRealNetPort F descDecoder sidDecoder
  let iE := WordInterface.exec party rPort
  let C : ℕ :=
    (party.query (0, ⟨sid₀, .params⟩)).length + 1 +
    ((party.query (0, ⟨sid₀, .key⟩)).length + 1 +
    ((party.query (1, ⟨sid₀, .key⟩)).length + 1 +
    ((rPort.query (.inr (.inr (.inr ⟨sid₀, .leak 0⟩)))).length + 1 +
    ((rPort.query (.inr (.inr (.inr ⟨sid₀, .leak 1⟩)))).length + 1 +
    ((rPort.query (.inr (.inr (.inr ⟨sid₀, .release 0⟩)))).length + 1 +
    ((party.query (1, ⟨sid₀, .key⟩)).length + 1))))))
  refine ⟨fun _ => C, .const C, fun κ z => ?_⟩
  dsimp only [dhMultiKeyCheckEnv, queryParty, queryAdv, ProbOracleComp.query]
  refine OracleComp.IsCostBounded.mono (n :=
      iE.requestCost (.inr (.inl (0, ⟨sid₀, .params⟩))) +
      (iE.requestCost (.inr (.inl (0, ⟨sid₀, .key⟩))) +
      (iE.requestCost (.inr (.inl (1, ⟨sid₀, .key⟩))) +
      (iE.requestCost (.inr (.inr (.inr (.inr (.inr ⟨sid₀, .leak 0⟩))))) +
      (iE.requestCost (.inr (.inr (.inr (.inr (.inr ⟨sid₀, .leak 1⟩))))) +
      (iE.requestCost (.inr (.inr (.inr (.inr (.inr ⟨sid₀, .release 0⟩))))) +
      (iE.requestCost (.inr (.inl (1, ⟨sid₀, .key⟩))) + 0)))))))
    ((OracleComp.IsCostBounded.query (cost := iE.requestCost) _).bind fun r0 => ?_) ?_
  · rcases r0 with _ | (d | _)
    · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
    · refine (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun ru =>
        (OracleComp.IsCostBounded.query _).bind fun rv =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun rk => ?_
      rcases ru with _ | (_ | (_ | (_ | _)))
      all_goals rcases rv with _ | (_ | (_ | (_ | _)))
      all_goals rcases rk with _ | (_ | _)
      all_goals exact OracleComp.IsCostBounded.pure _ 0
    · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  · dsimp only [C, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordInterface.requestCost, WordPort.sum, Sum.elim_inl, Sum.elim_inr]
    omega

/-- Concrete `FullRuntimeBudget` `7`-query separation against `dhMultiExecCutRuntimeTarget`
(`#10521`). -/
theorem not_dhMulti_execCut_concreteEmulates_of_check (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc) (sid₀ : SID)
    (check : F.Desc → List Bool → List Bool → List Bool → Bool)
    (hcheck : ComputableInPolyTime (fun x : F.Desc × List Bool × List Bool × List Bool =>
      check x.1 x.2.1 x.2.2.1 x.2.2.2) (encDhTripleInput F) encBool)
    {descBits elemBits minCap₁ minCap₂ : ℕ → ℕ}
    (hdesc : PolynomiallyBounded descBits) (helem : PolynomiallyBounded elemBits)
    (hminCap : PolynomiallyBounded minCap₁)
    (Φ : ℕ → Computational.FullRuntimeBudget → Computational.RuntimeBudget)
    (ε : ℕ → Computational.FullRuntimeBudget → ℝ≥0)
    (hbreak : ∀ budget : ℕ → Computational.FullRuntimeBudget,
      Computational.FullRuntimeBudget.IsPolynomial budget →
      (∀ κ, max (minCap₁ κ) (dhMultiDummyReplyCap (descBits κ) (elemBits κ)) ≤
        (budget κ).replyCap) →
      ∃ κ,
        (∀ d ∈ (gen κ).eval.support, ∀ a b : ZMod (F.order d),
          check d (F.encode d (a • F.generator d)) (F.encode d (b • F.generator d))
            (F.encode d ((a * b) • F.generator d)) = true) ∧
        (∀ d ∈ (gen κ).eval.support, ∀ u v w₁ w₂,
          check d u v w₁ = true → check d u v w₂ = true → w₁ = w₂) ∧
        ε κ (budget κ) + ∑' d : F.Desc, ((gen κ).eval d).toNNReal * (F.order d : ℝ≥0)⁻¹ < 1) :
    ¬ Computational.ConcreteEmulates
      (dhMultiExecCutFullConcreteSource F descDecoder sidDecoder
        (dhMultiRealNetPort F descDecoder sidDecoder) descBits elemBits minCap₁)
      (dhMultiExecCutRuntimeTarget F descDecoder sidDecoder gen
        (dhMultiRealNetPort F descDecoder sidDecoder) minCap₂)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol Φ ε := by
  intro hEm
  obtain ⟨S, hS⟩ := hEm (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F))
    (dhMultiSource_eligible_dummy F descDecoder sidDecoder)
  let draw : Computational.Sampler := fun _ => pure []
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) []).isPPTOn
  have hEnvPPT := isPPT_dhMultiKeyCheckEnv F descDecoder sidDecoder sid₀ check hcheck
  have hdummyP : PolynomiallyBounded fun κ => dhMultiDummyReplyCap (descBits κ) (elemBits κ) :=
    ((hdesc.add (.const 3)).add (helem.add (.const 4))).mono
      (Filter.Eventually.of_forall fun κ => by
        dsimp only [dhMultiDummyReplyCap]
        omega)
  obtain ⟨budget, hpoly, hcap, hct⟩ :=
    dhMultiConcreteSource_admits_polyFullRuntimeSchedule F descDecoder sidDecoder
      hdesc helem hminCap hdummyP
      (dhMultiSource_eligible_dummy F descDecoder sidDecoder).1 hEnvPPT
      (dhMultiSource_tests_dummy F descDecoder sidDecoder ∅ hEnvPPT).2 hdraw
      (fun _ κ => dhMultiNetReplyBounded_dummy F descDecoder sidDecoder (descBits κ) (elemBits κ) κ)
  obtain ⟨κ, hreal, huniq, hε⟩ := hbreak budget hpoly fun κ => (le_max_left _ _).trans (hcap κ)
  have hct' : (dhMultiExecCutFullConcreteSource F descDecoder sidDecoder
      (dhMultiRealNetPort F descDecoder sidDecoder) descBits elemBits minCap₁).tester
      κ (budget κ) (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) ∅
      (dhMultiKeyCheckEnv F SID sid₀ check) draw :=
    ⟨hct κ, hasPolyRequestCost_dhMultiKeyCheckEnv F descDecoder sidDecoder sid₀ check⟩
  refine Computational.ConcreteWitness.not_of_lt κ (budget κ) ∅
    (dhMultiKeyCheckEnv F SID sid₀ check) draw hct' ?_ hS
  have hterm (d : F.Desc) : (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹ =
      ((((gen κ).eval d).toNNReal * (F.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
      ENNReal.coe_inv (by exact_mod_cast (F.prime_order d).ne_zero)]
    rfl
  have hsm : Summable (fun d : F.Desc => ((gen κ).eval d).toNNReal * (F.order d : ℝ≥0)⁻¹) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (ne_top_of_le_ne_top ENNReal.one_ne_top
      (by
        simp only [← hterm]
        exact (tsum_le_tsum (fun d => mul_le_of_le_one_right (bot_le)
          (ENNReal.inv_le_one.mpr (by exact_mod_cast (F.prime_order d).one_lt.le)))).trans
          (le_of_eq (gen κ).eval.tsum_coe)))
  have hs1 : (Computational.sampled (exec (dhMultiReal F gen SID)
      (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) ∅
      (dhMultiKeyCheckEnv F SID sid₀ check)) draw κ).succProbability = 1 := by
    simp only [draw, Computational.sampled, ProbComp.eval_pure, PMF.pure_bind]
    exact succProbability_ucDummyGame_dhMultiReal_keyCheck_eq_one F gen SID sid₀ check [] κ hreal
  have hs2 : (Computational.sampled (exec (fkeGroupMulti F gen SID).toProtocol S ∅
      (dhMultiKeyCheckEnv F SID sid₀ check)) draw κ).succProbability ≤
      ∑' d : F.Desc, ((gen κ).eval d).toNNReal * (F.order d : ℝ≥0)⁻¹ := by
    have hle := succProbability_ucGame_fkeGroupMulti_keyCheck_le F gen SID sid₀ S check [] κ huniq
    simp only [hterm, ← ENNReal.coe_tsum hsm, ENNReal.toNNReal_coe] at hle
    simp only [draw, Computational.sampled, ProbComp.eval_pure, PMF.pure_bind]
    exact hle
  rw [← NNReal.coe_lt_coe, Game.coe_advantage]
  cast_linarith [le_abs_self
    (((Computational.sampled (exec (dhMultiReal F gen SID)
        (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) ∅
        (dhMultiKeyCheckEnv F SID sid₀ check)) draw κ).succProbability : ℝ) -
      (Computational.sampled (exec (fkeGroupMulti F gen SID).toProtocol S ∅
        (dhMultiKeyCheckEnv F SID sid₀ check)) draw κ).succProbability)]

end Emulation

end Cslib.Crypto.Protocols.UC

end
