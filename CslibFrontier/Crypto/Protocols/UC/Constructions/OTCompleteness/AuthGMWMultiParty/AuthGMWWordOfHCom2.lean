/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocolWord
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSimWord
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetSingleSlot
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete

import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.Bounds
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordRealize
import CslibFrontier.Tactic.RealizePPT

/-!
# Multi-Party Authenticated-GMW Protocol Composed over `(fHCom2Word, fHComMulWord)`

Intermediate step of `#1212`: instantiates the session-`0` `fMultiHComWord` subroutine of
`authGMWHybridWord` with `multiHComWordProtocol` (`MultiHComProtocolWord`), leaving the
pairwise `fHComMulWord` subroutines untouched, to certify strict-PPT UC emulation of
`authGMWWordProtocol` and `authGMWProtocol` over `(pairwise fHCom2Word, pairwise fHComMulWord)`
(`authGMWWordProtocolOfHCom2`).

## Model boundary and scope

This is an intermediate call-bounded, static-corruption, fixed-party-count (`n ≥ 1`), pull-based
word-port UC composition step:
* `authGMWWordProtocolOfHCom2` inherits the implicit authenticated broadcast and
  synchronous-barrier stand-ins of `authGMWHybridWord` and `multiHComHybridWord`.
* Source-profile emulation (`authGMWOfHCom2DummySource`) restricts the dummy-adversary class
  to `dummyAdversary` over `authGMWOfHCom2RealNetPort`, and target profiles leave `ExecCap`
  uncapped (`authGMWOfHCom2Target`). Unresolved scope tracked under `#1212`, `#5293`, and
  `#10521`.
* No equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWOfHCom2NQ`,
  `Cslib.Crypto.Protocols.UC.AuthGMWOfHCom2NR`,
  `Cslib.Crypto.Protocols.UC.AuthGMWOfHCom2CompNetQ`,
  `Cslib.Crypto.Protocols.UC.AuthGMWOfHCom2CompNetR`,
  `Cslib.Crypto.Protocols.UC.AuthGMWOfHCom2RealQ`,
  `Cslib.Crypto.Protocols.UC.AuthGMWOfHCom2RealR`
* `Cslib.Crypto.Protocols.UC.authGMWSubOfHCom2NetPort`,
  `Cslib.Crypto.Protocols.UC.authGMWOfHCom2CompNetPort`,
  `Cslib.Crypto.Protocols.UC.authGMWOfHCom2RealNetPort`
* `Cslib.Crypto.Protocols.UC.authGMWSubFamilyOfHCom2`,
  `Cslib.Crypto.Protocols.UC.authGMWWordProtocolOfHCom2`,
  `Cslib.Crypto.Protocols.UC.authGMWWordSimOfHCom2`
* `Cslib.Crypto.Protocols.UC.authGMWOfHCom2DummySource`,
  `Cslib.Crypto.Protocols.UC.authGMWOfHCom2Target`,
  `Cslib.Crypto.Protocols.UC.authGMWOfHCom2DummyRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.authGMWOfHCom2RuntimeTarget`,
  `Cslib.Crypto.Protocols.UC.authGMWOfHCom2DummySource_eligible`

## Main theorems

* `Cslib.Crypto.Protocols.UC.authGMWHybridWord_isPPT_compose`: `authGMWHybridWord` composed with
  any strict-PPT subroutine family is strict PPT, via `composeHetFamily_isPPT_of_steady`.
* `Cslib.Crypto.Protocols.UC.authGMWWordProtocolOfHCom2_isPPT`: uniform strict-PPT certificate
  for `authGMWWordProtocolOfHCom2`.
* `Cslib.Crypto.Protocols.UC.authGMWWordSimOfHCom2_isPPT`: uniform strict-PPT simulator
  certificate via `Adversary.IsPPT.singleSlotSim`.
* `Cslib.Crypto.Protocols.UC.steadyAdversaryAdmissible_authGMWWordSimOfHCom2`:
  `SteadyAdversaryAdmissible` certificate for `authGMWWordSimOfHCom2` via
  `SteadyAdversaryAdmissible.singleSlotSim`.
* `Cslib.Crypto.Protocols.UC.advantage_authGMWWordProtocolOfHCom2_compSim_le`,
  `Cslib.Crypto.Protocols.UC.negligible_authGMWOfHCom2_err`,
  `Cslib.Crypto.Protocols.UC.authGMWWordOfHCom2DummyConcreteWitness`,
  `Cslib.Crypto.Protocols.UC.authGMWWordOfHCom2_concreteEmulates_dummy`
* `Cslib.Crypto.Protocols.UC.authGMWWordOfHCom2DummyWitness`,
  `Cslib.Crypto.Protocols.UC.authGMWWordOfHCom2_emulatesOn_authGMWWordProtocol_dummy`,
  `Cslib.Crypto.Protocols.UC.authGMWWordOfHCom2_emulatesOn_authGMWProtocol_dummy`

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], ePrint 2000/067 (rev. Feb 11,
  2020), Section 4, Section 6.1 (pp. 58-62, Theorem 22 and Corollaries 23-24), and
  Section 7.1.1 (p. 74): static-corruption UC realization and hybrid composition context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705-706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3-7.5.5 (pp. 708-740; specifically Sections 7.5.3-7.5.4,
  pp. 708-728, for the malicious model with abort via the GMW zero-knowledge compiler) treat
  malicious multi-party security (this construction instead authenticates shares via committed
  homomorphic correlations).
-/

public section

noncomputable section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability AuthGMWWordState
open scoped NNReal ENNReal

/-! ### Subroutine interfaces, composed protocol, simulator, and profiles -/

/-- Subroutine backdoor query type family for `authGMWWordProtocolOfHCom2`: session `0` exposes
`MultiHComCompNetQ n`, while tail sessions `e.succ` retain `HComMulBackdoor`. -/
@[expose, reducible] def AuthGMWOfHCom2NQ (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (MultiHComCompNetQ n) fun _ => HComMulBackdoor

/-- Subroutine backdoor reply type family for `authGMWWordProtocolOfHCom2`: session `0` exposes
`MultiHComCompNetR`, while tail sessions `e.succ` retain `HComMulBackR`. -/
@[expose, reducible] def AuthGMWOfHCom2NR (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases MultiHComCompNetR fun _ => HComMulBackR

/-- Heterogeneous composed network query type of `authGMWWordProtocolOfHCom2 n cap`. -/
@[expose, reducible] def AuthGMWOfHCom2CompNetQ (n : ℕ) : Type :=
  HetMultiNetQ (pairCount n + 1) (AuthGMWNetQ n) fun j =>
    RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWOfHCom2NQ n j)

/-- Heterogeneous composed network reply type of `authGMWWordProtocolOfHCom2 n cap`. -/
@[expose, reducible] def AuthGMWOfHCom2CompNetR (n : ℕ) : Type :=
  AuthGMWNetR ⊕ (j : Fin (pairCount n + 1)) ×
    RoutedNetR (AuthGMWSubOut n j) (AuthGMWOfHCom2NR n j)

/-- Real-world adversarial network query type over `authGMWWordProtocolOfHCom2 n cap`. -/
@[expose, reducible] def AuthGMWOfHCom2RealQ (n : ℕ) : Type :=
  RoutedNetQ n (AuthGMWInput n) (AuthGMWOfHCom2CompNetQ n)

/-- Real-world adversarial network reply type over `authGMWWordProtocolOfHCom2 n cap`. -/
@[expose, reducible] def AuthGMWOfHCom2RealR (n : ℕ) : Type :=
  RoutedNetR AuthGMWOutput (AuthGMWOfHCom2CompNetR n)

/-- Subroutine network port family for `authGMWWordProtocolOfHCom2`, summing
`authGMWSubPartyPort n` with `singleSlotPort (multiHComCompNetPort n) (fun _ => hcomMulBackPort)`
(`multiHComRealNetPort n` at slot `0`, pairwise `fHComMulWord` backdoor ports on tail slots). -/
@[expose] def authGMWSubOfHCom2NetPort (n : ℕ) [NeZero n] (j : Fin (pairCount n + 1)) :
    WordPort (RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWOfHCom2NQ n j))
      (RoutedNetR (AuthGMWSubOut n j) (AuthGMWOfHCom2NR n j)) :=
  (authGMWSubPartyPort n j).sum
    (singleSlotPort (multiHComCompNetPort n) (fun _ => hcomMulBackPort) j)

/-- Composed heterogeneous network port of `authGMWWordProtocolOfHCom2 n cap`. -/
@[expose] def authGMWOfHCom2CompNetPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWOfHCom2CompNetQ n) (AuthGMWOfHCom2CompNetR n) :=
  (authGMWNetPort n).hetMultiNet (authGMWSubOfHCom2NetPort n)

/-- Real-world routed network port of `authGMWWordProtocolOfHCom2 n cap`. -/
@[expose] def authGMWOfHCom2RealNetPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWOfHCom2RealQ n) (AuthGMWOfHCom2RealR n) :=
  (authGMWPartyPort n).sum (authGMWOfHCom2CompNetPort n)

/-- Subroutine protocol family instantiating slot `0` with `multiHComWordProtocol` and keeping
the pairwise `fHComMulWord` functionalities on tail slots `e.succ`. -/
@[expose] def authGMWSubFamilyOfHCom2 (n : ℕ) (cap : ℕ → ℕ) : (j : Fin (pairCount n + 1)) →
    Protocol n (AuthGMWSubIn n j) (AuthGMWSubOut n j)
      (AuthGMWOfHCom2NQ n j) (AuthGMWOfHCom2NR n j) :=
  singleSlotProto (multiHComWordProtocol n (authGMWMultiCap n cap)) fun e =>
    authGMWSubFamilyWord n cap e.succ

/-- Composed `n`-party `authGMW` word-state protocol over `(fHCom2Word, fHComMulWord)`, inheriting
the synchronous-barrier / implicit-broadcast stand-ins of `authGMWHybridWord` and
`multiHComHybridWord` (`#1212`). -/
@[expose] def authGMWWordProtocolOfHCom2 (n : ℕ) (cap : ℕ → ℕ) :
    Protocol n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2CompNetQ n) (AuthGMWOfHCom2CompNetR n) :=
  composeHetFamily (authGMWHybridWord n cap) (authGMWSubFamilyOfHCom2 n cap)

/-- Single-slot word-port simulator lifting `multiHComSimWord` to `authGMWWordProtocol`. -/
@[expose] def authGMWWordSimOfHCom2 (n : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWCompNetQ n) (AuthGMWCompNetR n)
      (AuthGMWOfHCom2RealQ n) (AuthGMWOfHCom2RealR n) :=
  singleSlotSim (AuthGMWInput n) AuthGMWOutput (AuthGMWNetQ n) AuthGMWNetR
    (multiHComSimWord n (authGMWMultiCap n cap))

/-- Intermediate `#1212` dummy-adversary source profile over `authGMWOfHCom2RealNetPort n`. -/
@[expose] def authGMWOfHCom2DummySource (n : ℕ) [NeZero n] :
    Computational.Profile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2CompNetQ n) (AuthGMWOfHCom2CompNetR n)
      (AuthGMWOfHCom2RealQ n) (AuthGMWOfHCom2RealR n) where
  network := authGMWOfHCom2RealNetPort n
  adversary A := A = dummyAdversary n (AuthGMWOfHCom2RealQ n) (AuthGMWOfHCom2RealR n)
  tester _ _ _ := True

/-- Uncapped intermediate `#1212` target profile over `authGMWRealNetPort n` (`#10521`). -/
@[expose] def authGMWOfHCom2Target (n : ℕ) [NeZero n] (AdvQ AdvR : Type) :
    Computational.Profile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWCompNetQ n) (AuthGMWCompNetR n) AdvQ AdvR :=
  Computational.Profile.all (authGMWRealNetPort n)

/-- Concrete `RuntimeBudget` dummy-adversary source profile over `authGMWOfHCom2RealNetPort n`. -/
@[expose] def authGMWOfHCom2DummyRuntimeSource (n : ℕ) [NeZero n] :
    Computational.ConcreteProfile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2CompNetQ n) (AuthGMWOfHCom2CompNetR n)
      (AuthGMWOfHCom2RealQ n) (AuthGMWOfHCom2RealR n) Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (authGMWPartyPort n)
    (authGMWOfHCom2RealNetPort n) (authGMWOfHCom2DummySource n) fun _ => 0

/-- Concrete `RuntimeBudget` uncapped target profile over `control`. -/
@[expose] def authGMWOfHCom2RuntimeTarget (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWCompNetQ n) (AuthGMWCompNetR n) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (authGMWPartyPort n) control
    (authGMWOfHCom2Target n Q R) fun _ => 0

/-- Eligibility of `dummyAdversary` in `authGMWOfHCom2DummySource n`. -/
theorem authGMWOfHCom2DummySource_eligible (n : ℕ) [NeZero n] :
    (authGMWOfHCom2DummySource n).Eligible (authGMWOfHCom2RealNetPort n)
      (dummyAdversary n (AuthGMWOfHCom2RealQ n) (AuthGMWOfHCom2RealR n)) :=
  ⟨Adversary.isPPT_dummyAdversary n (authGMWOfHCom2RealNetPort n), rfl⟩

/-! ### Strict-PPT certification of `authGMWWordProtocolOfHCom2` and `authGMWWordSimOfHCom2` -/

/-- Composing `authGMWHybridWord n cap` with any strict-PPT protocol family for its subroutine
sessions is uniform strict PPT. -/
theorem authGMWHybridWord_isPPT_compose (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {NQ NR : Fin (pairCount n + 1) → Type}
    {σ : (j : Fin (pairCount n + 1)) →
      Protocol n (AuthGMWSubIn n j) (AuthGMWSubOut n j) (NQ j) (NR j)}
    {back : (j : Fin (pairCount n + 1)) → WordPort (NQ j) (NR j)}
    (hσ : ∀ j, (σ j).IsPPT (authGMWSubPartyPort n j) (back j)) :
    (composeHetFamily (authGMWHybridWord n cap) σ).IsPPT (authGMWPartyPort n)
      ((authGMWNetPort n).hetMultiNet fun j => (authGMWSubPartyPort n j).sum (back j)) :=
  composeHetFamily_isPPT_of_steady (subParty := authGMWSubPartyPort n)
    (Fin.cases (WordPort.computable_partyIndex (multiHComIn n)) fun _ =>
      WordPort.computable_partyIndex hcomMulIn)
    (authGMWHybridWordCert n hcap) (authGMWHybridWordCert_growth_replyBound n hcap)
    (fun p _ => netCostBound n p.secParam (cap p.secParam))
    ((computable_netCostBound n hcap).comp (by realize_ppt))
    (fun p ⟨ch, w⟩ s => by
      cases ch with
      | inl _ =>
        exact (isCostBounded_authGMWHybridWord_party cap p.secParam p.corrupted
          ((authGMWPartyPort n).queryDecoder.decode w) s).mono (Nat.zero_le _)
      | inr _ =>
        exact isCostBounded_netHandleWord p.secParam (cap p.secParam) p.corrupted
          ((authGMWNetPort n).queryDecoder.decode w) s)
    hσ

/-- Uniform strict-PPT certificate for `authGMWWordProtocolOfHCom2 n cap` over
`(authGMWPartyPort n, authGMWOfHCom2CompNetPort n)` under `ComputableInPolyTime cap`. -/
theorem authGMWWordProtocolOfHCom2_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (authGMWWordProtocolOfHCom2 n cap).IsPPT
      (authGMWPartyPort n) (authGMWOfHCom2CompNetPort n) :=
  authGMWHybridWord_isPPT_compose n hcap
    (back := singleSlotPort (multiHComCompNetPort n) fun _ => hcomMulBackPort)
    (Fin.cases (multiHComWordProtocol_isPPT n (computable_authGMWMultiCap n hcap)) fun e =>
      authGMWSubFamilyWord_isPPT n hcap e.succ)

/-- Uniform strict-PPT certificate for `authGMWWordSimOfHCom2 n cap`. -/
theorem authGMWWordSimOfHCom2_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    Adversary.IsPPT (authGMWWordSimOfHCom2 n cap)
      (authGMWRealNetPort n) (authGMWOfHCom2RealNetPort n) :=
  Adversary.IsPPT.singleSlotSim (authGMWPartyPort n) (authGMWNetPort n)
    (authGMWSubPartyPort n) (multiHComCompNetPort n) (multiHComBackPort n)
    (fun _ => hcomMulBackPort) (multiHComSimWord_isPPT n (computable_authGMWMultiCap n hcap))

/-- `authGMWWordSimOfHCom2 n cap` is `SteadyAdversaryAdmissible` against `authGMWRealNetPort n`
under control port `authGMWOfHCom2RealNetPort n` whenever `cap` is computable in polynomial time
from unary `κ` to binary `encNat`, allowing outer simulators to compose with it. -/
theorem steadyAdversaryAdmissible_authGMWWordSimOfHCom2 (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    SteadyAdversaryAdmissible (authGMWRealNetPort n) (authGMWOfHCom2RealNetPort n)
      (authGMWWordSimOfHCom2 n cap) :=
  SteadyAdversaryAdmissible.singleSlotSim (authGMWPartyPort n) (authGMWNetPort n)
    (authGMWSubPartyPort n) (multiHComCompNetPort n) (multiHComBackPort n)
    (fun _ => hcomMulBackPort)
    (steadyAdversaryAdmissible_multiHComSimWord n (computable_authGMWMultiCap n hcap))

/-! ### UC security and concrete/asymptotic `EmulatesOn` composition -/

/-- Pointwise distinguishing advantage bound `≤ n * authGMWMultiCap n cap κ * 2⁻¹ ^ (κ + 1)`
between `authGMWWordProtocolOfHCom2 n cap` with any adversary `A` and `authGMWWordProtocol n cap`
with `compSim (authGMWWordSimOfHCom2 n cap) A` (retaining implicit broadcast and synchronous-barrier
stand-ins, `#1212`). -/
theorem advantage_authGMWWordProtocolOfHCom2_compSim_le (n : ℕ) (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2CompNetQ n) (AuthGMWOfHCom2CompNetR n) Q R)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (authGMWWordProtocolOfHCom2 n cap) (authGMWWordProtocol n cap) A
        (compSim (authGMWWordSimOfHCom2 n cap) A) C Z κ z ≤
      ((n * authGMWMultiCap n cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  dsimp only [advantage]
  rw [exec_eq_exec_dummy (authGMWWordProtocolOfHCom2 n cap) A, exec_compSim]
  have hφ : singleSlotProto (SubIn := AuthGMWSubIn n) (SubOut := AuthGMWSubOut n)
      (fMultiHComWord n (authGMWMultiCap n cap)).toProtocol
      (fun e => authGMWSubFamilyWord n cap e.succ) = authGMWSubFamilyWord n cap :=
    funext (Fin.cases rfl fun _ => rfl)
  have hstep := advantage_composeHetFamily_singleSlot_le (authGMWHybridWord n cap)
    (multiHComWordProtocol n (authGMWMultiCap n cap))
    (fMultiHComWord n (authGMWMultiCap n cap)).toProtocol
    (fun e => authGMWSubFamilyWord n cap e.succ)
    (multiHComSimWord n (authGMWMultiCap n cap)) C (absorbAdversary C A Z) κ z
  rw [hφ] at hstep
  refine hstep.trans ?_
  let D : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComRealQ n) (MultiHComRealR n) :=
    hetSessionHopEnv C (authGMWHybridWord n cap)
      (authGMWSubFamilyOfHCom2 n cap) (authGMWSubFamilyWord n cap)
      (singleSlotSimFamily (multiHComSimWord n (authGMWMultiCap n cap)))
      (absorbAdversary C A Z) 0
  have h1 := (advantage_multiHComWord_compSim_le (authGMWMultiCap n cap)
    (dummyAdversary n (MultiHComRealQ n) (MultiHComRealR n)) C D κ z).trans
    (multiHComErr_le_global n (authGMWMultiCap n cap) C κ)
  dsimp only [MultiHComRealQ, MultiHComRealR] at h1
  rw [advantage_compSim_dummy] at h1
  exact h1

/-- Concrete `RuntimeBudget`-indexed `Computational.ConcreteWitness` for `dummyAdversary` over
`authGMWOfHCom2RealNetPort n`, targeting `authGMWWordProtocol n cap` over
`(fHCom2Word, fHComMulWord)` with dummy-adversary-only source `authGMWOfHCom2DummyRuntimeSource`,
uncapped target `authGMWOfHCom2RuntimeTarget`, and inherited synchronous-barrier /
implicit-broadcast stand-ins (`#1212`, `#5293`, `#10521`). -/
theorem authGMWWordOfHCom2DummyConcreteWitness (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    Computational.ConcreteWitness (authGMWOfHCom2DummyRuntimeSource n)
      (authGMWOfHCom2RuntimeTarget n (authGMWOfHCom2RealNetPort n))
      (authGMWWordProtocolOfHCom2 n cap) (authGMWWordProtocol n cap)
      (dummyAdversary n (AuthGMWOfHCom2RealQ n) (AuthGMWOfHCom2RealR n))
      (authGMWWordSimOfHCom2 n cap) (fun _ b => b)
      (fun κ _ => ((n * authGMWMultiCap n cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) where
  eligible := ⟨authGMWWordSimOfHCom2_isPPT n hcap, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ C Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ => by
    have h := advantage_authGMWWordProtocolOfHCom2_compSim_le n cap
      (dummyAdversary n (AuthGMWOfHCom2RealQ n) (AuthGMWOfHCom2RealR n)) C Z κ z
    rwa [advantage_compSim_dummy] at h

/-- Concrete `RuntimeBudget`-indexed `Computational.ConcreteEmulates` step for
`authGMWWordProtocolOfHCom2 n cap` realizing `authGMWWordProtocol n cap` over
`(fHCom2Word, fHComMulWord)` with dummy-adversary-only source `authGMWOfHCom2DummyRuntimeSource`,
uncapped target `authGMWOfHCom2RuntimeTarget`, and inherited synchronous-barrier /
implicit-broadcast stand-ins (`#1212`, `#5293`, `#10521`). -/
theorem authGMWWordOfHCom2_concreteEmulates_dummy (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    Computational.ConcreteEmulates (authGMWOfHCom2DummyRuntimeSource n)
      (authGMWOfHCom2RuntimeTarget n (authGMWOfHCom2RealNetPort n))
      (authGMWWordProtocolOfHCom2 n cap) (authGMWWordProtocol n cap) (fun _ b => b)
      (fun κ _ => ((n * authGMWMultiCap n cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  fun _ hA => by
    dsimp only [authGMWOfHCom2DummyRuntimeSource, authGMWOfHCom2DummySource,
      Computational.ConcreteProfile.ofRuntime] at hA
    rcases hA with ⟨_, hEq⟩
    change _ = dummyAdversary n (AuthGMWOfHCom2RealQ n) (AuthGMWOfHCom2RealR n) at hEq
    subst hEq
    exact ⟨authGMWWordSimOfHCom2 n cap, authGMWWordOfHCom2DummyConcreteWitness n hcap⟩

/-- The statistical error `n * authGMWMultiCap n cap κ * 2⁻¹ ^ (κ + 1)` of
`advantage_authGMWWordProtocolOfHCom2_compSim_le` is negligible whenever `cap` is polynomially
bounded. -/
theorem negligible_authGMWOfHCom2_err (n : ℕ) {cap : ℕ → ℕ}
    (hpb : PolynomiallyBounded cap) :
    Negligible (fun κ => ((n * authGMWMultiCap n cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
  have hmc : PolynomiallyBounded (authGMWMultiCap n cap) :=
    authGMWMultiCap_polynomiallyBounded n hpb
  have hmul : PolynomiallyBounded (fun κ => n * authGMWMultiCap n cap κ) :=
    (PolynomiallyBounded.const n).mul hmc
  simpa only [pow_succ, inv_pow, ← mul_assoc] using
    (Cslib.PolynomiallyBounded.negligible_mul_inv_two_pow hmul).mul_const (2 : ℝ≥0)⁻¹

/-- Intermediate `#1212` dummy-adversary `Computational.Witness` targeting
`authGMWWordProtocol n cap`. -/
theorem authGMWWordOfHCom2DummyWitness (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hpb : PolynomiallyBounded cap) :
    Computational.Witness (authGMWPartyPort n) (authGMWOfHCom2RealNetPort n)
      (authGMWOfHCom2DummySource n)
      (authGMWOfHCom2Target n (AuthGMWOfHCom2RealQ n) (AuthGMWOfHCom2RealR n))
      (authGMWWordProtocolOfHCom2 n cap) (authGMWWordProtocol n cap)
      (dummyAdversary n (AuthGMWOfHCom2RealQ n) (AuthGMWOfHCom2RealR n))
      (authGMWWordSimOfHCom2 n cap) :=
  (authGMWWordOfHCom2DummyConcreteWitness n hcap).toWitness_runtime (.const 0) fun _ _ =>
    negligible_authGMWOfHCom2_err n hpb

/-- Intermediate `#1212` dummy-adversary `Computational.EmulatesOn` theorem for
`authGMWWordProtocolOfHCom2 n cap` realizing `authGMWWordProtocol n cap` over
`(fHCom2Word, fHComMulWord)` with dummy-adversary-only source `authGMWOfHCom2DummySource n`,
uncapped target `authGMWOfHCom2Target n`, and inherited synchronous-barrier /
implicit-broadcast stand-ins (unresolved scope tracked under `#1212`, `#5293`, and
`#10521`). -/
theorem authGMWWordOfHCom2_emulatesOn_authGMWWordProtocol_dummy (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hpb : PolynomiallyBounded cap) :
    Computational.EmulatesOn (authGMWPartyPort n) (authGMWOfHCom2RealNetPort n)
      (authGMWOfHCom2DummySource n)
      (authGMWOfHCom2Target n (AuthGMWOfHCom2RealQ n) (AuthGMWOfHCom2RealR n))
      (authGMWWordProtocolOfHCom2 n cap) (authGMWWordProtocol n cap) :=
  fun _ hA => by
    dsimp only [authGMWOfHCom2DummySource] at hA
    rcases hA with ⟨_, rfl⟩
    exact ⟨authGMWWordSimOfHCom2 n cap, authGMWWordOfHCom2DummyWitness n hcap hpb⟩

/-- Intermediate `#1212` dummy-adversary `Computational.EmulatesOn` theorem for
`authGMWWordProtocolOfHCom2 n cap` realizing `authGMWProtocol n cap` over
`(fHCom2Word, fHComMulWord)` with dummy-adversary-only source `authGMWOfHCom2DummySource n`,
uncapped target `authGMWOfHCom2Target n`, and inherited synchronous-barrier /
implicit-broadcast stand-ins (unresolved scope tracked under `#1212`, `#5293`, and
`#10521`). -/
theorem authGMWWordOfHCom2_emulatesOn_authGMWProtocol_dummy (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hpb : PolynomiallyBounded cap) :
    Computational.EmulatesOn (authGMWPartyPort n) (authGMWOfHCom2RealNetPort n)
      (authGMWOfHCom2DummySource n)
      (authGMWOfHCom2Target n (AuthGMWOfHCom2RealQ n) (AuthGMWOfHCom2RealR n))
      (authGMWWordProtocolOfHCom2 n cap) (authGMWProtocol n cap) :=
  fun _ hA => by
    dsimp only [authGMWOfHCom2DummySource] at hA
    rcases hA with ⟨_, rfl⟩
    have w := authGMWWordOfHCom2DummyWitness n hcap hpb
    exact ⟨authGMWWordSimOfHCom2 n cap, {
      eligible := w.eligible
      carry := w.carry
      close := fun C Z hZ => (w.close C Z hZ).trans
        (Computational.Close.of_eval_eq fun κ z =>
          eval_exec_authGMWWordProtocol_eq n cap (authGMWWordSimOfHCom2 n cap) C Z κ z) }⟩

/-! ### Checked non-vacuity and boundary witnesses -/

/- Concrete `(n = 3, cap κ = κ + 2)` strict-PPT environment & sampler inhabitation without assuming
`hZ`, `exists_polyRuntimeSchedule` runtime witnessing, `RuntimeBudget` zero-state rejection, and
a `< 1` concrete advantage bound. -/
private example :
    let cap : ℕ → ℕ := fun κ => κ + 2
    let Z : Environment 3 (AuthGMWInput 3) AuthGMWOutput
        (AuthGMWOfHCom2RealQ 3) (AuthGMWOfHCom2RealR 3) := fun _ z => pure (z.headD false)
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    Z.IsPPT (authGMWPartyPort 3) (authGMWOfHCom2RealNetPort 3) ∧
      IsPPTOn encUnary encBits draw ∧
      (3 * authGMWMultiCap 3 cap 20 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (20 + 1) < 1 ∧
      (¬ Computational.WithinEnvControlTime (authGMWPartyPort 3) (authGMWOfHCom2RealNetPort 3)
        0 0 0 { tapes := 1, states := 0, steps := 1 } Z) ∧
      (¬ Computational.WithinStageEnvControlTime (authGMWPartyPort 3)
        (authGMWOfHCom2RealNetPort 3) 0 0 0 { tapes := 1, states := 0, steps := 1 } Z) ∧
      (¬ Computational.WithinSamplerControlTime 0 { tapes := 1, states := 0, steps := 1 } draw) ∧
      (∃ budget, Computational.RuntimeBudget.IsPolynomial budget ∧
        (∀ κ, Computational.WithinRuntime (authGMWPartyPort 3) (authGMWOfHCom2RealNetPort 3)
          κ (budget κ) Z draw)) := by
  let cap : ℕ → ℕ := fun κ => κ + 2
  let Z : Environment 3 (AuthGMWInput 3) AuthGMWOutput
      (AuthGMWOfHCom2RealQ 3) (AuthGMWOfHCom2RealR 3) := fun _ z => pure (z.headD false)
  let draw : Computational.Sampler := fun κ => pure (encUnary κ)
  have hZ : Z.IsPPT (authGMWPartyPort 3) (authGMWOfHCom2RealNetPort 3) :=
    (show ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool by
      realize_ppt).isOraclePPTOn.congr fun _ _ _ _ => rfl
  have hdraw : IsPPTOn encUnary encBits draw :=
    (show ComputableInPolyTime encUnary encUnary encBits by realize_ppt).isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  refine ⟨hZ, hdraw, ?_,
    Computational.not_withinEnvControlTime_zero_states,
    Computational.not_withinStageEnvControlTime_zero_states,
    Computational.not_withinSamplerControlTime_zero_states,
    ⟨budget, hpoly, hrun⟩⟩
  norm_num [cap, authGMWMultiCap, mpGMWMultiStride]

/- Instantiate concrete, asymptotic, and `n = 1` (`pairCount 1 = 0`) boundary results on the
concrete `(Z, draw)` pair without assuming `hZ`. -/
private example :
    let cap : ℕ → ℕ := fun κ => κ + 2
    let Z : Environment 3 (AuthGMWInput 3) AuthGMWOutput
        (AuthGMWOfHCom2RealQ 3) (AuthGMWOfHCom2RealR 3) := fun _ z => pure (z.headD false)
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    ((authGMWWordProtocolOfHCom2 3 cap).IsPPT
        (authGMWPartyPort 3) (authGMWOfHCom2CompNetPort 3)) ∧
      ((authGMWWordProtocolOfHCom2 1 fun _ => 0).IsPPT
        (authGMWPartyPort 1) (authGMWOfHCom2CompNetPort 1)) ∧
      Adversary.IsPPT (authGMWWordSimOfHCom2 1 fun _ => 0)
        (authGMWRealNetPort 1) (authGMWOfHCom2RealNetPort 1) ∧
      Computational.EmulatesOn (authGMWPartyPort 1) (authGMWOfHCom2RealNetPort 1)
        (authGMWOfHCom2DummySource 1)
        (authGMWOfHCom2Target 1 (AuthGMWOfHCom2RealQ 1) (AuthGMWOfHCom2RealR 1))
        (authGMWWordProtocolOfHCom2 1 fun _ => 0)
        (authGMWWordProtocol 1 fun _ => 0) ∧
      Computational.EmulatesOn (authGMWPartyPort 1) (authGMWOfHCom2RealNetPort 1)
        (authGMWOfHCom2DummySource 1)
        (authGMWOfHCom2Target 1 (AuthGMWOfHCom2RealQ 1) (AuthGMWOfHCom2RealR 1))
        (authGMWWordProtocolOfHCom2 1 fun _ => 0) (authGMWProtocol 1 fun _ => 0) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (fun κ z => exec (authGMWWordProtocolOfHCom2 3 cap)
          (dummyAdversary 3 (AuthGMWOfHCom2RealQ 3) (AuthGMWOfHCom2RealR 3)) ∅ Z κ z) draw κ)
        (Computational.sampled (fun κ z => exec (authGMWWordProtocol 3 cap)
          (authGMWWordSimOfHCom2 3 cap) ∅ Z κ z) draw κ)) := by
  let cap : ℕ → ℕ := fun κ => κ + 2
  let Z : Environment 3 (AuthGMWInput 3) AuthGMWOutput
      (AuthGMWOfHCom2RealQ 3) (AuthGMWOfHCom2RealR 3) := fun _ z => pure (z.headD false)
  let draw : Computational.Sampler := fun κ => pure (encUnary κ)
  have hcap : ComputableInPolyTime cap encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  have hpb : PolynomiallyBounded cap := (PolynomiallyBounded.id).add (.const 2)
  have hZ : Z.IsPPT (authGMWPartyPort 3) (authGMWOfHCom2RealNetPort 3) :=
    (show ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool by
      realize_ppt).isOraclePPTOn.congr fun _ _ _ _ => rfl
  have hdraw : IsPPTOn encUnary encBits draw :=
    (show ComputableInPolyTime encUnary encUnary encBits by realize_ppt).isPPTOn
  exact ⟨authGMWWordProtocolOfHCom2_isPPT 3 hcap,
    authGMWWordProtocolOfHCom2_isPPT 1 (.const 0),
    authGMWWordSimOfHCom2_isPPT 1 (.const 0),
    authGMWWordOfHCom2_emulatesOn_authGMWWordProtocol_dummy 1 (.const 0) (.const 0),
    authGMWWordOfHCom2_emulatesOn_authGMWProtocol_dummy 1 (.const 0) (.const 0),
    (authGMWWordOfHCom2DummyWitness 3 hcap hpb).close ∅ Z ⟨hZ, trivial⟩ draw hdraw⟩

/- Off-index reply boundary on the `n = 3` (`pairCount 3 = 3`) `authGMWWordSimOfHCom2` adapter: a
matching tail reply at `e₀.succ` preserves its encoded word (distinct from the fallback), whereas a
reply tagged for a distinct tail session `e₁.succ` collapses under `hetNon0Reply e₀` to the silent
encoded `none` fallback (and `singleSlotSub0ReplyBack` likewise maps `e₀.succ` to `.inl none`). -/
private example :
    let e₀ : Fin (pairCount 3) := ⟨0, by decide⟩
    let e₁ : Fin (pairCount 3) := ⟨1, by decide⟩
    let rMatch : AuthGMWRealR 3 := .inr (.inr ⟨e₀.succ, .inr .ack⟩)
    let rMiss : AuthGMWRealR 3 := .inr (.inr ⟨e₁.succ, .inr .ack⟩)
    let rFall : AuthGMWOfHCom2RealR 3 := .inr (.inr ⟨e₀.succ, .inl none⟩)
    let fallWord : List Bool := true :: true :: encProd (encFinite (Fin (pairCount 3 + 1))) encBits
      (e₀.succ, false :: (authGMWSubPartyPort 3 e₀.succ).reply none)
    e₀.succ ≠ e₁.succ ∧
      (authGMWOfHCom2RealNetPort 3).reply (hetNon0Reply (NR₁₀ := MultiHComCompNetR) e₀ rMatch) =
        (authGMWRealNetPort 3).reply rMatch ∧
      (authGMWRealNetPort 3).reply rMatch ≠ fallWord ∧
      (authGMWOfHCom2RealNetPort 3).reply (hetNon0Reply (NR₁₀ := MultiHComCompNetR) e₀ rMiss) =
        fallWord ∧
      (authGMWOfHCom2RealNetPort 3).reply rFall = fallWord ∧
      fallWord ≠ (authGMWRealNetPort 3).reply rMiss ∧
      singleSlotSub0ReplyBack (Out := AuthGMWOutput) (NetR := AuthGMWNetR)
        (SubOut := AuthGMWSubOut 3) (NR₂₀ := Option (MultiHComOutput 3))
        (TailNR := fun _ => HComMulBackR) (.inr (.inr ⟨0, .inr (some .aborted)⟩)) =
        .inr (some .aborted) ∧
      singleSlotSub0ReplyBack (Out := AuthGMWOutput) (NetR := AuthGMWNetR)
        (SubOut := AuthGMWSubOut 3) (NR₂₀ := Option (MultiHComOutput 3))
        (TailNR := fun _ => HComMulBackR) rMatch = .inl none := by
  intro e₀ e₁ rMatch rMiss rFall fallWord
  have hne : e₀.succ ≠ e₁.succ := by decide
  refine ⟨hne, ?_, fun h => ?_, ?_, rfl, fun h => ?_,
    by
      simp only [singleSlotSub0ReplyBack, hetReplyPkg, ↓reduceDIte]
      rfl,
    by
      simp only [singleSlotSub0ReplyBack, hetReplyPkg, rMatch, Fin.succ_ne_zero, ↓reduceDIte]
      rfl⟩
  · simp only [hetNon0Reply, hetReplyPkg, rMatch, ↓reduceDIte]
    rfl
  · have hd := congrArg (authGMWRealNetPort 3).replyDecoder.decode h
    change _ = (authGMWRealNetPort 3).replyDecoder.decode
      ((authGMWRealNetPort 3).reply (.inr (.inr ⟨e₀.succ, .inl none⟩))) at hd
    rw [(authGMWRealNetPort 3).replyDecoder.decode_enc,
      (authGMWRealNetPort 3).replyDecoder.decode_enc] at hd
    dsimp only [rMatch] at hd
    cases hd
  · simp only [hetNon0Reply, hetReplyPkg, rMiss, hne.symm, ↓reduceDIte]
    rfl
  · have hd := congrArg (authGMWRealNetPort 3).replyDecoder.decode h
    change (authGMWRealNetPort 3).replyDecoder.decode
      ((authGMWRealNetPort 3).reply (.inr (.inr ⟨e₀.succ, .inl none⟩))) = _ at hd
    rw [(authGMWRealNetPort 3).replyDecoder.decode_enc,
      (authGMWRealNetPort 3).replyDecoder.decode_enc] at hd
    exact hne (congrArg Sigma.fst (Sum.inr.inj (Sum.inr.inj hd)))

end Cslib.Crypto.Protocols.UC

end
