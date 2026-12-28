/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBitOT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Crypto.Protocols.UC.PPT.MultiSessionSim
import CslibFrontier.Crypto.Protocols.UC.PPT.PairEmbedSim

/-!
# Execution-Capped UC Emulation for `fMultiHComWord` over Bit OT

`AuthGMWMultiParty.MultiHComWordOfBitOT` emulates `Cslib.Crypto.Protocols.UC.fMultiHComWord` by
`Cslib.Crypto.Protocols.UC.multiHComWordProtocolOfBitOT` directly over pairwise bidirectional
1-out-of-2 bit OT (`Cslib.Crypto.Protocols.UC.fot` on Booleans), into the uncapped target
`Cslib.Crypto.Protocols.UC.multiHComTarget`, which imposes no
`Cslib.Crypto.Protocols.UC.Computational.ExecCap` on the untruncated ideal execution (#10521).
This module restates the emulation into the `Computational.Profile.execCut` target
`Cslib.Crypto.Protocols.UC.multiHComExecCutTarget` (reused from
`AuthGMWMultiParty.MultiHComExecCut`) and certifies that both untruncated closed executions have
uniform strict-PPT output laws (#1212).

## Where the caps come from

* **Ideal `ProtocolCap`.** `fMultiHComWord n cap` echoes queried slot indices and index lists, so
  its replies have no global length bound, but `protocolCap_fMultiHComWord_of_cost` and
  `execCap_fMultiHComWord_of_cost` (`AuthGMWMultiParty.MultiHComExecCut`, publicly re-exported here)
  discharge full ideal-side `Computational.ExecCap` for every `cap : ℕ → ℕ` whenever the simulator
  is strict PPT and `AdversaryRequestCostBounded` and the environment has polynomially bounded
  unary-computable `WordInterface.requestCost`.
* **Simulator request cost.** `multiHComSimWordOfBitOT n cap` composes `multiHComSimWord n cap`
  with `multiHybridSim (multiHComPairSimOfBitOT n cap)`. Combining
  `adversaryRequestCostBounded_multiHComSimWord` (requiring no computability or growth assumption
  on `cap`) with `adversaryRequestCostBounded_hCom2BitOTSimWord`,
  `AdversaryRequestCostBounded.embedDummySim`, `AdversaryRequestCostBounded.multiHybridSim`, and
  `AdversaryRequestCostBounded.compSim` proves `adversaryRequestCostBounded_multiHComSimWordOfBitOT`
  for every fixed `n ≥ 1` and every `cap : ℕ → ℕ`.
* **Environment restriction and ideal `ExecCap`.** Because a strict-PPT certificate bounds a reply
  only relative to the request and stored state, an environment feeding replies back as requests
  can double their length per round. The simulator-independent source profile
  `multiHComWordOfBitOTExecCutSource` therefore restricts environments to those with a
  polynomial-time computable unary bound on their total `WordInterface.requestCost`. Under it,
  `execCap_fMultiHComWord_of_cost` gives full ideal-side `Computational.ExecCap` for both
  `multiHComSimWordOfBitOT n cap` and `compSim (multiHComSimWordOfBitOT n cap) A` (via
  `AdversaryRequestCostBounded.compSim` and `SteadyAdversaryAdmissible.requestCostBounded`).
* **Real `ExecCap`.** On the real side, `execCap_multiHComWordProtocolOfBitOT_of_cost` transports
  the environment's request-cost bound through any strict-PPT `AdversaryRequestCostBounded`
  adversary `A` (via `hasPolyRequestCost_absorbAdversary`, without requiring
  `SteadyAdversaryAdmissible`) and applies `Machine.IsPPTFamily.replyCapOn_of_cost` to
  `multiHComWordProtocolOfBitOT_isPPT`.

The protocol and simulators are unchanged from `AuthGMWMultiParty.MultiHComWordOfBitOT`, so the
unconditional pointwise distinguishing advantage bound remains `multiHComErr n cap C κ +
(C.card * (n - C.card) * (2 * max (κ + 1) (2 * κ))) * 2⁻¹ ^ κ` (uniformly at most
`multiHComWordOfBitOTErr n cap κ`, and exact `0` whenever all parties share the same corruption
status).

## Model boundary

Every result is an intermediate step toward #1212, neither
`Cslib.Crypto.Protocols.UC.Computational.Realizes` nor
`Cslib.Crypto.Protocols.UC.Computational.BoundedEmulation`, in this library's constant-party,
single-session, static-corruption (`C : Finset (Fin n)`), pull-based, uniform strict-PPT word-port
UC model with zero computational hardness assumptions. No equivalence with interactive Turing
machine UC [Canetti2020] is claimed. The remaining restrictions are:

* **Implicit broadcast and synchronous abort (#1212):** inherited from `multiHComHybridWord`, the
  outer hybrid stores control messages in the shared write-once transcript
  `MultiHComHybridWordState.pub` (acting as a non-equivocating authenticated broadcast, not an
  explicit `fbc` hybrid) and aborts all honest parties simultaneously via
  `MultiHComHybridWordState.setAbortAll` on `MultiHComNetQ.abort` when `C.Nonempty` (no-op when
  `C = ∅`, matching `fMultiHComWord`'s `canAbort`-gated `MultiHComBackdoor.abort`). Witness and
  emulation theorem names carry the `_of_implicitBroadcast` suffix.
* **Hybrid functionality and inline channels:** the only remaining ideal subroutine is local
  (non-global) pairwise bidirectional `fot Bool` in dynamic-SID sessions nested beneath each
  unordered pair `(pair0 e, pair1 e)` (no ideal commitment or string-OT functionality remains).
  Authenticated channels between honest parties inside `hComBitOTWordProtocol` and
  `stringOTWordProtocol` are modeled inline.
* **Adversaries (#5293):** `multiHComWordOfBitOTExecCutSource` restricts general adversaries to
  `SteadyAdversaryAdmissible` (inherited from `multiHComWordOfBitOTSource`; `dummyAdversary` is
  covered directly by `multiHComWordOfBitOTSource_eligible_dummy` and the dummy witness, while
  `execCap_multiHComWordProtocolOfBitOT_of_cost` requires only `AdversaryRequestCostBounded`).
* **Environments (#10521):** the uniform polynomial-time unary `WordInterface.requestCost` bound
  holds over every sequence of oracle replies, not only reachable ones, excluding some strict-PPT
  environments admitted by `multiHComWordOfBitOTSource`.
* **Party count and capacity schedule:** `n ≥ 1` (`[NeZero n]`) is a fixed constant, not a function
  of `κ` (at `n = 0`, `MultiHComOfBitOTCompNetQ 0` is empty so no total `WordPort` exists, while
  the pointwise bounds in `MultiHComWordOfBitOT` still hold; at `n = 1`, `pairCount 1 = 0`).
  Re-exported `protocolCap_fMultiHComWord_of_cost` and `execCap_fMultiHComWord_of_cost`, as well as
  `adversaryRequestCostBounded_multiHComSimWordOfBitOT`, hold for arbitrary `cap : ℕ → ℕ`
  (covering exponential `cap κ = 2 ^ κ` and super-exponential `cap κ = 2 ^ 2 ^ κ` with no
  computability or growth assumption); the real-side cap, witnesses, emulation, and
  closed-execution PPT theorems require `ComputableInPolyTime cap encUnary encUnary` (matching the
  bit-OT string width `multiHComPairCap n cap κ + κ`, which already implies polynomial growth).
* **Auxiliary input and computability:** `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers rather than non-uniform advice. `multiHComWordOfBitOTExecCutSource` is
  `noncomputable` (inheriting from `multiHComOfBitOTRealNetPort`), while the underlying protocol
  and simulator remain computable.

## Main definitions

* `Cslib.Crypto.Protocols.UC.multiHComWordOfBitOTExecCutSource`: `multiHComWordOfBitOTSource`
  extended with a polynomial-time computable unary `WordInterface.requestCost` bound on the
  environment (pairing with `Cslib.Crypto.Protocols.UC.multiHComExecCutTarget` re-exported from
  `AuthGMWMultiParty.MultiHComExecCut`).

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `adversaryRequestCostBounded_multiHComSimWordOfBitOT`: simulator ideal-network request-cost bound
  for arbitrary `cap : ℕ → ℕ`.
* `execCap_multiHComWordProtocolOfBitOT_of_cost`: real-side execution cap (reusing
  `execCap_fMultiHComWord_of_cost` on the ideal side).
* `multiHComWordOfBitOT_execCut_dummy_witness_of_implicitBroadcast`,
  `multiHComWordOfBitOT_execCut_admissible_witness_of_implicitBroadcast`, and
  `multiHComWordOfBitOT_emulatesOn_execCut_admissible_of_implicitBroadcast`:
  `Computational.Profile.execCut` witnesses and `Computational.EmulatesOn` for
  `(fMultiHComWord n cap).toProtocol` directly over pairwise `fot Bool`.
* `isPPT_ideal_exec_multiHComWordOfBitOT_execCut`, `isPPT_real_exec_multiHComWordOfBitOT_execCut`:
  uniform closed strict-PPT output laws for untruncated ideal and real executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22):
  UC realization and composition in the hybrid model, adapted here to this library's word-port
  framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface generalized by `Cslib.Crypto.Protocols.UC.fMultiHCom`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Execution-capped source profile -/

/-- Library definition (no cited definition): `multiHComWordOfBitOTSource n control` restricted to
environments whose total `WordInterface.requestCost` on
`WordInterface.exec (multiHComPartyPort n) control` is at most a polynomial-time computable
unary-encoded (hence polynomially bounded) function of `(1^κ, z)`, whatever replies they receive
(#10521). The condition mentions neither the adversary, simulator, protocol, nor corruption set. -/
@[expose] noncomputable def multiHComWordOfBitOTExecCutSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBitOTCompNetQ n) MultiHComOfBitOTCompNetR Q R :=
  { multiHComWordOfBitOTSource n control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (multiHComPartyPort n) control).requestCost (Z κ z) (B (κ, z)) }

/-! ### 2. Simulator request-cost bound and real-side execution cap -/

/-- `multiHComSimWordOfBitOT n cap` satisfies `AdversaryRequestCostBounded` over
`(multiHComIdealNetPort n, multiHComOfBitOTRealNetPort n)` for every fixed `n ≥ 1` (including
`n = 1` where `pairCount 1 = 0`) and every capacity schedule `cap : ℕ → ℕ` (no computability or
growth assumption on `cap` is required). -/
theorem adversaryRequestCostBounded_multiHComSimWordOfBitOT (n : ℕ) [NeZero n] (cap : ℕ → ℕ) :
    AdversaryRequestCostBounded (multiHComIdealNetPort n) (multiHComOfBitOTRealNetPort n)
      (multiHComSimWordOfBitOT n cap) :=
  (adversaryRequestCostBounded_multiHComSimWord n cap).compSim
    (AdversaryRequestCostBounded.multiHybridSim (multiHComPartyPort n) (multiHComNetPort n)
      fun e =>
        (adversaryRequestCostBounded_hCom2BitOTSimWord (multiHComPairCap n cap)).embedDummySim
          hcomIn (pair0 e) (pair1 e) (pair0_ne_pair1 e))

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and an environment of polynomially bounded unary-computable
`WordInterface.requestCost`, the untruncated real execution of `multiHComWordProtocolOfBitOT n cap`
(with the implicit broadcast and synchronous abort of `multiHComHybridWord`) carries full
`Computational.ExecCap` (#10521). -/
theorem execCap_multiHComWordProtocolOfBitOT_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBitOTCompNetQ n) MultiHComOfBitOTCompNetR Q R}
    (hA : A.IsPPT (multiHComOfBitOTRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (multiHComOfBitOTRealNetPort n) control A)
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (multiHComPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (multiHComPartyPort n) (multiHComOfBitOTCompNetPort n) control
      (multiHComWordProtocolOfBitOT n cap) A C Z :=
  ⟨(hA.liftAdversary (party := multiHComPartyPort n)).replyCapOn_of_cost C Z hcost,
    ((multiHComWordProtocolOfBitOT_isPPT n hcap).corruptRouter
      (WordPort.computable_partyIndex (multiHComIn n))).replyCapOn_of_cost C _
      (hasPolyRequestCost_absorbAdversary (multiHComPartyPort n)
        (multiHComOfBitOTRealNetPort n) control hcostA C Z hcost)⟩

/-! ### 3. Emulation into the execution-capped target -/

/-- Implicit-broadcast step of `#1212` (restrictions as in the module docstring:
`MultiHComHybridWordState.pub`, `MultiHComHybridWordState.setAbortAll`, inline authenticated
channels over pairwise bidirectional `fot Bool`, and polynomial-time unary environment `requestCost`
bound `#10521`; neither `Computational.BoundedEmulation` nor `Computational.Realizes` nor ITM UC
[Canetti2020]): `multiHComSimWordOfBitOT n cap` simulates `dummyAdversary` for every static
corruption set and carries full `Computational.ExecCap` against `(fMultiHComWord n cap).toProtocol`
(#10521). -/
theorem multiHComWordOfBitOT_execCut_dummy_witness_of_implicitBroadcast (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness (multiHComPartyPort n) (multiHComOfBitOTRealNetPort n)
      (multiHComWordOfBitOTExecCutSource n (multiHComOfBitOTRealNetPort n))
      (multiHComExecCutTarget n cap (multiHComOfBitOTRealNetPort n))
      (multiHComWordProtocolOfBitOT n cap) (fMultiHComWord n cap).toProtocol
      (dummyAdversary n (MultiHComOfBitOTRealQ n) (MultiHComOfBitOTRealR n))
      (multiHComSimWordOfBitOT n cap) where
  eligible := ⟨multiHComSimWordOfBitOT_isPPT n hcap, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fMultiHComWord_of_cost n cap
    (multiHComSimWordOfBitOT_isPPT n hcap)
    (adversaryRequestCostBounded_multiHComSimWordOfBitOT n cap) C Z hZ.2⟩
  close C Z hZ := (multiHComWordOfBitOT_dummyWitness_of_implicitBroadcast n hcap).close C Z
    ⟨hZ.1, trivial⟩

/-- Implicit-broadcast step of `#1212` (restrictions as in the module docstring:
`MultiHComHybridWordState.pub`, `MultiHComHybridWordState.setAbortAll`, inline authenticated
channels over pairwise bidirectional `fot Bool`, `SteadyAdversaryAdmissible` `#5293`, and
polynomial-time unary environment `requestCost` bound `#10521`; neither
`Computational.BoundedEmulation` nor `Computational.Realizes` nor ITM UC [Canetti2020]):
`compSim (multiHComSimWordOfBitOT n cap) A` simulates every
`multiHComWordOfBitOTExecCutSource`-eligible adversary `A` for every static corruption set and
carries full `Computational.ExecCap` against `(fMultiHComWord n cap).toProtocol` (#10521). -/
theorem multiHComWordOfBitOT_execCut_admissible_witness_of_implicitBroadcast (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBitOTCompNetQ n) MultiHComOfBitOTCompNetR Q R}
    (hA : (multiHComWordOfBitOTExecCutSource n control).Eligible control A) :
    Computational.Witness (multiHComPartyPort n) control
      (multiHComWordOfBitOTExecCutSource n control) (multiHComExecCutTarget n cap control)
      (multiHComWordProtocolOfBitOT n cap) (fMultiHComWord n cap).toProtocol
      A (compSim (multiHComSimWordOfBitOT n cap) A) where
  eligible := ⟨isPPT_compSim_multiHComSimWordOfBitOT n hcap hA.2, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fMultiHComWord_of_cost n cap
    (isPPT_compSim_multiHComSimWordOfBitOT n hcap hA.2)
    ((adversaryRequestCostBounded_multiHComSimWordOfBitOT n cap).compSim
      hA.2.requestCostBounded)
    C Z hZ.2⟩
  close C Z hZ := (multiHComWordOfBitOT_admissibleWitness_of_implicitBroadcast n hcap control
    hA).close C Z ⟨hZ.1, trivial⟩

/-- Implicit-broadcast step of `#1212` (restrictions as in the module docstring:
`MultiHComHybridWordState.pub`, `MultiHComHybridWordState.setAbortAll`, inline authenticated
channels over pairwise bidirectional `fot Bool`, `SteadyAdversaryAdmissible` `#5293`, and
polynomial-time unary environment `requestCost` bound `#10521`; neither
`Computational.BoundedEmulation` nor `Computational.Realizes` nor ITM UC [Canetti2020]): uniform
strict-PPT emulation of `(fMultiHComWord n cap).toProtocol` by `multiHComWordProtocolOfBitOT n cap`
into `multiHComExecCutTarget`, for every constant `n ≥ 1`, every static corruption set, every
control port, and every unary-to-unary polynomial-time computable `cap`. In contrast to
`multiHComWordOfBitOT_emulatesOn_word_admissible_of_implicitBroadcast`, the simulator must keep the
untruncated ideal execution within `Computational.ExecCap` (#10521). -/
theorem multiHComWordOfBitOT_emulatesOn_execCut_admissible_of_implicitBroadcast (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiHComPartyPort n) control
      (multiHComWordOfBitOTExecCutSource n control) (multiHComExecCutTarget n cap control)
      (multiHComWordProtocolOfBitOT n cap) (fMultiHComWord n cap).toProtocol :=
  fun _ hA =>
    ⟨_, multiHComWordOfBitOT_execCut_admissible_witness_of_implicitBroadcast n hcap control hA⟩

/-! ### 4. Strict-PPT output laws of the untruncated executions -/

/-- Under `multiHComWordOfBitOTExecCutSource` (implicit-broadcast / `fot Bool` model boundary of
`#1212`, `#10521`, `#5293`), one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated ideal execution of `(fMultiHComWord n cap).toProtocol` with
`compSim (multiHComSimWordOfBitOT n cap) A`. -/
theorem isPPT_ideal_exec_multiHComWordOfBitOT_execCut (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBitOTCompNetQ n) MultiHComOfBitOTCompNetR Q R}
    (hA : (multiHComWordOfBitOTExecCutSource n control).Eligible control A)
    (C : Finset (Fin n))
    {Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R}
    (hZ : (multiHComWordOfBitOTExecCutSource n control).Tests (multiHComPartyPort n) control A C
      Z) :
    IsPPT encBool (fun κ z =>
      exec (fMultiHComWord n cap).toProtocol (compSim (multiHComSimWordOfBitOT n cap) A) C Z κ z) :=
  (multiHComWordOfBitOT_execCut_admissible_witness_of_implicitBroadcast n hcap control
    hA).isPPT_ideal_exec rfl (fun h => h.2)
    (WordPort.computable_partyIndex (multiHComIn n))
    (fMultiHComWord_isPPT n (ComputableInPolyTime.unary_to_binary.comp hcap)).toProtocol hZ

/-- Under `multiHComWordOfBitOTExecCutSource` (implicit-broadcast / `fot Bool` model boundary of
`#1212`, `#10521`, `#5293`), one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated real execution of `multiHComWordProtocolOfBitOT n cap` with `A`. -/
theorem isPPT_real_exec_multiHComWordOfBitOT_execCut (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBitOTCompNetQ n) MultiHComOfBitOTCompNetR Q R}
    (hA : (multiHComWordOfBitOTExecCutSource n control).Eligible control A)
    (C : Finset (Fin n))
    {Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R}
    (hZ : (multiHComWordOfBitOTExecCutSource n control).Tests (multiHComPartyPort n) control A C
      Z) :
    IsPPT encBool (fun κ z => exec (multiHComWordProtocolOfBitOT n cap) A C Z κ z) :=
  have hcaps := execCap_multiHComWordProtocolOfBitOT_of_cost n hcap hA.1
    hA.2.requestCostBounded C Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (multiHComIn n))
    (multiHComWordProtocolOfBitOT_isPPT n hcap) hA.1 hZ.1 C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
