/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.BitOTWordRealize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom2.Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.BitOTExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Equiv
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.PPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom2.PairSim
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.PPT
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Crypto.Protocols.UC.PPT.MultiSessionSim
import CslibFrontier.Crypto.Protocols.UC.PPT.PairEmbedSim
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Crypto.Protocols.UC.PPT.SwapTransport
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Word-Port UC Emulation of `fHCom2Word` over Bit OT

Certifies the end-to-end realization of the bidirectional homomorphic commitment functionality
`Cslib.Crypto.Protocols.UC.fHCom2Word` directly over ideal 1-out-of-2 bit OT
`Cslib.Crypto.Protocols.UC.fot` on Booleans (#1212).

`Cslib.Crypto.Protocols.UC.hCom2BitOTWordProtocol` plugs the bit-OT commitment protocol
`Cslib.Crypto.Protocols.UC.hComBitOTWordProtocol` (committer `0`) and its party swap (committer `1`)
into the two-session hybrid `Cslib.Crypto.Protocols.UC.hCom2Hybrid`, so no commitment or string-OT
functionality remains as an ideal subroutine. Its simulator
`Cslib.Crypto.Protocols.UC.hCom2BitOTSimWord` runs one copy of
`Cslib.Crypto.Protocols.UC.hComBitOTSimWord` per session.

The security argument is a two-step hybrid over the sessions. The per-session bound
`Cslib.Crypto.Protocols.UC.advantage_hComBitOTWord_dummy_le` holds for every environment, including
the ones that run the other session internally, so the two errors add up and the reduction to a
single session needs no strict-PPT or request-cost hypothesis. This is why, unlike
`Cslib.Crypto.Protocols.UC.hCom2Hybrid_of_hCom0_dummyWitness` (`HCom2WordRealize`), which composes
arbitrary computational per-session witnesses, the results here cover all strict-PPT environments
and give an explicit error.

## Model boundary

Every result holds in this library's two-party, pull-based, uniform strict-PPT word-port UC model
with a static corruption set `C : Finset (Fin 2)` and no computational hardness assumption. Ideal
functionalities return outputs synchronously, without first activating the simulator. No equivalence
with interactive Turing machine UC [Canetti2020] is claimed, and the results are intermediate steps
toward #1212, short of `Cslib.Crypto.Protocols.UC.Computational.BoundedEmulation` and
`Cslib.Crypto.Protocols.UC.Computational.Realizes`.

* **Adversaries.** `Cslib.Crypto.Protocols.UC.hCom2BitOTSource` restricts general adversaries to
  `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible` (#5293), the condition under which their
  composition with the simulator is certified strict PPT. Strict-PPT environments are not restricted
  further. The pointwise bounds hold for all adversaries and environments.
* **Reply lengths.** The ideal-world profile `Cslib.Crypto.Protocols.UC.hCom2Target` has no
  execution reply cap (#10521); strict-PPT environments read replies truncated at their own reply
  bound.
* **Hybrid functionality.** The remaining ideal subroutine is `Cslib.Crypto.Protocols.UC.fot` on
  Booleans, in dynamic-SID sessions nested below each of the two commitment sessions: session `0`
  (committer `0` to verifier `1`) uses `fot Bool` (`0 → 1` bit OT), while session `1` (committer
  `1` to verifier `0`) runs the party-swapped protocol using `(fot Bool).embedPair 1 0 _`
  (`1 → 0` bit OT; pairwise bidirectional bit OT, no OT reversal). Authenticated channels between
  honest parties are modeled inline.
* **Capacity.** The strict-PPT results assume the capacity schedule is computable in polynomial time
  from `Turing.MultiTapeTM.encUnary` to `Turing.MultiTapeTM.encUnary`, since the parties exchange
  strings of length `cap κ + κ`. The pointwise bounds hold for every schedule.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hCom2BitOTWordProtocol`,
  `Cslib.Crypto.Protocols.UC.hCom2BitOTSimWord`: the composed protocol and its simulator.
* `Cslib.Crypto.Protocols.UC.hCom2BitOTRoutedNetPort`: routed binary word port of the protocol.
* `Cslib.Crypto.Protocols.UC.hCom2BitOTSource`,
  `Cslib.Crypto.Protocols.UC.hCom2BitOTRuntimeSource`: asymptotic and runtime-indexed real-world
  computational UC profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.hCom2BitOTWordProtocol_isPPT`,
  `Cslib.Crypto.Protocols.UC.hCom2BitOTSimWord_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_hCom2BitOTSimWord`: uniform strict-PPT certificates.
* `Cslib.Crypto.Protocols.UC.adversaryRequestCostBounded_hCom2BitOTSimWord`: per-activation
  `AdversaryRequestCostBounded` certificate for `hCom2BitOTSimWord cap` (for every `cap`).
* `Cslib.Crypto.Protocols.UC.advantage_hCom2BitOTWord_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_hCom2BitOTWord_compSim_le`: unconditional pointwise bound
  `2 * max (κ + 1) (2 * κ) * 2⁻¹ ^ κ` for all static corruption sets.
* `Cslib.Crypto.Protocols.UC.eval_exec_hCom2BitOTWord_dummy_eq`: exact zero-error simulation when
  both parties have the same corruption status.
* `Cslib.Crypto.Protocols.UC.hCom2BitOTWord_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.hCom2BitOTWord_concreteEmulates`: runtime-indexed concrete emulation of
  `Cslib.Crypto.Protocols.UC.fHCom2Word` with the identity budget map.
* `Cslib.Crypto.Protocols.UC.hCom2BitOTWord_dummyWitness`,
  `Cslib.Crypto.Protocols.UC.hCom2BitOTWord_admissibleWitness`,
  `Cslib.Crypto.Protocols.UC.hCom2BitOTWord_emulatesOn_fHCom2Word_admissible`,
  `Cslib.Crypto.Protocols.UC.hCom2BitOTWord_emulatesOn_admissible`: asymptotic emulation witnesses
  and `Cslib.Crypto.Protocols.UC.Computational.EmulatesOn` for
  `Cslib.Crypto.Protocols.UC.fHCom2Word` and `Cslib.Crypto.Protocols.UC.fHCom2`.
* `Cslib.Crypto.Protocols.UC.hCom2BitOTSimWord_polyBounded`,
  `Cslib.Crypto.Protocols.UC.steadyAdversaryAdmissible_hCom2BitOTSimWord`: capacity-independent
  call-budget and steady-admissibility certificates for
  `Cslib.Crypto.Protocols.UC.hCom2BitOTSimWord`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22): UC
  realization and composition in the hybrid model, adapted here to this library's
  static-corruption pull-based word-port framework.
* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]: the parallel-composition hybrid argument
  `Cslib.Crypto.Protocols.SSP.advantage_parFinDep_le_sum`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Composed protocol, simulator, port, and profiles -/

/-- Composed network query type of `hCom2BitOTWordProtocol`: a session index in `Fin 2` with a
routed `hComBitOTWordProtocol` network query. -/
abbrev HCom2BitOTCompNetQ : Type :=
  MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBitOTCompNetQ)

/-- Composed network reply type of `hCom2BitOTWordProtocol`. -/
abbrev HCom2BitOTCompNetR : Type :=
  Empty ⊕ RoutedNetR HComOutput HComBitOTCompNetR

/-- Certified statically routed network word port of `hCom2BitOTWordProtocol`. -/
noncomputable abbrev hCom2BitOTRoutedNetPort :
    WordPort (RoutedNetQ 2 HComInput HCom2BitOTCompNetQ)
      (RoutedNetR HComOutput HCom2BitOTCompNetR) :=
  hCom2RealNetPortOf hComBitOTRealNetPort

/-- Bidirectional homomorphic commitment protocol over ideal bit OT `fot` on Booleans: `hCom2Hybrid`
runs `hComBitOTWordProtocol cap` for committer `0` as session `0` and its party swap for committer
`1` as session `1`. -/
abbrev hCom2BitOTWordProtocol (cap : ℕ → ℕ) :
    Protocol 2 HComInput HComOutput HCom2BitOTCompNetQ HCom2BitOTCompNetR :=
  composeFamily hCom2Hybrid
    ![hComBitOTWordProtocol cap,
      (hComBitOTWordProtocol cap).embedPair (1 : Fin 2) (0 : Fin 2) (by decide)]

/-- Straight-line dummy-adversary simulator for `hCom2BitOTWordProtocol cap` against
`(fHCom2Word cap).toProtocol`: `hCom2Sim` composed with one copy of `hComBitOTSimWord cap` per
session, party-swapped in session `1`. -/
@[expose] def hCom2BitOTSimWord (cap : ℕ → ℕ) :
    ExecAdversary 2 HComInput HComOutput HCom2Backdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput HCom2BitOTCompNetQ) (RoutedNetR HComOutput HCom2BitOTCompNetR) :=
  compSim hCom2Sim (multiHybridSim
    ![hComBitOTSimWord cap,
      embedDummySim (1 : Fin 2) (0 : Fin 2) (by decide) (hComBitOTSimWord cap)])

/-- Library construction (no cited definition): real-world computational UC profile for
`hCom2BitOTWordProtocol cap` over control port `control` (#1212). It requires
`SteadyAdversaryAdmissible` of adversaries (#5293) and places no condition on environments beyond
strict PPT. -/
@[expose] noncomputable def hCom2BitOTSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 HComInput HComOutput HCom2BitOTCompNetQ HCom2BitOTCompNetR Q R where
  network := hCom2BitOTRoutedNetPort
  adversary A := SteadyAdversaryAdmissible hCom2BitOTRoutedNetPort control A
  tester _ _ _ := True

/-- `hCom2BitOTSource control` indexed by `Computational.RuntimeBudget` with reply-cap floor `0`
(#11047, #1212). -/
@[expose] noncomputable def hCom2BitOTRuntimeSource {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComInput HComOutput HCom2BitOTCompNetQ HCom2BitOTCompNetR Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime hcomPartyPort control (hCom2BitOTSource control)
    (fun _ => 0)

/-- `dummyAdversary` satisfies `hCom2BitOTSource` eligibility over `hCom2BitOTRoutedNetPort`. -/
theorem hCom2BitOTSource_eligible_dummy :
    (hCom2BitOTSource hCom2BitOTRoutedNetPort).Eligible hCom2BitOTRoutedNetPort
      (dummyAdversary 2 (RoutedNetQ 2 HComInput HCom2BitOTCompNetQ)
        (RoutedNetR HComOutput HCom2BitOTCompNetR)) :=
  ⟨Adversary.isPPT_dummyAdversary 2 hCom2BitOTRoutedNetPort,
    steadyAdversaryAdmissible_dummy 2 hCom2BitOTRoutedNetPort⟩

/-! ### 2. Uniform strict-PPT certificates -/

/-- `hCom2BitOTWordProtocol cap` is uniform strict PPT whenever `cap` is computable in polynomial
time from unary `κ` to unary `cap κ`. -/
theorem hCom2BitOTWordProtocol_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (hCom2BitOTWordProtocol cap).IsPPT hcomPartyPort (hCom2CompNetPortOf hComBitOTRealNetPort) :=
  let ⟨cert⟩ := hComBitOTWordProtocol_isPPT hcap
  hCom2Hybrid_composeFamily_isPPT
    (Fin.forall_fin_two.mpr ⟨⟨cert⟩, ⟨cert.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)⟩⟩)

/-- The simulator `hCom2BitOTSimWord cap` is uniform strict PPT whenever `cap` is computable in
polynomial time from unary `κ` to unary `cap κ`. -/
theorem hCom2BitOTSimWord_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (hCom2BitOTSimWord cap).IsPPT hCom2IdealNetPort hCom2BitOTRoutedNetPort :=
  isPPT_compSim_hCom2Sim (hCom2_multiHybridSim_isPPT hComBitOTRealNetPort _
    (Fin.forall_fin_two.mpr ⟨hComBitOTSimWord_isPPT hcap,
      (hComBitOTSimWord_isPPT hcap).embedDummySim hcomIn (1 : Fin 2) (0 : Fin 2) (by decide)⟩))

/-- `compSim (hCom2BitOTSimWord cap) A` is uniform strict PPT for every `SteadyAdversaryAdmissible`
adversary `A` (#5293), whenever `cap` is computable in polynomial time from unary `κ` to unary
`cap κ`. -/
theorem isPPT_compSim_hCom2BitOTSimWord {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComInput HComOutput HCom2BitOTCompNetQ HCom2BitOTCompNetR Q R}
    (hA : SteadyAdversaryAdmissible hCom2BitOTRoutedNetPort control A) :
    (compSim (hCom2BitOTSimWord cap) A).IsPPT hCom2IdealNetPort control :=
  hA.isPPT_compSim (hCom2BitOTSimWord_isPPT hcap)

private theorem adversaryRequestCostBounded_hCom2_pairSim
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput HComBitOTCompNetQ) (RoutedNetR HComOutput HComBitOTCompNetR))
    (hS : ∀ j : Fin 2,
      AdversaryRequestCostBounded hComIdealNetPort hComBitOTRoutedNetPort (S j)) :
    AdversaryRequestCostBounded hCom2RealNetPort hCom2BitOTRoutedNetPort
      (multiHybridSim (In := HComInput) (Out := HComOutput) (NetQ := Empty) (NetR := Empty) S) := by
  choose b hb hs using hS
  have hdrop : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool => (x.1, dropDelimited x.2.tail))
      (encProd (encPPTParam 2) encBits) (encProd (encPPTParam 2) encBits) := by
    realize_ppt
  have hp : ComputableInPolyTime (fun x : PPTParam 2 × List Bool =>
      (hcomPartyPort.query (hcomPartyPort.queryDecoder.decode x.2.tail)).length + 2)
      (encProd (encPPTParam 2) encBits) encUnary := by
    have := hcomPartyPort.queryDecoder.computableInPolyTime.encoding_comp
    realize_ppt
  refine ⟨fun p w =>
      (b 0 p (dropDelimited w.tail) + b 1 p (dropDelimited w.tail)) * 5 +
        ((hcomPartyPort.query (hcomPartyPort.queryDecoder.decode w.tail)).length + 2),
    (by
      have h0 := (hb 0).comp hdrop.polyBounded_length
      have h1 := (hb 1).comp hdrop.polyBounded_length
      have hp' := hp.polyBounded
      growth_poly [h0, h1, hp']),
    fun p w s => ?_⟩
  rcases w with _ | ⟨_ | _, u⟩
  · exact (OracleComp.isCostBounded_run_lift_map s).mpr
      ((OracleComp.IsCostBounded.query _).mono (Nat.le_add_left _ _))
  · exact (OracleComp.isCostBounded_run_lift_map s).mpr
      ((OracleComp.IsCostBounded.query _).mono (Nat.le_add_left _ _))
  · let j := (WordPort.finDecoder 2).decode (undelimit u)
    have hscale (q : RoutedNetQ 2 HComInput HComBackdoor) :
        (hCom2RealNetPort.query (.inr (.sub j q))).length + 1 ≤
          ((hComIdealNetPort.query q).length + 1) * 5 := by
      have hj : j.val < 2 := j.isLt
      change (true :: encProd (encFinEnum (Fin 2)) hComIdealNetPort.query (j, q)).length + 1 ≤ _
      enc_len [encFinEnum_fin_apply]
    refine (isCostBounded_liftPkgMultiSubNet (multiReplyPkg 2 HComOutput (Option HComOutput)) j
      hComIdealNetPort hCom2RealNetPort 5 hscale
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (hs j p (dropDelimited u) (s j)))).mono ?_
    refine (Nat.mul_le_mul_right 5 ?_).trans (Nat.le_add_right _ _)
    exact (Fin.forall_fin_two.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩ :
      ∀ k : Fin 2, b k p (dropDelimited u) ≤
        b 0 p (dropDelimited u) + b 1 p (dropDelimited u)) j

/-- `hCom2BitOTSimWord cap` satisfies `AdversaryRequestCostBounded` over
`(hCom2IdealNetPort, hCom2BitOTRoutedNetPort)` for every capacity schedule `cap`, allowing it to be
composed as a caller against any strict-PPT outer simulator with a state-independent linear reply
bound (via `AdversaryRequestCostBounded.isPPT_compSim_of_linearReply`). -/
theorem adversaryRequestCostBounded_hCom2BitOTSimWord (cap : ℕ → ℕ) :
    AdversaryRequestCostBounded hCom2IdealNetPort hCom2BitOTRoutedNetPort
      (hCom2BitOTSimWord cap) :=
  steadyAdversaryAdmissible_hCom2Sim.requestCostBounded.compSim
    (adversaryRequestCostBounded_hCom2_pairSim _
      (Fin.forall_fin_two.mpr
        ⟨adversaryRequestCostBounded_hComBitOTSimWord cap,
          (adversaryRequestCostBounded_hComBitOTSimWord cap).embedDummySim hcomIn
            (1 : Fin 2) (0 : Fin 2) (by decide)⟩))

/-! ### 3. Unconditional statistical simulation bounds -/

/-- Composition through `hCom2Hybrid` adds no loss of its own: at any fixed `κ` and `C`, session
simulators `S j` with unconditional dummy-adversary errors `δ j` against `fHComWord j cap` give a
simulator for `fHCom2Word cap` with error `δ 0 + δ 1`. -/
private theorem advantage_hCom2Hybrid_compose_le {NQ NR : Type} (cap : ℕ → ℕ)
    (P : Fin 2 → Protocol 2 HComInput HComOutput NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (C : Finset (Fin 2)) (κ : ℕ) (δ : Fin 2 → ℝ≥0)
    (h : ∀ j Z z, advantage (P j) (fHComWord j cap).toProtocol (dummyAdversary 2 _ _) (S j)
      C Z κ z ≤ δ j)
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput NR))) (z : List Bool) :
    advantage (composeFamily hCom2Hybrid P) (fHCom2Word cap).toProtocol (dummyAdversary 2 _ _)
      (compSim hCom2Sim (multiHybridSim S)) C Z κ z ≤ δ 0 + δ 1 := by
  rw [advantage, ← eval_exec_hCom2Word_compSim_eq, eval_exec_composeFamily_multiHybridSim,
    exec_composeFamily_dummy, ← Fin.sum_univ_two δ]
  refine (SSP.advantage_parFinDep_le_sum (fun j => corruptRouter C (P j κ C))
    (fun j => execMachine (fHComWord j cap).toProtocol (S j) κ C)
    (absorbMultiHybrid C hCom2Hybrid Z κ z)).trans (Finset.sum_le_sum fun j _ => ?_)
  have hj := h j (fun _ _ => SSP.hybridDistinguisherDep (fun j => corruptRouter C (P j κ C))
    (fun j => execMachine (fHComWord j cap).toProtocol (S j) κ C)
    (absorbMultiHybrid C hCom2Hybrid Z κ z) j) z
  rwa [advantage, exec_dummyAdversary] at hj

/-- Session `1` is the party swap of session `0`, so its error at `C` is the error of session `0` at
the swapped corruption set. -/
private theorem advantage_hCom2BitOTWord_dummy_le_of_sessions (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (κ : ℕ) (ε : ℝ≥0)
    (h : ∀ C' ∈ ({C, pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C} : Set (Finset (Fin 2))),
      ∀ Z z, advantage (hComBitOTWordProtocol cap) (fHComWord 0 cap).toProtocol
        (dummyAdversary 2 _ _) (hComBitOTSimWord cap) C' Z κ z ≤ ε)
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HCom2BitOTCompNetQ) (RoutedNetR HComOutput HCom2BitOTCompNetR))
    (z : List Bool) :
    advantage (hCom2BitOTWordProtocol cap) (fHCom2Word cap).toProtocol
      (dummyAdversary 2 _ _) (hCom2BitOTSimWord cap) C Z κ z ≤ ε + ε := by
  refine advantage_hCom2Hybrid_compose_le cap
    ![hComBitOTWordProtocol cap,
      (hComBitOTWordProtocol cap).embedPair (1 : Fin 2) (0 : Fin 2) (by decide)]
    ![hComBitOTSimWord cap,
      embedDummySim (1 : Fin 2) (0 : Fin 2) (by decide) (hComBitOTSimWord cap)]
    C κ (fun _ => ε) (Fin.forall_fin_two.mpr ⟨h C (.inl rfl), fun Z z => ?_⟩) Z z
  rw [← fHComWord_toProtocol_embedPair_swap]
  change UC.advantage (Protocol.embedPair _ _ _ _) _ _ (embedDummySim _ _ _ _) C Z κ z ≤ ε
  rw [advantage, exec_embedPair_dummy, exec_embedPair_sim]
  exact h _ (.inr rfl) _ z

/-- Pointwise distinguishing advantage at most `2 * max (κ + 1) (2 * κ) * 2⁻¹ ^ κ` between
`hCom2BitOTWordProtocol cap` with `dummyAdversary` and `(fHCom2Word cap).toProtocol` with
`hCom2BitOTSimWord cap`, for every capacity `cap`, static corruption set, environment, security
parameter, and auxiliary input. -/
theorem advantage_hCom2BitOTWord_dummy_le (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HCom2BitOTCompNetQ) (RoutedNetR HComOutput HCom2BitOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    advantage (hCom2BitOTWordProtocol cap) (fHCom2Word cap).toProtocol
      (dummyAdversary 2 _ _) (hCom2BitOTSimWord cap) C Z κ z ≤
      ((2 * max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  refine (advantage_hCom2BitOTWord_dummy_le_of_sessions cap C κ _
    (fun C' _ Z z => advantage_hComBitOTWord_dummy_le cap C' Z κ z) Z z).trans_eq ?_
  rw [← two_mul, Nat.cast_mul, Nat.cast_two, mul_assoc]

/-- Exact zero-error execution equality between `hCom2BitOTWordProtocol cap` (with `dummyAdversary`)
and `(fHCom2Word cap).toProtocol` (with `hCom2BitOTSimWord cap`) whenever both parties share the
same corruption status (`C = ∅` or `C = {0, 1}`). -/
theorem eval_exec_hCom2BitOTWord_dummy_eq (cap : ℕ → ℕ) {C : Finset (Fin 2)}
    (hC : (0 : Fin 2) ∈ C ↔ (1 : Fin 2) ∈ C)
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HCom2BitOTCompNetQ) (RoutedNetR HComOutput HCom2BitOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (hCom2BitOTWordProtocol cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fHCom2Word cap).toProtocol (hCom2BitOTSimWord cap) C Z κ z).eval := by
  have hswap : (0 : Fin 2) ∈ pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C ↔
      (1 : Fin 2) ∈ pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C := by
    decide +revert
  rw [← Game.advantage_eq_zero_iff, ← nonpos_iff_eq_zero, ← add_zero 0]
  refine advantage_hCom2BitOTWord_dummy_le_of_sessions cap C κ 0 (fun C' hC' Z z =>
    (Game.advantage_eq_zero_iff.mpr (eval_exec_hComBitOTWord_dummy_eq cap ?_ Z κ z)).le) Z z
  rcases hC' with rfl | rfl
  exacts [hC, hswap]

/-- Pointwise distinguishing advantage at most `2 * max (κ + 1) (2 * κ) * 2⁻¹ ^ κ` between
`hCom2BitOTWordProtocol cap` with any adversary `A` and `(fHCom2Word cap).toProtocol` with
`compSim (hCom2BitOTSimWord cap) A`, for every capacity `cap`, static corruption set, environment,
security parameter, and auxiliary input. -/
theorem advantage_hCom2BitOTWord_compSim_le (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComInput HComOutput HCom2BitOTCompNetQ HCom2BitOTCompNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (hCom2BitOTWordProtocol cap) (fHCom2Word cap).toProtocol A
      (compSim (hCom2BitOTSimWord cap) A) C Z κ z ≤
      ((2 * max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  rw [advantage, exec_eq_exec_dummy, exec_compSim]
  exact advantage_hCom2BitOTWord_dummy_le cap C (absorbAdversary C A Z) κ z

/-! ### 4. Concrete and asymptotic uniform strict-PPT UC emulation -/

private theorem negligible_hCom2BitOT_err :
    Negligible (fun κ => ((2 * max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) := by
  have hpoly : PolynomiallyBounded (fun κ : ℕ => 2 * max (κ + 1) (2 * κ)) :=
    (by fun_prop : PolynomiallyBounded (fun κ : ℕ => 4 * κ + 2)).mono
      (Filter.Eventually.of_forall fun κ =>
        show 2 * max (κ + 1) (2 * κ) ≤ 4 * κ + 2 by omega)
  simpa only [inv_pow] using hpoly.negligible_mul_inv_two_pow

/-- Intermediate step toward `#1212` (adversaries restricted to `SteadyAdversaryAdmissible`,
`#5293`; uncapped `hCom2Target`, `#10521`): `Computational.ConcreteWitness` pairing any
`hCom2BitOTSource`-eligible adversary `A` with `compSim (hCom2BitOTSimWord cap) A`, with the
identity budget map and error `2 * max (κ + 1) (2 * κ) * 2⁻¹ ^ κ`. -/
theorem hCom2BitOTWord_concreteWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HCom2BitOTCompNetQ HCom2BitOTCompNetR Q R}
    (hA : (hCom2BitOTSource control).Eligible control A) :
    Computational.ConcreteWitness (hCom2BitOTRuntimeSource control) (hCom2RuntimeTarget control)
      (hCom2BitOTWordProtocol cap) (fHCom2Word cap).toProtocol A
      (compSim (hCom2BitOTSimWord cap) A) (fun _ b => b)
      (fun κ _ => ((2 * max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) where
  eligible := ⟨isPPT_compSim_hCom2BitOTSimWord hcap hA.2, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ C Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    advantage_hCom2BitOTWord_compSim_le cap A C Z κ z

/-- Intermediate step toward `#1212` (same restrictions as `hCom2BitOTWord_concreteWitness`,
`#5293`, `#10521`): `Computational.ConcreteEmulates` of `(fHCom2Word cap).toProtocol` by
`hCom2BitOTWordProtocol cap` over any control port, with the identity budget map and error
`2 * max (κ + 1) (2 * κ) * 2⁻¹ ^ κ`. -/
theorem hCom2BitOTWord_concreteEmulates {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (hCom2BitOTRuntimeSource control) (hCom2RuntimeTarget control)
      (hCom2BitOTWordProtocol cap) (fHCom2Word cap).toProtocol (fun _ b => b)
      (fun κ _ => ((2 * max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
  fun _ hA => ⟨compSim (hCom2BitOTSimWord cap) _, hCom2BitOTWord_concreteWitness hcap control hA⟩

/-- Intermediate step toward `#1212` (uncapped `hCom2Target`, `#10521`): `Computational.Witness`
pairing `dummyAdversary` over `hCom2BitOTRoutedNetPort` directly with `hCom2BitOTSimWord cap`. -/
theorem hCom2BitOTWord_dummyWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness hcomPartyPort hCom2BitOTRoutedNetPort
      (hCom2BitOTSource hCom2BitOTRoutedNetPort)
      (hCom2Target (RoutedNetQ 2 HComInput HCom2BitOTCompNetQ)
        (RoutedNetR HComOutput HCom2BitOTCompNetR))
      (hCom2BitOTWordProtocol cap) (fHCom2Word cap).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 HComInput HCom2BitOTCompNetQ)
        (RoutedNetR HComOutput HCom2BitOTCompNetR))
      (hCom2BitOTSimWord cap) where
  eligible := ⟨hCom2BitOTSimWord_isPPT hcap, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ draw _ := negligible_of_le negligible_hCom2BitOT_err fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
      advantage_hCom2BitOTWord_dummy_le cap C Z κ z

/-- Intermediate step toward `#1212` (adversaries restricted to `SteadyAdversaryAdmissible`,
`#5293`; uncapped `hCom2Target`, `#10521`): `Computational.Witness` pairing any
`hCom2BitOTSource`-eligible adversary `A` with `compSim (hCom2BitOTSimWord cap) A`. -/
theorem hCom2BitOTWord_admissibleWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HCom2BitOTCompNetQ HCom2BitOTCompNetR Q R}
    (hA : (hCom2BitOTSource control).Eligible control A) :
    Computational.Witness hcomPartyPort control (hCom2BitOTSource control) (hCom2Target Q R)
      (hCom2BitOTWordProtocol cap) (fHCom2Word cap).toProtocol A
      (compSim (hCom2BitOTSimWord cap) A) :=
  (hCom2BitOTWord_concreteWitness hcap control hA).toWitness_runtime (.const 0) fun _ _ =>
    negligible_hCom2BitOT_err

/-- Intermediate step toward `#1212` (same restrictions as `hCom2BitOTWord_admissibleWitness`,
`#5293`, `#10521`): `Computational.EmulatesOn` of `(fHCom2Word cap).toProtocol` by
`hCom2BitOTWordProtocol cap` for all static corruption sets, with no computational hardness
assumption. -/
theorem hCom2BitOTWord_emulatesOn_fHCom2Word_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomPartyPort control (hCom2BitOTSource control) (hCom2Target Q R)
      (hCom2BitOTWordProtocol cap) (fHCom2Word cap).toProtocol :=
  fun _ hA => ⟨compSim (hCom2BitOTSimWord cap) _, hCom2BitOTWord_admissibleWitness hcap control hA⟩

/-- Intermediate step toward `#1212` (same restrictions as
`hCom2BitOTWord_emulatesOn_fHCom2Word_admissible`, `#5293`, `#10521`): `Computational.EmulatesOn` of
the abstract functionality `(fHCom2 cap).toProtocol` by `hCom2BitOTWordProtocol cap`, by the
execution equivalence `eval_exec_fHCom2Word_eq`. -/
theorem hCom2BitOTWord_emulatesOn_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomPartyPort control (hCom2BitOTSource control) (hCom2Target Q R)
      (hCom2BitOTWordProtocol cap) (fHCom2 cap).toProtocol :=
  fun A hA =>
    let w := hCom2BitOTWord_admissibleWitness hcap control hA
    ⟨compSim (hCom2BitOTSimWord cap) A, w.eligible, w.carry, fun C Z hZ =>
      (w.close C Z hZ).trans (Computational.Close.of_eval_eq
        (eval_exec_fHCom2Word_eq cap _ C Z))⟩

/-! ### 5. Steady admissibility and call budget of `hCom2BitOTSimWord` -/

/-- `hCom2BitOTSimWord cap` has capacity-independent per-activation call budget `288 * X + 287`. -/
theorem hCom2BitOTSimWord_polyBounded (cap : ℕ → ℕ) :
    (hCom2BitOTSimWord cap).PolyBounded (288 * Polynomial.X + 287) := by
  have h0 : (hComBitOTSimWord cap).PolyBounded
      ((2 * 8 + 1) * (4 * Polynomial.X + 3 + 1) + (4 * Polynomial.X + 3)) :=
    compSim_polyBounded (hComSim0Word_polyBounded cap)
      (dynHybridSimWord_polyBounded (stringOTSimWord_polyBounded (hComOTLen cap)))
  have hpair := multiHybridSim_polyBounded (In := HComInput) (Out := HComOutput)
    (NetQ := Empty) (NetR := Empty)
    (S := ![hComBitOTSimWord cap,
      embedDummySim (1 : Fin 2) (0 : Fin 2) (by decide) (hComBitOTSimWord cap)])
    (Fin.forall_fin_two.mpr
      ⟨h0, embedDummySim_polyBounded (1 : Fin 2) (0 : Fin 2) (by decide) h0⟩)
  have h1 : hCom2Sim.PolyBounded 1 := fun κ C => by
    rw [Polynomial.eval_one]
    exact hCom2Sim_isBounded κ C
  have h2 := compSim_polyBounded h1 hpair
  refine h2.mono fun κ => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  omega

/-- `hCom2BitOTSimWord cap` is `SteadyAdversaryAdmissible` whenever `cap` is computable in
polynomial time from unary `κ` to unary `cap κ`. -/
theorem steadyAdversaryAdmissible_hCom2BitOTSimWord {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    SteadyAdversaryAdmissible hCom2IdealNetPort hCom2BitOTRoutedNetPort
      (hCom2BitOTSimWord cap) := by
  have hlen : ComputableInPolyTime (hComOTLen cap) encUnary encUnary := by realize_ppt [hComOTLen]
  have h0 : SteadyAdversaryAdmissible hComIdealNetPort hComBitOTRoutedNetPort
      (hComBitOTSimWord cap) :=
    ((steadyAdversaryAdmissible_stringOTSimWord hlen).dynHybridSimWord Decoder.nat
      hcomPartyPort hComNetPort).compSim (steadyAdversaryAdmissible_hComSim0Word hcap)
  exact (steadyAdversaryAdmissible_hCom2_multiHybridSim hComBitOTRealNetPort
    ![hComBitOTSimWord cap,
      embedDummySim (1 : Fin 2) (0 : Fin 2) (by decide) (hComBitOTSimWord cap)]
    (Fin.forall_fin_two.mpr ⟨h0,
      steadyAdversaryAdmissible_embedDummySim_swap hcomIn h0⟩)).compSim
    steadyAdversaryAdmissible_hCom2Sim

end Cslib.Crypto.Protocols.UC

end
