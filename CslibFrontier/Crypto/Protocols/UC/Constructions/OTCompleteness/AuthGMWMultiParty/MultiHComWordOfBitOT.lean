/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordRealize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom2.BitOTWordRealize
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocolWord
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Crypto.Protocols.UC.PPT.MultiSessionSim
import CslibFrontier.Crypto.Protocols.UC.PPT.PairEmbedSim
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Word-Port UC Emulation of `fMultiHComWord` over Bit OT

Composes the `n`-party globally consistent XOR-homomorphic commitment hybrid
`Cslib.Crypto.Protocols.UC.multiHComHybridWord` (`MultiHComWordRealize`) with `pairCount n`
pairwise-embedded instances of `Cslib.Crypto.Protocols.UC.hCom2BitOTWordProtocol`
(`HCom2.BitOTWordRealize`) at per-pair slot capacity `multiHComPairCap n cap`, yielding a uniform
strict-PPT word-port UC emulation of `Cslib.Crypto.Protocols.UC.fMultiHComWord` (and abstract
`Cslib.Crypto.Protocols.UC.fMultiHCom`) directly over pairwise ideal 1-out-of-2 bit OT
`Cslib.Crypto.Protocols.UC.fot` on Booleans (#1212). No ideal commitment or string-OT functionality
remains as a subroutine.

The protocol `multiHComWordProtocolOfBitOT` is certified strict PPT via
`multiHComHybridWord_exists_steady_cert`, `composeFamily_isPPT_of_steady`,
`hCom2BitOTWordProtocol_isPPT`, and `PPTCertificate.embedPair`. The simulator
`multiHComSimWordOfBitOT` composes `multiHComSimWord` (callee) with `multiHybridSim` over
`embedDummySim`-embedded copies of `hCom2BitOTSimWord` (caller). Because `multiHComSimWord`'s
encoded replies are bounded by `2 * |q| + 16` independently of its state
(`length_multiHComSimWord_reply_le`), `AdversaryRequestCostBounded.isPPT_compSim_of_linearReply`
certifies `multiHComSimWordOfBitOT` strict PPT directly from `multiHComSimWord_isPPT`,
`hCom2BitOTSimWord_isPPT`, and `adversaryRequestCostBounded_hCom2BitOTSimWord`, without requiring
steadiness of `hCom2BitOTSimWord`.

The security proof applies the triangle inequality through `multiHComWordProtocol n cap` and
`multiHybridSim (multiHComPairSimOfBitOT n cap)`. The pairwise hybrid uses
`SSP.advantage_parFinDep_le_sum`: pairs whose endpoints share corruption status contribute `0` by
`eval_exec_hCom2BitOTWord_dummy_eq`, and the `C.card * (n - C.card)` crossing pairs each contribute
at most `2 * max (κ + 1) (2 * κ) * 2⁻¹ ^ κ` by `advantage_hCom2BitOTWord_dummy_le`. Adding the outer
`multiHComErr n cap C κ` from `advantage_multiHComWord_compSim_le` gives the sharp pointwise bound,
bounded uniformly over `C` by `multiHComWordOfBitOTErr n cap κ`.

## Model boundary

Every result holds in this library's constant-party, pull-based, uniform strict-PPT word-port UC
model with a static corruption set `C : Finset (Fin n)` and no computational hardness assumption.
Ideal functionalities return outputs synchronously without first activating the simulator. No
equivalence with interactive Turing machine UC [Canetti2020] is claimed. All results are
intermediate steps toward #1212 (which remains open), and prove neither
`Cslib.Crypto.Protocols.UC.Computational.Realizes` nor
`Cslib.Crypto.Protocols.UC.Computational.BoundedEmulation`.

* **Implicit broadcast and synchronous abort (inherited from `multiHComHybridWord`).** The outer
  hybrid stores an implicit non-equivocating authenticated broadcast transcript in
  `MultiHComHybridWordState.pub` (not an explicit `fbc` hybrid) and applies a `C.Nonempty`-gated
  synchronous abort `MultiHComHybridWordState.setAbortAll` on `MultiHComNetQ.abort` (no-op when
  `C = ∅`, matching `fMultiHComWord`'s `canAbort`-gated `MultiHComBackdoor.abort`). Witness and
  emulation theorem names carry the `_of_implicitBroadcast` suffix to reflect this boundary.
* **Hybrid functionality and inline channels.** The only remaining ideal subroutine is local
  (non-global) `fot Bool` in dynamic-SID sessions nested beneath each unordered pair
  `(pair0 e, pair1 e)` (`e : Fin (pairCount n)`): within each pair, session `0` uses `fot Bool`
  (`pair0 e → pair1 e`) and session `1` uses `(fot Bool).embedPair 1 0 _` (`pair1 e → pair0 e`),
  i.e. pairwise bidirectional bit OT with no OT reversal. Authenticated point-to-point channels
  between honest parties inside `hComBitOTWordProtocol` and `stringOTWordProtocol` are modeled
  inline.
* **Adversaries and environments.** `multiHComWordOfBitOTSource` restricts general adversaries to
  `SteadyAdversaryAdmissible` (#5293); `dummyAdversary` is covered directly without that premise by
  the dummy witnesses. Strict-PPT environments are not restricted further, and asymptotic closeness
  quantifies over uniform strict-PPT auxiliary-input samplers, whereas the pointwise advantage
  bounds hold for all adversaries, environments, and arbitrary `z : List Bool`.
* **Reply lengths.** The ideal-world profile `multiHComTarget` has no execution reply cap (#10521);
  strict-PPT environments read replies truncated at their own reply bound.
* **Party count and boundaries.** `n` is a fixed constant, not a function of `κ`. All pointwise
  bounds and `eval_exec_multiHComWordOfBitOT_dummy_eq` hold for every `n : ℕ` (including `n = 0`).
  Ports, strict-PPT certificates, and emulation theorems require `[NeZero n]` because
  `MultiHComOfBitOTCompNetQ 0` is empty so no total `WordPort` exists at `n = 0`. At `n = 1`,
  `pairCount 1 = 0` and the pointwise error vanishes for every `C : Finset (Fin 1)`, while the
  global bound `multiHComWordOfBitOTErr 1 cap κ` simplifies to `cap κ * 2⁻¹ ^ (κ + 1)`.
* **Capacity schedule.** Strict-PPT and emulation theorems take
  `ComputableInPolyTime cap encUnary encUnary` (needed because the underlying bit-OT commitment
  exchanges strings of length `multiHComPairCap n cap κ + κ`); this already implies both
  `ComputableInPolyTime cap encUnary encNat` and `PolynomiallyBounded cap`. Pointwise bounds hold
  for every `cap : ℕ → ℕ`, and `negligible_multiHComWordOfBitOTErr` assumes only
  `PolynomiallyBounded cap`.
* **Computability.** `multiHComWordProtocolOfBitOT` and `multiHComSimWordOfBitOT` are computable;
  the word ports, profiles, and `multiHComWordOfBitOTErr` are `noncomputable` (inheriting from
  `hComBitOTRealNetPort` and `ℝ≥0`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiHComOfBitOTCompNetQ`,
  `Cslib.Crypto.Protocols.UC.MultiHComOfBitOTCompNetR`,
  `Cslib.Crypto.Protocols.UC.MultiHComOfBitOTRealQ`,
  `Cslib.Crypto.Protocols.UC.MultiHComOfBitOTRealR`: unrouted and statically routed network types.
* `Cslib.Crypto.Protocols.UC.multiHComOfBitOTSubNetPort`,
  `Cslib.Crypto.Protocols.UC.multiHComOfBitOTCompNetPort`,
  `Cslib.Crypto.Protocols.UC.multiHComOfBitOTRealNetPort`: certified binary word ports (`n ≥ 1`).
* `Cslib.Crypto.Protocols.UC.multiHComPairSubsOfBitOT`,
  `Cslib.Crypto.Protocols.UC.multiHComWordProtocolOfBitOT`: embedded pairwise bit-OT subroutines
  and composed `n`-party protocol.
* `Cslib.Crypto.Protocols.UC.multiHComPairSimOfBitOT`,
  `Cslib.Crypto.Protocols.UC.multiHComSimWordOfBitOT`: embedded pairwise simulators and composed
  straight-line dummy-adversary simulator.
* `Cslib.Crypto.Protocols.UC.multiHComWordOfBitOTErr`: corruption-set-independent statistical error
  bound.
* `Cslib.Crypto.Protocols.UC.multiHComWordOfBitOTSource`,
  `Cslib.Crypto.Protocols.UC.multiHComWordOfBitOTRuntimeSource`: asymptotic and
  `RuntimeBudget`-indexed real-world computational UC profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.multiHComWordOfBitOTSource_eligible_dummy`: eligibility of
  `dummyAdversary`.
* `Cslib.Crypto.Protocols.UC.multiHComWordProtocolOfBitOT_isPPT`,
  `Cslib.Crypto.Protocols.UC.multiHComSimWordOfBitOT_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_multiHComSimWordOfBitOT`: uniform strict-PPT
  certificates.
* `Cslib.Crypto.Protocols.UC.advantage_multiHComPairOfBitOT_le`,
  `Cslib.Crypto.Protocols.UC.advantage_multiHComWordOfBitOT_pairs_le`: advantage bounds for
  replacing one, or every, pairwise `fHCom2Word` session of `multiHComWordProtocol`.
* `Cslib.Crypto.Protocols.UC.card_crossing_pairs_eq`,
  `Cslib.Crypto.Protocols.UC.card_mul_sub_le_pairCount`,
  `Cslib.Crypto.Protocols.UC.multiHComErr_add_crossing_le_global`: the number
  `C.card * (n - C.card)` of crossing pairs, its bound `pairCount n`, and the resulting
  corruption-set-independent error.
* `Cslib.Crypto.Protocols.UC.advantage_multiHComWordOfBitOT_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_multiHComWordOfBitOT_compSim_le`: sharp unconditional
  pointwise advantage bounds in terms of `multiHComErr` and the `C.card * (n - C.card)` crossing
  pairs.
* `Cslib.Crypto.Protocols.UC.eval_exec_multiHComWordOfBitOT_dummy_eq`: exact zero-error `PMF`
  equality whenever all parties share the same corruption status (`C = ∅`, `C = Finset.univ`, or
  `n ≤ 1`).
* `Cslib.Crypto.Protocols.UC.negligible_multiHComWordOfBitOTErr`: negligibility of
  `multiHComWordOfBitOTErr n cap` for polynomially bounded `cap`.
* `Cslib.Crypto.Protocols.UC.multiHComWordOfBitOT_dummyConcreteWitness_of_implicitBroadcast`,
  `Cslib.Crypto.Protocols.UC.multiHComWordOfBitOT_concreteWitness_of_implicitBroadcast`,
  `Cslib.Crypto.Protocols.UC.multiHComWordOfBitOT_concreteEmulates_of_implicitBroadcast`:
  `RuntimeBudget`-indexed concrete emulation of `fMultiHComWord n cap` with the identity budget map.
* `Cslib.Crypto.Protocols.UC.multiHComWordOfBitOT_dummyWitness_of_implicitBroadcast`,
  `Cslib.Crypto.Protocols.UC.multiHComWordOfBitOT_admissibleWitness_of_implicitBroadcast`,
  `Cslib.Crypto.Protocols.UC.multiHComWordOfBitOT_emulatesOn_word_admissible_of_implicitBroadcast`,
  `Cslib.Crypto.Protocols.UC.multiHComWordOfBitOT_emulatesOn_admissible_of_implicitBroadcast`:
  asymptotic emulation witnesses and `Computational.EmulatesOn` for `fMultiHComWord n cap` and
  `fMultiHCom n cap`.

## References

* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]: the parallel-composition hybrid argument
  `Cslib.Crypto.Protocols.SSP.advantage_parFinDep_le_sum`.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22): UC
  realization and composition in the hybrid model, adapted here to this library's
  static-corruption pull-based word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface generalized by `fMultiHCom`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Network types, word ports, composed protocol, simulator, and profiles -/

/-- Unrouted composed network query type of `multiHComWordProtocolOfBitOT n cap`: either an outer
`MultiHComNetQ n` scheduling query or a session-indexed, `n`-party-routed `hCom2BitOTWordProtocol`
query. -/
abbrev MultiHComOfBitOTCompNetQ (n : ℕ) : Type :=
  MultiNetQ (pairCount n) (MultiHComNetQ n) (RoutedNetQ n HComInput HCom2BitOTCompNetQ)

/-- Unrouted composed network reply type of `multiHComWordProtocolOfBitOT n cap`. -/
abbrev MultiHComOfBitOTCompNetR : Type :=
  MultiHComNetR ⊕ RoutedNetR HComOutput HCom2BitOTCompNetR

/-- Statically routed real-network query type of `multiHComWordProtocolOfBitOT n cap`. -/
abbrev MultiHComOfBitOTRealQ (n : ℕ) : Type :=
  RoutedNetQ n (MultiHComInput n) (MultiHComOfBitOTCompNetQ n)

/-- Statically routed real-network reply type of `multiHComWordProtocolOfBitOT n cap`. -/
abbrev MultiHComOfBitOTRealR (n : ℕ) : Type :=
  RoutedNetR (MultiHComOutput n) MultiHComOfBitOTCompNetR

/-- Certified word port for one statically routed `n`-party-embedded `hCom2BitOTWordProtocol`
session (`n ≥ 1`). -/
noncomputable abbrev multiHComOfBitOTSubNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n HComInput HCom2BitOTCompNetQ)
      (RoutedNetR HComOutput HCom2BitOTCompNetR) :=
  WordPort.sum (WordPort.party hcomIn) (hCom2CompNetPortOf hComBitOTRealNetPort)

/-- Certified unrouted composed network word port of `multiHComWordProtocolOfBitOT n cap` (`n ≥ 1`).
-/
noncomputable abbrev multiHComOfBitOTCompNetPort (n : ℕ) [NeZero n] :
    WordPort (MultiHComOfBitOTCompNetQ n) MultiHComOfBitOTCompNetR :=
  WordPort.multiNet (pairCount n) (multiHComNetPort n) (multiHComOfBitOTSubNetPort n)

/-- Certified statically routed real-network word port of `multiHComWordProtocolOfBitOT n cap`
(`n ≥ 1`). -/
noncomputable abbrev multiHComOfBitOTRealNetPort (n : ℕ) [NeZero n] :
    WordPort (MultiHComOfBitOTRealQ n) (MultiHComOfBitOTRealR n) :=
  WordPort.sum (multiHComPartyPort n) (multiHComOfBitOTCompNetPort n)

/-- Pairwise `hCom2BitOTWordProtocol` subroutine family at capacity `multiHComPairCap n cap`,
embedded onto each unordered pair `(pair0 e, pair1 e)` of distinct parties in `Fin n`. -/
@[expose] def multiHComPairSubsOfBitOT (n : ℕ) (cap : ℕ → ℕ) :
    Fin (pairCount n) →
      Protocol n HComInput HComOutput HCom2BitOTCompNetQ HCom2BitOTCompNetR :=
  fun e =>
    (hCom2BitOTWordProtocol (multiHComPairCap n cap)).embedPair
      (pair0 e) (pair1 e) (pair0_ne_pair1 e)

/-- Computable `n`-party word-state globally consistent XOR-homomorphic commitment protocol over
pairwise bidirectional ideal 1-out-of-2 bit OT (`fot Bool`), plugging `multiHComPairSubsOfBitOT`
into `multiHComHybridWord n cap`. Inherits `multiHComHybridWord`'s implicit non-equivocating
authenticated broadcast (`MultiHComHybridWordState.pub`) and `C.Nonempty`-gated synchronous abort
(`MultiHComHybridWordState.setAbortAll`), plus inline authenticated channels inside
`hComBitOTWordProtocol` and `stringOTWordProtocol`. -/
@[expose] def multiHComWordProtocolOfBitOT (n : ℕ) (cap : ℕ → ℕ) :
    Protocol n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBitOTCompNetQ n) MultiHComOfBitOTCompNetR :=
  composeFamily (multiHComHybridWord n cap) (multiHComPairSubsOfBitOT n cap)

/-- Pairwise `hCom2BitOTSimWord` simulator family at capacity `multiHComPairCap n cap`, embedded
onto each unordered pair `(pair0 e, pair1 e)` via `embedDummySim`. -/
@[expose] def multiHComPairSimOfBitOT (n : ℕ) (cap : ℕ → ℕ) :
    Fin (pairCount n) →
      ExecAdversary n HComInput HComOutput HCom2Backdoor (Option HComOutput)
        (RoutedNetQ n HComInput HCom2BitOTCompNetQ) (RoutedNetR HComOutput HCom2BitOTCompNetR) :=
  fun e =>
    embedDummySim (pair0 e) (pair1 e) (pair0_ne_pair1 e)
      (hCom2BitOTSimWord (multiHComPairCap n cap))

/-- Computable straight-line dummy-adversary simulator for `multiHComWordProtocolOfBitOT n cap`
against `(fMultiHComWord n cap).toProtocol`: `multiHComSimWord n cap` composed with
`multiHybridSim (multiHComPairSimOfBitOT n cap)`. -/
@[expose] def multiHComSimWordOfBitOT (n : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n))
      (MultiHComOfBitOTRealQ n) (MultiHComOfBitOTRealR n) :=
  compSim (multiHComSimWord n cap) (multiHybridSim (multiHComPairSimOfBitOT n cap))

/-- Corruption-set-independent statistical simulation error bound for
`multiHComWordProtocolOfBitOT n cap` against `(fMultiHComWord n cap).toProtocol`:
`(n * cap κ) * 2⁻¹ ^ (κ + 1) + (pairCount n * (2 * max (κ + 1) (2 * κ))) * 2⁻¹ ^ κ`. -/
@[expose] noncomputable def multiHComWordOfBitOTErr (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) : ℝ≥0 :=
  ((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) +
    ((pairCount n * (2 * max (κ + 1) (2 * κ)) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ

/-- Library construction (no cited definition): real-world computational UC profile for
`multiHComWordProtocolOfBitOT n cap` over control port `control` (#1212). Requires
`SteadyAdversaryAdmissible` on adversaries (#5293) and imposes no condition on environments beyond
strict PPT. -/
@[expose] noncomputable def multiHComWordOfBitOTSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBitOTCompNetQ n) MultiHComOfBitOTCompNetR Q R where
  network := multiHComOfBitOTRealNetPort n
  adversary A := SteadyAdversaryAdmissible (multiHComOfBitOTRealNetPort n) control A
  tester _ _ _ := True

/-- `multiHComWordOfBitOTSource n control` indexed by `Computational.RuntimeBudget` with reply-cap
floor `0` (#11047, #1212). -/
@[expose] noncomputable def multiHComWordOfBitOTRuntimeSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBitOTCompNetQ n) MultiHComOfBitOTCompNetR Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (multiHComPartyPort n) control
    (multiHComWordOfBitOTSource n control) (fun _ => 0)

/-- `dummyAdversary` satisfies `multiHComWordOfBitOTSource` eligibility over
`multiHComOfBitOTRealNetPort n`. -/
theorem multiHComWordOfBitOTSource_eligible_dummy (n : ℕ) [NeZero n] :
    (multiHComWordOfBitOTSource n (multiHComOfBitOTRealNetPort n)).Eligible
      (multiHComOfBitOTRealNetPort n)
      (dummyAdversary n (MultiHComOfBitOTRealQ n) (MultiHComOfBitOTRealR n)) :=
  ⟨Adversary.isPPT_dummyAdversary n (multiHComOfBitOTRealNetPort n),
    steadyAdversaryAdmissible_dummy n (multiHComOfBitOTRealNetPort n)⟩

/-! ### 2. Uniform strict-PPT certificates -/

private theorem computable_multiHComPairCap_unary (n : ℕ) {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    ComputableInPolyTime (multiHComPairCap n cap) encUnary encUnary := by
  realize_ppt [multiHComPairCap]

/-- `multiHComWordProtocolOfBitOT n cap` is uniform strict PPT over
`(multiHComPartyPort n, multiHComOfBitOTCompNetPort n)` for every fixed `n ≥ 1` (including `n = 1`
and `n = 2`) whenever `cap` is computable in polynomial time from unary `κ` to unary `cap κ`. -/
theorem multiHComWordProtocolOfBitOT_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (multiHComWordProtocolOfBitOT n cap).IsPPT
      (multiHComPartyPort n) (multiHComOfBitOTCompNetPort n) := by
  obtain ⟨cert, budget, hsteady, hbudget, hsends⟩ :=
    multiHComHybridWord_exists_steady_cert n (ComputableInPolyTime.unary_to_binary.comp hcap)
  obtain ⟨pairCert⟩ := hCom2BitOTWordProtocol_isPPT (computable_multiHComPairCap_unary n hcap)
  exact composeFamily_isPPT_of_steady cert hsteady budget hbudget hsends
    (WordPort.computable_partyIndex hcomIn) fun e =>
      ⟨pairCert.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)⟩

/-- `multiHComSimWordOfBitOT n cap` is uniform strict PPT over
`(multiHComIdealNetPort n, multiHComOfBitOTRealNetPort n)` for every fixed `n ≥ 1` whenever `cap`
is computable in polynomial time from unary `κ` to unary `cap κ`. -/
theorem multiHComSimWordOfBitOT_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (multiHComSimWordOfBitOT n cap).IsPPT
      (multiHComIdealNetPort n) (multiHComOfBitOTRealNetPort n) := by
  have hpairPPT := hCom2BitOTSimWord_isPPT (computable_multiHComPairCap_unary n hcap)
  have hpairCost := adversaryRequestCostBounded_hCom2BitOTSimWord (multiHComPairCap n cap)
  have hmidPPT : (multiHybridSim (In := MultiHComInput n) (Out := MultiHComOutput n)
      (NetQ := MultiHComNetQ n) (NetR := MultiHComNetR) (multiHComPairSimOfBitOT n cap)).IsPPT
      (multiHComRealNetPort n) (multiHComOfBitOTRealNetPort n) :=
    Adversary.IsPPT.multiHybridSim (multiHComPartyPort n) (multiHComNetPort n) fun e =>
      hpairPPT.embedDummySim hcomIn (pair0 e) (pair1 e) (pair0_ne_pair1 e)
  have hmidCost : AdversaryRequestCostBounded (multiHComRealNetPort n)
      (multiHComOfBitOTRealNetPort n)
      (multiHybridSim (In := MultiHComInput n) (Out := MultiHComOutput n)
        (NetQ := MultiHComNetQ n) (NetR := MultiHComNetR) (multiHComPairSimOfBitOT n cap)) :=
    AdversaryRequestCostBounded.multiHybridSim (multiHComPartyPort n) (multiHComNetPort n)
      fun e => hpairCost.embedDummySim hcomIn (pair0 e) (pair1 e) (pair0_ne_pair1 e)
  exact hmidCost.isPPT_compSim_of_linearReply hmidPPT
    (multiHComSimWord_isPPT n (ComputableInPolyTime.unary_to_binary.comp hcap)) 2 16
    (length_multiHComSimWord_reply_le n cap)

/-- `compSim (multiHComSimWordOfBitOT n cap) A` is uniform strict PPT for every
`SteadyAdversaryAdmissible` adversary `A` (#5293), every fixed `n ≥ 1`, and every `cap` computable
in polynomial time from unary `κ` to unary `cap κ`. -/
theorem isPPT_compSim_multiHComSimWordOfBitOT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBitOTCompNetQ n) MultiHComOfBitOTCompNetR Q R}
    (hA : SteadyAdversaryAdmissible (multiHComOfBitOTRealNetPort n) control A) :
    (compSim (multiHComSimWordOfBitOT n cap) A).IsPPT (multiHComIdealNetPort n) control :=
  hA.isPPT_compSim (multiHComSimWordOfBitOT_isPPT n hcap)

/-! ### 3. Unconditional concrete statistical bounds and negligibility -/

/-- The unordered pairs with one corrupted and one honest endpoint are in bijection with
`C ×ˢ (Finset.univ \ C)`, so there are exactly `C.card * (n - C.card)` of them. -/
theorem card_crossing_pairs_eq {n : ℕ} (C : Finset (Fin n)) :
    (Finset.univ.filter fun e : Fin (pairCount n) =>
      ¬ (pair0 e ∈ C ↔ pair1 e ∈ C)).card = C.card * (n - C.card) := by
  have hprod : (C ×ˢ (Finset.univ \ C)).card = C.card * (n - C.card) := by
    rw [Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ C),
      Finset.card_univ, Fintype.card_fin]
  rw [← hprod]
  refine Finset.card_bij
    (fun e _ => if pair0 e ∈ C then (pair0 e, pair1 e) else (pair1 e, pair0 e))
    (fun e he => ?_) (fun e₁ _ e₂ _ h => ?_) (fun ⟨i, j⟩ hij => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    split_ifs with h0 <;> simp_all
  · apply pairAt_injective
    have h1 := pair0_lt_pair1 e₁
    have h2 := pair0_lt_pair1 e₂
    split_ifs at h <;> rcases Prod.mk.inj h with ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · exact absurd (ha ▸ hb ▸ h1) (not_lt.mpr h2.le)
    · exact absurd (ha ▸ hb ▸ h1) (not_lt.mpr h2.le)
    · exact Prod.ext hb ha
  · simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at hij
    have hne : i ≠ j := fun h => hij.2 (h ▸ hij.1)
    refine ⟨findPair i j hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simp only [pair0, pair1, pairAt_findPair, orderedPair]
      split_ifs <;> simp [hij.1, hij.2]
    · simp only [pair0, pair1, pairAt_findPair, orderedPair]
      split_ifs <;> simp_all

/-- At most `pairCount n` unordered pairs have one corrupted and one honest endpoint. -/
theorem card_mul_sub_le_pairCount {n : ℕ} (C : Finset (Fin n)) :
    C.card * (n - C.card) ≤ pairCount n := by
  rw [← card_crossing_pairs_eq C]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- The pointwise error of `advantage_multiHComWordOfBitOT_compSim_le` is at most
`multiHComWordOfBitOTErr n cap κ`, uniformly in the corruption set. -/
theorem multiHComErr_add_crossing_le_global (n : ℕ) (cap : ℕ → ℕ) (C : Finset (Fin n)) (κ : ℕ) :
    multiHComErr n cap C κ +
        ((C.card * (n - C.card) * (2 * max (κ + 1) (2 * κ)) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ ≤
      multiHComWordOfBitOTErr n cap κ := by
  refine add_le_add (multiHComErr_le_global n cap C κ) (mul_le_mul_of_nonneg_right ?_ zero_le)
  exact_mod_cast Nat.mul_le_mul_right _ (card_mul_sub_le_pairCount C)

/-- One pairwise session of `multiHComPairSubsOfBitOT n cap` costs nothing when its endpoints have
the same corruption status, and at most the `hCom2BitOTWordProtocol` error otherwise. -/
theorem advantage_multiHComPairOfBitOT_le {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n))
    (D : Environment n HComInput HComOutput (RoutedNetQ n HComInput HCom2BitOTCompNetQ)
      (RoutedNetR HComOutput HCom2BitOTCompNetR)) (κ : ℕ) (z : List Bool) :
    advantage (multiHComPairSubsOfBitOT n cap e) (multiHComPairSubsWord n cap e)
        (dummyAdversary n _ _) (multiHComPairSimOfBitOT n cap e) C D κ z ≤
      if ¬ (pair0 e ∈ C ↔ pair1 e ∈ C) then
        ((2 * max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ else 0 := by
  rw [advantage, multiHComPairSubsOfBitOT, multiHComPairSubsWord, multiHComPairSimOfBitOT,
    exec_embedPair_dummy, exec_embedPair_sim]
  split_ifs with hsame
  · refine (Game.advantage_eq_zero_iff.mpr
      (eval_exec_hCom2BitOTWord_dummy_eq (multiHComPairCap n cap) ?_ _ κ z)).le
    simpa only [mem_pairCorrupt, pairEmb_zero, pairEmb_one] using hsame
  · exact advantage_hCom2BitOTWord_dummy_le (multiHComPairCap n cap) _ _ κ z

/-- Pairwise hybrid step replacing `multiHComPairSubsOfBitOT` with `multiHComPairSubsWord` inside
`multiHComHybridWord`: only the `C.card * (n - C.card)` crossing pairs contribute error. -/
theorem advantage_multiHComWordOfBitOT_pairs_le {n : ℕ} (cap : ℕ → ℕ)
    (C : Finset (Fin n))
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBitOTRealQ n) (MultiHComOfBitOTRealR n))
    (κ : ℕ) (z : List Bool) :
    advantage (multiHComWordProtocolOfBitOT n cap) (multiHComWordProtocol n cap)
      (dummyAdversary n _ _) (multiHybridSim (multiHComPairSimOfBitOT n cap)) C Z κ z ≤
      ((C.card * (n - C.card) * (2 * max (κ + 1) (2 * κ)) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  let ε : ℝ≥0 := ((2 * max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ
  let L := fun e => corruptRouter C (multiHComPairSubsOfBitOT n cap e κ C)
  let R := fun e => execMachine (multiHComPairSubsWord n cap e)
    (multiHComPairSimOfBitOT n cap e) κ C
  let D := absorbMultiHybrid C (multiHComHybridWord n cap) Z κ z
  rw [advantage, multiHComWordProtocolOfBitOT, multiHComWordProtocol, exec_composeFamily_dummy,
    eval_exec_composeFamily_multiHybridSim]
  refine (SSP.advantage_parFinDep_le_sum L R D).trans ?_
  have hterm (e : Fin (pairCount n)) :
      Game.advantage ((L e).run (SSP.hybridDistinguisherDep L R D e)).eval
        ((R e).run (SSP.hybridDistinguisherDep L R D e)).eval ≤
        if ¬ (pair0 e ∈ C ↔ pair1 e ∈ C) then ε else 0 := by
    let Ze : Environment n HComInput HComOutput
        (RoutedNetQ n HComInput HCom2BitOTCompNetQ) (RoutedNetR HComOutput HCom2BitOTCompNetR) :=
      fun _ _ => SSP.hybridDistinguisherDep L R D e
    have hL : (L e).run (Ze κ z) =
        exec (multiHComPairSubsOfBitOT n cap e) (dummyAdversary n _ _) C Ze κ z :=
      (exec_dummyAdversary _ C Ze κ z).symm
    change Game.advantage ((L e).run (Ze κ z)).eval
      (exec (multiHComPairSubsWord n cap e) (multiHComPairSimOfBitOT n cap e) C Ze κ z).eval ≤ _
    rw [hL]
    exact advantage_multiHComPairOfBitOT_le cap C e Ze κ z
  refine (Finset.sum_le_sum fun e _ => hterm e).trans_eq ?_
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, card_crossing_pairs_eq,
    nsmul_eq_mul]
  simp only [ε, Nat.cast_mul, mul_assoc]

/-- Intermediate `#1212` step (retaining `multiHComHybridWord`'s implicit non-equivocating
authenticated broadcast `MultiHComHybridWordState.pub`, `C.Nonempty`-gated synchronous abort
`MultiHComHybridWordState.setAbortAll`, and inline authenticated channels inside the pairwise
bit-OT commitment sessions): sharp pointwise distinguishing advantage bound between
`multiHComWordProtocolOfBitOT n cap` (with `dummyAdversary`) and `(fMultiHComWord n cap).toProtocol`
(with `multiHComSimWordOfBitOT n cap`), for every `n : ℕ` (including `n = 0`), capacity schedule
`cap`, static corruption set `C`, environment `Z`, security parameter `κ`, and auxiliary input `z`.
-/
theorem advantage_multiHComWordOfBitOT_dummy_le {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBitOTRealQ n) (MultiHComOfBitOTRealR n))
    (κ : ℕ) (z : List Bool) :
    advantage (multiHComWordProtocolOfBitOT n cap) (fMultiHComWord n cap).toProtocol
      (dummyAdversary n _ _) (multiHComSimWordOfBitOT n cap) C Z κ z ≤
      multiHComErr n cap C κ +
        ((C.card * (n - C.card) * (2 * max (κ + 1) (2 * κ)) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  refine (advantage_triangle (multiHComWordProtocolOfBitOT n cap) (multiHComWordProtocol n cap)
    (fMultiHComWord n cap).toProtocol (dummyAdversary n _ _)
    (multiHybridSim (multiHComPairSimOfBitOT n cap)) (multiHComSimWordOfBitOT n cap)
    C Z κ z).trans ?_
  rw [add_comm (multiHComErr n cap C κ)]
  exact add_le_add (advantage_multiHComWordOfBitOT_pairs_le cap C Z κ z)
    (advantage_multiHComWord_compSim_le cap (multiHybridSim (multiHComPairSimOfBitOT n cap))
      C Z κ z)

/-- Intermediate `#1212` step (same model boundary as `advantage_multiHComWordOfBitOT_dummy_le`):
exact zero-error `PMF` execution equality between `multiHComWordProtocolOfBitOT n cap` (with
`dummyAdversary`) and `(fMultiHComWord n cap).toProtocol` (with `multiHComSimWordOfBitOT n cap`)
whenever all parties share the same corruption status (covering `C = ∅`, `C = Finset.univ`, and
every `C` when `n ≤ 1`), for every `n : ℕ`, `cap`, `Z`, `κ`, and `z`. -/
theorem eval_exec_multiHComWordOfBitOT_dummy_eq {n : ℕ} (cap : ℕ → ℕ) {C : Finset (Fin n)}
    (hC : ∀ i j : Fin n, i ∈ C ↔ j ∈ C)
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBitOTRealQ n) (MultiHComOfBitOTRealR n))
    (κ : ℕ) (z : List Bool) :
    (exec (multiHComWordProtocolOfBitOT n cap) (dummyAdversary n _ _) C Z κ z).eval =
      (exec (fMultiHComWord n cap).toProtocol (multiHComSimWordOfBitOT n cap) C Z κ z).eval := by
  have hcases : C = ∅ ∨ C = Finset.univ := by
    by_cases hne : C.Nonempty
    · obtain ⟨i, hi⟩ := hne
      exact .inr (Finset.eq_univ_iff_forall.mpr fun j => (hC i j).mp hi)
    · exact .inl (Finset.not_nonempty_iff_eq_empty.mp hne)
  rw [← Game.advantage_eq_zero_iff, ← nonpos_iff_eq_zero]
  refine (advantage_multiHComWordOfBitOT_dummy_le cap C Z κ z).trans_eq ?_
  rcases hcases with rfl | rfl <;> simp

/-- Intermediate `#1212` step (same model boundary as `advantage_multiHComWordOfBitOT_dummy_le`):
sharp pointwise distinguishing advantage bound between `multiHComWordProtocolOfBitOT n cap` with
any adversary `A` and `(fMultiHComWord n cap).toProtocol` with
`compSim (multiHComSimWordOfBitOT n cap) A`, for every `n : ℕ` (including `n = 0`), `cap`, `C`,
`Z`, `κ`, and `z`. -/
theorem advantage_multiHComWordOfBitOT_compSim_le {n : ℕ} (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBitOTCompNetQ n) MultiHComOfBitOTCompNetR Q R)
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (multiHComWordProtocolOfBitOT n cap) (fMultiHComWord n cap).toProtocol A
      (compSim (multiHComSimWordOfBitOT n cap) A) C Z κ z ≤
      multiHComErr n cap C κ +
        ((C.card * (n - C.card) * (2 * max (κ + 1) (2 * κ)) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  rw [advantage, exec_eq_exec_dummy, exec_compSim]
  exact advantage_multiHComWordOfBitOT_dummy_le cap C (absorbAdversary C A Z) κ z

/-- `multiHComWordOfBitOTErr n cap` is negligible in `κ` for every fixed `n : ℕ` and every
polynomially bounded capacity schedule `cap`. -/
theorem negligible_multiHComWordOfBitOTErr (n : ℕ) {cap : ℕ → ℕ}
    (hcap : PolynomiallyBounded cap) :
    Negligible (multiHComWordOfBitOTErr n cap) := by
  have hmax : PolynomiallyBounded (fun κ : ℕ => 2 * max (κ + 1) (2 * κ)) :=
    (by fun_prop : PolynomiallyBounded (fun κ : ℕ => 4 * κ + 2)).mono
      (Filter.Eventually.of_forall fun κ =>
        show 2 * max (κ + 1) (2 * κ) ≤ 4 * κ + 2 by omega)
  have h1 := ((PolynomiallyBounded.const n).mul hcap).negligible_mul_inv_two_pow
  have h2 := ((PolynomiallyBounded.const (pairCount n)).mul hmax).negligible_mul_inv_two_pow
  unfold multiHComWordOfBitOTErr
  simp only [pow_succ, inv_pow, ← mul_assoc]
  negligible

/-! ### 4. Concrete and asymptotic uniform strict-PPT UC emulation -/

/-- Intermediate step toward `#1212` (retains implicit authenticated broadcast
`MultiHComHybridWordState.pub`, `C.Nonempty`-gated synchronous abort
`MultiHComHybridWordState.setAbortAll`, and inline authenticated channels over pairwise
bidirectional `fot Bool`; uncapped `multiHComTarget`, `#10521`; pull-based word-port model, not ITM
UC [Canetti2020], neither `Computational.Realizes` nor `Computational.BoundedEmulation`):
`Computational.ConcreteWitness` pairing `dummyAdversary` directly with
`multiHComSimWordOfBitOT n cap` over `multiHComOfBitOTRealNetPort n`, with the identity budget map
and error `multiHComWordOfBitOTErr n cap κ`. -/
theorem multiHComWordOfBitOT_dummyConcreteWitness_of_implicitBroadcast (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.ConcreteWitness
      (multiHComWordOfBitOTRuntimeSource n (multiHComOfBitOTRealNetPort n))
      (multiHComRuntimeTarget n (multiHComOfBitOTRealNetPort n))
      (multiHComWordProtocolOfBitOT n cap) (fMultiHComWord n cap).toProtocol
      (dummyAdversary n (MultiHComOfBitOTRealQ n) (MultiHComOfBitOTRealR n))
      (multiHComSimWordOfBitOT n cap) (fun _ b => b)
      (fun κ _ => multiHComWordOfBitOTErr n cap κ) where
  eligible := ⟨multiHComSimWordOfBitOT_isPPT n hcap, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ C Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    (advantage_multiHComWordOfBitOT_dummy_le cap C Z κ z).trans
      (multiHComErr_add_crossing_le_global n cap C κ)

/-- Intermediate step toward `#1212` (retains implicit authenticated broadcast
`MultiHComHybridWordState.pub`, `C.Nonempty`-gated synchronous abort
`MultiHComHybridWordState.setAbortAll`, and inline authenticated channels over pairwise
bidirectional `fot Bool`; adversaries restricted to `SteadyAdversaryAdmissible`, `#5293`; uncapped
`multiHComTarget`, `#10521`; pull-based word-port model, not ITM UC [Canetti2020], neither
`Computational.Realizes` nor `Computational.BoundedEmulation`): `Computational.ConcreteWitness`
pairing any `multiHComWordOfBitOTSource`-eligible adversary `A` with
`compSim (multiHComSimWordOfBitOT n cap) A`, with the identity budget map and error
`multiHComWordOfBitOTErr n cap κ`. -/
theorem multiHComWordOfBitOT_concreteWitness_of_implicitBroadcast (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBitOTCompNetQ n) MultiHComOfBitOTCompNetR Q R}
    (hA : (multiHComWordOfBitOTSource n control).Eligible control A) :
    Computational.ConcreteWitness
      (multiHComWordOfBitOTRuntimeSource n control) (multiHComRuntimeTarget n control)
      (multiHComWordProtocolOfBitOT n cap) (fMultiHComWord n cap).toProtocol A
      (compSim (multiHComSimWordOfBitOT n cap) A) (fun _ b => b)
      (fun κ _ => multiHComWordOfBitOTErr n cap κ) where
  eligible := ⟨isPPT_compSim_multiHComSimWordOfBitOT n hcap hA.2, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ C Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    (advantage_multiHComWordOfBitOT_compSim_le cap A C Z κ z).trans
      (multiHComErr_add_crossing_le_global n cap C κ)

/-- Intermediate step toward `#1212` (same restrictions as
`multiHComWordOfBitOT_concreteWitness_of_implicitBroadcast`, `#5293`, `#10521`):
`Computational.ConcreteEmulates` of `(fMultiHComWord n cap).toProtocol` by
`multiHComWordProtocolOfBitOT n cap` over any control port, with the identity budget map and error
`multiHComWordOfBitOTErr n cap κ`. -/
theorem multiHComWordOfBitOT_concreteEmulates_of_implicitBroadcast (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (multiHComWordOfBitOTRuntimeSource n control) (multiHComRuntimeTarget n control)
      (multiHComWordProtocolOfBitOT n cap) (fMultiHComWord n cap).toProtocol (fun _ b => b)
      (fun κ _ => multiHComWordOfBitOTErr n cap κ) :=
  fun _ hA => ⟨compSim (multiHComSimWordOfBitOT n cap) _,
    multiHComWordOfBitOT_concreteWitness_of_implicitBroadcast n hcap control hA⟩

/-- Intermediate step toward `#1212` (same restrictions as
`multiHComWordOfBitOT_dummyConcreteWitness_of_implicitBroadcast`, `#10521`): asymptotic
`Computational.Witness` pairing `dummyAdversary` directly with `multiHComSimWordOfBitOT n cap` over
`multiHComOfBitOTRealNetPort n`. -/
theorem multiHComWordOfBitOT_dummyWitness_of_implicitBroadcast (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness (multiHComPartyPort n) (multiHComOfBitOTRealNetPort n)
      (multiHComWordOfBitOTSource n (multiHComOfBitOTRealNetPort n))
      (multiHComTarget n (MultiHComOfBitOTRealQ n) (MultiHComOfBitOTRealR n))
      (multiHComWordProtocolOfBitOT n cap) (fMultiHComWord n cap).toProtocol
      (dummyAdversary n (MultiHComOfBitOTRealQ n) (MultiHComOfBitOTRealR n))
      (multiHComSimWordOfBitOT n cap) :=
  (multiHComWordOfBitOT_dummyConcreteWitness_of_implicitBroadcast n hcap).toWitness_runtime
    (.const 0) fun _ _ => negligible_multiHComWordOfBitOTErr n hcap.polynomiallyBounded

/-- Intermediate step toward `#1212` (same restrictions as
`multiHComWordOfBitOT_concreteWitness_of_implicitBroadcast`, `#5293`, `#10521`): asymptotic
`Computational.Witness` pairing any `multiHComWordOfBitOTSource`-eligible adversary `A` with
`compSim (multiHComSimWordOfBitOT n cap) A`. -/
theorem multiHComWordOfBitOT_admissibleWitness_of_implicitBroadcast (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBitOTCompNetQ n) MultiHComOfBitOTCompNetR Q R}
    (hA : (multiHComWordOfBitOTSource n control).Eligible control A) :
    Computational.Witness (multiHComPartyPort n) control
      (multiHComWordOfBitOTSource n control) (multiHComTarget n Q R)
      (multiHComWordProtocolOfBitOT n cap) (fMultiHComWord n cap).toProtocol
      A (compSim (multiHComSimWordOfBitOT n cap) A) :=
  (multiHComWordOfBitOT_concreteWitness_of_implicitBroadcast n hcap control hA).toWitness_runtime
    (.const 0) fun _ _ => negligible_multiHComWordOfBitOTErr n hcap.polynomiallyBounded

/-- Intermediate step toward `#1212` (same restrictions as
`multiHComWordOfBitOT_concreteWitness_of_implicitBroadcast`, `#5293`, `#10521`): uniform strict-PPT
`Computational.EmulatesOn` of `(fMultiHComWord n cap).toProtocol` by
`multiHComWordProtocolOfBitOT n cap` across all static corruption sets `C : Finset (Fin n)`, for
every fixed `n ≥ 1`, with no computational hardness assumption. -/
theorem multiHComWordOfBitOT_emulatesOn_word_admissible_of_implicitBroadcast
    (n : ℕ) [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiHComPartyPort n) control
      (multiHComWordOfBitOTSource n control) (multiHComTarget n Q R)
      (multiHComWordProtocolOfBitOT n cap) (fMultiHComWord n cap).toProtocol :=
  (multiHComWordOfBitOT_concreteEmulates_of_implicitBroadcast n hcap control).toEmulatesOn_runtime
    (.const 0) fun _ _ => negligible_multiHComWordOfBitOTErr n hcap.polynomiallyBounded

/-- Intermediate step toward `#1212` (same restrictions as
`multiHComWordOfBitOT_emulatesOn_word_admissible_of_implicitBroadcast`, `#5293`,
`#10521`): `Computational.EmulatesOn` of the abstract functionality `(fMultiHCom n cap).toProtocol`
by `multiHComWordProtocolOfBitOT n cap`, transferred via `eval_exec_fMultiHComWord_eq`. -/
theorem multiHComWordOfBitOT_emulatesOn_admissible_of_implicitBroadcast
    (n : ℕ) [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiHComPartyPort n) control
      (multiHComWordOfBitOTSource n control) (multiHComTarget n Q R)
      (multiHComWordProtocolOfBitOT n cap) (fMultiHCom n cap).toProtocol :=
  fun A hA =>
    let w := multiHComWordOfBitOT_admissibleWitness_of_implicitBroadcast n hcap control hA
    ⟨compSim (multiHComSimWordOfBitOT n cap) A, w.eligible, w.carry, fun C Z hZ =>
      Game.Indistinguishable.trans (w.close C Z hZ)
        (Computational.Close.of_eval_eq fun κ z =>
          eval_exec_fMultiHComWord_eq n cap _ C Z κ z)⟩

end Cslib.Crypto.Protocols.UC

end
