/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Primitives.VRF
public import CslibFrontier.Crypto.Protocols.Threshold.BLS
public import CslibFrontier.Crypto.Protocols.Threshold.BLSSecurity
public import CslibFrontier.Crypto.Protocols.Threshold.DKG.GJKR
public import CslibFrontier.Languages.Probabilistic.Notation

import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Threshold Randomness Beacons (`drand`-Style Threshold BLS) and VRF Bridge

This module defines an **original** unified game-based interface for unbiasable distributed
randomness beacons (`ThresholdBeacon`), instantiates a `drand`-style threshold BLS beacon
(`blsBeacon`, `blsBeaconToVRF`, `pairingBLSBeacon`) directly on
`CslibFrontier.Crypto.Protocols.Threshold.BLS`, `Threshold.BLSSecurity`, and
`CslibFrontier.Crypto.Primitives.VRF`, proves asymptotic static-corruption trusted-dealer raw
round-proof unforgeability under `PrimeOrderGroupFamily.CoCDH` via an explicit uniform strict
oracle-PPT reduction (`CoCDH.staticPerRoundFreshBLSBeaconProofUnforgeable` under zero-honest-query
per-round freshness for arbitrary `|corrupt n| ≤ threshold n`, and
`CoCDH.staticBLSBeaconProofUnforgeable` under threshold-quota freshness for maximal static
coalitions `|corrupt n| = threshold n`; not `extractOutput` unpredictability or `H_out(σ)` output
pseudorandomness; see `## Scope`), and supplies checked last-revealer bias attack witnesses
(`Game.succProbability = 1`, `Game.advantage = 1`, and rushing-abort bias `3 / 4` vs `1 / 2`)
alongside inline non-vacuity, predictable-extractor boundary, threshold-quota freshness-boundary,
and selective-abort witnesses.

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.Beacon.KeySetup`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon`: documented key-setup and
  threshold-beacon interfaces.
* `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.Authorized`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.Complete`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.Unique`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.StronglyUnique`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.beaconOutcomeWithAbort`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.honestBeaconGame`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.beaconBiasGame`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.beaconBiasAdvantage`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.beaconSteeringAdvantage`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.queriedHonestOnRound`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.proofUnforgeabilityGame`: completeness,
  uniqueness, abort-aware unbiasability/steering games, and typed static-corruption
  threshold-quota raw-proof unforgeability game.
* `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeacon`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeaconToVRF`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.pairingBLSBeacon`: `drand`-style threshold BLS beacon
  and `Cslib.Crypto.VRF` bridge over bilinear pairings.
* `Cslib.Crypto.Protocols.Threshold.Beacon.BeaconOracleOp`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.WordBeaconProofForger`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.wordBLSBeaconOracle`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeaconProofUnforgeabilityGame`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.StaticPerRoundFreshBLSBeaconProofUnforgeable`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.honestBeaconEvaluators`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.wordBLSBeaconQuotaOracle`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeaconQuotaProofUnforgeabilityGame`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.StaticBLSBeaconProofUnforgeable`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.beaconProofForgerToThreshBLSForger`: word-level
  static-corruption threshold BLS raw round-proof unforgeability games (per-round and
  threshold-quota freshness) and explicit uniform strict oracle-PPT reduction to
  `Threshold.BLS.wordThreshBLSEufCmaGame`.
* `Cslib.Crypto.Protocols.Threshold.Beacon.xorBeacon`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.lastRevealerGrindingAttacker`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.abortableXorBeacon`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.rushingAbortBeaconAttacker`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.nonUniqueBeacon`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.nonUniqueFlipAttacker`: concrete negative attack
  witnesses for last-revealer grinding (`succProbability = 1`, `steeringAdvantage = 1`),
  last-revealer rushing abort (`3 / 4` vs `1 / 2`, `biasAdvantage = 1 / 4`), and non-unique proof
  selection (`succProbability = 1`, `biasAdvantage = 1`).

## Main results

* `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.Unique.beaconBiasAdvantage_eq_zero`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.Unique.beaconSteeringAdvantage_eq_zero`:
  exact structural theorem showing every complete, unique threshold beacon under an authorized
  honest-only coalition `Finset.univ \ I` has zero bias, zero abort probability, and zero steering
  advantage against every unbounded adversary and every target predicate on `Option Output`.
* `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeacon_complete`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeacon_stronglyUnique`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeacon_unique`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeacon_crossCoalition_combine_eq`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeacon_biasAdvantage_eq_zero`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeaconToVRF_completeOn`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeaconToVRF_stronglyUniqueOn`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeacon_combine_eq_vrf_eval`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeacon_dlogProofForger_succProbability_eq_one`:
  completeness, unconditional uniqueness, zero bias / zero abort under honest majority, VRF bridge,
  and `= 1` broken-group DL attack for `blsBeacon`.
* `Cslib.Crypto.Protocols.Threshold.Beacon.isOraclePPT_beaconProofForgerToThreshBLSForger`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeaconProofUnforgeabilityGame_eq_threshBLSEufCmaGame`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeaconQuotaGame_eq_of_maximalCorrupt`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.CoCDH.staticPerRoundFreshBLSBeaconProofUnforgeable`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.CoCDH.staticBLSBeaconProofUnforgeable`: uniform strict
  oracle-PPT certificate, zero-loss game identities, and asymptotic static-corruption trusted-dealer
  threshold BLS raw round-proof unforgeability under `PrimeOrderGroupFamily.CoCDH` (reusing
  `Threshold.BLS.CoCDH.staticPerMessageFreshThreshBLSEUFCMA` with zero new hardness assumptions;
  does not prove `extractOutput` unpredictability or `H_out(σ)` output pseudorandomness).
* `Cslib.Crypto.Protocols.Threshold.Beacon.xorBeacon_grinding_succProbability_eq_one`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.xorBeacon_grinding_steeringAdvantage_eq_one`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.xorBeacon_grinding_biasAdvantage_balanced`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.abortableXorBeacon_rushingAbort_prob_eq`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.abortableXorBeacon_rushingAbort_balanced`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.nonUniqueBeacon_biasAdvantage_eq_one`: checked
  last-revealer grinding, rushing-abort (`3 / 4`), and non-unique proof bias attacks.

## Scope

This module provides an **original** unified threshold-beacon formalization and `Cslib.Crypto.VRF`
bridge:

* **Raw round-proof unforgeability only:** `ThresholdBeacon.proofUnforgeabilityGame`,
  `StaticPerRoundFreshBLSBeaconProofUnforgeable`, `StaticBLSBeaconProofUnforgeable`,
  `CoCDH.staticPerRoundFreshBLSBeaconProofUnforgeable`, and `CoCDH.staticBLSBeaconProofUnforgeable`
  establish raw round-proof (signature) unforgeability only, NOT `extractOutput` unpredictability,
  bit/predicate unpredictability, or `drand`-style `H_out(σ)` output pseudorandomness. In
  particular, `proofUnforgeabilityGame` does not read `extractOutput`, and
  `blsBeaconProofUnforgeabilityGame` models no output-extraction random oracle `H_out` (raw BLS
  proofs `σ` are publicly checkable via the pairing and hence not pseudorandom, and choices such
  as `extract = fun _ => false` or injective `extract σ = P.pair d σ (P.G₁.generator d)` yield
  outputs computable directly from `(pk, hash r)` with zero queries despite proof unforgeability).
* **Abort-aware unbiasability model (`beaconBiasGame`):** assumes trusted `keyGen`, fixed round
  `r`, and static corrupt coalition `I`; when the adversary's proof fails `verifyOutput`, the game
  falls back to the honest-only coalition `Finset.univ \ I` iff `b.Authorized (Finset.univ \ I)`
  (honest majority, e.g. `I.card ≤ threshold` and `2 * threshold < Fintype.card Party`) and aborts
  with `none` otherwise. `beaconBiasAdvantage` measures deviation from the honest beacon
  distribution (not uniformity: e.g. `extract := fun _ => false` has `beaconBiasAdvantage = 0`).
* **Corruption, dealing, and freshness models:** typed `ThresholdBeacon.proofUnforgeabilityGame`
  enforces static-corruption threshold-quota freshness `¬ b.Authorized (I ∪ queriedHonestOnRound r*
  log)`. Word-level `blsBeaconProofUnforgeabilityGame` /
  `StaticPerRoundFreshBLSBeaconProofUnforgeable` enforces zero-honest-query per-round freshness
  (strictly weaker than Attack Game 22.9 quota freshness whenever `|corrupt n| < threshold n`),
  while `blsBeaconQuotaProofUnforgeabilityGame` / `StaticBLSBeaconProofUnforgeable` tracks distinct
  honest evaluators per round; both games sample nonzero master secrets (`sampleNonzeroExp`),
  non-degenerate Shamir tails (`BLS.sampleShamirTail`), reject zero digests and identity keys
  (`BLS.threshBLSVerifyDigest`), and enforce canonical `encProd encNat encNat` query framing.
  Asymptotic unforgeability inherits the static-corruption, trusted-Feldman-dealing,
  deterministic-schedule ROM model of `CslibFrontier.Crypto.Protocols.Threshold.BLSSecurity`
  (tracked in `#5684`); under-threshold quota security (`|corrupt n| < threshold n`) remains open.
  All standalone probabilities are stated as `Pr[e] : ℝ` and all advantages in `ℝ≥0` via
  `Game.advantage` / `Game.succProbability`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 15.5.1 (BLS signatures), Section 22.2 (threshold BLS), and Exercise 13.20 (VRFs);
  inherits the source-verification status of `Threshold.BLS`, `Threshold.BLSSecurity`, and
  `Primitives.VRF`.
* [A. Boldyreva, *Threshold Signatures, Multisignatures and Blind Signatures Based on the
  Gap-Diffie-Hellman-Group Signature Scheme*][Boldyreva2003] (historical provenance for
  non-interactive threshold BLS).
-/

public section

namespace Cslib.Crypto.Protocols.Threshold.Beacon

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.Threshold
open Finset
open scoped NNReal

/-! ### 1. Canonical `ThresholdBeacon` and `ThresholdVRF` Interface -/

section Interface

/-- Key-generation output for a threshold randomness beacon: master public key `pk`, per-party
public verification keys `vk`, and per-party secret shares `sk`. -/
@[ext] structure KeySetup (Party PK VK SK : Type*) where
  /-- Master public key verifying final beacon outputs. -/
  pk : PK
  /-- Per-party public verification key verifying partial evaluations. -/
  vk : Party → VK
  /-- Per-party secret key share. -/
  sk : Party → SK

/-- Canonical `drand`-style threshold randomness beacon interface with privacy threshold
`threshold` (authorized coalitions satisfy `threshold + 1 ≤ |S|`). -/
structure ThresholdBeacon (Party PK VK SK Round Partial Proof Output : Type*) where
  /-- Privacy threshold `t`: at least `t + 1` parties are required to produce a round output. -/
  threshold : ℕ
  /-- Probabilistic setup generating `(pk, vk, sk)`. -/
  keyGen : PMF (KeySetup Party PK VK SK)
  /-- Deterministic partial beacon evaluation produced by one party for `round`. -/
  partialEval : SK → Round → Partial
  /-- Public verification of a party's partial evaluation against `(pk, vk_i, round)`. -/
  verifyPartial : PK → VK → Round → Partial → Prop
  /-- Deterministic aggregation of an authorized coalition's partial evaluations into a proof. -/
  combine : (S : Finset Party) → (S → Partial) → Proof
  /-- Public verification of a combined round proof against `(pk, round)`. -/
  verifyOutput : PK → Round → Proof → Prop
  /-- Deterministic randomness extraction from a valid round proof. -/
  extractOutput : Proof → Output

namespace ThresholdBeacon

variable {Party PK VK SK Round Partial Proof Output : Type*}

/-- A coalition `S` is authorized for `b` when `b.threshold + 1 ≤ S.card`. -/
@[expose] def Authorized (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output)
    (S : Finset Party) : Prop :=
  b.threshold + 1 ≤ S.card

/-- Linear characterization of `ThresholdBeacon.Authorized`. -/
@[scoped grind =]
theorem authorized_iff (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output)
    (S : Finset Party) :
    b.Authorized S ↔ b.threshold + 1 ≤ S.card := Iff.rfl

/-- Canonical honest round proof combined from coalition `S` under `setup`. -/
@[expose] def honestProof (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output)
    (setup : KeySetup Party PK VK SK) (S : Finset Party) (r : Round) : Proof :=
  b.combine S fun i => b.partialEval (setup.sk i.val) r

/-- **Completeness**: for every setup in `b.keyGen.support` and every round `r`, every honest
party's partial evaluation verifies and every authorized coalition `S` combines its honest
partial evaluations into a valid round proof. (Does not imply liveness under corruption without an
authorized honest-only coalition `Finset.univ \ I`.) -/
@[expose] def Complete (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output) : Prop :=
  ∀ setup ∈ b.keyGen.support, ∀ r : Round,
    (∀ i : Party, b.verifyPartial setup.pk (setup.vk i) r (b.partialEval (setup.sk i) r)) ∧
    ∀ (S : Finset Party), b.Authorized S → b.verifyOutput setup.pk r (b.honestProof setup S r)

/-- **Output uniqueness**: for every public key `pk` and round `r`, any two valid proofs extract
to the exact same beacon output. -/
@[expose] def Unique (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output) : Prop :=
  ∀ pk r π₁ π₂, b.verifyOutput pk r π₁ → b.verifyOutput pk r π₂ →
    b.extractOutput π₁ = b.extractOutput π₂

/-- **Strong (proof) uniqueness**: for every public key `pk` and round `r`, at most one proof
verifies. -/
@[expose] def StronglyUnique
    (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output) : Prop :=
  ∀ pk r π₁ π₂, b.verifyOutput pk r π₁ → b.verifyOutput pk r π₂ → π₁ = π₂

/-- Strong proof uniqueness implies output uniqueness. -/
theorem StronglyUnique.unique
    {b : ThresholdBeacon Party PK VK SK Round Partial Proof Output}
    (h : b.StronglyUnique) : b.Unique :=
  fun pk r π₁ π₂ h₁ h₂ => congrArg b.extractOutput (h pk r π₁ π₂ h₁ h₂)

/-- Honest beacon experiment for an all-honest authorized reference coalition `S`, round `r`, and
target predicate `P`. -/
@[expose] noncomputable def honestBeaconGame
    (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output)
    (S : Finset Party) (r : Round) (P : Output → Bool) : Game :=
  b.keyGen.map fun setup => P (b.extractOutput (b.honestProof setup S r))

/-- Abort-aware beacon round outcome under static corrupt coalition `I`: accepts
`some (b.extractOutput π)` when candidate proof `π` verifies, falls back to the honest-only
coalition `Finset.univ \ I` iff `b.Authorized (Finset.univ \ I)`, and aborts with `none`
otherwise. -/
@[expose] noncomputable def beaconOutcomeWithAbort [Fintype Party] [DecidableEq Party]
    (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output)
    (I : Finset Party) (setup : KeySetup Party PK VK SK) (r : Round) (π : Proof) :
    Option Output :=
  open scoped Classical in
  if b.verifyOutput setup.pk r π then some (b.extractOutput π)
  else if b.Authorized (Finset.univ \ I) then
    some (b.extractOutput (b.honestProof setup (Finset.univ \ I) r))
  else none

/-- **Abort-aware beacon unbiasability game** under static corrupt coalition `I` (trusted `keyGen`,
fixed round `r`): an unbounded rushing adversary `A` (even given the full `KeySetup`) proposes a
candidate proof `π`; the round yields `b.beaconOutcomeWithAbort I setup r π` (falling back to
honest-only `Finset.univ \ I` iff `b.Authorized (Finset.univ \ I)` and aborting with `none`
otherwise), evaluated by `P : Option Output → Bool`. -/
@[expose] noncomputable def beaconBiasGame [Fintype Party] [DecidableEq Party]
    (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output)
    (I : Finset Party) (r : Round) (P : Option Output → Bool)
    (A : KeySetup Party PK VK SK → PMF Proof) : Game :=
  b.keyGen.bind fun setup =>
    (A setup).map fun π => P (b.beaconOutcomeWithAbort I setup r π)

/-- Bias advantage measuring how far adversary `A` under corrupt coalition `I` shifts predicate
`P : Option Output → Bool` away from the non-aborting honest beacon distribution `some y` for
reference coalition `S` (measures deviation from honest output, not uniformity). -/
@[expose] noncomputable def beaconBiasAdvantage [Fintype Party] [DecidableEq Party]
    (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output)
    (S I : Finset Party) (r : Round) (P : Option Output → Bool)
    (A : KeySetup Party PK VK SK → PMF Proof) : ℝ≥0 :=
  Game.advantage (b.beaconBiasGame I r P A) (b.honestBeaconGame S r (P ∘ some))

/-- Real-valued probability expansion of `beaconBiasAdvantage`. -/
theorem coe_beaconBiasAdvantage [Fintype Party] [DecidableEq Party]
    (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output)
    (S I : Finset Party) (r : Round) (P : Option Output → Bool)
    (A : KeySetup Party PK VK SK → PMF Proof) :
    (b.beaconBiasAdvantage S I r P A : ℝ) =
      |Pr[b.beaconBiasGame I r P A] - Pr[b.honestBeaconGame S r (P ∘ some)]| := by
  rw [beaconBiasAdvantage, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]

/-- Steering advantage measuring how far two adversarial strategies `A₁, A₀` under corrupt
coalition `I` can separate the probability of predicate `P : Option Output → Bool` on the round-`r`
beacon outcome. -/
@[expose] noncomputable def beaconSteeringAdvantage [Fintype Party] [DecidableEq Party]
    (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output)
    (I : Finset Party) (r : Round) (P : Option Output → Bool)
    (A₁ A₀ : KeySetup Party PK VK SK → PMF Proof) : ℝ≥0 :=
  Game.advantage (b.beaconBiasGame I r P A₁) (b.beaconBiasGame I r P A₀)

/-- **Uniqueness with honest-only authorized fallback implies exact zero bias and zero abort**:
for every complete, unique threshold beacon, any authorized reference coalition `S`, and any static
corrupt coalition `I` whose honest complement `Finset.univ \ I` is authorized (e.g. honest majority
`I.card ≤ b.threshold` and `2 * b.threshold < Fintype.card Party`), every unbounded rushing
adversary induces the exact non-aborting honest beacon distribution, achieving
`beaconBiasAdvantage = 0` and abort probability `0`. -/
theorem Unique.beaconBiasAdvantage_eq_zero [Fintype Party] [DecidableEq Party]
    {b : ThresholdBeacon Party PK VK SK Round Partial Proof Output}
    (hcomp : b.Complete) (huniq : b.Unique) {S I : Finset Party} (hS : b.Authorized S)
    (hHon : b.Authorized (Finset.univ \ I))
    (r : Round) (P : Option Output → Bool) (A : KeySetup Party PK VK SK → PMF Proof) :
    b.beaconBiasAdvantage S I r P A = 0 ∧
      Pr[b.beaconBiasGame I r P A] = Pr[b.honestBeaconGame S r (P ∘ some)] ∧
      Pr[b.beaconBiasGame I r Option.isNone A] = 0 := by
  have heq : ∀ Q : Option Output → Bool,
      b.beaconBiasGame I r Q A = b.honestBeaconGame S r (Q ∘ some) := fun Q => by
    classical
    unfold beaconBiasGame honestBeaconGame beaconOutcomeWithAbort
    rw [← PMF.bind_pure_comp]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun setup hsetup => ?_
    have hhonS : b.verifyOutput setup.pk r (b.honestProof setup S r) :=
      (hcomp setup hsetup r).2 S hS
    have hhonH : b.verifyOutput setup.pk r (b.honestProof setup (Finset.univ \ I) r) :=
      (hcomp setup hsetup r).2 (Finset.univ \ I) hHon
    have hfun : (fun π => Q (if b.verifyOutput setup.pk r π then some (b.extractOutput π)
          else if b.Authorized (Finset.univ \ I) then
            some (b.extractOutput (b.honestProof setup (Finset.univ \ I) r))
          else none)) =
        fun _ => Q (some (b.extractOutput (b.honestProof setup S r))) := by
      funext π
      split_ifs with hv
      · exact congrArg (Q ∘ some) (huniq setup.pk r π (b.honestProof setup S r) hv hhonS)
      · exact congrArg (Q ∘ some) (huniq setup.pk r _ _ hhonH hhonS)
    rw [hfun]
    simp only [PMF.map, Function.comp_def, PMF.bind_const]
  have habort : Pr[b.honestBeaconGame S r (Option.isNone ∘ some)] = 0 := by
    have hfalse : b.honestBeaconGame S r (Option.isNone ∘ some) = PMF.pure false := by
      simp [honestBeaconGame, PMF.map, Function.comp_def]
    rw [hfalse]
    simp
  rw [beaconBiasAdvantage, heq P, heq Option.isNone, Game.advantage_self, habort]
  exact ⟨rfl, rfl, rfl⟩

/-- **Uniqueness with honest-only authorized fallback implies zero steering advantage**: when
`Finset.univ \ I` is authorized, no two adversarial strategies can separate the beacon outcome
distribution under a complete, unique threshold beacon. -/
theorem Unique.beaconSteeringAdvantage_eq_zero [Fintype Party] [DecidableEq Party]
    {b : ThresholdBeacon Party PK VK SK Round Partial Proof Output}
    (hcomp : b.Complete) (huniq : b.Unique) {I : Finset Party}
    (hHon : b.Authorized (Finset.univ \ I))
    (r : Round) (P : Option Output → Bool) (A₁ A₀ : KeySetup Party PK VK SK → PMF Proof) :
    b.beaconSteeringAdvantage I r P A₁ A₀ = 0 := by
  have h1 := (huniq.beaconBiasAdvantage_eq_zero hcomp hHon hHon r P A₁).1
  have h0 := (huniq.beaconBiasAdvantage_eq_zero hcomp hHon hHon r P A₀).1
  have hle : b.beaconSteeringAdvantage I r P A₁ A₀ ≤
      b.beaconBiasAdvantage (Finset.univ \ I) I r P A₁ +
        b.beaconBiasAdvantage (Finset.univ \ I) I r P A₀ := by
    unfold beaconSteeringAdvantage beaconBiasAdvantage
    game_trans (b.honestBeaconGame (Finset.univ \ I) r (P ∘ some)) using
      [le_rfl, Game.advantage_comm _ _ |>.le]
  rw [h1, h0, add_zero] at hle
  exact le_antisymm hle zero_le

end ThresholdBeacon

/-! #### Typed static-corruption threshold-quota raw-proof unforgeability game -/

section TypedProofUnforgeability

variable {Party PK VK SK Round Partial Proof Output : Type}

/-- Adaptive typed beacon proof forger for static corrupt coalition `I`: receives `(pk, vk, sk|_I)`,
makes adaptive partial-evaluation queries `(i, r)`, and outputs a target round and raw proof
`(r*, π*)` (this tests raw proof unforgeability, not `extractOutput` unpredictability). -/
abbrev TypedProofForger (Party PK VK SK Round Partial Proof : Type) (I : Finset Party) : Type :=
  PK → (Party → VK) → (I → SK) → ProbOracleComp (fun _ : Party × Round => Partial) (Round × Proof)

/-- Distinct honest parties queried on round `r` in a `proofUnforgeabilityOracle` log. -/
@[expose] def ThresholdBeacon.queriedHonestOnRound [DecidableEq Party] [DecidableEq Round]
    (r : Round) (log : List (Party × Round)) : Finset Party :=
  (log.filterMap fun p => if p.2 = r then some p.1 else none).toFinset

/-- Stateful partial-evaluation oracle logging `(i, r)` for every query to an honest party
`i ∉ I`. -/
@[expose] def ThresholdBeacon.proofUnforgeabilityOracle [DecidableEq Party]
    (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output) (I : Finset Party)
    (setup : KeySetup Party PK VK SK) :
    (Party × Round) → StateT (List (Party × Round)) ProbComp Partial
  | (i, r), log => pure (b.partialEval (setup.sk i) r, if i ∈ I then log else (i, r) :: log)

open scoped Classical in
/-- **Typed static-corruption threshold-quota raw-proof unforgeability game** (static corrupt
coalition `I`, trusted `keyGen`, threshold-quota freshness
`¬ b.Authorized (I ∪ queriedHonestOnRound r* log)`; does not read `b.extractOutput` and does not
measure `Output` unpredictability or pseudorandomness): samples `setup ← b.keyGen`, gives `A` the
public keys, corrupt shares `sk|_I`, and adaptive partial-evaluation oracle access, and accepts iff
`A` outputs a valid raw proof `(r*, π*)` such that the static corrupt set together with the
distinct honest parties queried on `r*` remains unauthorized. -/
@[expose] noncomputable def ThresholdBeacon.proofUnforgeabilityGame
    [DecidableEq Party] [DecidableEq Round]
    (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output) (I : Finset Party)
    (A : TypedProofForger Party PK VK SK Round Partial Proof I) : Game :=
  b.keyGen.bind fun setup =>
    (ProbComp.eval (((A setup.pk setup.vk fun i => setup.sk i.val).runState
      (b.proofUnforgeabilityOracle I setup)).run [])).map fun ⟨⟨rStar, πStar⟩, queried⟩ =>
        decide (b.verifyOutput setup.pk rStar πStar ∧
          ¬ b.Authorized (I ∪ ThresholdBeacon.queriedHonestOnRound rStar queried))

end TypedProofUnforgeability

end Interface

/-! ### 2. `drand`-Style Threshold BLS Beacon and VRF Bridge -/

section BLSBeacon

variable {F Party G₀ G₁ Gₜ Round Output : Type*} [Field F] [Fintype F] [Fintype Party]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- **`drand`-style Threshold BLS Beacon** instantiated directly on `Threshold.BLS` and
`Shamir.Feldman`: master key `pk = α • g₁`, verification key shares `vk_i = share_i • g₁`,
partial beacon evaluation `share_i • hash r`, Lagrange aggregation `BLS.aggregateSig`, and
pairing verification `BLS.verifySig`. -/
@[expose] noncomputable def blsBeacon (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (params : Shamir.Params F Party) (hash : Round → G₀) (extract : G₀ → Output) :
    ThresholdBeacon Party G₁ G₁ F Round G₀ G₀ Output where
  threshold := params.threshold
  keyGen := (PMF.uniformOfFintype (F × Shamir.Randomness params)).map fun ⟨α, r⟩ =>
    { pk := α • g₁
      vk := fun i => Shamir.Feldman.evalCommit (Shamir.Feldman.commit params g₁ r α)
        (params.point i)
      sk := Shamir.share params r α }
  partialEval sk_i r := sk_i • hash r
  verifyPartial _ vk_i r σ_i := BLS.verifySig pair g₁ vk_i (hash r) σ_i
  combine S σ := BLS.aggregateSig params S σ
  verifyOutput pk r σ := BLS.verifySig pair g₁ pk (hash r) σ
  extractOutput := extract

/-- The threshold of `blsBeacon` is `params.threshold`. -/
@[simp, scoped grind =]
theorem blsBeacon_threshold (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (params : Shamir.Params F Party) (hash : Round → G₀) (extract : G₀ → Output) :
    (blsBeacon pair g₁ params hash extract).threshold = params.threshold := rfl

/-- Output verification of `blsBeacon` is `BLS.verifySig`. -/
@[simp, scoped grind =]
theorem blsBeacon_verifyOutput (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (params : Shamir.Params F Party) (hash : Round → G₀) (extract : G₀ → Output)
    (pk : G₁) (r : Round) (σ : G₀) :
    (blsBeacon pair g₁ params hash extract).verifyOutput pk r σ =
      BLS.verifySig pair g₁ pk (hash r) σ := rfl

/-- Output extraction of `blsBeacon` is `extract`. -/
@[simp, scoped grind =]
theorem blsBeacon_extractOutput (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (params : Shamir.Params F Party) (hash : Round → G₀) (extract : G₀ → Output) (σ : G₀) :
    (blsBeacon pair g₁ params hash extract).extractOutput σ = extract σ := rfl

/-- **Completeness of `blsBeacon`**: every honest partial evaluation verifies and every
authorized coalition aggregates to a valid round signature. -/
theorem blsBeacon_complete (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (params : Shamir.Params F Party) (hash : Round → G₀) (extract : G₀ → Output) :
    (blsBeacon pair g₁ params hash extract).Complete := by
  intro setup hsetup r
  rw [blsBeacon, PMF.mem_support_map_iff] at hsetup
  rcases hsetup with ⟨⟨α, tail⟩, -, rfl⟩
  refine ⟨fun i => BLS.verifySig_honest pair g₁ params tail α i (hash r), fun S hS => ?_⟩
  have hagg : (blsBeacon pair g₁ params hash extract).honestProof
      ⟨α • g₁, fun i => Shamir.Feldman.evalCommit (Shamir.Feldman.commit params g₁ tail α)
        (params.point i), Shamir.share params tail α⟩ S r = α • hash r :=
    BLS.aggregateSig_honest params tail α hS (hash r)
  rw [blsBeacon_verifyOutput, hagg, BLS.verifySig]
  dsimp only
  rw [map_smul, LinearMap.smul_apply, map_smul]

/-- **Unconditional strong proof uniqueness of `blsBeacon`**: whenever `σ ↦ pair σ g₁` is
injective, at most one proof verifies for any public key `pk` and round `r`. -/
theorem blsBeacon_stronglyUnique {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (params : Shamir.Params F Party) (hash : Round → G₀) (extract : G₀ → Output) :
    (blsBeacon pair g₁ params hash extract).StronglyUnique :=
  fun _ _ _ _ h₁ h₂ => hpair (h₁.trans h₂.symm)

/-- **Unconditional output uniqueness of `blsBeacon`** when `σ ↦ pair σ g₁` is injective. -/
theorem blsBeacon_unique {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (params : Shamir.Params F Party) (hash : Round → G₀) (extract : G₀ → Output) :
    (blsBeacon pair g₁ params hash extract).Unique :=
  (blsBeacon_stronglyUnique hpair params hash extract).unique

/-- **Cross-coalition aggregation agreement**: for *any* Feldman commitment vector `C` and any two
authorized coalitions with verified partial evaluations, `blsBeacon.combine` produces the exact
same round proof (reusing `BLS.aggregateSig_eq_of_verifySig_two`). -/
theorem blsBeacon_crossCoalition_combine_eq {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (params : Shamir.Params F Party) (hash : Round → G₀) (extract : G₀ → Output)
    (C : Fin (params.threshold + 1) → G₁) {S₁ S₂ : Finset Party}
    (hS₁ : Shamir.authorized params S₁) (hS₂ : Shamir.authorized params S₂)
    (r : Round) (σ₁ : S₁ → G₀) (σ₂ : S₂ → G₀)
    (hver₁ : ∀ i : S₁, (blsBeacon pair g₁ params hash extract).verifyPartial (C 0)
      (Shamir.Feldman.evalCommit C (params.point i.val)) r (σ₁ i))
    (hver₂ : ∀ i : S₂, (blsBeacon pair g₁ params hash extract).verifyPartial (C 0)
      (Shamir.Feldman.evalCommit C (params.point i.val)) r (σ₂ i)) :
    (blsBeacon pair g₁ params hash extract).combine S₁ σ₁ =
      (blsBeacon pair g₁ params hash extract).combine S₂ σ₂ :=
  BLS.aggregateSig_eq_of_verifySig_two hpair params C hS₁ hS₂ (hash r) σ₁ σ₂ hver₁ hver₂

/-- **Unconditional zero bias and zero abort of `blsBeacon` under honest-only authorized
fallback**: when `σ ↦ pair σ g₁` is injective, `S` is authorized, and the honest complement
`Finset.univ \ I` is authorized (e.g. `I.card ≤ params.threshold` and
`2 * params.threshold < Fintype.card Party`), every unbounded rushing adversary has exact bias
advantage `0` and abort probability `0`. -/
theorem blsBeacon_biasAdvantage_eq_zero [DecidableEq Party] {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (params : Shamir.Params F Party) (hash : Round → G₀) (extract : G₀ → Output)
    {S I : Finset Party} (hS : Shamir.authorized params S)
    (hHon : Shamir.authorized params (Finset.univ \ I)) (r : Round) (P : Option Output → Bool)
    (A : KeySetup Party G₁ G₁ F → PMF G₀) :
    (blsBeacon pair g₁ params hash extract).beaconBiasAdvantage S I r P A = 0 ∧
      Pr[(blsBeacon pair g₁ params hash extract).beaconBiasGame I r P A] =
        Pr[(blsBeacon pair g₁ params hash extract).honestBeaconGame S r (P ∘ some)] ∧
      Pr[(blsBeacon pair g₁ params hash extract).beaconBiasGame I r Option.isNone A] = 0 :=
  (blsBeacon_unique hpair params hash extract).beaconBiasAdvantage_eq_zero
    (blsBeacon_complete pair g₁ params hash extract) hS hHon r P A

/-- **Zero steering advantage for `blsBeacon`** under honest-only authorized fallback
`Shamir.authorized params (Finset.univ \ I)`. -/
theorem blsBeacon_steeringAdvantage_eq_zero [DecidableEq Party] {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ}
    {g₁ : G₁} (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (params : Shamir.Params F Party) (hash : Round → G₀) (extract : G₀ → Output)
    {I : Finset Party} (hHon : Shamir.authorized params (Finset.univ \ I)) (r : Round)
    (P : Option Output → Bool) (A₁ A₀ : KeySetup Party G₁ G₁ F → PMF G₀) :
    (blsBeacon pair g₁ params hash extract).beaconSteeringAdvantage I r P A₁ A₀ = 0 :=
  (blsBeacon_unique hpair params hash extract).beaconSteeringAdvantage_eq_zero
    (blsBeacon_complete pair g₁ params hash extract) hHon r P A₁ A₀

end BLSBeacon

section BLSVRFBridge

section SingleKeyVRF

variable {F G₀ G₁ Gₜ Round Output : Type} [Field F] [Fintype F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Canonical single-key `Cslib.Crypto.VRF` underlying `blsBeacon`. -/
@[expose] noncomputable def blsBeaconToVRF [DecidableEq Gₜ] [DecidableEq Output]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hash : Round → G₀) (extract : G₀ → Output) :
    Cslib.Crypto.VRF G₁ F Round Output G₀ where
  keyGen := do
    let α ← $ᵗ F
    pure (α • g₁, α)
  eval α r := (extract (α • hash r), α • hash r)
  verify pk r y π := decide (pair π g₁ = pair (hash r) pk ∧ extract π = y)

/-- **VRF completeness of `blsBeaconToVRF`**: every key pair in `keyGen.support` and every round
`r` verifies under `blsBeaconToVRF`. -/
theorem blsBeaconToVRF_completeOn [DecidableEq Gₜ] [DecidableEq Output]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hash : Round → G₀) (extract : G₀ → Output) :
    (blsBeaconToVRF pair g₁ hash extract).CompleteOn (fun _ _ => True) := by
  intro pk α hsupp r _
  simp only [blsBeaconToVRF] at hsupp
  supp_cases hsupp
  simp [blsBeaconToVRF, map_smul]

/-- **Unconditional VRF strong uniqueness of `blsBeaconToVRF`**: when `σ ↦ pair σ g₁` is
injective, both the output `y` and proof `π` are uniquely determined for every public key `pk`
and round `r`. -/
theorem blsBeaconToVRF_stronglyUniqueOn [DecidableEq Gₜ] [DecidableEq Output]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (hash : Round → G₀) (extract : G₀ → Output) :
    (blsBeaconToVRF pair g₁ hash extract).StronglyUniqueOn (fun _ => True) := by
  intro pk _ r y₁ y₂ π₁ π₂ h₁ h₂
  simp only [blsBeaconToVRF, decide_eq_true_eq] at h₁ h₂
  have hπ : π₁ = π₂ := hpair (h₁.1.trans h₂.1.symm)
  exact ⟨h₁.2.symm.trans ((congrArg extract hπ).trans h₂.2), hπ⟩

/-- **VRF output uniqueness of `blsBeaconToVRF`** via `StronglyUniqueOn.uniqueOn`. -/
theorem blsBeaconToVRF_uniqueOn [DecidableEq Gₜ] [DecidableEq Output]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (hash : Round → G₀) (extract : G₀ → Output) :
    (blsBeaconToVRF pair g₁ hash extract).UniqueOn (fun _ => True) :=
  (blsBeaconToVRF_stronglyUniqueOn hpair hash extract).uniqueOn

end SingleKeyVRF

variable {F Party G₀ G₁ Gₜ Round Output : Type} [Field F] [Fintype F] [Fintype Party]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- **Threshold-to-VRF agreement**: combining honest partial evaluations of `blsBeacon` over any
authorized coalition `S` produces the exact same `(output, proof)` as `blsBeaconToVRF.eval α r`. -/
theorem blsBeacon_combine_eq_vrf_eval [DecidableEq Gₜ] [DecidableEq Output]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (params : Shamir.Params F Party)
    (hash : Round → G₀) (extract : G₀ → Output)
    (α : F) (tail : Shamir.Randomness params) {S : Finset Party} (hS : Shamir.authorized params S)
    (r : Round) :
    let π := (blsBeacon pair g₁ params hash extract).combine S
      (fun i => (blsBeacon pair g₁ params hash extract).partialEval
        (Shamir.share params tail α i) r)
    ((blsBeacon pair g₁ params hash extract).extractOutput π, π) =
      (blsBeaconToVRF pair g₁ hash extract).eval α r := by
  have hπ : BLS.aggregateSig params S (fun i : S => Shamir.share params tail α i • hash r) =
      α • hash r := BLS.aggregateSig_honest params tail α hS (hash r)
  simp [blsBeacon, blsBeaconToVRF, hπ]

/-! Non-vacuity (`< 1`) witness in `ThresholdBeacon.proofUnforgeabilityGame`: when
`pair (hash rStar) g₁ ≠ 0` and `I` is unauthorized (`I.card ≤ params.threshold`), a blind forger
outputting `(rStar, 0)` succeeds with exact probability `1 / |F| < 1`. -/
private example [DecidableEq Party] [DecidableEq Round]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (params : Shamir.Params F Party)
    (hash : Round → G₀) (extract : G₀ → Output) {I : Finset Party}
    (hI : ¬ Shamir.authorized params I) (rStar : Round)
    (hnondeg : pair (hash rStar) g₁ ≠ 0) :
    let A : TypedProofForger Party G₁ G₁ F Round G₀ G₀ I := fun _ _ _ => pure (rStar, 0)
    Game.succProbability ((blsBeacon pair g₁ params hash extract).proofUnforgeabilityGame I A) =
        (Fintype.card F : ℝ≥0)⁻¹ ∧
      Game.succProbability ((blsBeacon pair g₁ params hash extract).proofUnforgeabilityGame I A) <
        1 := by
  classical
  intro A
  have hgame : (blsBeacon pair g₁ params hash extract).proofUnforgeabilityGame I A =
      (PMF.uniformOfFintype F).bind fun α => PMF.pure (decide (0 = α)) := by
    unfold ThresholdBeacon.proofUnforgeabilityGame blsBeacon
    dsimp only [A]
    simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
      PMF.bind_map, PMF.pure_map]
    change PMF.map (fun p : F × Shamir.Randomness params =>
        decide (BLS.verifySig pair g₁ (p.1 • g₁) (hash rStar) 0 ∧
          ¬ Shamir.authorized params (I ∪ ThresholdBeacon.queriedHonestOnRound rStar [])))
      (PMF.uniformOfFintype (F × Shamir.Randomness params)) = _
    rw [← Probability.PMF.uniformOfFintype_bind_map
      (f := fun (α : F) (_ : Shamir.Randomness params) =>
        decide (BLS.verifySig pair g₁ (α • g₁) (hash rStar) 0 ∧
          ¬ Shamir.authorized params (I ∪ ThresholdBeacon.queriedHonestOnRound rStar [])))]
    congr 1
    funext α
    have hiff : BLS.verifySig pair g₁ (α • g₁) (hash rStar) 0 ↔ 0 = α := by
      rw [BLS.verifySig, map_zero, LinearMap.zero_apply, map_smul, eq_comm, smul_eq_zero]
      simp [hnondeg, eq_comm]
    have hq : ThresholdBeacon.queriedHonestOnRound (Party := Party) rStar [] = ∅ := by
      simp [ThresholdBeacon.queriedHonestOnRound]
    simp only [hq, Finset.union_empty, hI, not_false_eq_true, and_true, hiff, PMF.map,
      Function.comp_def, PMF.bind_const]
  have hnn : Game.succProbability
      ((blsBeacon pair g₁ params hash extract).proofUnforgeabilityGame I A) =
      (Fintype.card F : ℝ≥0)⁻¹ := by
    rw [hgame, Game.succProbability, Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true]
    simp
  have hcard : (1 : ℝ≥0) < (Fintype.card F : ℝ≥0) := by
    exact_mod_cast Fintype.one_lt_card
  refine ⟨hnn, ?_⟩
  rw [hnn]
  exact inv_lt_one_of_one_lt₀ hcard

/-- Broken-group discrete-log proof forger for `ThresholdBeacon.proofUnforgeabilityGame`: recovers
`α = inv pk` from the public key and outputs `(rStar, inv pk • hash rStar)` without queries. -/
@[expose] def blsDLogProofForger {Party G₁ F Round G₀ : Type} [SMul F G₀]
    (inv : G₁ → F) (hash : Round → G₀) (I : Finset Party) (rStar : Round) :
    TypedProofForger Party G₁ G₁ F Round G₀ G₀ I :=
  fun pk _ _ => pure (rStar, inv pk • hash rStar)

/-- **Checked attack witness (`= 1`) on `ThresholdBeacon.proofUnforgeabilityGame`**: when `inv`
inverts `α ↦ α • g₁` and `I` is unauthorized (`¬ Shamir.authorized params I`), `blsDLogProofForger`
forges round `rStar`'s raw proof with `Game.succProbability = 1` and `Pr[...] = 1`. -/
theorem blsBeacon_dlogProofForger_succProbability_eq_one [DecidableEq Party] [DecidableEq Round]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (params : Shamir.Params F Party)
    (hash : Round → G₀) (extract : G₀ → Output) (inv : G₁ → F) (hinv : ∀ α : F, inv (α • g₁) = α)
    {I : Finset Party} (hI : ¬ Shamir.authorized params I) (rStar : Round) :
    Game.succProbability
        ((blsBeacon pair g₁ params hash extract).proofUnforgeabilityGame I
          (blsDLogProofForger inv hash I rStar)) = 1 ∧
      Pr[(blsBeacon pair g₁ params hash extract).proofUnforgeabilityGame I
          (blsDLogProofForger inv hash I rStar)] = 1 := by
  have hsupp : ∀ b ∈ ((blsBeacon pair g₁ params hash extract).proofUnforgeabilityGame I
      (blsDLogProofForger inv hash I rStar)).support, b = true := by
    intro b hb
    supp_cases hb [ThresholdBeacon.proofUnforgeabilityGame, blsBeacon, blsDLogProofForger,
      ProbOracleComp.runState_pure, StateT.run_pure]
    have hq : ThresholdBeacon.queriedHonestOnRound (Party := Party) rStar [] = ∅ := by
      simp [ThresholdBeacon.queriedHonestOnRound]
    simp [hinv, BLS.verifySig, map_smul, hq, ThresholdBeacon.Authorized,
      show ¬ params.threshold + 1 ≤ I.card from hI]
  exact ⟨Game.succProbability_eq_one_of_support hsupp, Game.pr_eq_one_of_support hsupp⟩

/-! Freshness-boundary witness (`= 0`) on `ThresholdBeacon.proofUnforgeabilityGame` at maximal
static coalition `I.card = params.threshold`: even with a valid proof `inv pk • hash rStar`,
querying one honest party `iHonest ∉ I` on `rStar` reaches `params.threshold + 1` shares and forces
`proofUnforgeabilityGame` to reject with exact `Game.succProbability = 0`. -/
private example [DecidableEq Party] [DecidableEq Round]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (params : Shamir.Params F Party)
    (hash : Round → G₀) (extract : G₀ → Output) (inv : G₁ → F) {I : Finset Party}
    (hI : I.card = params.threshold) {iHonest : Party} (hHonest : iHonest ∉ I) (rStar : Round) :
    let A : TypedProofForger Party G₁ G₁ F Round G₀ G₀ I := fun pk _ _ => do
      let _ ← ProbOracleComp.query (iHonest, rStar)
      return (rStar, inv pk • hash rStar)
    Game.succProbability ((blsBeacon pair g₁ params hash extract).proofUnforgeabilityGame I A) =
      0 := by
  refine Game.succProbability_eq_zero_of_support fun b hb => ?_
  supp_cases hb [ThresholdBeacon.proofUnforgeabilityGame, blsBeacon, ProbOracleComp.runState,
    runWith_norm, ThresholdBeacon.proofUnforgeabilityOracle, hHonest]
  have hauth : (blsBeacon pair g₁ params hash extract).Authorized
      (I ∪ ThresholdBeacon.queriedHonestOnRound rStar [(iHonest, rStar)]) := by
    have hq : ThresholdBeacon.queriedHonestOnRound rStar [(iHonest, rStar)] = {iHonest} := by
      simp [ThresholdBeacon.queriedHonestOnRound]
    rw [hq, ThresholdBeacon.Authorized, blsBeacon_threshold, Finset.union_singleton,
      Finset.card_insert_of_notMem hHonest, hI]
  dsimp only [blsBeacon] at hauth
  simp [hauth]

/-- Specialization of `blsBeacon` to a `PairingGroupFamily` at parameters `d`, automatically
inheriting `P.pair_right_generator_injective d` for unconditional uniqueness and zero bias. -/
@[expose] noncomputable def pairingBLSBeacon (P : PairingGroupFamily) (d : P.G₀.Desc)
    {Party Round Output : Type*} [Fintype Party]
    (params : Shamir.Params (ZMod (P.G₀.order d)) Party)
    (hash : Round → P.G₀.Carrier d) (extract : P.G₀.Carrier d → Output) :
    ThresholdBeacon Party (P.G₁.Carrier d) (P.G₁.Carrier d) (ZMod (P.G₀.order d))
      Round (P.G₀.Carrier d) (P.G₀.Carrier d) Output :=
  letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  blsBeacon (P.pair d) (P.G₁.generator d) params hash extract

/-- Every `pairingBLSBeacon` is complete, strongly unique, and has zero bias advantage and zero
abort probability for every authorized reference coalition `S` and every static corrupt coalition
`I` whose honest complement `Finset.univ \ I` is authorized (for example, `I.card ≤
params.threshold` under honest majority `2 * params.threshold < Fintype.card Party`). Assumes
trusted `keyGen` and fixed round `r`; measures deviation from the honest output distribution (not
uniformity). -/
theorem pairingBLSBeacon_complete_unique_unbiasable (P : PairingGroupFamily) (d : P.G₀.Desc)
    {Party Round Output : Type*} [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params (ZMod (P.G₀.order d)) Party)
    (hash : Round → P.G₀.Carrier d) (extract : P.G₀.Carrier d → Output) :
    (pairingBLSBeacon P d params hash extract).Complete ∧
      (pairingBLSBeacon P d params hash extract).StronglyUnique ∧
      ∀ (S I : Finset Party), Shamir.authorized params S →
        Shamir.authorized params (Finset.univ \ I) → ∀ r pred A,
        (pairingBLSBeacon P d params hash extract).beaconBiasAdvantage S I r pred A = 0 ∧
          Pr[(pairingBLSBeacon P d params hash extract).beaconBiasGame
            I r Option.isNone A] = 0 := by
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  exact ⟨blsBeacon_complete (P.pair d) (P.G₁.generator d) params hash extract,
    blsBeacon_stronglyUnique (P.pair_right_generator_injective d) params hash extract,
    fun S I hS hHon r pred A =>
      let h := blsBeacon_biasAdvantage_eq_zero (P.pair_right_generator_injective d) params hash
        extract hS hHon r pred A
      ⟨h.1, h.2.2⟩⟩

/-! Negative boundary witness showing why `proofUnforgeabilityGame` does NOT capture `extractOutput`
unpredictability: both the constant-output beacon (`extract := fun _ => false`) and the injective
pairing-output beacon (`extract := fun σ => P.pair d σ (P.G₁.generator d)`) have the exact same
`proofUnforgeabilityGame` as `extract := id` (`rfl`) while their extracted honest outputs are
deterministically computable from public `(setup.pk, hash r)` in zero queries. -/
private example (P : PairingGroupFamily) (d : P.G₀.Desc) {Party Round : Type} [Fintype Party]
    [DecidableEq Party] [DecidableEq Round]
    (params : Shamir.Params (ZMod (P.G₀.order d)) Party) (hash : Round → P.G₀.Carrier d)
    (I : Finset Party)
    (A : TypedProofForger Party (P.G₁.Carrier d) (P.G₁.Carrier d) (ZMod (P.G₀.order d)) Round
      (P.G₀.Carrier d) (P.G₀.Carrier d) I) :
    let bConst := pairingBLSBeacon P d params hash (fun _ => false)
    let bPair := pairingBLSBeacon P d params hash (fun σ => P.pair d σ (P.G₁.generator d))
    let bId := pairingBLSBeacon P d params hash id
    bConst.proofUnforgeabilityGame I A = bId.proofUnforgeabilityGame I A ∧
    bPair.proofUnforgeabilityGame I A = bId.proofUnforgeabilityGame I A ∧
    Function.Injective bPair.extractOutput ∧
    (∀ setup ∈ bPair.keyGen.support, ∀ S, Shamir.authorized params S → ∀ r,
      bConst.extractOutput (bConst.honestProof setup S r) = false ∧
      bPair.extractOutput (bPair.honestProof setup S r) = P.pair d (hash r) setup.pk) := by
  intro bConst bPair bId
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  refine ⟨rfl, rfl, P.pair_right_generator_injective d, fun setup hsetup S hS r => ⟨rfl, ?_⟩⟩
  have hcomp := (pairingBLSBeacon_complete_unique_unbiasable P d params hash
    (fun σ => P.pair d σ (P.G₁.generator d))).1 setup hsetup r
  exact hcomp.2 S hS

end BLSVRFBridge

/-! ### 3. Asymptotic Raw Round-Proof Unforgeability of Threshold BLS Beacon under `CoCDH` -/

section AsymptoticBLSBeacon

open _root_.Turing.MultiTapeTM
open Cslib.Crypto.Protocols
open scoped Cslib.Crypto.Protocols.Threshold.BLS

/-- Oracle channels of the word-level threshold BLS beacon raw-proof unforgeability game (no
output-extraction random oracle `H_out` is modeled here). -/
inductive BeaconOracleOp where
  /-- Partial beacon evaluation taking `encProd encNat encNat (i, round)`. -/
  | partialEval
  /-- Random oracle `H : List Bool → G₀`. -/
  | hash
  deriving DecidableEq

/-- Constructive finite enumeration of `BeaconOracleOp`. -/
instance instFinEnumBeaconOracleOp : FinEnum BeaconOracleOp :=
  FinEnum.ofList [.partialEval, .hash] fun op => by cases op <;> simp

/-- A word-level static-corruption threshold BLS beacon proof forger receiving
`(n, d, commitments, corruptShares)` with adaptive oracle access to `partialEval` and `hash`,
outputting a target round number and candidate raw BLS proof `(round*, proof*)`. -/
abbrev WordBeaconProofForger (P : PairingGroupFamily) : Type :=
  ℕ → P.G₀.Desc → List (List Bool) → List ℕ → FunctionOracleComp BeaconOracleOp (ℕ × List Bool)

/-- Uniform strict oracle-PPT admissibility for a `WordBeaconProofForger`. -/
@[expose] def WordBeaconProofForger.IsOraclePPT {P : PairingGroupFamily}
    (A : WordBeaconProofForger P) : Prop :=
  IsOraclePPTOn (BLS.encThreshBLSPublicInput P) (encProd encNat encBits)
    (fun x => A x.secParam x.groupParameters x.commitments x.corruptShares)

/-- Stateful oracle for the word-level static-corruption per-round-fresh threshold BLS beacon
raw-proof unforgeability game: hash queries consult `ROMSignature.oracle (P.G₀.Carrier d)`;
partial-evaluation queries decode `(i, round)` via `(Decoder.nat.pair Decoder.nat).decode`,
enforce canonical `encProd encNat encNat` framing and `i < N` (returning `[]` without modifying
state otherwise), and otherwise return `P.G₀.encode d (share_i • H(encNat round))`, logging
`round` iff `i ∉ corrupt`. -/
@[expose] noncomputable def wordBLSBeaconOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {N t : ℕ} (ht : t < N) (hNq : N < P.G₀.order d)
    (corrupt : List ℕ) (α : ZMod (P.G₀.order d))
    (r : letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
      Shamir.Randomness (Shamir.zmodShamirParams ht hNq)) :
    BeaconOracleOp × List Bool →
      StateT (List (List Bool × P.G₀.Carrier d) × List ℕ) PMF (List Bool)
  | (.hash, m), (cache, queried) => do
      let (h, cache') ← ROMSignature.oracle (P.G₀.Carrier d) m cache
      return (P.G₀.encode d h, (cache', queried))
  | (.partialEval, payload), (cache, queried) =>
      let decoded := (Decoder.nat.pair Decoder.nat).decode payload
      if encProd encNat encNat decoded == payload then
        if hi : decoded.1 < N then do
          let (h, cache') ← ROMSignature.oracle (P.G₀.Carrier d) (encNat decoded.2) cache
          let s :=
            letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
            Shamir.share (Shamir.zmodShamirParams ht hNq) r α ⟨decoded.1, hi⟩
          let queried' := if corrupt.contains decoded.1 then queried else decoded.2 :: queried
          return (P.G₀.encode d (s • h), (cache', queried'))
        else
          PMF.pure ([], (cache, queried))
      else
        PMF.pure ([], (cache, queried))

/-- Distinct honest party indices queried on `round` in a quota-tracking beacon log. -/
@[expose] def honestBeaconEvaluators (round : ℕ) (log : List (ℕ × ℕ)) : Finset ℕ :=
  BLS.honestQueriedOn round log

/-- Stateful quota-tracking oracle for the word-level threshold BLS beacon game: enforces canonical
`encProd encNat encNat` framing and `i < N`, returning `P.G₀.encode d (share_i • H(encNat round))`
and recording `(i, round)` iff `i ∉ corrupt`. -/
@[expose] noncomputable def wordBLSBeaconQuotaOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {N t : ℕ} (ht : t < N) (hNq : N < P.G₀.order d)
    (corrupt : List ℕ) (α : ZMod (P.G₀.order d))
    (r : letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
      Shamir.Randomness (Shamir.zmodShamirParams ht hNq)) :
    BeaconOracleOp × List Bool →
      StateT (List (List Bool × P.G₀.Carrier d) × List (ℕ × ℕ)) PMF (List Bool)
  | (.hash, m), (cache, log) => do
      let (h, cache') ← ROMSignature.oracle (P.G₀.Carrier d) m cache
      return (P.G₀.encode d h, (cache', log))
  | (.partialEval, payload), (cache, log) =>
      let decoded := (Decoder.nat.pair Decoder.nat).decode payload
      if encProd encNat encNat decoded == payload then
        if hi : decoded.1 < N then do
          let (h, cache') ← ROMSignature.oracle (P.G₀.Carrier d) (encNat decoded.2) cache
          let s :=
            letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
            Shamir.share (Shamir.zmodShamirParams ht hNq) r α ⟨decoded.1, hi⟩
          let log' := if corrupt.contains decoded.1 then log else (decoded.1, decoded.2) :: log
          return (P.G₀.encode d (s • h), (cache', log'))
        else
          PMF.pure ([], (cache, log))
      else
        PMF.pure ([], (cache, log))

/-- **Word-level static-corruption per-round-fresh threshold BLS beacon raw-proof unforgeability
game** (trusted Feldman dealing, deterministic schedule `cfg`, zero-honest-query per-round
freshness, random-oracle model; verifies only the raw BLS proof/signature without modeling
`extractOutput` or an output-extraction random oracle `H_out`): samples a nonzero master secret
`α ← P.G₁.toFamily.sampleNonzeroExp n d` and a non-degenerate Shamir tail via
`BLS.sampleShamirTail`, runs `A` with adaptive `partialEval` (`wordBLSBeaconOracle`, canonical
`encProd encNat encNat` framing) and `hash` oracles, and accepts iff `(round*, proof*)` passes
`BLS.threshBLSVerifyDigest` (rejecting zero digests and identity keys) on message `encNat round*`
and `round*` was never queried to an honest party (`i ∉ cfg.corrupt n`). When
`(cfg.corrupt n).length < cfg.threshold n`, this freshness rule is strictly weaker than Attack
Game 22.9 threshold-quota freshness (`blsBeaconQuotaProofUnforgeabilityGame`). -/
@[expose] noncomputable def blsBeaconProofUnforgeabilityGame (P : DecodablePairingGroupFamily)
    (cfg : BLS.ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))]
    (A : WordBeaconProofForger P.toPairingGroupFamily) (n : ℕ) : Game :=
  let d := cfg.description n
  letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let params := Shamir.zmodShamirParams (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n)
  (ProbComp.eval (P.G₁.toFamily.sampleNonzeroExp n d)).bind fun αNat =>
    (ProbComp.eval (BLS.sampleShamirTail P.G₀ n d (cfg.threshold n))).bind fun rNats =>
      let α : ZMod (P.G₀.order d) := αNat
      let r : Shamir.Randomness params := fun k => (rNats.getD k.val 0 : ZMod (P.G₀.order d))
      let C := Shamir.Feldman.commit params (P.G₁.generator d) r α
      let commitWords := List.ofFn fun k : Fin (cfg.threshold n + 1) => P.G₁.encode d (C k)
      let corruptShares := (cfg.corrupt n).map fun i =>
        if hi : i < cfg.numParties n then (Shamir.share params r α ⟨i, hi⟩).val else 0
      (ProbOracleComp.runWith
          (wordBLSBeaconOracle P.toPairingGroupFamily d (cfg.threshold_lt_numParties n)
            (cfg.numParties_lt_order n) (cfg.corrupt n) α r)
          (A n d commitWords corruptShares) ([], [])).bind
        fun ⟨⟨roundStar, proofStar⟩, ⟨cache, queried⟩⟩ =>
        (ROMSignature.oracle (P.G₀.Carrier d) (encNat roundStar) cache).map fun ⟨h, _⟩ =>
          BLS.threshBLSVerifyDigest P d (P.G₁.encode d (α • P.G₁.generator d)) h proofStar &&
            !queried.contains roundStar

/-- **Static-corruption trusted-dealer per-round-freshness threshold BLS beacon raw-proof
unforgeability** (static corruption, trusted Feldman dealing, deterministic polynomial-time
schedule `cfg`, zero-honest-query per-round freshness, random-oracle model; raw BLS proof/signature
unforgeability only, NOT `extractOutput` unpredictability or `H_out(σ)` output pseudorandomness):
every uniform strict oracle-PPT `WordBeaconProofForger` wins
`blsBeaconProofUnforgeabilityGame P cfg A n` with negligible probability. -/
@[expose] def StaticPerRoundFreshBLSBeaconProofUnforgeable (P : DecodablePairingGroupFamily)
    (cfg : BLS.ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))] : Prop :=
  ∀ A : WordBeaconProofForger P.toPairingGroupFamily, A.IsOraclePPT →
    Negligible fun n => Game.succProbability (blsBeaconProofUnforgeabilityGame P cfg A n)

/-- **Word-level static-corruption threshold-quota BLS beacon raw-proof unforgeability game**
(trusted Feldman dealing, deterministic schedule `cfg`, Attack Game 22.9 threshold-quota freshness,
random-oracle model; raw proof only): identical to `blsBeaconProofUnforgeabilityGame` except
honest partial evaluations record `(i, round)` and freshness requires
`(cfg.corrupt n).length + (honestBeaconEvaluators round* log).card ≤ cfg.threshold n`. -/
@[expose] noncomputable def blsBeaconQuotaProofUnforgeabilityGame (P : DecodablePairingGroupFamily)
    (cfg : BLS.ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))]
    (A : WordBeaconProofForger P.toPairingGroupFamily) (n : ℕ) : Game :=
  let d := cfg.description n
  letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let params := Shamir.zmodShamirParams (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n)
  (ProbComp.eval (P.G₁.toFamily.sampleNonzeroExp n d)).bind fun αNat =>
    (ProbComp.eval (BLS.sampleShamirTail P.G₀ n d (cfg.threshold n))).bind fun rNats =>
      let α : ZMod (P.G₀.order d) := αNat
      let r : Shamir.Randomness params := fun k => (rNats.getD k.val 0 : ZMod (P.G₀.order d))
      let C := Shamir.Feldman.commit params (P.G₁.generator d) r α
      let commitWords := List.ofFn fun k : Fin (cfg.threshold n + 1) => P.G₁.encode d (C k)
      let corruptShares := (cfg.corrupt n).map fun i =>
        if hi : i < cfg.numParties n then (Shamir.share params r α ⟨i, hi⟩).val else 0
      (ProbOracleComp.runWith
          (wordBLSBeaconQuotaOracle P.toPairingGroupFamily d (cfg.threshold_lt_numParties n)
            (cfg.numParties_lt_order n) (cfg.corrupt n) α r)
          (A n d commitWords corruptShares) ([], [])).bind
        fun ⟨⟨roundStar, proofStar⟩, ⟨cache, log⟩⟩ =>
        (ROMSignature.oracle (P.G₀.Carrier d) (encNat roundStar) cache).map fun ⟨h, _⟩ =>
          BLS.threshBLSVerifyDigest P d (P.G₁.encode d (α • P.G₁.generator d)) h proofStar &&
            decide ((cfg.corrupt n).length + (honestBeaconEvaluators roundStar log).card ≤
              cfg.threshold n)

/-- **Static-corruption trusted-dealer threshold-quota BLS beacon raw-proof unforgeability**
(static corruption, trusted Feldman dealing, deterministic polynomial-time schedule `cfg`,
threshold-quota freshness `|corrupt n| + |honestBeaconEvaluators round* log| ≤ threshold n`,
random-oracle model; raw BLS proof/signature unforgeability only, NOT `extractOutput`
unpredictability or `H_out(σ)` output pseudorandomness): every uniform strict oracle-PPT
`WordBeaconProofForger` wins `blsBeaconQuotaProofUnforgeabilityGame P cfg A n` with negligible
probability. -/
@[expose] def StaticBLSBeaconProofUnforgeable (P : DecodablePairingGroupFamily)
    (cfg : BLS.ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))] : Prop :=
  ∀ A : WordBeaconProofForger P.toPairingGroupFamily, A.IsOraclePPT →
    Negligible fun n => Game.succProbability (blsBeaconQuotaProofUnforgeabilityGame P cfg A n)

/-- At maximal static coalitions `(cfg.corrupt n).length = cfg.threshold n`, threshold-quota
freshness and zero-honest-query per-round freshness coincide identically:
`blsBeaconQuotaProofUnforgeabilityGame P cfg A n = blsBeaconProofUnforgeabilityGame P cfg A n`. -/
theorem blsBeaconQuotaGame_eq_of_maximalCorrupt
    (P : DecodablePairingGroupFamily) (cfg : BLS.ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))]
    (A : WordBeaconProofForger P.toPairingGroupFamily) (n : ℕ)
    (hmax : (cfg.corrupt n).length = cfg.threshold n) :
    blsBeaconQuotaProofUnforgeabilityGame P cfg A n =
      blsBeaconProofUnforgeabilityGame P cfg A n := by
  unfold blsBeaconQuotaProofUnforgeabilityGame blsBeaconProofUnforgeabilityGame
  peel_binds αNat rNats
  dsimp only [honestBeaconEvaluators]
  refine BLS.runWith_quota_bind_eq_of_maximal
    (spec := fun _ : BeaconOracleOp × List Bool => List Bool)
    (wordBLSBeaconQuotaOracle P.toPairingGroupFamily (cfg.description n)
      (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n) (cfg.corrupt n)
      (αNat : ZMod (P.G₀.order (cfg.description n))) _)
    (wordBLSBeaconOracle P.toPairingGroupFamily (cfg.description n)
      (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n) (cfg.corrupt n)
      (αNat : ZMod (P.G₀.order (cfg.description n))) _) ?_ _ []
    (fun r c => Protocols.ROMSignature.oracle (P.G₀.Carrier (cfg.description n)) (encNat r) c)
    (fun _ s y => BLS.threshBLSVerifyDigest P (cfg.description n)
      (P.G₁.encode (cfg.description n)
        ((αNat : ZMod (P.G₀.order (cfg.description n))) • P.G₁.generator (cfg.description n)))
      y.1 s) hmax
  rintro ⟨op, _⟩ ⟨_, _⟩
  cases op with
  | hash => simp [wordBLSBeaconQuotaOracle, wordBLSBeaconOracle, pmf_norm]
  | partialEval =>
    simp only [wordBLSBeaconQuotaOracle, wordBLSBeaconOracle]
    split_ifs <;> simp [pmf_norm]

/-- Stateless oracle adapter translating `BeaconOracleOp` queries into `BLS.ThreshBLSOracleOp`
queries by enforcing canonical `encProd encNat encNat` framing, encoding round numbers via
`encNat`, and bounding replies to `P.G₀.elemLenBound d`. -/
private noncomputable def beaconToThreshBLSHandler (P : PairingGroupFamily) (d : P.G₀.Desc) :
    BeaconOracleOp × List Bool → FunctionOracleComp BLS.ThreshBLSOracleOp (List Bool)
  | (.hash, m) =>
      List.take (P.G₀.elemLenBound d) <$> ProbOracleComp.query (BLS.ThreshBLSOracleOp.hash, m)
  | (.partialEval, payload) =>
      let decoded := (Decoder.nat.pair Decoder.nat).decode payload
      if encProd encNat encNat decoded == payload then
        List.take (P.G₀.elemLenBound d) <$> ProbOracleComp.query
          (BLS.ThreshBLSOracleOp.partialSign, encProd encNat encBits (decoded.1, encNat decoded.2))
      else
        pure []

/-- **Explicit uniform strict oracle-PPT reduction** from a threshold BLS beacon proof forger to a
static-corruption threshold BLS EUF-CMA forger (`BLS.WordThreshBLSForger`): translates each
`partialEval (i, round)` query into `partialSign (i, encNat round)` and forwards `(round*, proof*)`
as `(encNat round*, proof*)`. -/
noncomputable def beaconProofForgerToThreshBLSForger {P : PairingGroupFamily}
    (A : WordBeaconProofForger P) : BLS.WordThreshBLSForger P :=
  fun n d commits corruptShares =>
    (fun p => (encNat p.1, p.2)) <$>
      ProbOracleComp.simulate (beaconToThreshBLSHandler P d) (A n d commits corruptShares)

private theorem isOraclePPTOn_beaconToThreshBLSHandler (P : PairingGroupFamily) :
    IsOraclePPTOn
      (encStatelessHandlerCall (BLS.encThreshBLSPublicInput P) (encFinEnum BeaconOracleOp)) encBits
      (fun ⟨caller, req⟩ => beaconToThreshBLSHandler P caller.groupParameters req) := by
  have _ := (Decoder.nat.pair Decoder.nat).computableInPolyTime
  realize_oracle_ppt [beaconToThreshBLSHandler]

/-- **Uniform strict oracle-PPT certificate**: `beaconProofForgerToThreshBLSForger A` is
`BLS.WordThreshBLSForger.IsOraclePPT` whenever `A` is `WordBeaconProofForger.IsOraclePPT`. -/
theorem isOraclePPT_beaconProofForgerToThreshBLSForger {P : PairingGroupFamily}
    {A : WordBeaconProofForger P} (hA : A.IsOraclePPT) :
    (beaconProofForgerToThreshBLSForger A).IsOraclePPT := by
  have hsim : IsOraclePPTOn (BLS.encThreshBLSPublicInput P) (encProd encNat encBits)
      (fun x => ProbOracleComp.simulate (beaconToThreshBLSHandler P x.groupParameters)
        (A x.secParam x.groupParameters x.commitments x.corruptShares)) :=
    hA.isOraclePPTOn_simulate (operationEncoding := encFinEnum BeaconOracleOp)
      (prepare := id) (ComputableInPolyTime.id') (isOraclePPTOn_beaconToThreshBLSHandler P)
  have hmap : ComputableInPolyTime (fun p : ℕ × List Bool => (encNat p.1, p.2))
      (encProd encNat encBits) (encProd encBits encBits) := by
    polytime
  exact hsim.map hmap

private theorem beaconToThreshBLS_step_sim (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {N t : ℕ} (ht : t < N) (hNq : N < P.G₀.order d)
    (corrupt : List ℕ) (α : ZMod (P.G₀.order d))
    (r : letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
      Shamir.Randomness (Shamir.zmodShamirParams ht hNq))
    (q : BeaconOracleOp × List Bool)
    (st : List (List Bool × P.G₀.Carrier d) × List ℕ) :
    (wordBLSBeaconOracle P d ht hNq corrupt α r q st).map
        (fun ⟨a, cache, queried⟩ => (a, (cache, queried.map encNat))) =
      ProbOracleComp.runWith (BLS.wordThreshBLSOracle P d ht hNq corrupt α r)
        (beaconToThreshBLSHandler P d q) (st.1, st.2.map encNat) := by
  rcases q with ⟨op, word⟩
  cases op with
  | hash =>
    simp only [wordBLSBeaconOracle, beaconToThreshBLSHandler, BLS.wordThreshBLSOracle,
      runWith_norm, pmf_norm]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun ⟨h, _⟩ _ => by
      simp [List.take_of_length_le (P.G₀.length_encode_le_elemLenBound d h)]
  | partialEval =>
    simp only [wordBLSBeaconOracle, beaconToThreshBLSHandler]
    by_cases hcanon : encProd encNat encNat ((Decoder.nat.pair Decoder.nat).decode word) = word
    · simp only [hcanon, beq_self_eq_true, ↓reduceIte, BLS.wordThreshBLSOracle, runWith_norm,
        (Decoder.nat.pair Decoder.bits).decode_enc]
      by_cases hi : ((Decoder.nat.pair Decoder.nat).decode word).1 < N
      · simp only [hi, ↓reduceDIte, pmf_norm]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨h, _⟩ _ => ?_
        split_ifs <;>
          simp [List.take_of_length_le (P.G₀.length_encode_le_elemLenBound d _)]
      · simp [hi, pmf_norm]
    · have hcanon' : (encProd encNat encNat ((Decoder.nat.pair Decoder.nat).decode word) == word) =
          false := beq_eq_false_iff_ne.mpr hcanon
      simp only [hcanon', Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]

/-- **Exact zero-loss game identity**: `blsBeaconProofUnforgeabilityGame` has the exact same
distribution as `BLS.wordThreshBLSEufCmaGame` run on `beaconProofForgerToThreshBLSForger A`. -/
theorem blsBeaconProofUnforgeabilityGame_eq_threshBLSEufCmaGame (P : DecodablePairingGroupFamily)
    (cfg : BLS.ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))]
    (A : WordBeaconProofForger P.toPairingGroupFamily) (n : ℕ) :
    blsBeaconProofUnforgeabilityGame P cfg A n =
      BLS.wordThreshBLSEufCmaGame P cfg (beaconProofForgerToThreshBLSForger A) n := by
  unfold blsBeaconProofUnforgeabilityGame BLS.wordThreshBLSEufCmaGame
    beaconProofForgerToThreshBLSForger
  refine Probability.PMF.bind_congr_on_support _ _ _ fun αNat _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun rNats _ => ?_
  dsimp only
  let d := cfg.description n
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let params := Shamir.zmodShamirParams (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n)
  let α : ZMod (P.G₀.order d) := αNat
  let r : Shamir.Randomness params := fun k => (rNats.getD k.val 0 : ZMod (P.G₀.order d))
  let C := Shamir.Feldman.commit params (P.G₁.generator d) r α
  let commitWords := List.ofFn fun k : Fin (cfg.threshold n + 1) => P.G₁.encode d (C k)
  let corruptShares := (cfg.corrupt n).map fun i =>
    if hi : i < cfg.numParties n then (Shamir.share params r α ⟨i, hi⟩).val else 0
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_simulate, PMF.bind_map]
  have hsim := (ProbOracleComp.runWith_map_state
    (wordBLSBeaconOracle P.toPairingGroupFamily d (cfg.threshold_lt_numParties n)
      (cfg.numParties_lt_order n) (cfg.corrupt n) α r)
    (fun q s => ProbOracleComp.runWith
      (BLS.wordThreshBLSOracle P.toPairingGroupFamily d (cfg.threshold_lt_numParties n)
        (cfg.numParties_lt_order n) (cfg.corrupt n) α r)
      (beaconToThreshBLSHandler P.toPairingGroupFamily d q) s)
    (represent := fun s : List (List Bool × P.G₀.Carrier d) × List ℕ => (s.1, s.2.map encNat))
    (fun q s => beaconToThreshBLS_step_sim P.toPairingGroupFamily d
      (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n) (cfg.corrupt n) α r q s)
    (A n d commitWords corruptShares) ([], [])).symm
  simp only [List.map_nil] at hsim
  rw [hsim, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _
    fun ⟨⟨roundStar, proofStar⟩, ⟨cache, queried⟩⟩ _ => ?_
  simp only [Function.comp_def, Prod.map_apply, id_eq]
  congr 1
  funext ⟨h, _⟩
  have hmem : (queried.map encNat).contains (encNat roundStar) = queried.contains roundStar := by
    simp [List.contains_eq_mem]
  rw [hmem]

/-- **Static-corruption trusted-dealer per-round-freshness threshold BLS beacon raw-proof
unforgeability under `CoCDH`** (static corruption, trusted Feldman dealing with nonzero master key
and non-degenerate Shamir tail, deterministic polynomial-time schedule `cfg`, zero-honest-query
per-round freshness, random-oracle model; raw BLS proof/signature unforgeability only, NOT
`extractOutput` unpredictability or `drand`-style `H_out(σ)` output pseudorandomness): under
`PrimeOrderGroupFamily.CoCDH` (zero new hardness assumptions), every uniform strict oracle-PPT
`WordBeaconProofForger` succeeds in `blsBeaconProofUnforgeabilityGame` with negligible probability.
-/
theorem CoCDH.staticPerRoundFreshBLSBeaconProofUnforgeable (P : DecodablePairingGroupFamily)
    (cfg : BLS.ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))]
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (cfg.description n)) :
    StaticPerRoundFreshBLSBeaconProofUnforgeable P cfg := by
  intro A hA
  have hneg := BLS.CoCDH.staticPerMessageFreshThreshBLSEUFCMA P cfg hCoCDH
    (beaconProofForgerToThreshBLSForger A) (isOraclePPT_beaconProofForgerToThreshBLSForger hA)
  exact hneg.congr fun n => by
    rw [blsBeaconProofUnforgeabilityGame_eq_threshBLSEufCmaGame P cfg A n]

/-- **Static-corruption trusted-dealer threshold-quota BLS beacon raw-proof unforgeability under
`CoCDH` at maximal static coalitions** (static corruption, trusted Feldman dealing with nonzero
master key and non-degenerate Shamir tail, deterministic polynomial-time schedule `cfg` with
`(cfg.corrupt n).length = cfg.threshold n`, Attack Game 22.9 threshold-quota freshness,
random-oracle model; raw BLS proof/signature unforgeability only, NOT `extractOutput`
unpredictability or `H_out(σ)` output pseudorandomness): under `PrimeOrderGroupFamily.CoCDH`, every
uniform strict oracle-PPT `WordBeaconProofForger` succeeds in
`blsBeaconQuotaProofUnforgeabilityGame` with negligible probability. -/
theorem CoCDH.staticBLSBeaconProofUnforgeable (P : DecodablePairingGroupFamily)
    (cfg : BLS.ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))]
    (hmax : ∀ n, (cfg.corrupt n).length = cfg.threshold n)
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (cfg.description n)) :
    StaticBLSBeaconProofUnforgeable P cfg := by
  intro A hA
  exact (CoCDH.staticPerRoundFreshBLSBeaconProofUnforgeable P cfg hCoCDH A hA).congr fun n => by
    rw [blsBeaconQuotaGame_eq_of_maximalCorrupt P cfg A n (hmax n)]

/-! Freshness-boundary oracle-PPT witness (`= 0`) on `blsBeaconProofUnforgeabilityGame`: when
`honestParty < cfg.numParties n` and `honestParty ∉ cfg.corrupt n`, querying `.partialEval` on
`(honestParty, roundStar)` is uniformly strict oracle-PPT, logs `roundStar`, and forces
`blsBeaconProofUnforgeabilityGame` to reject with exact `Game.succProbability = 0`. -/
private example (P : DecodablePairingGroupFamily)
    (cfg : BLS.ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))]
    (honestParty roundStar n : ℕ)
    (hlt : honestParty < cfg.numParties n) (hnot : honestParty ∉ cfg.corrupt n) :
    let A : WordBeaconProofForger P.toPairingGroupFamily := fun _ _ _ _ => do
      let _ ← List.take 0 <$>
        ProbOracleComp.query
          (BeaconOracleOp.partialEval, encProd encNat encNat (honestParty, roundStar))
      return (roundStar, [])
    A.IsOraclePPT ∧
      Game.succProbability (blsBeaconProofUnforgeabilityGame P cfg A n) = 0 := by
  intro A
  have hA : A.IsOraclePPT := by
    unfold WordBeaconProofForger.IsOraclePPT
    dsimp only [A]
    realize_ppt
  have hcontains : (cfg.corrupt n).contains honestParty = false := by
    simp [List.contains_eq_mem, hnot]
  have hdec : (Decoder.nat.pair Decoder.nat).decode
      (encProd encNat encNat (honestParty, roundStar)) = (honestParty, roundStar) :=
    (Decoder.nat.pair Decoder.nat).decode_enc (honestParty, roundStar)
  refine ⟨hA, Game.succProbability_eq_zero_of_support fun b hb => ?_⟩
  supp_cases hb [blsBeaconProofUnforgeabilityGame, A, runWith_norm, wordBLSBeaconOracle, hdec,
    beq_self_eq_true, ↓reduceIte, hlt, hcontains, Bool.false_eq_true]
  simp

end AsymptoticBLSBeacon

/-! ### 4. Checked Last-Revealer Bias Attack Witnesses (`adv = 1` and Rushing Abort `3 / 4`) -/

section BiasAttackWitnesses

private theorem eq_univ_of_card_sub_one_add_one_le {Party : Type*} [Fintype Party]
    (iStar : Party) {S : Finset Party} (hS : Fintype.card Party - 1 + 1 ≤ S.card) :
    S = Finset.univ := by
  have : Nonempty Party := ⟨iStar⟩
  have hpos : 0 < Fintype.card Party := Fintype.card_pos
  have hle : S.card ≤ Fintype.card Party := Finset.card_le_univ S
  exact Finset.eq_univ_of_card S (by omega)

section GrindingXOR

variable {Party G Round : Type*} [Fintype Party] [DecidableEq Party] [AddCommGroup G] [Fintype G]

/-- **Naive last-revealer XOR / sum beacon (`xorBeacon`)**: parties `i ≠ iStar` commit/reveal
values `pk i`, while the last revealer `iStar` chooses its contribution after observing the honest
prefix; `verifyOutput` checks only that non-last-revealer entries match `pk`. -/
@[expose] noncomputable def xorBeacon (iStar : Party) :
    ThresholdBeacon Party ({j : Party // j ≠ iStar} → G) Unit G Round G (Party → G) G where
  threshold := Fintype.card Party - 1
  keyGen := (PMF.uniformOfFintype (Party → G)).map fun z =>
    { pk := fun i => z i.val
      vk := fun _ => ()
      sk := z }
  partialEval sk_i _ := sk_i
  verifyPartial _ _ _ _ := True
  combine S σ i := if hi : i ∈ S then σ ⟨i, hi⟩ else 0
  verifyOutput pk _ contrib := ∀ i : {j : Party // j ≠ iStar}, contrib i.val = pk i
  extractOutput contrib := ∑ i : Party, contrib i

/-- `xorBeacon` is complete: honest full-coalition reveals pass `verifyOutput` on
`Finset.univ`. -/
theorem xorBeacon_complete (iStar : Party) :
    (xorBeacon (G := G) (Round := Round) iStar).Complete := by
  intro setup hsetup r
  rw [xorBeacon, PMF.mem_support_map_iff] at hsetup
  rcases hsetup with ⟨z, -, rfl⟩
  refine ⟨fun _ => trivial, fun S hS i => ?_⟩
  have hS_univ : S = Finset.univ := eq_univ_of_card_sub_one_add_one_le iStar hS
  subst hS_univ
  simp [ThresholdBeacon.honestProof, xorBeacon]

/-- **Last-revealer grinding attacker**: reads ONLY the public honest prefix `setup.pk` (never
`setup.sk`), computes `Y = ∑ j : {j // j ≠ iStar}, setup.pk j`, and sets its own contribution to
`target - Y` so the combined sum equals `target` deterministically while passing `verifyOutput`. -/
@[expose] noncomputable def lastRevealerGrindingAttacker (iStar : Party) (target : G) :
    KeySetup Party ({j : Party // j ≠ iStar} → G) Unit G → PMF (Party → G) :=
  fun setup =>
    PMF.pure fun i =>
      if hi : i = iStar then target - ∑ j : {j : Party // j ≠ iStar}, setup.pk j
      else setup.pk ⟨i, hi⟩

private theorem xorBeacon_honest_sum_uniform (iStar : Party) :
    (PMF.uniformOfFintype (Party → G)).map (fun z : Party → G => ∑ i : Party, z i) =
      PMF.uniformOfFintype G := by
  let f : (Party → G) →+ G :=
    { toFun := fun z => ∑ i : Party, z i
      map_zero' := by simp
      map_add' := fun _ _ => Finset.sum_add_distrib }
  have hf : Function.Surjective f := fun y =>
    ⟨Pi.single iStar y, by simp [f]⟩
  exact Probability.PMF.uniformOfFintype_map_addHom f hf

/-- Honest `xorBeacon` output distribution is uniform on `G`. -/
theorem xorBeacon_honestBeaconGame_eq_uniform (iStar : Party) (r : Round) (P : G → Bool) :
    (xorBeacon (G := G) (Round := Round) iStar).honestBeaconGame Finset.univ r P =
      (PMF.uniformOfFintype G).map P := by
  simp only [ThresholdBeacon.honestBeaconGame, ThresholdBeacon.honestProof, xorBeacon,
    Finset.mem_univ, ↓reduceDIte, PMF.map_comp]
  rw [show ((fun setup : KeySetup Party ({j : Party // j ≠ iStar} → G) Unit G =>
        P (∑ i : Party, setup.sk i)) ∘ fun z : Party → G => ⟨fun i => z i.val, fun _ => (), z⟩) =
      P ∘ (fun z : Party → G => ∑ i : Party, z i) from rfl,
    ← PMF.map_comp, xorBeacon_honest_sum_uniform iStar]

/-- **Checked last-revealer grinding attack (`Game.succProbability = 1`)**: for any `target` with
`P target = true`, `lastRevealerGrindingAttacker` (with corrupt last revealer `{iStar}`) forces
`P(output) = true` with probability `1`. -/
theorem xorBeacon_grinding_succProbability_eq_one (iStar : Party) (r : Round) (P : G → Bool)
    {target : G} (htarget : P target = true) :
    Game.succProbability
        ((xorBeacon (G := G) (Round := Round) iStar).beaconBiasGame {iStar} r
          (fun o => o.elim false P) (lastRevealerGrindingAttacker iStar target)) = 1 ∧
      Pr[(xorBeacon (G := G) (Round := Round) iStar).beaconBiasGame {iStar} r
          (fun o => o.elim false P) (lastRevealerGrindingAttacker iStar target)] = 1 := by
  have hsupp : ∀ b ∈ ((xorBeacon (G := G) (Round := Round) iStar).beaconBiasGame {iStar} r
      (fun o => o.elim false P) (lastRevealerGrindingAttacker iStar target)).support, b = true := by
    intro b hb
    supp_cases hb [ThresholdBeacon.beaconBiasGame, ThresholdBeacon.beaconOutcomeWithAbort,
      xorBeacon, lastRevealerGrindingAttacker] with ⟨_, ⟨z, rfl⟩, rfl⟩
    have hver : ∀ i : {j : Party // j ≠ iStar},
        (if hi : i.val = iStar then target - ∑ j : {j : Party // j ≠ iStar}, z j.val
          else z i.val) = z i.val := fun i => by simp [i.property]
    have hsum : ∑ i : Party,
        (if hi : i = iStar then target - ∑ j : {j : Party // j ≠ iStar}, z j.val
          else z i) = target := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iStar), dite_eq_left rfl,
        Finset.sum_congr rfl fun j hj => dite_eq_right (Finset.ne_of_mem_erase hj),
        Finset.sum_subtype (Finset.univ.erase iStar) (p := (· ≠ iStar)) (fun _ => by simp) z,
        sub_add_cancel]
    dsimp only
    simp only [hver, implies_true, ↓reduceIte, Option.elim_some, hsum, htarget]
  exact ⟨Game.succProbability_eq_one_of_support hsupp, Game.pr_eq_one_of_support hsupp⟩

/-- **Checked last-revealer steering witness (`Game.advantage = 1`)**: when `P y₁ = true` and
`P y₀ = false`, the last revealer steers the beacon between `Pr = 1` and `Pr = 0`, achieving
exact `beaconSteeringAdvantage = 1`. -/
theorem xorBeacon_grinding_steeringAdvantage_eq_one (iStar : Party) (r : Round) (P : G → Bool)
    {y₁ y₀ : G} (hy₁ : P y₁ = true) (hy₀ : P y₀ = false) :
    (xorBeacon (G := G) (Round := Round) iStar).beaconSteeringAdvantage {iStar} r
      (fun o => o.elim false P)
      (lastRevealerGrindingAttacker iStar y₁) (lastRevealerGrindingAttacker iStar y₀) = 1 := by
  have h1 := Game.succProbability_eq_one_iff.mp
    (xorBeacon_grinding_succProbability_eq_one (Round := Round) iStar r P hy₁).1
  have h0 := Game.succProbability_eq_one_iff.mp
    (xorBeacon_grinding_succProbability_eq_one (Round := Round) iStar r
      (fun y => !(P y)) (target := y₀) (by simp [hy₀])).1
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm
    (fun b hb => (PMF.mem_support_pure_iff _ _).mp (h1 ▸ hb)) fun b hb => ?_
  have hmem : (!b) ∈ ((xorBeacon (G := G) (Round := Round) iStar).beaconBiasGame {iStar} r
      (fun o => o.elim false fun y => !(P y)) (lastRevealerGrindingAttacker iStar y₀)).support := by
    supp_cases hb [ThresholdBeacon.beaconBiasGame] with ⟨s, hs, π, hπ, rfl⟩
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨s, hs, (PMF.mem_support_map_iff _ _ _).mpr
      ⟨π, hπ, ?_⟩⟩
    have hver : (xorBeacon (G := G) (Round := Round) iStar).verifyOutput s.pk r π := by
      simp only [lastRevealerGrindingAttacker, PMF.mem_support_pure_iff] at hπ
      subst hπ
      intro i
      simp [i.property]
    simp [ThresholdBeacon.beaconOutcomeWithAbort, hver]
  simpa [h0] using hmem

/-- For any balanced predicate `P` on `G`, `lastRevealerGrindingAttacker` raises `Pr[P = true]`
from `1 / 2` to `1`, achieving `beaconBiasAdvantage = 1 / 2`. -/
theorem xorBeacon_grinding_biasAdvantage_balanced (iStar : Party) (r : Round) (P : G → Bool)
    (hbal : 2 * (Finset.univ.filter fun y : G => P y = true).card = Fintype.card G)
    {y₁ : G} (hy₁ : P y₁ = true) :
    Pr[(xorBeacon (G := G) (Round := Round) iStar).beaconBiasGame {iStar} r
        (fun o => o.elim false P) (lastRevealerGrindingAttacker iStar y₁)] = 1 ∧
      Pr[(xorBeacon (G := G) (Round := Round) iStar).honestBeaconGame Finset.univ r P] = 1 / 2 ∧
      (xorBeacon (G := G) (Round := Round) iStar).beaconBiasAdvantage Finset.univ {iStar} r
        (fun o => o.elim false P) (lastRevealerGrindingAttacker iStar y₁) = 1 / 2 := by
  have h1 := (xorBeacon_grinding_succProbability_eq_one (Round := Round) iStar r P hy₁).2
  have hunif : Pr[(xorBeacon (G := G) (Round := Round) iStar).honestBeaconGame Finset.univ r P] =
      1 / 2 := by
    rw [xorBeacon_honestBeaconGame_eq_uniform, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply]
    change ((PMF.uniformOfFintype G).toOuterMeasure {y | P y = true}).toReal = 1 / 2
    rw [Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
    have hcard : ((Finset.univ.filter fun y : G => y ∈ {y | P y = true}).card : ℝ) =
        (Fintype.card G : ℝ) / 2 := by
      have hbalR : 2 * ((Finset.univ.filter fun y : G => P y = true).card : ℝ) =
          (Fintype.card G : ℝ) := by exact_mod_cast hbal
      simpa using (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr (by linarith)
    rw [hcard]
    field_simp
  refine ⟨h1, hunif, ?_⟩
  apply NNReal.coe_injective
  rw [ThresholdBeacon.coe_beaconBiasAdvantage, h1, show ((fun o => o.elim false P) ∘ some) = P from
    rfl, hunif]
  norm_num

/-- `xorBeacon` is not unique whenever `G` is nontrivial (`∃ x : G, x ≠ 0`). -/
theorem xorBeacon_not_unique (iStar : Party) (r : Round) {x : G} (hx : x ≠ 0) :
    ¬ (xorBeacon (G := G) (Round := Round) iStar).Unique := by
  intro huniq
  have heq := huniq (fun _ => 0) r (fun _ => 0) (Pi.single iStar x)
    (fun _ => rfl) (fun i => by simp [i.property])
  simp only [xorBeacon, Finset.sum_const_zero, Finset.sum_pi_single', Finset.mem_univ,
    ↓reduceIte] at heq
  exact hx heq.symm

end GrindingXOR

section RushingAbortXOR

variable {F Party G Round : Type*} [Ring F] [Fintype F] [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module F G] [Fintype G]

/-- **Commit-reveal XOR beacon with last-revealer abort (`abortableXorBeacon`)**: every party
commits to `A₀ i = z_i • g`; honest execution combines all `Party` values (`∑ i, A₀ i`), while
a rushing last revealer `iStar` may either reveal or abort (leaving the honest prefix
`∑ i ∈ univ.erase iStar, A₀ i`). -/
@[expose] noncomputable def abortableXorBeacon (g : G) (iStar : Party) :
    ThresholdBeacon Party (Party → G) Unit F Round G G G where
  threshold := Fintype.card Party - 1
  keyGen := (PMF.uniformOfFintype (Party → F)).map fun z =>
    { pk := fun i => z i • g
      vk := fun _ => ()
      sk := z }
  partialEval sk_i _ := sk_i • g
  verifyPartial _ _ _ _ := True
  combine S σ := ∑ i : S, σ i
  verifyOutput pk _ out :=
    out = DKG.GJKR.jointPublicKey pk Finset.univ ∨
      out = DKG.GJKR.jointPublicKey pk (Finset.univ.erase iStar)
  extractOutput := id

/-- **Rushing last-revealer abort attacker**: reveals iff the full sum satisfies `P`, and aborts
(leaving the honest-only prefix) otherwise. -/
@[expose] noncomputable def rushingAbortBeaconAttacker (iStar : Party) (P : G → Bool) :
    KeySetup Party (Party → G) Unit F → PMF G :=
  fun setup =>
    PMF.pure <|
      if P (DKG.GJKR.jointPublicKey setup.pk Finset.univ) = true then
        DKG.GJKR.jointPublicKey setup.pk Finset.univ
      else
        DKG.GJKR.jointPublicKey setup.pk (Finset.univ.erase iStar)

private theorem abortableXorBeacon_rushing_dist_eq (g : G)
    (hg : Function.Surjective fun a : F => a • g) (iStar : Party)
    (hH : (Finset.univ.erase iStar).Nonempty) (r : Round) (P : G → Bool) :
    (abortableXorBeacon (F := F) (Round := Round) g iStar).beaconBiasGame {iStar} r
        (fun o => o.elim false P) (rushingAbortBeaconAttacker iStar P) =
      (DKG.GJKR.rushingBiasKeyDist F g P).map P := by
  classical
  rw [← DKG.GJKR.rushingJointPublicKeyDist_eq g hg P iStar hH, PMF.map_comp]
  unfold ThresholdBeacon.beaconBiasGame ThresholdBeacon.beaconOutcomeWithAbort
    abortableXorBeacon rushingAbortBeaconAttacker
  simp only [PMF.bind_map, PMF.pure_map, Function.comp_def, id_eq]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext z
  dsimp only [Function.comp_def]
  by_cases hP : P (DKG.GJKR.jointPublicKey (fun i => z i • g) Finset.univ) = true <;>
    simp [hP]

/-- **Checked rushing-abort bias formula (`2p - p²`)**: directly reuses
`DKG.GJKR.rushingBias_prob_eq` to show a selectively aborting last revealer biases any predicate
of density `p` to `Pr = 2p - p²`. -/
theorem abortableXorBeacon_rushingAbort_prob_eq (g : G)
    (hg : Function.Surjective fun a : F => a • g) (iStar : Party)
    (hH : (Finset.univ.erase iStar).Nonempty) (r : Round) (P : G → Bool) :
    Pr[(abortableXorBeacon (F := F) (Round := Round) g iStar).beaconBiasGame {iStar} r
        (fun o => o.elim false P) (rushingAbortBeaconAttacker iStar P)] =
      2 * ((Finset.univ.filter fun y : G => P y = true).dens : ℝ) -
        ((Finset.univ.filter fun y : G => P y = true).dens : ℝ) ^ 2 := by
  rw [abortableXorBeacon_rushing_dist_eq g hg iStar hH r P, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  exact DKG.GJKR.rushingBias_prob_eq g hg P

/-- **Checked rushing-abort attack on balanced predicates (`3 / 4` vs `1 / 2`, advantage `1 / 4`)**:
directly reuses `DKG.GJKR.rushingBias_balanced` and `DKG.GJKR.honestSum_uniform`. -/
theorem abortableXorBeacon_rushingAbort_balanced (g : G)
    (hg : Function.Surjective fun a : F => a • g) (iStar : Party)
    (hH : (Finset.univ.erase iStar).Nonempty) (r : Round) (P : G → Bool)
    (hbal : 2 * (Finset.univ.filter fun y : G => P y = true).card = Fintype.card G) :
    Pr[(abortableXorBeacon (F := F) (Round := Round) g iStar).beaconBiasGame {iStar} r
        (fun o => o.elim false P) (rushingAbortBeaconAttacker iStar P)] = 3 / 4 ∧
      Pr[(abortableXorBeacon (F := F) (Round := Round) g iStar).honestBeaconGame Finset.univ r P] =
        1 / 2 ∧
      (abortableXorBeacon (F := F) (Round := Round) g iStar).beaconBiasAdvantage Finset.univ {iStar}
        r (fun o => o.elim false P) (rushingAbortBeaconAttacker iStar P) = 1 / 4 := by
  obtain ⟨hrush, hunif⟩ := DKG.GJKR.rushingBias_balanced (F := F) g hg P hbal
  have hprob : ∀ μ : PMF G, Pr[μ.map P] = (μ.toOuterMeasure {y | P y = true}).toReal := by
    intro μ
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  have hr : Pr[(abortableXorBeacon (F := F) (Round := Round) g iStar).beaconBiasGame {iStar} r
      (fun o => o.elim false P) (rushingAbortBeaconAttacker iStar P)] = 3 / 4 := by
    rw [abortableXorBeacon_rushing_dist_eq g hg iStar hH r P, hprob, hrush]
  have hhon_dist : (abortableXorBeacon (F := F) (Round := Round) g iStar).honestBeaconGame
      Finset.univ r P = (PMF.uniformOfFintype G).map P := by
    simp only [ThresholdBeacon.honestBeaconGame, ThresholdBeacon.honestProof, abortableXorBeacon,
      PMF.map_comp, Function.comp_def, id_eq]
    have hsum : (PMF.uniformOfFintype (Party → F)).map
        (fun z => ∑ i : ↥(Finset.univ : Finset Party), z i.val • g) =
        PMF.uniformOfFintype G := by
      let e : (Party → F) ≃ (↥(Finset.univ : Finset Party) → F) :=
        { toFun := fun z i => z i.val
          invFun := fun z i => z ⟨i, Finset.mem_univ i⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← DKG.GJKR.honestSum_uniform g hg ⟨iStar, Finset.mem_univ iStar⟩]
      relabel_uniform e with z
    rw [show (fun x : Party → F => P (∑ i : ↥(Finset.univ : Finset Party), x i.val • g)) =
        P ∘ (fun z : Party → F => ∑ i : ↥(Finset.univ : Finset Party), z i.val • g) from rfl,
      ← PMF.map_comp, hsum]
  have hu : Pr[(abortableXorBeacon (F := F) (Round := Round) g iStar).honestBeaconGame
      Finset.univ r P] = 1 / 2 := by
    rw [hhon_dist, hprob, hunif]
  refine ⟨hr, hu, ?_⟩
  apply NNReal.coe_injective
  rw [ThresholdBeacon.coe_beaconBiasAdvantage, hr, show ((fun o => o.elim false P) ∘ some) = P from
    rfl, hu]
  norm_num

omit [Fintype G] in
/-- `abortableXorBeacon` is complete: honest full-coalition reveals pass `verifyOutput` via the
full-sum branch `DKG.GJKR.jointPublicKey setup.pk Finset.univ`. -/
theorem abortableXorBeacon_complete (g : G) (iStar : Party) :
    (abortableXorBeacon (F := F) (Round := Round) g iStar).Complete := by
  intro setup hsetup r
  rw [abortableXorBeacon, PMF.mem_support_map_iff] at hsetup
  rcases hsetup with ⟨z, -, rfl⟩
  refine ⟨fun _ => trivial, fun S hS => ?_⟩
  have hS_univ : S = Finset.univ := eq_univ_of_card_sub_one_add_one_le iStar hS
  subst hS_univ
  left
  simp [ThresholdBeacon.honestProof, abortableXorBeacon, DKG.GJKR.jointPublicKey]

omit [Fintype G] in
/-- `abortableXorBeacon` is NOT unique whenever `G` is nontrivial (`∃ x : G, x ≠ 0`): the full sum
and the aborted prefix differ by `x` for `pk := Pi.single iStar x`. -/
theorem abortableXorBeacon_not_unique (g : G) (iStar : Party) (r : Round) {x : G} (hx : x ≠ 0) :
    ¬ (abortableXorBeacon (F := F) (Round := Round) g iStar).Unique := by
  intro huniq
  let pk : Party → G := Pi.single iStar x
  have hfull : (abortableXorBeacon (F := F) (Round := Round) g iStar).verifyOutput pk r
      (DKG.GJKR.jointPublicKey pk Finset.univ) := Or.inl rfl
  have habort : (abortableXorBeacon (F := F) (Round := Round) g iStar).verifyOutput pk r
      (DKG.GJKR.jointPublicKey pk (Finset.univ.erase iStar)) := Or.inr rfl
  have heq := huniq pk r _ _ hfull habort
  simp only [abortableXorBeacon, id_eq, DKG.GJKR.jointPublicKey, pk] at heq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iStar)] at heq
  have hzero : ∑ i ∈ Finset.univ.erase iStar, (Pi.single iStar x : Party → G) i = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [Finset.ne_of_mem_erase hi]
  rw [Pi.single_eq_same, hzero, add_zero] at heq
  exact hx heq

end RushingAbortXOR

section NonUniqueProofWitness

/-- **Non-unique proof beacon (`nonUniqueBeacon`)**: honest execution outputs `false`, but
`verifyOutput` accepts both `false` and `true` for the same `(pk, r)`, allowing an adversary to
achieve `Game.succProbability = 1` AND `beaconBiasAdvantage = 1`. -/
@[expose] noncomputable def nonUniqueBeacon :
    ThresholdBeacon Unit Unit Unit Unit Unit Bool Bool Bool where
  threshold := 0
  keyGen := PMF.pure ⟨(), fun _ => (), fun _ => ()⟩
  partialEval _ _ := false
  verifyPartial _ _ _ _ := True
  combine _ _ := false
  verifyOutput _ _ _ := True
  extractOutput := id

/-- Adversary attacking `nonUniqueBeacon` by outputting the alternate valid proof `true`. -/
@[expose] noncomputable def nonUniqueFlipAttacker :
    KeySetup Unit Unit Unit Unit → PMF Bool :=
  fun _ => PMF.pure true

/-- **Checked non-unique beacon attack (`Game.succProbability = 1`, `beaconBiasAdvantage = 1`,
`beaconSteeringAdvantage = 1`)**. -/
theorem nonUniqueBeacon_biasAdvantage_eq_one :
    Game.succProbability
        (nonUniqueBeacon.beaconBiasGame ∅ () (fun o => o.elim false id) nonUniqueFlipAttacker) =
        1 ∧
      Pr[nonUniqueBeacon.beaconBiasGame ∅ () (fun o => o.elim false id) nonUniqueFlipAttacker] =
        1 ∧
      nonUniqueBeacon.beaconBiasAdvantage Finset.univ ∅ () (fun o => o.elim false id)
        nonUniqueFlipAttacker = 1 ∧
      nonUniqueBeacon.beaconSteeringAdvantage ∅ () (fun o => o.elim false id)
        nonUniqueFlipAttacker (fun _ => PMF.pure false) = 1 := by
  have hatt : ∀ b ∈ (nonUniqueBeacon.beaconBiasGame ∅ () (fun o => o.elim false id)
      nonUniqueFlipAttacker).support, b = true := fun b hb => by
    supp_cases hb [ThresholdBeacon.beaconBiasGame, ThresholdBeacon.beaconOutcomeWithAbort,
      nonUniqueBeacon, nonUniqueFlipAttacker]
    simp
  refine ⟨Game.succProbability_eq_one_of_support hatt, Game.pr_eq_one_of_support hatt,
    Game.advantage_eq_one_of_support Bool.false_ne_true.symm hatt fun b hb => ?_,
    Game.advantage_eq_one_of_support Bool.false_ne_true.symm hatt fun b hb => ?_⟩
  · supp_cases hb [ThresholdBeacon.honestBeaconGame, ThresholdBeacon.honestProof, nonUniqueBeacon]
    rfl
  · supp_cases hb [ThresholdBeacon.beaconBiasGame, ThresholdBeacon.beaconOutcomeWithAbort,
      nonUniqueBeacon]
    simp

end NonUniqueProofWitness

end BiasAttackWitnesses

end Cslib.Crypto.Protocols.Threshold.Beacon
