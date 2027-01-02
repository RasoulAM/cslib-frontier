/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiscreteLog.Interpolation
public import CslibFrontier.Foundations.Control.Monad.Memoize
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Computability.Probabilistic.Retry
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
import CslibFrontier.Crypto.Negligible.DyadicAbsorption
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Probability.StatisticalDistance.HeterogeneousProduct
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Asymptotic Word-Level ROM Threshold DDH-PRF Security under DDH

This module formalizes an **original** asymptotic, word-level, static-corruption random-oracle
security step for the Shamir-shared Diffie–Hellman threshold PRF `F_k(x) = k • H(x)` over any
`PrimeOrderGroupFamily` under the standard Decisional Diffie–Hellman assumption
`PrimeOrderGroupFamily.DDH` (after [NaorPinkasReingold1999] and [BonehShoup2023], Sections 10.11
and 22.5.2; remaining gaps toward full verifiable/distributed threshold PRF security—distributed
key generation `#5684`, Fiat–Shamir Chaum–Pedersen DLEQ proofs on partial replies `#5770`, adaptive
corruption, and primary-source theorem-level registration of [NaorPinkasReingold1999]—remain
tracked separately).

## Model and scheme

For a prime-order group family `F : PrimeOrderGroupFamily`, setup distribution `setup`, polynomial-
time party-node schedule `parties : F.Desc → List ℕ`, threshold schedule `threshold : F.Desc → ℕ`,
and polynomial-time static corruption schedule `corrupt : F.Desc → List ℕ` (with `|corrupt d| =
threshold d` distinct validated nodes `1 ≤ l < F.order d`):

* **Key dealing:** draw `d ← setup n`, a uniform nonzero master secret `k : (ZMod (F.order d))ˣ`,
  and a uniform non-degenerate degree-`threshold d` Shamir tail
  `r ← uniformNondegenerateTail (F.order d) (threshold d)` (excluding the all-zero constant tail
  and degree drops whenever `0 < threshold d`). `shareAt` validates `1 ≤ node < F.order d`,
  returning `none` for `0` and all `node ≥ F.order d`. The adversary receives the validated
  corrupt shares and public verification keys filtered through `shareAt`.
* **Correctness (`thresholdPRF_combine_honest`):** combining honest partial evaluations
  `s • h` (for `shareAt F d k r i = some s`) across any duplicate-free list `S` of more than
  `threshold d` validated nodes `1 ≤ i < F.order d` via `PrimeOrderGroupFamily.lagrangeCombine d 0`
  recovers `k • h`.
* **Real vs. ideal ROM games (`thresholdPRFWordRealGame`, `thresholdPRFWordIdealGame`):** an
  adaptive `FunctionOracleComp ThresholdPRFOp Bool` adversary queries `.hash` on arbitrary bit words
  `x : List Bool` and `.partialEval` on `encProd encNat encBits (i, x)` (malformed payloads,
  invalid nodes outside `1 ≤ i < F.order d`, or `i ∉ parties d` return `[]` without modifying the
  lazy cache). In the real game, `.hash x` lazily draws a uniform non-identity group element
  `H(x) ∈ G \ {0}` (`(ZMod (F.order d))ˣ • g`) and `.partialEval (i, x)` returns `s • H(x)`. In
  the ideal game, `.hash x` and `.partialEval (i, x)` share a lazy cache of independent uniform
  non-identity pairs `(H(x), Φ(x)) ∈ (G \ {0}) × (G \ {0})`, and `thresholdPRFPairSimOracle`
  additionally guards `H(x) = 0` to `F.encode d 0`, answering `.partialEval (i, x)` with
  `F.lagrangeCombine d i ((0, Φ(x)) :: validCorrupt.map (fun l => (l, σ_l • H(x))))` over
  validated corrupt nodes `1 ≤ l < F.order d` (reconstructing `Φ(x)` on authorized coalitions
  while matching corrupt shares on validated corrupt nodes).

## Reduction and proof structure

`thresholdPRFToDDHWord F parties corrupt A : F.DDHDistinguisher` is an explicit uniform strict-PPT
DDH distinguisher (`isPPT_thresholdPRFToDDHWord`, depending only on `A.IsOraclePPT`, `hparties`,
and `hcorrupt`):

1. On `(n, d, u, v, w)`, it samples `t = (corrupt d).length` corrupt shares via
   `OracleComp.replicate t (F.sampleExp (n + t) d)` (total statistical distance `≤ 1 / 2 ^ n`
   independent of `t` and `d`), computes validated public verification keys via
   `F.lagrangeCombine`, and runs `A` against a lazy memoized handler performing
   `6 * (n + |d|)`-trial bounded rejection sampling over `F.ddhFixedURerandomize d u v w` with
   exponent precision `2 * (n + |d|) + 4` to select non-identity pairs `(H(x), Φ(x))`.
2. Replacing approximate bounded rejection sampling by exact conditioned non-identity
   rerandomization incurs at most `1 / 2 ^ n + 2 * Q / 2 ^ (n + (F.encDesc d).length)` per world
   (`ProbOracleComp.closeTo_runWith_map_of_isQueryBounded`). Because `Q` is bounded by a fixed
   polynomial in `n + (F.encDesc d).length`, the exponential denominator `2 ^ (F.encDesc d).length`
   absorbs the polynomial dependence on `d`, requiring no length-bound hypothesis on `setup`.
3. Under exact rerandomization (`ddhFixedURerandomizeLaw_real` / `_random`), Shamir marginal
   uniformity, and restricting `(k, r)` to nonzero master secrets and non-degenerate tails, the
   real and random DDH worlds stay within `5 * (F.order d)⁻¹` of `thresholdPRFWordRealGame` and
   `thresholdPRFWordIdealGame`. `PrimeOrderGroupFamily.DDH.negligible_expected_inv_order` then
   discharges the expected inverse-order term directly from `F.DDH setup`
   (`DDH.indistinguishable_thresholdPRFWord`).

## Scope and honest caveats

* Static corruption of `corrupt d` with `(corrupt d).length = threshold d` fixed as a
  polynomial-time function of `d`; adaptive corruptions and dynamic adversary-chosen coalitions
  are out of scope.
* Trusted Shamir key dealing and partial replies without Chaum–Pedersen Fiat–Shamir DLEQ proofs
  (distributed key generation and verifiable partial evaluation are tracked in `#5684` and `#5770`).
* Original asymptotic word-level ROM formulation over `PrimeOrderGroupFamily`; not a registered
  formalization of a specific numbered theorem of [NaorPinkasReingold1999].

## Main definitions

* `Cslib.Crypto.Protocols.ThresholdPRF.ThresholdPRFOp`,
  `Cslib.Crypto.Protocols.ThresholdPRF.ThresholdPRFWordInput`,
  `Cslib.Crypto.Protocols.ThresholdPRF.encThresholdPRFWordInput`,
  `Cslib.Crypto.Protocols.ThresholdPRF.ThresholdPRFWordAdversary`,
  `Cslib.Crypto.Protocols.ThresholdPRF.ThresholdPRFWordAdversary.IsOraclePPT`: word-level
  oracle channels, adversary input encoding, and uniform strict oracle-PPT adversary class.
* `Cslib.Crypto.Protocols.ThresholdPRF.decodePartialQuery`: total payload decoder for
  `.partialEval` queries validating canonical `encProd encNat encBits (i, x)` encoding,
  `1 ≤ i < order`, and `i ∈ parties`.
* `Cslib.Crypto.Protocols.ThresholdPRF.uniformNondegenerateTail`: uniform distribution on
  non-degenerate degree-`t` Shamir tails with nonzero leading coefficient.
* `Cslib.Crypto.Protocols.ThresholdPRF.shareAt`: validated Shamir sharing polynomial evaluation at
  a party node `1 ≤ node < F.order d` over `ZMod (F.order d)` (returning `none` outside range).
* `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFRealOracle`,
  `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFPairSimOracle`,
  `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFWordRealGame`,
  `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFWordIdealGame`: word-level static-corruption
  ROM oracles and real/ideal threshold DDH-PRF games.
* `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFToDDHWord`: explicit uniform strict-PPT DDH
  distinguisher built from a word-level threshold-PRF adversary.

## Main results

* `Cslib.Crypto.Protocols.ThresholdPRF.decodePartialQuery_eq_some_iff`: exact characterization of
  accepted `.partialEval` query payloads.
* `Cslib.Crypto.Protocols.ThresholdPRF.mem_support_uniformNondegenerateTail_ne_zero`: support
  characterization excluding zero leading coefficients and all-zero tails.
* `Cslib.Crypto.Protocols.ThresholdPRF.shareAt_of_valid`,
  `Cslib.Crypto.Protocols.ThresholdPRF.shareAt_eq_none_of_not_valid`: validated evaluation and
  out-of-range rejection equations for `shareAt`.
* `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRF_combine_honest`: Lagrange combination of
  honest partial evaluations over any authorized coalition recovers `k • h`.
* `Cslib.Crypto.Protocols.ThresholdPRF.isPPT_thresholdPRFToDDHWord`: uniform strict-PPT
  certificate for `thresholdPRFToDDHWord`.
* `Cslib.Crypto.Protocols.ThresholdPRF.advantage_thresholdPRFWordRealGame_idealGame_le`:
  concrete per-parameter advantage reduction bound to `PrimeOrderGroupFamily.DDH`.
* `Cslib.Crypto.Protocols.ThresholdPRF.exists_query_poly_bound`: polynomial total-query bound
  for `ThresholdPRFWordAdversary.IsOraclePPT` adversaries evaluated on valid threshold-PRF inputs.
* `Cslib.Crypto.Protocols.ThresholdPRF.DDH.indistinguishable_thresholdPRFWord`: asymptotic
  word-level ROM threshold DDH-PRF pseudorandomness under `PrimeOrderGroupFamily.DDH`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.5 (Attack Game 10.6 / Definition 10.8, pp. 410–411),
  Section 10.11 (Exercise 10.8, p. 425), Section 22.1.1 (Lemma 22.1 / Corollary 22.2,
  pp. 928–929), and Section 22.5.2 (pp. 977–978).
* Historical context: M. Naor, B. Pinkas, O. Reingold, *Distributed Pseudo-Random Functions and
  KDCs*, EUROCRYPT 1999 (cited for bibliographic attribution; no numbered theorem claim or
  `CslibFrontierResults/` registration).
-/

public section

namespace Cslib.Crypto.Protocols.ThresholdPRF

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing Cslib.Probability
open Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Oracle channels, adversary wire interface, and payload decoding -/

/-- Oracle operations of a word-level ROM threshold DDH-PRF adversary: random-oracle hash queries
(`.hash`) and per-party partial-evaluation queries (`.partialEval`). -/
inductive ThresholdPRFOp where
  /-- Evaluate the random oracle `H(x)` on an arbitrary bit word `x`. -/
  | hash
  /-- Evaluate party `i`'s partial PRF share on input `x` (payload encodes `(i, x)`). -/
  | partialEval
  deriving DecidableEq

private instance : FinEnum ThresholdPRFOp :=
  FinEnum.ofList [.hash, .partialEval] fun x => by cases x <;> simp

instance : Finite ThresholdPRFOp :=
  Finite.of_injective (fun | .hash => false | .partialEval => true)
    (by rintro (_ | _) (_ | _) <;> simp)

/-- Setup input handed to a word-level static-corruption threshold DDH-PRF adversary: the unary
security parameter, group parameters, corrupt parties' Shamir secret shares, and all parties'
encoded public verification keys. -/
structure ThresholdPRFWordInput (F : PrimeOrderGroupFamily) where
  /-- The security parameter, given to machines in unary. -/
  secParam : ℕ
  /-- Public parameters selecting the prime-order group and generator. -/
  groupParameters : F.Desc
  /-- Canonical secret shares `0 ≤ σ_l < F.order d` for the statically corrupted parties. -/
  corruptShares : List ℕ
  /-- Encoded public verification keys `vk_i = share_i • g` for all parties in `parties d`. -/
  verificationKeys : List (List Bool)

/-- Multi-tape encoding of `ThresholdPRFWordInput F` in field order
`(secParam, groupParameters, corruptShares, verificationKeys)`, with `secParam` in unary
(`encUnary`), `groupParameters` via `F.encDesc`, `corruptShares` via `encList encNat`, and
`verificationKeys` via `encList encBits`; each field except the last is framed. -/
enc_structure encThresholdPRFWordInput (F : PrimeOrderGroupFamily) :
    ThresholdPRFWordInput F where
  secParam : encUnary,
  groupParameters : F.encDesc,
  corruptShares : (encList encNat),
  verificationKeys : (encList encBits)

/-- A word-level ROM threshold DDH-PRF adversary with adaptive `.hash` and `.partialEval` oracle
access. -/
abbrev ThresholdPRFWordAdversary (F : PrimeOrderGroupFamily) : Type :=
  ThresholdPRFWordInput F → FunctionOracleComp ThresholdPRFOp Bool

/-- Uniform strict oracle-PPT membership for `ThresholdPRFWordAdversary`. -/
@[expose] def ThresholdPRFWordAdversary.IsOraclePPT {F : PrimeOrderGroupFamily}
    (A : ThresholdPRFWordAdversary F) : Prop :=
  IsOraclePPTOn (encThresholdPRFWordInput F) encBool A

/-- Decode a `.partialEval` query payload `payload` against prime group order `order` and admitted
party list `parties`: returns `some (i, x)` iff `payload = encProd encNat encBits (i, x)`,
`1 ≤ i < order`, and `i ∈ parties`, and `none` otherwise. -/
@[expose] def decodePartialQuery (order : ℕ) (parties : List ℕ) (payload : List Bool) :
    Option (ℕ × List Bool) :=
  ((PartialDecoder.ofDecoder (Decoder.pair Decoder.nat Decoder.bits)).decode payload).filter
    fun ix => decide (1 ≤ ix.1 ∧ ix.1 < order) && parties.contains ix.1

/-- Evaluation of `decodePartialQuery` on a canonical `encProd encNat encBits (i, x)` payload:
returns `some (i, x)` iff `1 ≤ i < order` and `parties.contains i`, and `none` otherwise. -/
theorem decodePartialQuery_encProd (order : ℕ) (parties : List ℕ) (i : ℕ) (x : List Bool) :
    decodePartialQuery order parties (encProd encNat encBits (i, x)) =
      if 1 ≤ i ∧ i < order ∧ parties.contains i then some (i, x) else none := by
  simp only [decodePartialQuery, PartialDecoder.decode_enc, Option.filter_some,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- `decodePartialQuery order parties payload = some (i, x)` iff `payload` is the canonical
encoding `encProd encNat encBits (i, x)` with `1 ≤ i < order` and `i ∈ parties`. -/
theorem decodePartialQuery_eq_some_iff (order : ℕ) (parties : List ℕ) (payload : List Bool)
    (i : ℕ) (x : List Bool) :
    decodePartialQuery order parties payload = some (i, x) ↔
      encProd encNat encBits (i, x) = payload ∧ 1 ≤ i ∧ i < order ∧ i ∈ parties := by
  simp only [decodePartialQuery, Option.filter_eq_some_iff,
    (PartialDecoder.ofDecoder (Decoder.pair Decoder.nat Decoder.bits)).decode_eq_some_iff,
    Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, and_assoc]

/-! ### Non-degenerate Shamir tails, validated share evaluation, and marginal uniformity -/

section ShamirCore

variable (F : PrimeOrderGroupFamily)

/-- Uniform distribution on non-degenerate Shamir tails `Fin t → ZMod q`: returns `Fin.elim0`
when `t = 0`, and otherwise draws `t - 1` uniform lower coefficients in `ZMod q` together with a
uniform nonzero leading coefficient in `(ZMod q)ˣ`, excluding the all-zero constant tail and all
degree drops. -/
@[expose] noncomputable def uniformNondegenerateTail (q : ℕ) [Fact q.Prime] :
    (t : ℕ) → PMF (Fin t → ZMod q)
  | 0 => PMF.pure Fin.elim0
  | t + 1 =>
    (PMF.uniformOfFintype (Fin t → ZMod q)).bind fun lower =>
      (PMF.uniformOfFintype (ZMod q)ˣ).map fun (lead : (ZMod q)ˣ) =>
        Fin.snoc lower (lead : ZMod q)

/-- Every Shamir tail `r` in the support of `uniformNondegenerateTail q (t + 1)` has nonzero
leading coefficient `r (Fin.last t) ≠ 0` and is therefore not the all-zero tail `0`. -/
theorem mem_support_uniformNondegenerateTail_ne_zero {q : ℕ} [Fact q.Prime] {t : ℕ}
    {r : Fin (t + 1) → ZMod q} (hr : r ∈ (uniformNondegenerateTail q (t + 1)).support) :
    r (Fin.last t) ≠ 0 ∧ r ≠ 0 := by
  rw [uniformNondegenerateTail, PMF.mem_support_bind_iff] at hr
  obtain ⟨lower, _, hr'⟩ := hr
  rw [PMF.mem_support_map_iff] at hr'
  obtain ⟨lead, _, rfl⟩ := hr'
  have hlast : (Fin.snoc lower (lead : ZMod q) : Fin (t + 1) → ZMod q) (Fin.last t) ≠ 0 := by
    simpa only [Fin.snoc_last] using Units.ne_zero lead
  exact ⟨hlast, fun h0 => hlast (congrFun h0 (Fin.last t))⟩

private theorem advantage_bind_uniformNondegenerateTail_le (d : F.Desc) (t : ℕ)
    (g : (Fin t → ZMod (F.order d)) → Game) :
    letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    Game.advantage ((uniformNondegenerateTail (F.order d) t).bind g)
      ((PMF.uniformOfFintype (Fin t → ZMod (F.order d))).bind g) ≤
      (F.order d : ℝ≥0)⁻¹ := by
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  cases t with
  | zero =>
    have hunif : PMF.uniformOfFintype (Fin 0 → ZMod (F.order d)) = PMF.pure Fin.elim0 := by
      ext f
      have hf : f = Fin.elim0 := funext fun j => Fin.elim0 j
      simp [hf, PMF.uniformOfFintype_apply, PMF.pure_apply]
    simp [uniformNondegenerateTail, hunif]
  | succ t =>
    let q := F.order d
    let e : (Fin t → ZMod q) × ZMod q ≃ (Fin (t + 1) → ZMod q) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun f => (Fin.init f, f (Fin.last t))
        left_inv := fun ⟨lo, hi⟩ => Prod.ext (by simp) (by simp)
        right_inv := fun f => by simp }
    have hR : (PMF.uniformOfFintype (Fin (t + 1) → ZMod q)).bind g =
        (PMF.uniformOfFintype (Fin t → ZMod q)).bind fun lo =>
          (PMF.uniformOfFintype (ZMod q)).bind fun hi => g (Fin.snoc lo hi) := by
      relabel_uniform e
    rw [uniformNondegenerateTail, hR]
    simp only [PMF.bind_bind, pmf_norm]
    peel_binds lo
    exact F.advantage_bind_uniform_units_le d fun hi => g (Fin.snoc lo hi)

private theorem advantage_bind_nonzeroKeyTail_le (d : F.Desc) [Fact (F.order d).Prime] (t : ℕ)
    (g : ZMod (F.order d) → (Fin t → ZMod (F.order d)) → Game) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun k =>
        (uniformNondegenerateTail (F.order d) t).bind fun r => g (k : ZMod (F.order d)) r)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
        (PMF.uniformOfFintype (Fin t → ZMod (F.order d))).bind fun r => g k r) ≤
      2 * (F.order d : ℝ≥0)⁻¹ := by
  game_trans using [Game.advantage_bind_le_of_support _ _ _ fun k _ =>
      advantage_bind_uniformNondegenerateTail_le F d t (g k),
    F.advantage_bind_uniform_units_le d fun k =>
      (PMF.uniformOfFintype (Fin t → ZMod (F.order d))).bind (g k)]

/-- Evaluate the Shamir degree-`≤ t` sharing polynomial for secret `k` and tail coefficients
`r : Fin t → ZMod (F.order d)` at a validated party node `1 ≤ node < F.order d`, returning `none`
for invalid node IDs (`0` or `≥ F.order d`). -/
@[expose] noncomputable def shareAt (d : F.Desc) {t : ℕ} (k : ZMod (F.order d))
    (r : Fin t → ZMod (F.order d)) (node : ℕ) : Option (ZMod (F.order d)) :=
  if 1 ≤ node ∧ node < F.order d then
    letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    some ((Shamir.Polynomial.sharingPolynomial k (Shamir.Polynomial.tailPolynomial t r)).eval
      (node : ZMod (F.order d)))
  else
    none

/-- Evaluation equation for `shareAt` on a validated node `1 ≤ node < F.order d`. -/
theorem shareAt_of_valid (d : F.Desc) {t : ℕ} (k : ZMod (F.order d))
    (r : Fin t → ZMod (F.order d)) {node : ℕ} (hvalid : 1 ≤ node ∧ node < F.order d) :
    letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    shareAt F d k r node =
      some ((Shamir.Polynomial.sharingPolynomial k (Shamir.Polynomial.tailPolynomial t r)).eval
        (node : ZMod (F.order d))) := by
  simp [shareAt, hvalid]

/-- `shareAt` returns `none` whenever `node` fails `1 ≤ node ∧ node < F.order d` (in particular
for `node = 0` and `node = F.order d`). -/
theorem shareAt_eq_none_of_not_valid (d : F.Desc) {t : ℕ} (k : ZMod (F.order d))
    (r : Fin t → ZMod (F.order d)) {node : ℕ} (hbad : ¬ (1 ≤ node ∧ node < F.order d)) :
    shareAt F d k r node = none := by
  simp [shareAt, hbad]

private noncomputable def rawShareAt (d : F.Desc) {t : ℕ} (k : ZMod (F.order d))
    (r : Fin t → ZMod (F.order d)) (node : ℕ) : ZMod (F.order d) :=
  letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  (Shamir.Polynomial.sharingPolynomial k (Shamir.Polynomial.tailPolynomial t r)).eval
    (node : ZMod (F.order d))

private theorem validNodes_cast_nz_nodup (d : F.Desc) {nodes : List ℕ}
    (hvalid : ∀ x ∈ nodes, 1 ≤ x ∧ x < F.order d) (hnodup : nodes.Nodup) :
    (∀ x ∈ nodes, (x : ZMod (F.order d)) ≠ 0) ∧
      (nodes.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  refine ⟨fun x hx h0 => ?_, hnodup.map_on fun a ha b hb hab => ?_⟩
  · have ⟨h1, hlt⟩ := hvalid x hx
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
    omega
  · have hv := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt (hvalid a ha).2, ZMod.val_natCast_of_lt (hvalid b hb).2] at hv
    exact hv

/-- **Correctness of threshold DDH-PRF combination**: combining honest partial evaluations
`s • h` (for `shareAt F d k r i = some s`) over any duplicate-free coalition `S` of more than `t`
validated nodes `1 ≤ i < F.order d` via `PrimeOrderGroupFamily.lagrangeCombine d 0` recovers
`k • h`. -/
theorem thresholdPRF_combine_honest (d : F.Desc) {t : ℕ} (k : ZMod (F.order d))
    (r : Fin t → ZMod (F.order d)) (h : F.Carrier d) {S : List ℕ}
    (hS : t < S.length) (hvalid : ∀ i ∈ S, 1 ≤ i ∧ i < F.order d) (hnodup : S.Nodup) :
    F.lagrangeCombine d 0
        (S.filterMap fun i => (shareAt F d k r i).map fun s => (i, s • h)) = k • h := by
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hcast := (validNodes_cast_nz_nodup F d hvalid hnodup).2
  have hfm : ∀ L : List ℕ, (∀ i ∈ L, 1 ≤ i ∧ i < F.order d) →
      (L.filterMap fun i => (shareAt F d k r i).map fun s => (i, s • h)) =
        L.map fun i => (i, rawShareAt F d k r i • h) := by
    intro L
    induction L with
    | nil => exact fun _ => rfl
    | cons a tl ih =>
      intro hL
      have ha := hL a List.mem_cons_self
      simp only [List.filterMap_cons, shareAt_of_valid F d k r ha, Option.map_some, List.map_cons,
        rawShareAt]
      exact congrArg _ (ih fun x hx => hL x (List.mem_cons_of_mem a hx))
  rw [hfm S hvalid]
  simpa only [rawShareAt, Nat.cast_zero, Shamir.Polynomial.sharingPolynomial_eval,
    zero_mul, add_zero] using F.lagrangeCombine_eval_smul d hcast
      ((Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ k t r).trans_le
        (by exact_mod_cast hS)) 0 h

private noncomputable def evalCorrupt (d : F.Desc) (nodes : List ℕ) (k : ZMod (F.order d))
    (r : Fin nodes.length → ZMod (F.order d)) : Fin nodes.length → ZMod (F.order d) :=
  fun j => rawShareAt F d k r (nodes[j.val]'j.isLt)

private theorem bijective_evalCorrupt (d : F.Desc) {nodes : List ℕ}
    (hnz : ∀ x ∈ nodes, (x : ZMod (F.order d)) ≠ 0)
    (hnodup : (nodes.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup) (k : ZMod (F.order d)) :
    Function.Bijective (evalCorrupt F d nodes k) := by
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r₁ r₂ heq => funext fun j => ?_, rfl⟩
  have hdeg (r : Fin nodes.length → ZMod (F.order d)) := (congrArg (Nat.cast : ℕ → WithBot ℕ)
    (List.toFinset_card_of_nodup hnodup.of_map)).symm ▸
      Shamir.Polynomial.tailPolynomial_degree_lt nodes.length r
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod (F.order d)) nodes.toFinset := fun _ ha _ hb =>
    List.inj_on_of_nodup_map hnodup (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
  have ht := (Lagrange.eq_interpolate hinj (hdeg r₁)).trans
    ((Lagrange.interpolate_eq_of_values_eq_on _ _ fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
      have hi' := congrFun heq ⟨i, hi⟩
      simp only [evalCorrupt, rawShareAt, Shamir.Polynomial.sharingPolynomial_eval,
        add_right_inj] at hi'
      exact mul_left_cancel₀ (hnz _ (List.getElem_mem hi)) hi').trans
    (Lagrange.eq_interpolate hinj (hdeg r₂)).symm)
  simpa only [Shamir.Polynomial.tailPolynomial_coeff] using congrArg (fun f => f.coeff j.val) ht

private theorem uniformOfFintype_map_evalCorrupt (d : F.Desc) {nodes : List ℕ}
    (hnz : ∀ x ∈ nodes, (x : ZMod (F.order d)) ≠ 0)
    (hnodup : (nodes.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup) (k : ZMod (F.order d)) :
    (PMF.uniformOfFintype (Fin nodes.length → ZMod (F.order d))).map (evalCorrupt F d nodes k) =
      PMF.uniformOfFintype (Fin nodes.length → ZMod (F.order d)) :=
  PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ (bijective_evalCorrupt F d hnz hnodup k))

private theorem lagrangeCombine_rawShareAt_eq (d : F.Desc) {nodes : List ℕ}
    (hnz : ∀ x ∈ nodes, (x : ZMod (F.order d)) ≠ 0)
    (hnodup : (nodes.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (k : ZMod (F.order d)) (r : Fin nodes.length → ZMod (F.order d))
    (i : ℕ) (h : F.Carrier d) :
    F.lagrangeCombine d i ((0, k • h) :: nodes.map fun l => (l, rawShareAt F d k r l • h)) =
      rawShareAt F d k r i • h := by
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hdeg : (Shamir.Polynomial.sharingPolynomial k
      (Shamir.Polynomial.tailPolynomial nodes.length r)).degree <
      ((0 :: nodes).length : WithBot ℕ) := by
    simpa only [List.length_cons, Nat.cast_add, Nat.cast_one] using
      Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ k nodes.length r
  simpa [rawShareAt, Shamir.Polynomial.sharingPolynomial_eval] using
    F.lagrangeCombine_eval_smul d (by simpa [List.nodup_cons] using ⟨hnz, hnodup⟩) hdeg i h

private theorem zip_ofFn_evalCorrupt (d : F.Desc) (nodes : List ℕ) (k : ZMod (F.order d))
    (r : Fin nodes.length → ZMod (F.order d)) (h : F.Carrier d) :
    (nodes.zip (List.ofFn fun j => (evalCorrupt F d nodes k r j).val)).map
        (fun lc => (lc.1, (lc.2 : ZMod (F.order d)) • h)) =
      nodes.map fun l => (l, rawShareAt F d k r l • h) :=
  List.ext_getElem (by simp) fun _ _ _ => by
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, evalCorrupt,
      ZMod.natCast_zmod_val]

end ShamirCore

/-! ### Word-level static-corruption ROM games -/

section Games

variable (F : PrimeOrderGroupFamily)

/-- Lazy random oracle for the real threshold DDH-PRF game: hashes `x` to a uniform non-identity
group element `H(x) ∈ G \ {0}` (`(ZMod (F.order d))ˣ • g`) and answers `.partialEval` on valid
`encProd encNat encBits (i, x)` (`1 ≤ i < F.order d`, `i ∈ parties`) with `s • H(x)` where
`shareAt F d k r i = some s`. -/
@[expose] noncomputable def thresholdPRFRealOracle (d : F.Desc) (parties : List ℕ) {t : ℕ}
    (k : ZMod (F.order d)) (r : Fin t → ZMod (F.order d)) :
    ThresholdPRFOp × List Bool → StateT (List (List Bool × F.Carrier d)) PMF (List Bool)
  | (.hash, x), cache =>
    letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    do
      let (h, cache') ← memoize
        (fun _ => (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun (β : (ZMod (F.order d))ˣ) =>
          (β : ZMod (F.order d)) • F.generator d) x cache
      return (F.encode d h, cache')
  | (.partialEval, payload), cache =>
    match decodePartialQuery (F.order d) parties payload with
    | none => PMF.pure ([], cache)
    | some (i, x) =>
      match shareAt F d k r i with
      | none => PMF.pure ([], cache)
      | some s =>
        letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
        do
          let (h, cache') ← memoize
            (fun _ => (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
              fun (β : (ZMod (F.order d))ˣ) => (β : ZMod (F.order d)) • F.generator d) x cache
          return (F.encode d (s • h), cache')

/-- Pair-caching simulator oracle parameterized by `pairLaw : PMF (F.Carrier d × F.Carrier d)`:
lazily draws `(h, y) ← pairLaw` per input `x`, answering `.hash x` with `h` and `.partialEval`
at `(i, x)` (`1 ≤ i < F.order d`, `i ∈ parties`) with `F.encode d 0` if `h = 0` and otherwise by
exponent Lagrange interpolation through `(0, y)` and the corrupt shares `(corrupt.zip σ)` scaled
by `h`. -/
@[expose] noncomputable def thresholdPRFPairSimOracle (d : F.Desc) (parties corrupt : List ℕ)
    (σ : List ℕ) (pairLaw : PMF (F.Carrier d × F.Carrier d)) :
    ThresholdPRFOp × List Bool →
      StateT (List (List Bool × (F.Carrier d × F.Carrier d))) PMF (List Bool)
  | (.hash, x), cache => do
    let (hy, cache') ← memoize (fun _ => pairLaw) x cache
    return (F.encode d hy.1, cache')
  | (.partialEval, payload), cache =>
    match decodePartialQuery (F.order d) parties payload with
    | none => PMF.pure ([], cache)
    | some (i, x) => do
      let (hy, cache') ← memoize (fun _ => pairLaw) x cache
      let reply :=
        if F.encode d hy.1 == F.encode d 0 then F.encode d 0
        else F.encode d (F.lagrangeCombine d i
          ((0, hy.2) :: (corrupt.zip σ).map fun lc => (lc.1, (lc.2 : ZMod (F.order d)) • hy.1)))
      return (reply, cache')

/-- Real word-level static-corruption ROM threshold DDH-PRF game over `PrimeOrderGroupFamily`:
draws `d ← setup n`, uniform nonzero master secret `k : (ZMod (F.order d))ˣ`, and non-degenerate
Shamir tail `r ← uniformNondegenerateTail (F.order d) (threshold d)`, hands `A` the validated
corrupt shares and public verification keys, and answers `.hash` and `.partialEval` queries
against one shared lazy non-identity random oracle `H`. -/
@[expose] noncomputable def thresholdPRFWordRealGame (setup : ℕ → PMF F.Desc)
    (parties : F.Desc → List ℕ) (threshold : F.Desc → ℕ) (corrupt : F.Desc → List ℕ)
    (A : ThresholdPRFWordAdversary F) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun k =>
      (uniformNondegenerateTail (F.order d) (threshold d)).bind fun r =>
        let inp : ThresholdPRFWordInput F :=
          { secParam := n
            groupParameters := d
            corruptShares :=
              (corrupt d).filterMap fun l => (shareAt F d (k : ZMod (F.order d)) r l).map ZMod.val
            verificationKeys :=
              (parties d).filterMap fun i =>
                (shareAt F d (k : ZMod (F.order d)) r i).map fun s =>
                  F.encode d (s • F.generator d) }
        (ProbOracleComp.runWith
          (thresholdPRFRealOracle F d (parties d) (k : ZMod (F.order d)) r) (A inp) []).map
          Prod.fst

/-- Ideal word-level static-corruption ROM threshold DDH-PRF game over `PrimeOrderGroupFamily`:
draws the same nonzero master secret `k`, non-degenerate Shamir tail `r`, validated corrupt shares,
and validated verification keys as `thresholdPRFWordRealGame`, and lazily draws independent uniform
non-identity pairs `(H(x), Φ(x)) ∈ (G \ {0}) × (G \ {0})`, answering `.partialEval (i, x)` by
exponent Lagrange interpolation through `(0, Φ(x))` and the validated corrupt nodes
(`1 ≤ l < F.order d`) paired with their shares `σ_l • H(x)`. -/
@[expose] noncomputable def thresholdPRFWordIdealGame (setup : ℕ → PMF F.Desc)
    (parties : F.Desc → List ℕ) (threshold : F.Desc → ℕ) (corrupt : F.Desc → List ℕ)
    (A : ThresholdPRFWordAdversary F) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun k =>
      (uniformNondegenerateTail (F.order d) (threshold d)).bind fun r =>
        let validCorrupt := (corrupt d).filter fun l => decide (1 ≤ l ∧ l < F.order d)
        let σ :=
          (corrupt d).filterMap fun l => (shareAt F d (k : ZMod (F.order d)) r l).map ZMod.val
        let inp : ThresholdPRFWordInput F :=
          { secParam := n
            groupParameters := d
            corruptShares := σ
            verificationKeys :=
              (parties d).filterMap fun i =>
                (shareAt F d (k : ZMod (F.order d)) r i).map fun s =>
                  F.encode d (s • F.generator d) }
        let randPair : PMF (F.Carrier d × F.Carrier d) := do
          let β ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
          let γ ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
          return ((β : ZMod (F.order d)) • F.generator d,
            (γ : ZMod (F.order d)) • F.generator d)
        (ProbOracleComp.runWith
          (thresholdPRFPairSimOracle F d (parties d) validCorrupt σ randPair) (A inp) []).map
          Prod.fst

end Games

/-! ### Explicit uniform strict-PPT DDH reduction -/

section Reduction

variable (F : PrimeOrderGroupFamily)

private structure RerandPair where
  s : ℕ
  t : ℕ
  deriving DecidableEq

private enc_structure encRerandPair : RerandPair where
  s : encNat, t : encNat

private structure SimCaller (F : PrimeOrderGroupFamily) where
  ddh : F.DDHInput
  corruptShares : List ℕ

private enc_structure encSimCaller (F : PrimeOrderGroupFamily) : SimCaller F where
  ddh : F.encDDHInput, corruptShares : (encList encNat)

attribute [local fun_prop] PrimeOrderGroupFamily.encDDHInput_secParam_polyTime
  PrimeOrderGroupFamily.encDDHInput_groupParameters_polyTime
  PrimeOrderGroupFamily.encDDHInput_leftPublic_polyTime
  PrimeOrderGroupFamily.encDDHInput_rightPublic_polyTime
  PrimeOrderGroupFamily.encDDHInput_candidateShared_polyTime
  encRerandPair_s_polyTime encRerandPair_t_polyTime encRerandPair_mk_polyTime
  encSimCaller_ddh_polyTime encSimCaller_corruptShares_polyTime encSimCaller_mk_polyTime

private noncomputable def sampleRerandPair (prec : ℕ) (d : F.Desc) : ProbComp RerandPair := do
  let s ← F.sampleExp prec d
  let t ← F.sampleExp prec d
  return ⟨s, t⟩

private def isNonzeroRerand (d : F.Desc) (u v w : F.Carrier d) (st : RerandPair) : Bool :=
  let hy := F.ddhFixedURerandomize d u v w st.s st.t
  let zeroWord := F.encode d 0
  (F.encode d hy.1 != zeroWord) && (F.encode d hy.2 != zeroWord)

private noncomputable def nonzeroRerandAttempt (n : ℕ) (d : F.Desc)
    (u v w : F.Carrier d) : ProbComp (Option RerandPair) :=
  (fun st => if isNonzeroRerand F d u v w st then some st else none) <$>
    sampleRerandPair F (2 * (n + (F.encDesc d).length) + 4) d

private noncomputable def sampleNonzeroRerandPair (n : ℕ) (d : F.Desc)
    (u v w : F.Carrier d) : ProbComp RerandPair :=
  (fun o => o.getD ⟨0, 0⟩) <$>
    OracleComp.retrySome (nonzeroRerandAttempt F n d u v w) (6 * (n + (F.encDesc d).length))

private def evalPartialReply (corrupt : F.Desc → List ℕ) (d : F.Desc)
    (h y : F.Carrier d) (σ : List ℕ) (i : ℕ) : List Bool :=
  if F.encode d h == F.encode d 0 then F.encode d 0
  else F.encode d (F.lagrangeCombine d i
    ((0, y) :: ((corrupt d).zip σ).map fun lc => (lc.1, (lc.2 : ZMod (F.order d)) • h)))

private def buildVerificationKeys (parties corrupt : F.Desc → List ℕ)
    (d : F.Desc) (u : F.Carrier d) (σ : List ℕ) : List (List Bool) :=
  ((parties d).filter fun i => decide (1 ≤ i ∧ i < F.order d)).map fun i =>
    evalPartialReply F corrupt d (F.generator d) u σ i

private noncomputable def rerandWordHandler (parties corrupt : F.Desc → List ℕ)
    (caller : SimCaller F) (req : ThresholdPRFOp × List Bool)
    (cache : List (List Bool × RerandPair)) :
    ProbComp (List Bool × List (List Bool × RerandPair)) :=
  let d := caller.ddh.groupParameters
  let u := caller.ddh.leftPublic
  let v := caller.ddh.rightPublic
  let w := caller.ddh.candidateShared
  if req.1 = .hash then do
    let (st, cache') ← memoize
      (fun _ => sampleNonzeroRerandPair F caller.ddh.secParam d u v w) req.2 cache
    let hy := F.ddhFixedURerandomize d u v w st.s st.t
    return (F.encode d hy.1, cache')
  else
    match decodePartialQuery (F.order d) (parties d) req.2 with
    | none => return ([], cache)
    | some (i, x) => do
      let (st, cache') ← memoize
        (fun _ => sampleNonzeroRerandPair F caller.ddh.secParam d u v w) x cache
      let hy := F.ddhFixedURerandomize d u v w st.s st.t
      return (evalPartialReply F corrupt d hy.1 hy.2 caller.corruptShares i, cache')

private def prepareAdvInput (parties corrupt : F.Desc → List ℕ)
    (caller : SimCaller F) : ThresholdPRFWordInput F where
  secParam := caller.ddh.secParam
  groupParameters := caller.ddh.groupParameters
  corruptShares := caller.corruptShares
  verificationKeys := buildVerificationKeys F parties corrupt caller.ddh.groupParameters
    caller.ddh.leftPublic caller.corruptShares

/-- Explicit uniform strict-PPT DDH distinguisher built from a word-level ROM threshold DDH-PRF
adversary: samples `|corrupt d|` corrupt shares via `F.sampleExp`, computes validated public
verification keys by `PrimeOrderGroupFamily.lagrangeCombine`, and simulates `.hash` and
`.partialEval` queries by lazily memoizing bounded rejection-sampled non-identity fixed-`u` DDH
rerandomizations `F.ddhFixedURerandomize`. -/
noncomputable def thresholdPRFToDDHWord (parties corrupt : F.Desc → List ℕ)
    (A : ThresholdPRFWordAdversary F) : F.DDHDistinguisher := fun n d u v w => do
  let σ ← OracleComp.replicate (corrupt d).length (F.sampleExp (n + (corrupt d).length) d)
  let caller : SimCaller F := ⟨⟨⟨n, d, u, v⟩, w⟩, σ⟩
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (rerandWordHandler F parties corrupt caller))
    (A (prepareAdvInput F parties corrupt caller))).run []
  return res.1

/-! ### Uniform strict-PPT certificates -/

private theorem computableInPolyTime_evalPartialReply {α : Type} {enc : α ↪ List Bool}
    {corrupt : F.Desc → List ℕ}
    (hcorrupt : ComputableInPolyTime corrupt F.encDesc (encList encNat))
    {d : α → F.Desc} {h y : (a : α) → F.Carrier (d a)} {σ : α → List ℕ} {i : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hh : ComputableInPolyTime (fun a => F.encode (d a) (h a)) enc encBits)
    (hy : ComputableInPolyTime (fun a => F.encode (d a) (y a)) enc encBits)
    (hσ : ComputableInPolyTime σ enc (encList encNat))
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun a => evalPartialReply F corrupt (d a) (h a) (y a) (σ a) (i a))
      enc encBits := by
  have _ : ComputableInPolyTime
      (fun a => F.encode (d a) (F.lagrangeCombine (d a) (i a)
        ((0, y a) :: ((corrupt (d a)).zip (σ a)).map fun lc =>
          (lc.1, (lc.2 : ZMod (F.order (d a))) • h a))))
      enc encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_lagrangeCombine hd hi
      ((by realize_ppt : ComputableInPolyTime
          (fun a => (0, F.encode (d a) (y a)) :: ((corrupt (d a)).zip (σ a)).map fun lc =>
            (lc.1, F.smul (d a, lc.2, F.encode (d a) (h a))))
          enc (encList (encProd encNat encBits))).of_enc_eq fun a => by
        simp [List.map_map, Function.comp_def, F.smul_encode])
  realize_ppt [evalPartialReply]

private theorem computableInPolyTime_prepareAdvInput
    {parties corrupt : F.Desc → List ℕ}
    (hparties : ComputableInPolyTime parties F.encDesc (encList encNat))
    (hcorrupt : ComputableInPolyTime corrupt F.encDesc (encList encNat)) :
    ComputableInPolyTime (prepareAdvInput F parties corrupt)
      (encSimCaller F) (encThresholdPRFWordInput F) := by
  have _ := computableInPolyTime_evalPartialReply F (enc := encProd (encSimCaller F) encNat)
    hcorrupt (d := fun p => p.1.ddh.groupParameters) (by realize_ppt)
    (PrimeOrderGroupFamily.computableInPolyTime_encode_generator (by realize_ppt))
    (y := fun p => p.1.ddh.leftPublic) (by realize_ppt)
    (σ := fun p => p.1.corruptShares) (by realize_ppt) (i := fun p => p.2) (by realize_ppt)
  have _ := F.computableInPolyTime_order
  realize_ppt [prepareAdvInput, buildVerificationKeys]

private theorem computableInPolyTime_encode_ddhRerand :
    ComputableInPolyTime
      (fun p : F.DDHInput × RerandPair =>
        (F.encode p.1.groupParameters (F.ddhFixedURerandomize p.1.groupParameters p.1.leftPublic
            p.1.rightPublic p.1.candidateShared p.2.s p.2.t).1,
         F.encode p.1.groupParameters (F.ddhFixedURerandomize p.1.groupParameters p.1.leftPublic
            p.1.rightPublic p.1.candidateShared p.2.s p.2.t).2))
      (encProd F.encDDHInput encRerandPair) (encProd encBits encBits) := by
  realize_ppt

private theorem isPPTOn_sampleNonzeroRerandPair :
    IsPPTOn F.encDDHInput encRerandPair fun x =>
      sampleNonzeroRerandPair F x.secParam x.groupParameters
        x.leftPublic x.rightPublic x.candidateShared := by
  have _ := (F.encDDHInput_secParam_polyTime .id').unary_add'
    ((ComputableInPolyTime.encoding_length F.encDesc).comp
      (F.encDDHInput_groupParameters_polyTime .id'))
  have _ := F.isPPTOn_sampleExp (by realize_ppt : ComputableInPolyTime (fun x : F.DDHInput =>
    2 * (x.secParam + (F.encDesc x.groupParameters).length) + 4) _ encUnary)
    (F.encDDHInput_groupParameters_polyTime .id')
  exact (by realize_ppt [nonzeroRerandAttempt, sampleRerandPair, isNonzeroRerand] :
    IsPPTOn F.encDDHInput encRerandPair fun x => (fun o : Option (Option RerandPair) =>
      (o.getD none).getD ⟨0, 0⟩) <$> OracleComp.retry (fun o => o.isSome = true)
        (nonzeroRerandAttempt F x.secParam x.groupParameters x.leftPublic x.rightPublic
          x.candidateShared) (6 * (x.secParam + (F.encDesc x.groupParameters).length))).congr
    fun x => by
      simp only [sampleNonzeroRerandPair, OracleComp.retrySome, Functor.map_map]
      exact congrArg (ProbComp.eval <| · <$> _) (funext fun | none | some none | some _ => rfl)

private theorem isPPTOn_rerandWordHandler {parties corrupt : F.Desc → List ℕ}
    (hparties : ComputableInPolyTime parties F.encDesc (encList encNat))
    (hcorrupt : ComputableInPolyTime corrupt F.encDesc (encList encNat)) :
    IsPPTOn
      (encHandlerCall (encSimCaller F) (encFinEnum ThresholdPRFOp)
        (encMemoCache encBits encRerandPair))
      (encProd encBits (encMemoCache encBits encRerandPair))
      (fun inp =>
        let (caller, req, cache) := inp
        rerandWordHandler F parties corrupt caller req cache) := by
  have _ : IsPPTOn (encProd F.encDDHInput (encProd encBits (encMemoCache encBits encRerandPair))) _
      (fun p => memoize (fun _ => sampleNonzeroRerandPair F p.1.secParam p.1.groupParameters
        p.1.leftPublic p.1.rightPublic p.1.candidateShared) p.2.1 p.2.2) :=
    IsPPTOn.memoize ((isPPTOn_sampleNonzeroRerandPair F).preprocess (by realize_ppt))
      (by realize_ppt) (by realize_ppt)
  have hddh := computableInPolyTime_encode_ddhRerand F
  have _ := (ComputableInPolyTime.fst encBits encBits).comp' hddh
  have hddhP := hddh.comp (by realize_ppt : ComputableInPolyTime
    (fun p : (SimCaller F × ℕ) × RerandPair => (p.1.1.ddh, p.2))
    (encProd (encProd (encSimCaller F) encNat) encRerandPair) _)
  have _ := computableInPolyTime_evalPartialReply F hcorrupt
    (d := fun p : (SimCaller F × ℕ) × RerandPair => p.1.1.ddh.groupParameters) (by realize_ppt)
    ((ComputableInPolyTime.fst _ _).comp' hddhP) ((ComputableInPolyTime.snd _ _).comp' hddhP)
    (σ := fun p => p.1.1.corruptShares) (by realize_ppt) (i := fun p => p.1.2) (by realize_ppt)
  have _ := F.computableInPolyTime_order
  have _ : ComputableInPolyTime
      (fun p : F.Desc × List Bool => decodePartialQuery (F.order p.1) (parties p.1) p.2)
      (encProd F.encDesc encBits) (encSilentOption (encProd encNat encBits)) :=
    (((PartialDecoder.ofDecoder (Decoder.pair Decoder.nat Decoder.bits)).computable.comp
      (.snd _ _)).optionElimWithInput (body := fun p ix =>
        if decide (1 ≤ ix.1 ∧ ix.1 < F.order p.1) && (parties p.1).contains ix.1 then some ix
        else none) (.const none) (by realize_ppt)).of_enc_eq fun p => by
        cases h : (PartialDecoder.ofDecoder (Decoder.pair Decoder.nat Decoder.bits)).decode p.2 <;>
          simp [decodePartialQuery, h, Option.filter]
  dsimp only [rerandWordHandler]
  realize_ppt [encHandlerCall]

private theorem rerandWordHandler_step_bound (parties corrupt : F.Desc → List ℕ)
    (caller : SimCaller F) (req : ThresholdPRFOp × List Bool)
    (cache : List (List Bool × RerandPair))
    (res : List Bool × List (List Bool × RerandPair))
    (hres : res ∈ (ProbComp.eval (rerandWordHandler F parties corrupt caller req cache)).support) :
    res.2 = cache ∨ ∃ e : List Bool × RerandPair, res.2 = e :: cache ∧
      (encProd encBits encRerandPair e).length ≤
        2 * req.2.length + 3 * (encNat (F.order caller.ddh.groupParameters)).length + 2 := by
  rcases caller with ⟨⟨⟨n, d, u, v⟩, w⟩, σ⟩
  suffices h : res.2 = cache ∨ ∃ x st, x.length ≤ req.2.length ∧ (st, res.2) ∈
      (memoize (fun _ => ProbComp.eval (sampleNonzeroRerandPair F n d u v w)) x cache).support by
    rcases h with h | ⟨x, st, hx, hm⟩
    · exact Or.inl h
    · rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hm with ⟨_, h⟩ | ⟨_, hst, h⟩
      · exact Or.inl h
      · supp_cases hst [sampleNonzeroRerandPair] with ⟨o, ho, rfl⟩
        rcases o with _ | st'
        · have h0 := length_encNat_mono (Nat.zero_le (F.order d))
          exact Or.inr ⟨(x, ⟨0, 0⟩), h, by enc_len [encRerandPair_apply, h0, hx]⟩
        · have hatt := OracleComp.mem_support_eval_retrySome ho
          supp_cases hatt [nonzeroRerandAttempt] with ⟨p, hp, hite⟩
          split_ifs at hite
          cases hite
          supp_cases hp [sampleRerandPair] with ⟨s, hs, t, ht, rfl⟩
          have hs' := length_encNat_mono (F.lt_order_of_mem_support_sampleExp hs).le
          have ht' := length_encNat_mono (F.lt_order_of_mem_support_sampleExp ht).le
          exact Or.inr ⟨(x, ⟨s, t⟩), h, by enc_len [encRerandPair_apply, hs', ht', hx]⟩
  rcases req with ⟨_ | _, payload⟩
  · supp_cases hres [rerandWordHandler, ProbComp.eval_memoize] with ⟨⟨_, _⟩, hm, rfl⟩
    exact Or.inr ⟨payload, _, le_rfl, hm⟩
  · simp only [rerandWordHandler, reduceCtorEq, ↓reduceIte] at hres
    rcases hdec : decodePartialQuery (F.order d) (parties d) payload with _ | ix
    · exact Or.inl (congrArg Prod.snd (by simpa [hdec] using hres))
    · supp_cases hres [hdec, ProbComp.eval_memoize] with ⟨⟨_, _⟩, hm, rfl⟩
      exact Or.inr ⟨ix.2, _, ((decodePartialQuery_eq_some_iff ..).mp hdec).1 ▸ by enc_len, hm⟩

/-- **Uniform strict-PPT certificate for `thresholdPRFToDDHWord`**: whenever `parties` and `corrupt`
are polynomial-time functions of `F.Desc` and `A` is uniform strict oracle-PPT, the DDH
distinguisher `thresholdPRFToDDHWord F parties corrupt A` is uniform strict PPT. -/
theorem isPPT_thresholdPRFToDDHWord {parties corrupt : F.Desc → List ℕ}
    (hparties : ComputableInPolyTime parties F.encDesc (encList encNat))
    (hcorrupt : ComputableInPolyTime corrupt F.encDesc (encList encNat))
    {A : ThresholdPRFWordAdversary F} (hA : A.IsOraclePPT) :
    (thresholdPRFToDDHWord F parties corrupt A).IsPPT := by
  have _ := (F.computableInPolyTime_order.comp (by realize_ppt : ComputableInPolyTime
    (fun p : SimCaller F × List Bool => p.1.ddh.groupParameters)
    (encProd (encSimCaller F) encBits) F.encDesc)).polyBounded_length
  have _ := hA.run_interpret_preprocess_of_cons_le (operationEncoding := encFinEnum ThresholdPRFOp)
    (entryEncoding := encProd encBits encRerandPair) (entryBound := fun caller w =>
      2 * w.length + 3 * (encNat (F.order caller.ddh.groupParameters)).length + 2)
    (computableInPolyTime_prepareAdvInput F hparties hcorrupt)
    (isPPTOn_rerandWordHandler F hparties hcorrupt) (.const []) (by growth_poly)
    (rerandWordHandler_step_bound F parties corrupt)
  have _ := F.isPPTOn_sampleExp (by realize_ppt : ComputableInPolyTime
    (fun x : F.DDHInput => x.secParam + (corrupt x.groupParameters).length) _ encUnary)
    (F.encDDHInput_groupParameters_polyTime .id')
  exact (by realize_ppt : IsPPTOn F.encDDHInput encBool fun x => do
    let σ ← OracleComp.replicate (corrupt x.groupParameters).length
      (F.sampleExp (x.secParam + (corrupt x.groupParameters).length) x.groupParameters)
    let res ← (OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin
      m)) (rerandWordHandler F parties corrupt ⟨x, σ⟩))
      (A (prepareAdvInput F parties corrupt ⟨x, σ⟩))).run []
    return res.1).congr fun ⟨⟨_, _, _, _⟩, _⟩ => rfl

end Reduction

/-! ### Bounded rejection filtering and exact game equivalences -/

section SecurityProof

open Cslib.OracleComp (conditionedSome closeTo_retrySome_conditioned)
open Cslib.ProbComp (eval_map)
open PMF (mem_support_map_iff mem_support_filter_iff)
open Cslib.Crypto.PrimeOrderGroupFamily (ddhFixedURealLaw ddhFixedURandomLaw)
open Cslib.Probability.PMF (filter_map map_congr_on_support toOuterMeasure_ne_top
  toOuterMeasure_toReal_add_compl toOuterMeasure_toReal_pos_iff
  abs_toOuterMeasure_toReal_sub_le_dist dist_filter_le)
open Function (comp_def)
open Function.Embedding (coeFn_mk refl_apply)
open Prod (map_fst map_snd)

variable (F : PrimeOrderGroupFamily)

private noncomputable abbrev shareVals (corrupt : F.Desc → List ℕ) (d : F.Desc) {t : ℕ}
    (k : ZMod (F.order d)) (r : Fin t → ZMod (F.order d)) : List ℕ :=
  (corrupt d).filterMap fun l => (shareAt F d k r l).map ZMod.val

private def nonzeroPairSet (d : F.Desc) : Set (F.Carrier d × F.Carrier d) :=
  {hy | hy.1 ≠ 0 ∧ hy.2 ≠ 0}

private noncomputable def nonzeroDDHPairLaw (d : F.Desc) (α? : Option (ZMod (F.order d))) :
    PMF (F.Carrier d × F.Carrier d) :=
  letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  match α? with
  | some α =>
    (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun (β : (ZMod (F.order d))ˣ) =>
      ((β : ZMod (F.order d)) • F.generator d, (α * (β : ZMod (F.order d))) • F.generator d)
  | none =>
    (PMF.uniformOfFintype ((ZMod (F.order d))ˣ × (ZMod (F.order d))ˣ)).map fun p =>
      ((p.1 : ZMod (F.order d)) • F.generator d, (p.2 : ZMod (F.order d)) • F.generator d)

private theorem closeTo_retrySome_ite_filter {α β : Type} (c : ProbComp α) (p : α → Bool)
    (f : α → β) (E : Set β) (d₀ : α) (fuel : ℕ) {q : ℝ≥0∞}
    (hp : ∀ a, p a = true ↔ f a ∈ E)
    (hE : ∃ b ∈ E, b ∈ ((ProbComp.eval c).map f).support)
    (hfail : ((ProbComp.eval c).map f).toOuterMeasure Eᶜ ≤ q) :
    CloseTo ((ProbComp.eval ((fun o => o.getD d₀) <$>
        OracleComp.retrySome ((fun a => if p a then some a else none) <$> c) fuel)).map f)
      (((ProbComp.eval c).map f).filter E hE) (q ^ fuel) := by
  let g (a : α) : Option α := if p a then some a else none
  obtain ⟨_, hbE, a₀, ha₀, rfl⟩ := hE.imp fun _ h => And.intro h.1 ((mem_support_map_iff ..).1 h.2)
  have hset : g ⁻¹' {o | o.isSome = true} = f ⁻¹' E :=
    Set.ext fun a => by cases h : p a <;> simp [g, h, ← hp a]
  have hnone : ProbComp.eval (g <$> c) none = ((ProbComp.eval c).map f).toOuterMeasure Eᶜ := by
    rw [eval_map, PMF.map_apply, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    exact tsum_congr fun a => by cases h : p a <;> simp [g, h, ← hp a]
  rw [filter_map _ f E hE ⟨a₀, hbE, ha₀⟩, ← map_congr_on_support ((ProbComp.eval c).filter _ _)
    ((f <| ·.getD d₀) ∘ g) f fun a h => by simp [g, (hp a).2 ((mem_support_filter_iff ..).1 h).1]]
  simpa only [conditionedSome, eval_map, PMF.map_comp, comp_def, hset,
    filter_map _ g {o | o.isSome = true} _ ⟨a₀, by simp [g, (hp _).2 hbE], ha₀⟩] using
    (closeTo_retrySome_conditioned (g <$> c) ⟨some a₀, rfl, (eval_map ..).symm ▸
      (mem_support_map_iff ..).2 ⟨a₀, ha₀, ite_eq_left ((hp _).2 hbE)⟩⟩ fuel
      (hnone.trans_le hfail)).map (f <| ·.getD d₀)

private theorem closeTo_sampleNonzeroRerandPair_filter (n : ℕ) (d : F.Desc)
    (u v w : F.Carrier d)
    (hν_mass : (1 / 4 : ℝ) ≤
      ((F.ddhFixedURerandomizeLaw d u v w).toOuterMeasure (nonzeroPairSet F d)).toReal) :
    ∃ hν : ∃ p ∈ nonzeroPairSet F d, p ∈ (F.ddhFixedURerandomizeLaw d u v w).support,
      CloseTo
        ((ProbComp.eval (sampleNonzeroRerandPair F n d u v w)).map fun st =>
          F.ddhFixedURerandomize d u v w st.s st.t)
        ((F.ddhFixedURerandomizeLaw d u v w).filter (nonzeroPairSet F d) hν)
        ((2 / 2 ^ (n + (F.encDesc d).length) : ℝ≥0) : ℝ≥0∞) := by
  classical
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  set M := n + (F.encDesc d).length
  let q := F.order d
  let toZ : RerandPair → ZMod q × ZMod q := fun st => (st.s, st.t)
  let g : ZMod q × ZMod q → _ := fun p => (p.1 • F.generator d + p.2 • v, p.1 • u + p.2 • w)
  let E : Set (ZMod q × ZMod q) := g ⁻¹' nonzeroPairSet F d
  let μz : PMF (ZMod q × ZMod q) := (ProbComp.eval (sampleRerandPair F (2 * M + 4) d)).map toZ
  let νz := PMF.uniformOfFintype (ZMod q × ZMod q)
  have hν_eq : νz.map g = F.ddhFixedURerandomizeLaw d u v w := by
    simp [νz, ← PMF.uniformOfFintype_prod, PrimeOrderGroupFamily.ddhFixedURerandomizeLaw,
      PrimeOrderGroupFamily.ddhFixedURerandomize, g, q, PMF.map, pmf_norm]
  have hνE : (1 / 4 : ℝ) ≤ (νz.toOuterMeasure E).toReal := by
    simpa [E, ← PMF.toOuterMeasure_map_apply g νz, hν_eq] using hν_mass
  have hdist_z : dist μz νz ≤ (2 : ℝ) / 2 ^ (2 * M + 4) := by
    have h1 := (F.closeTo_uniform_sampleExp (2 * M + 4) d).symm
    have h2 := h1.bind fun s _ => h1.map fun t => (s, t)
    rw [← ENNReal.coe_add, ← add_div, one_add_one_eq_two] at h2
    simpa [μz, νz, sampleRerandPair, toZ, q, ← PMF.uniformOfFintype_prod, PMF.map, pmf_norm] using
      Probability.closeTo_coe_iff_dist_le.mp h2
  have hμE : (1 / 8 : ℝ) ≤ (μz.toOuterMeasure E).toReal := by
    have h16 : (16 : ℝ) ≤ 2 ^ (2 * M + 4) := by
      exact_mod_cast (show 2 ^ 4 ≤ 2 ^ (2 * M + 4) from
        Nat.pow_le_pow_right (by norm_num) (by omega))
    have hδ8 : (2 : ℝ) / 2 ^ (2 * M + 4) ≤ 1 / 8 :=
      (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by linarith)
    linarith [(neg_le_abs _).trans (abs_toOuterMeasure_toReal_sub_le_dist μz νz E)]
  have hμz := (toOuterMeasure_toReal_pos_iff μz E).1 (by linarith)
  have hνz := (toOuterMeasure_toReal_pos_iff νz E).1 (by linarith)
  have ⟨p, hp, hps⟩ := hνz
  have hν : ∃ p ∈ nonzeroPairSet F d, p ∈ (F.ddhFixedURerandomizeLaw d u v w).support :=
    hν_eq ▸ ⟨g p, hp, (PMF.mem_support_map_iff ..).2 ⟨p, hps, rfl⟩⟩
  refine ⟨hν, ?_⟩
  have hstep1 : CloseTo ((ProbComp.eval (sampleNonzeroRerandPair F n d u v w)).map toZ)
      (μz.filter E hμz) ((1 / 2 ^ M : ℝ≥0) : ℝ≥0∞) := by
    refine (closeTo_retrySome_ite_filter (sampleRerandPair F (2 * M + 4) d)
      (isNonzeroRerand F d u v w) toZ E ⟨0, 0⟩ (6 * M) (q := ((7 / 8 : ℝ≥0) : ℝ≥0∞))
      (fun st => by simp [isNonzeroRerand, E, nonzeroPairSet, g, toZ, q,
        PrimeOrderGroupFamily.ddhFixedURerandomize, (F.encode_injective d).eq_iff]) hμz ?_).mono ?_
    · rw [← ENNReal.ofReal_toReal (toOuterMeasure_ne_top μz Eᶜ), ← ENNReal.ofReal_coe_nnreal]
      have h78 : ((7 / 8 : ℝ≥0) : ℝ) = 7 / 8 := by norm_num
      exact ENNReal.ofReal_le_ofReal (by linarith [toOuterMeasure_toReal_add_compl μz E])
    · rw [← ENNReal.coe_pow, ENNReal.coe_le_coe, pow_mul, ← one_div_pow]
      exact pow_le_pow_left₀ zero_le (by exact_mod_cast (by norm_num : (7 / 8 : ℝ) ^ 6 ≤ 1 / 2)) M
  have hstep2 : CloseTo (μz.filter E hμz) (νz.filter E hνz) ((1 / 2 ^ M : ℝ≥0) : ℝ≥0∞) := by
    refine Probability.closeTo_coe_iff_dist_le.mpr <| ((dist_filter_le μz νz E hμz hνz).trans
      (div_le_div₀ (by positivity) hdist_z (by norm_num) hνE)).trans ?_
    push_cast
    rw [show 2 * M + 4 = M + M + 4 by omega, pow_add, pow_add, div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (1 : ℝ) ≤ 2 ^ M by exact_mod_cast Nat.one_le_two_pow,
      show (0 : ℝ) < 2 ^ M by positivity]
  have htot := (hstep1.trans hstep2).map g
  rw [PMF.map_comp, ← filter_map νz g (nonzeroPairSet F d) (hν_eq ▸ hν) hνz,
    ← ENNReal.coe_add, ← add_div, one_add_one_eq_two] at htot
  simpa only [hν_eq, comp_def, g, toZ, q, PrimeOrderGroupFamily.ddhFixedURerandomize] using htot

private theorem filter_uniformOfFintype_map_of_emb {ι κ α : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] (e : κ ↪ ι) (φ : ι → α) (A : Set α) (L : PMF α)
    (hlaw : L = (PMF.uniformOfFintype ι).map φ)
    (hpre : φ ⁻¹' A = Set.range e) (hcard : Fintype.card ι ≤ 4 * Fintype.card κ) :
    (1 / 4 : ℝ) ≤ (L.toOuterMeasure A).toReal ∧
    ∀ hν, L.filter A hν = (PMF.uniformOfFintype κ).map (φ ∘ e) := by
  classical
  subst hlaw
  have hmass : (PMF.uniformOfFintype ι).toOuterMeasure (φ ⁻¹' A) =
      (Fintype.card κ : ℝ≥0∞) / Fintype.card ι := by
    rw [hpre, PMF.toOuterMeasure_apply, tsum_fintype]
    simp only [Set.indicator_apply, PMF.uniformOfFintype_apply, ← Finset.sum_filter]
    rw [show (Finset.univ.filter fun i : ι => i ∈ Set.range e) = Finset.univ.map e from
      Finset.ext fun i => by simp [Finset.mem_map], Finset.sum_const, Finset.card_map,
      Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]
  refine ⟨?_, fun hν => ?_⟩
  · rw [PMF.toOuterMeasure_map_apply, hmass, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, div_le_div_iff₀ (by norm_num) (by positivity)]
    rw [one_mul, mul_comm]
    exact_mod_cast hcard
  · have hgood : ∃ i ∈ φ ⁻¹' A, i ∈ (PMF.uniformOfFintype ι).support :=
      ⟨e (Classical.arbitrary κ), hpre ▸ ⟨_, rfl⟩, PMF.mem_support_uniformOfFintype _⟩
    rw [filter_map _ φ A hν hgood, ← PMF.map_comp]
    refine congrArg (PMF.map φ) (PMF.ext fun i => ?_)
    have hN0 : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply, hmass, hpre,
      div_eq_mul_inv, ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr hN0))
        (Or.inr (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))), inv_inv]
    by_cases hi : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := hi
      rw [Set.indicator_of_mem (show e k ∈ Set.range e from ⟨k, rfl⟩), PMF.uniformOfFintype_apply,
        mul_left_comm, ENNReal.inv_mul_cancel hN0 (ENNReal.natCast_ne_top _), mul_one,
        PMF.map_apply_of_injective _ e.injective, PMF.uniformOfFintype_apply]
    · rw [Set.indicator_of_notMem hi, zero_mul]
      exact ((PMF.apply_eq_zero_iff ..).2 fun h =>
        let ⟨k, _, hk⟩ := (PMF.mem_support_map_iff ..).1 h; hi ⟨k, hk⟩).symm

private theorem card_zmod_le_four_units (d : F.Desc) [Fact (F.order d).Prime] :
    Fintype.card (ZMod (F.order d)) ≤ 4 * Fintype.card (ZMod (F.order d))ˣ ∧
    Fintype.card (ZMod (F.order d) × ZMod (F.order d)) ≤
      4 * Fintype.card ((ZMod (F.order d))ˣ × (ZMod (F.order d))ˣ) := by
  have h2 : Fintype.card (ZMod (F.order d)) ≤ 2 * Fintype.card (ZMod (F.order d))ˣ := by
    rw [Fintype.card_units, ZMod.card]
    have := (F.prime_order d).two_le
    omega
  refine ⟨by omega, ?_⟩
  rw [Fintype.card_prod, Fintype.card_prod]
  nlinarith

private theorem closeTo_nonzeroRerand_real (n : ℕ) (d : F.Desc) [Fact (F.order d).Prime]
    {α : ZMod (F.order d)} (hα : α ≠ 0) (β : ZMod (F.order d)) :
    CloseTo
      ((ProbComp.eval (sampleNonzeroRerandPair F n d (α • F.generator d) (β • F.generator d)
        ((α * β) • F.generator d))).map fun st =>
          F.ddhFixedURerandomize d (α • F.generator d) (β • F.generator d)
            ((α * β) • F.generator d) st.s st.t)
      (nonzeroDDHPairLaw F d (some α)) ((2 / 2 ^ (n + (F.encDesc d).length) : ℝ≥0) : ℝ≥0∞) := by
  let g := F.generator d
  have h := filter_uniformOfFintype_map_of_emb ⟨Units.val, Units.val_injective⟩
    (fun γ : ZMod (F.order d) => (γ • g, (α * γ) • g)) (nonzeroPairSet F d)
    (F.ddhFixedURerandomizeLaw d (α • g) (β • g) ((α * β) • g))
    (by simp [F.ddhFixedURerandomizeLaw_real, ddhFixedURealLaw, g, PMF.map, pmf_norm])
    (Set.ext fun γ => by
      simp [g, nonzeroPairSet, F.generator_ne_zero d, hα, ← isUnit_iff_ne_zero, IsUnit])
    (card_zmod_le_four_units F d).1
  obtain ⟨_, hcl⟩ := closeTo_sampleNonzeroRerandPair_filter F n d (α • g) (β • g) ((α * β) • g) h.1
  simpa only [h.2, nonzeroDDHPairLaw, g, comp_def, coeFn_mk] using hcl

private theorem closeTo_nonzeroRerand_random (n : ℕ) (d : F.Desc) [Fact (F.order d).Prime]
    {α β γ : ZMod (F.order d)} (hγ : γ ≠ α * β) :
    CloseTo
      ((ProbComp.eval (sampleNonzeroRerandPair F n d (α • F.generator d) (β • F.generator d)
        (γ • F.generator d))).map fun st =>
          F.ddhFixedURerandomize d (α • F.generator d) (β • F.generator d)
            (γ • F.generator d) st.s st.t)
      (nonzeroDDHPairLaw F d none) ((2 / 2 ^ (n + (F.encDesc d).length) : ℝ≥0) : ℝ≥0∞) := by
  let g := F.generator d
  have h := filter_uniformOfFintype_map_of_emb
    ⟨Prod.map Units.val Units.val, Units.val_injective.prodMap Units.val_injective⟩
    (fun p : ZMod (F.order d) × ZMod (F.order d) => (p.1 • g, p.2 • g)) (nonzeroPairSet F d)
    (F.ddhFixedURerandomizeLaw d (α • g) (β • g) (γ • g))
    (by simp [F.ddhFixedURerandomizeLaw_random d hγ, ddhFixedURandomLaw,
      ← PMF.uniformOfFintype_prod, g, PMF.map, pmf_norm])
    (Set.ext fun ⟨a, b⟩ => by
      simp [g, nonzeroPairSet, F.generator_ne_zero d, ← isUnit_iff_ne_zero, IsUnit])
    (card_zmod_le_four_units F d).2
  obtain ⟨_, hcl⟩ := closeTo_sampleNonzeroRerandPair_filter F n d (α • g) (β • g) (γ • g) h.1
  simpa only [h.2, nonzeroDDHPairLaw, g, comp_def, coeFn_mk, map_fst, map_snd] using hcl

private noncomputable def dealingInput (parties corrupt : F.Desc → List ℕ) (n : ℕ) (d : F.Desc)
    {t : ℕ} (k : ZMod (F.order d)) (r : Fin t → ZMod (F.order d)) : ThresholdPRFWordInput F where
  secParam := n
  groupParameters := d
  corruptShares := (corrupt d).filterMap fun l => (shareAt F d k r l).map ZMod.val
  verificationKeys := (parties d).filterMap fun i =>
    (shareAt F d k r i).map fun s => F.encode d (s • F.generator d)

private noncomputable def realGameAt (parties corrupt : F.Desc → List ℕ)
    (A : ThresholdPRFWordAdversary F) (n : ℕ) (d : F.Desc) {t : ℕ}
    (k : ZMod (F.order d)) (r : Fin t → ZMod (F.order d)) : Game :=
  (ProbOracleComp.runWith (thresholdPRFRealOracle F d (parties d) k r)
    (A (dealingInput F parties corrupt n d k r)) []).map Prod.fst

private noncomputable def idealGameAt (parties corrupt : F.Desc → List ℕ)
    (A : ThresholdPRFWordAdversary F) (n : ℕ) (d : F.Desc) {t : ℕ}
    (k : ZMod (F.order d)) (r : Fin t → ZMod (F.order d)) : Game :=
  let validCorrupt := (corrupt d).filter fun l => decide (1 ≤ l ∧ l < F.order d)
  let inp := dealingInput F parties corrupt n d k r
  (ProbOracleComp.runWith
    (thresholdPRFPairSimOracle F d (parties d) validCorrupt inp.corruptShares
      (nonzeroDDHPairLaw F d none)) (A inp) []).map Prod.fst

private noncomputable def pairSimGameAt (parties corrupt : F.Desc → List ℕ)
    (A : ThresholdPRFWordAdversary F) (n : ℕ) (d : F.Desc) (u v w : F.Carrier d)
    (pairLaw : PMF (F.Carrier d × F.Carrier d)) : Game :=
  (PMF.uniformOfFintype (Fin (corrupt d).length → ZMod (F.order d))).bind fun σ =>
    let σList := List.ofFn fun j => (σ j).val
    (ProbOracleComp.runWith
      (thresholdPRFPairSimOracle F d (parties d) (corrupt d) σList pairLaw)
      (A (prepareAdvInput F parties corrupt ⟨⟨⟨n, d, u, v⟩, w⟩, σList⟩)) []).map Prod.fst

private theorem filterMap_shareAt_valid (d : F.Desc) {t : ℕ} (k : ZMod (F.order d))
    (r : Fin t → ZMod (F.order d)) {nodes : List ℕ}
    (hvalid : ∀ x ∈ nodes, 1 ≤ x ∧ x < F.order d) :
    (nodes.filterMap fun l => (shareAt F d k r l).map ZMod.val) =
      nodes.map fun l => (rawShareAt F d k r l).val := by
  induction nodes with
  | nil => rfl
  | cons a tl ih =>
    have ha := hvalid a List.mem_cons_self
    simp only [List.filterMap_cons, shareAt_of_valid F d k r ha, Option.map_some, List.map_cons,
      rawShareAt]
    exact congrArg _ (ih fun x hx => hvalid x (List.mem_cons_of_mem a hx))

private theorem filterMap_shareAt_vk (d : F.Desc) {t : ℕ} (k : ZMod (F.order d))
    (r : Fin t → ZMod (F.order d)) (parties : List ℕ) :
    (parties.filterMap fun i =>
        (shareAt F d k r i).map fun s => F.encode d (s • F.generator d)) =
      (parties.filter fun i => decide (1 ≤ i ∧ i < F.order d)).map fun i =>
        F.encode d (rawShareAt F d k r i • F.generator d) := by
  induction parties with
  | nil => rfl
  | cons a tl ih =>
    by_cases ha : 1 ≤ a ∧ a < F.order d
    · rw [List.filterMap_cons, List.filter_cons, shareAt_of_valid F d k r ha, Option.map_some, ih]
      simp only [ha]
      rfl
    · rw [List.filterMap_cons, List.filter_cons, shareAt_eq_none_of_not_valid F d k r ha,
        Option.map_none, ih]
      simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem list_ofFn_evalCorrupt_eq (d : F.Desc) {nodes : List ℕ}
    (hvalid : ∀ x ∈ nodes, 1 ≤ x ∧ x < F.order d)
    (α : ZMod (F.order d)) (r : Fin nodes.length → ZMod (F.order d)) :
    (List.ofFn fun j => (evalCorrupt F d nodes α r j).val) =
      nodes.filterMap fun l => (shareAt F d α r l).map ZMod.val := by
  rw [filterMap_shareAt_valid F d α r hvalid]
  exact List.ext_getElem (by simp) fun _ _ _ => by simp [evalCorrupt]

private theorem evalPartialReply_evalCorrupt (corrupt : F.Desc → List ℕ) (d : F.Desc)
    (hcv : ∀ x ∈ corrupt d, 1 ≤ x ∧ x < F.order d) (hcn : (corrupt d).Nodup)
    (α : ZMod (F.order d)) (r : Fin (corrupt d).length → ZMod (F.order d))
    (h : F.Carrier d) (i : ℕ) :
    (if F.encode d h == F.encode d 0 then F.encode d 0
      else F.encode d (F.lagrangeCombine d i ((0, α • h) :: ((corrupt d).zip
        ((corrupt d).filterMap fun l => (shareAt F d α r l).map ZMod.val)).map fun lc =>
          (lc.1, (lc.2 : ZMod (F.order d)) • h)))) =
      F.encode d (rawShareAt F d α r i • h) := by
  obtain ⟨hnz, hnodup⟩ := validNodes_cast_nz_nodup F d hcv hcn
  rw [← list_ofFn_evalCorrupt_eq F d hcv α r, zip_ofFn_evalCorrupt,
    lagrangeCombine_rawShareAt_eq F d hnz hnodup]
  simp only [beq_iff_eq, (F.encode_injective d).eq_iff]
  split_ifs with h0 <;> simp [h0]

private theorem realOracle_map_eq_pairSim (d : F.Desc) [Fact (F.order d).Prime]
    (parties : List ℕ) (corrupt : F.Desc → List ℕ)
    (hcv : ∀ x ∈ corrupt d, 1 ≤ x ∧ x < F.order d) (hcn : (corrupt d).Nodup)
    (α : ZMod (F.order d)) (r : Fin (corrupt d).length → ZMod (F.order d))
    (req : ThresholdPRFOp × List Bool) (cache : List (List Bool × F.Carrier d)) :
    (thresholdPRFRealOracle F d parties α r req cache).map
        (fun z => (z.1, z.2.map fun e => (e.1, (e.2, α • e.2)))) =
      thresholdPRFPairSimOracle F d parties (corrupt d)
        ((corrupt d).filterMap fun l => (shareAt F d α r l).map ZMod.val)
        (nonzeroDDHPairLaw F d (some α))
        req (cache.map fun e => (e.1, (e.2, α • e.2))) := by
  have hm (x) := Cslib.memoize_map (.refl _) (fun h : F.Carrier d => (h, α • h))
    (fun _ => (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map (·.val • F.generator d))
    (fun _ => nonzeroDDHPairLaw F d (some α))
    (fun _ => by simp only [nonzeroDDHPairLaw, PMF.map, pmf_norm, smul_smul]) x cache
  rcases req with ⟨_ | _, payload⟩
  · simpa only [thresholdPRFRealOracle, thresholdPRFPairSimOracle, refl_apply, PMF.map, pmf_norm]
      using congrArg (PMF.map fun (hy, c) => (F.encode d hy.1, c)) (hm payload)
  · rcases hdec : decodePartialQuery (F.order d) parties payload with _ | ix
    · simp [thresholdPRFRealOracle, thresholdPRFPairSimOracle, hdec]
    · have ⟨_, h1, hlt, _⟩ := (decodePartialQuery_eq_some_iff ..).mp hdec
      simpa only [thresholdPRFRealOracle, thresholdPRFPairSimOracle, hdec, refl_apply, PMF.map,
        shareAt_of_valid F d α r ⟨h1, hlt⟩, evalPartialReply, rawShareAt, pmf_norm,
        evalPartialReply_evalCorrupt F corrupt d hcv hcn α r] using congrArg (PMF.map fun p =>
        (evalPartialReply F corrupt d p.1.1 p.1.2 (shareVals F corrupt d α r) ix.1, p.2)) (hm ix.2)

private theorem pairSimGameAt_eq_dealingInput (parties corrupt : F.Desc → List ℕ)
    (A : ThresholdPRFWordAdversary F) {n : ℕ} {d : F.Desc}
    (hcv : ∀ x ∈ corrupt d, 1 ≤ x ∧ x < F.order d) (hcn : (corrupt d).Nodup)
    {α : ZMod (F.order d)} {v w : F.Carrier d} {pairLaw : PMF (F.Carrier d × F.Carrier d)} :
    pairSimGameAt F parties corrupt A n d (α • F.generator d) v w pairLaw =
      (PMF.uniformOfFintype (Fin (corrupt d).length → ZMod (F.order d))).bind fun r =>
        let validCorrupt := (corrupt d).filter fun l => decide (1 ≤ l ∧ l < F.order d)
        let inp := dealingInput F parties corrupt n d α r
        (ProbOracleComp.runWith
          (thresholdPRFPairSimOracle F d (parties d) validCorrupt inp.corruptShares pairLaw)
          (A inp) []).map Prod.fst := by
  obtain ⟨hnz, hnodup⟩ := validNodes_cast_nz_nodup F d hcv hcn
  have hvc : (corrupt d).filter (fun l => decide (1 ≤ l ∧ l < F.order d)) = corrupt d :=
    List.filter_eq_self.mpr fun l hl => decide_eq_true (hcv l hl)
  dsimp only [pairSimGameAt]
  conv_lhs => rw [← uniformOfFintype_map_evalCorrupt F d hnz hnodup α]
  rw [PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  have hσ := list_ofFn_evalCorrupt_eq F d hcv α r
  have heq : prepareAdvInput F parties corrupt
      ⟨⟨⟨n, d, α • F.generator d, v⟩, w⟩,
        List.ofFn fun j => (evalCorrupt F d (corrupt d) α r j).val⟩ =
      dealingInput F parties corrupt n d α r := by
    simp only [prepareAdvInput, dealingInput, buildVerificationKeys, evalPartialReply, hσ,
      evalPartialReply_evalCorrupt F corrupt d hcv hcn α r,
      filterMap_shareAt_vk F d α r (parties d)]
  simp only [Function.comp_def, hvc]
  rw [heq, hσ]
  rfl

private theorem closeTo_rerandWordHandler_step (parties corrupt : F.Desc → List ℕ)
    (caller : SimCaller F) (pairLaw : PMF (F.Carrier caller.ddh.groupParameters ×
      F.Carrier caller.ddh.groupParameters))
    (hpair : CloseTo
      ((ProbComp.eval (sampleNonzeroRerandPair F caller.ddh.secParam caller.ddh.groupParameters
        caller.ddh.leftPublic caller.ddh.rightPublic caller.ddh.candidateShared)).map fun st =>
          F.ddhFixedURerandomize caller.ddh.groupParameters caller.ddh.leftPublic
            caller.ddh.rightPublic caller.ddh.candidateShared st.s st.t)
      pairLaw ((2 / 2 ^ (caller.ddh.secParam + (F.encDesc caller.ddh.groupParameters).length) :
        ℝ≥0) : ℝ≥0∞))
    (req : ThresholdPRFOp × List Bool) (cache : List (List Bool × RerandPair)) :
    let d := caller.ddh.groupParameters
    let mapCache := List.map fun e : List Bool × RerandPair =>
      (e.1, F.ddhFixedURerandomize d caller.ddh.leftPublic caller.ddh.rightPublic
        caller.ddh.candidateShared e.2.s e.2.t)
    CloseTo
      ((ProbComp.eval (rerandWordHandler F parties corrupt caller req cache)).map fun z =>
        (z.1, mapCache z.2))
      (thresholdPRFPairSimOracle F d (parties d) (corrupt d) caller.corruptShares pairLaw req
        (mapCache cache))
      ((2 / 2 ^ (caller.ddh.secParam + (F.encDesc d).length) : ℝ≥0) : ℝ≥0∞) := by
  intro d mapCache
  have hmemo (x : List Bool) : CloseTo
      ((ProbComp.eval (memoize (fun _ => sampleNonzeroRerandPair F caller.ddh.secParam d
          caller.ddh.leftPublic caller.ddh.rightPublic caller.ddh.candidateShared) x cache)).map
        fun z => (F.ddhFixedURerandomize d caller.ddh.leftPublic caller.ddh.rightPublic
          caller.ddh.candidateShared z.1.s z.1.t, mapCache z.2))
      (memoize (fun _ => pairLaw) x (mapCache cache))
      ((2 / 2 ^ (caller.ddh.secParam + (F.encDesc d).length) : ℝ≥0) : ℝ≥0∞) := by
    dsimp only [mapCache]
    rw [ProbComp.eval_memoize, Cslib.memoize, Cslib.memoize,
      List.lookup_map_snd cache (fun st : RerandPair => F.ddhFixedURerandomize d
        caller.ddh.leftPublic caller.ddh.rightPublic caller.ddh.candidateShared st.s st.t)]
    cases cache.lookup x with
    | some _ => simpa only [Option.map_some, pmf_norm] using (CloseTo.refl _).mono zero_le
    | none => simpa only [Option.map_none, List.map_cons, PMF.map, pmf_norm] using
        hpair.map fun hy => (hy, (x, hy) :: mapCache cache)
  rcases req with ⟨_ | _, payload⟩
  · simpa only [rerandWordHandler, thresholdPRFPairSimOracle, ↓reduceIte, PMF.map, pmf_norm] using
      (hmemo payload).map fun (hy, c) => (F.encode d hy.1, c)
  · simp only [rerandWordHandler, thresholdPRFPairSimOracle, reduceCtorEq, ↓reduceIte]
    cases decodePartialQuery (F.order d) (parties d) payload with
    | none => simpa only [pmf_norm] using (CloseTo.refl _).mono zero_le
    | some ix =>
      simpa only [evalPartialReply, PMF.map, pmf_norm] using (hmemo ix.2).map fun p =>
        (evalPartialReply F corrupt d p.1.1 p.1.2 caller.corruptShares ix.1, p.2)

private theorem advantage_toDDH_pairSim_le
    (parties corrupt : F.Desc → List ℕ) (A : ThresholdPRFWordAdversary F)
    {n : ℕ} {d : F.Desc} {u v w : F.Carrier d} {pairLaw : PMF (F.Carrier d × F.Carrier d)}
    (hpair : CloseTo
      ((ProbComp.eval (sampleNonzeroRerandPair F n d u v w)).map fun st =>
        F.ddhFixedURerandomize d u v w st.s st.t)
      pairLaw ((2 / 2 ^ (n + (F.encDesc d).length) : ℝ≥0) : ℝ≥0∞))
    {Q : ℕ} {ε : ℝ≥0}
    (hQ : ∀ inp : ThresholdPRFWordInput F, inp.secParam = n → inp.groupParameters = d →
      inp.corruptShares.length = (corrupt d).length →
      (∀ c ∈ inp.corruptShares, c < F.order d) →
      inp.verificationKeys.length ≤ (parties d).length →
      (∀ vk ∈ inp.verificationKeys, vk ∈ Set.range (F.encode d)) →
      ProbOracleComp.IsQueryBounded (A inp) Q)
    (hε : (2 * (Q : ℝ≥0)) / 2 ^ (n + (F.encDesc d).length) ≤ ε) :
    Game.advantage
      (ProbComp.eval (thresholdPRFToDDHWord F parties corrupt A n d u v w))
      (pairSimGameAt F parties corrupt A n d u v w pairLaw) ≤ 1 / 2 ^ n + ε := by
  let exactCont (σ : List ℕ) : Game :=
    (ProbOracleComp.runWith
      (thresholdPRFPairSimOracle F d (parties d) (corrupt d) σ pairLaw)
      (A (prepareAdvInput F parties corrupt ⟨⟨⟨n, d, u, v⟩, w⟩, σ⟩)) []).map Prod.fst
  have h1 : Game.advantage (ProbComp.eval (thresholdPRFToDDHWord F parties corrupt A n d u v w))
      ((ProbComp.eval (OracleComp.replicate (corrupt d).length
        (F.sampleExp (n + (corrupt d).length) d))).bind exactCont) ≤ ε := by
    simp only [thresholdPRFToDDHWord, ProbOracleComp.eval_run_interpret_eq_runWith, pmf_norm]
    peel_binds σ
    have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    rw [PrimeOrderGroupFamily.sampleExp,
      ← ProbComp.sampleModIndex_eq_sampleModNat _ (F.prime_order d).pos] at σ_mem
    obtain ⟨v', rfl⟩ := ProbComp.exists_vector_of_mem_support_replicate_sampleModIndex σ_mem
    let cal : SimCaller F := ⟨⟨⟨n, d, u, v⟩, w⟩, List.ofFn fun j => (v' j).val⟩
    have hrun := ProbOracleComp.closeTo_runWith_map_of_isQueryBounded _ _ _ _
      (closeTo_rerandWordHandler_step F parties corrupt cal pairLaw hpair)
      (hQ (prepareAdvInput F parties corrupt cal) rfl rfl List.length_ofFn
        (fun _ hc => let ⟨j, hj⟩ := List.mem_ofFn.mp hc; hj ▸ ZMod.val_lt (v' j))
        (by simp [prepareAdvInput, buildVerificationKeys, cal, List.length_filter_le])
        fun _ hvk => by
          simp only [prepareAdvInput, buildVerificationKeys, evalPartialReply, List.mem_map] at hvk
          rcases hvk with ⟨_, _, rfl⟩
          split_ifs <;> exact ⟨_, rfl⟩) []
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← mul_div_assoc, mul_comm (Q : ℝ≥0)] at hrun
    have hadv := (Game.advantage_map_le_of_closeTo hrun Prod.fst).trans hε
    simpa only [exactCont, cal, PMF.map_comp, PMF.map, Function.comp_def, List.map_nil,
      pmf_norm] using hadv
  rw [add_comm]
  refine (Game.advantage_triangle _ _ _).trans (add_le_add h1 ?_)
  simpa only [pairSimGameAt, exactCont, PMF.bind_map, Function.comp_def] using
    Game.advantage_bind_le_of_closeTo (F.closeTo_replicate_sampleExp n (corrupt d).length d)
      exactCont

private theorem advantage_setup_four_point (setup : PMF F.Desc) (c₁ c₂ : ℝ≥0) (k₁ k₂ : ℕ)
    {g₁ g₂ g₃ g₄ : F.Desc → Game}
    (h : ∀ d ∈ setup.support, Game.advantage (g₁ d) (g₂ d) ≤ c₁ + k₁ * (F.order d : ℝ≥0)⁻¹ ∧
      Game.advantage (g₃ d) (g₄ d) ≤ c₂ + k₂ * (F.order d : ℝ≥0)⁻¹) :
    Game.advantage (setup.bind g₁) (setup.bind g₄) ≤
      Game.advantage (setup.bind g₂) (setup.bind g₃) +
      ((k₁ + k₂ : ℕ) : ℝ≥0) * (∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + c₁ + c₂ := by
  have h1 := F.advantage_bind_le_add_mul_expected_inv_order setup c₁ k₁ g₁ g₂ fun d hd => (h d hd).1
  have h2 := F.advantage_bind_le_add_mul_expected_inv_order setup c₂ k₂ g₃ g₄ fun d hd => (h d hd).2
  push_cast
  game_trans using [h1, le_rfl, h2]

/-- Concrete per-parameter advantage reduction bound for `thresholdPRFWordRealGame` vs.
`thresholdPRFWordIdealGame` against `thresholdPRFToDDHWord`, given a per-group query budget `Q d`
whose per-query rerandomization error `(2 * Q d) / 2 ^ (n + |d|)` is bounded by `ε`. -/
theorem advantage_thresholdPRFWordRealGame_idealGame_le (setup : ℕ → PMF F.Desc)
    (parties : F.Desc → List ℕ) (threshold : F.Desc → ℕ) (corrupt : F.Desc → List ℕ)
    (A : ThresholdPRFWordAdversary F) (n : ℕ) (Q : F.Desc → ℕ) (ε : ℝ≥0)
    (hvalid : ∀ d ∈ (setup n).support,
      (corrupt d).length = threshold d ∧
      (∀ x ∈ corrupt d, 1 ≤ x ∧ x < F.order d) ∧
      (corrupt d).Nodup)
    (hQ : ∀ d ∈ (setup n).support, ∀ inp : ThresholdPRFWordInput F,
      inp.secParam = n → inp.groupParameters = d →
      inp.corruptShares.length = (corrupt d).length →
      (∀ c ∈ inp.corruptShares, c < F.order d) →
      inp.verificationKeys.length ≤ (parties d).length →
      (∀ vk ∈ inp.verificationKeys, vk ∈ Set.range (F.encode d)) →
      ProbOracleComp.IsQueryBounded (A inp) (Q d))
    (hε : ∀ d ∈ (setup n).support, (2 * (Q d : ℝ≥0)) / 2 ^ (n + (F.encDesc d).length) ≤ ε) :
    Game.advantage
        (thresholdPRFWordRealGame F setup parties threshold corrupt A n)
        (thresholdPRFWordIdealGame F setup parties threshold corrupt A n) ≤
      Game.advantage
        (F.ddhRealGame setup (thresholdPRFToDDHWord F parties corrupt A) n)
        (F.ddhRandomGame setup (thresholdPRFToDDHWord F parties corrupt A) n) +
      5 * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
      2 / 2 ^ n + 2 * ε := by
  let D := thresholdPRFToDDHWord F parties corrupt A
  rw [thresholdPRFWordRealGame, thresholdPRFWordIdealGame, PrimeOrderGroupFamily.ddhRealGame_eq,
    PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup, Game.withSetup]
  refine (advantage_setup_four_point F (setup n) (1 / 2 ^ n + ε) (1 / 2 ^ n + ε) 2 3
    fun d hd => ?_).trans_eq (by ring)
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  obtain ⟨hlen, hcv, hcn⟩ := hvalid d hd
  rw [← hlen]
  let g := F.generator d
  let U := PMF.uniformOfFintype (ZMod (F.order d))
  let R := PMF.uniformOfFintype (Fin (corrupt d).length → ZMod (F.order d))
  let run (α β γ : ZMod (F.order d)) := ProbComp.eval (D n d (α • g) (β • g) (γ • g))
  refine ⟨?_, ?_⟩
  · simp only [ddhRealExperiment, ProbComp.eval_uniform, pmf_norm]
    refine (Game.advantage_triangle _ ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun k =>
      U.bind fun β => run k β (k * β)) _).trans ((add_le_add (b := (F.order d : ℝ≥0)⁻¹ +
      (1 / 2 ^ n + ε)) ?_ (F.advantage_bind_uniform_units_le d fun α =>
      U.bind fun β => run α β (α * β))).trans_eq (by ring))
    peel_binds k
    rw [← PMF.bind_const U ((uniformNondegenerateTail (F.order d) _).bind _)]
    peel_binds β
    have hRG : Game.advantage (run k β (k * β)) (R.bind (realGameAt F parties corrupt A n d k)) ≤
        1 / 2 ^ n + ε := by
      convert advantage_toDDH_pairSim_le F parties corrupt A
        (closeTo_nonzeroRerand_real F n d k.ne_zero β) (hQ d hd) (hε d hd) using 2
      rw [pairSimGameAt_eq_dealingInput F parties corrupt A hcv hcn]
      exact congrArg (PMF.bind R) (funext fun r => by
        simpa only [realGameAt, dealingInput, PMF.map_comp, comp_def, List.map_nil,
          List.filter_eq_self.mpr fun l hl => decide_eq_true (hcv l hl)] using
          congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_map_state _ _ _
            (realOracle_map_eq_pairSim F d (parties d) corrupt hcv hcn k r) (A _) []))
    game_trans using [advantage_bind_uniformNondegenerateTail_le F .., hRG]
  · let IG (α) := R.bind fun r => idealGameAt F parties corrupt A n d α r
    let mid (α β γ : ZMod (F.order d)) := if γ = α * β then run α β γ else
      pairSimGameAt F parties corrupt A n d (α • g) (β • g) (γ • g) (nonzeroDDHPairLaw F d none)
    simp only [ddhRandomExperiment, ProbComp.eval_uniform, pmf_norm]
    have h12 : Game.advantage (U.bind fun α => U.bind fun β => U.bind (run α β)) (U.bind IG) ≤
        1 / 2 ^ n + ε + (F.order d : ℝ≥0)⁻¹ := by
      peel_binds α
      rw [← PMF.bind_const U (IG α)]
      peel_binds β
      have h1 : Game.advantage (U.bind (run α β)) (U.bind (mid α β)) ≤ 1 / 2 ^ n + ε := by
        peel_binds γ
        exact if hγ : γ = α * β then by simp [mid, hγ] else by
          simpa only [mid, hγ, ↓reduceIte] using advantage_toDDH_pairSim_le F parties corrupt A
            (closeTo_nonzeroRerand_random F n d hγ) (hQ d hd) (hε d hd)
      game_trans using [h1, by
        simpa only [ZMod.card] using Game.advantage_bind_uniformOfFintype_of_ne_le (α * β)
          (mid α β) (IG α) fun γ hγ => by simpa only [mid, IG, idealGameAt, hγ, ↓reduceIte] using
            (pairSimGameAt_eq_dealingInput F parties corrupt A hcv hcn)]
    game_trans using [h12, by
      simpa only [U, R, IG, idealGameAt, dealingInput, nonzeroDDHPairLaw,
        ← PMF.uniformOfFintype_prod, PMF.map, pmf_norm] using
        advantage_bind_nonzeroKeyTail_le F d _ (idealGameAt F parties corrupt A n d)]

/-- Polynomial query bound on `ThresholdPRFWordAdversary.IsOraclePPT` adversaries evaluated on
valid threshold-PRF inputs. -/
theorem exists_query_poly_bound {parties corrupt : F.Desc → List ℕ}
    (hparties : ComputableInPolyTime parties F.encDesc (encList encNat))
    (hcorrupt : ComputableInPolyTime corrupt F.encDesc (encList encNat))
    {A : ThresholdPRFWordAdversary F} (hA : A.IsOraclePPT) :
    ∃ C deg : ℕ, ∀ (n : ℕ) (d : F.Desc) (inp : ThresholdPRFWordInput F),
      inp.secParam = n → inp.groupParameters = d →
      inp.corruptShares.length = (corrupt d).length →
      (∀ c ∈ inp.corruptShares, c < F.order d) →
      inp.verificationKeys.length ≤ (parties d).length →
      (∀ vk ∈ inp.verificationKeys, vk ∈ Set.range (F.encode d)) →
      ProbOracleComp.IsQueryBounded (A inp) (C * (n + (F.encDesc d).length + 1) ^ deg) := by
  obtain ⟨cA, dA, hqA⟩ := hA.query_bounds
  obtain ⟨ce, ke, helem⟩ := F.exists_length_encode_le
  obtain ⟨co, ko, hord⟩ := F.computableInPolyTime_order.polyBounded_length.exists_le
  obtain ⟨cp, kp, hpart⟩ := hparties.polyBounded_length.exists_le
  obtain ⟨cc, kc, hcor⟩ := hcorrupt.polyBounded_length.exists_le
  obtain ⟨C, deg, hC⟩ := polynomiallyBounded_iff_le.mp (show PolynomiallyBounded (fun M : ℕ =>
      cA * (4 * M + 2 * (cc * (M + 1) ^ kc * (2 * (co * (M + 1) ^ ko) + 1)) +
        (cp * (M + 1) ^ kp * (2 * (ce * (M + 1) ^ ke) + 1)) + 10) ^ dA) by fun_prop)
  refine ⟨C, deg, fun _ _ ⟨n, d, σ, vks⟩ hsec hgrp hσlen hσlt hvklen hvkrng => ?_⟩
  subst hsec hgrp
  dsimp only at hσlen hσlt hvklen hvkrng
  set M := n + (F.encDesc d).length
  have hpow (k : ℕ) : ((F.encDesc d).length + 1) ^ k ≤ (M + 1) ^ k :=
    Nat.pow_le_pow_left (by omega) k
  have hσ_enc := length_encList_le_mul encNat
    ((hσlen.le.trans ((length_le_length_encList encNat _).trans (hcor d))).trans
      (Nat.mul_le_mul_left _ (hpow kc)))
    fun c hc => ((length_encNat_mono (hσlt c hc).le).trans (hord d)).trans
      (Nat.mul_le_mul_left _ (hpow ko))
  have hvk_enc := length_encList_le_mul encBits
    ((hvklen.trans ((length_le_length_encList encNat _).trans (hpart d))).trans
      (Nat.mul_le_mul_left _ (hpow kp)))
    fun b hb => let ⟨z, hz⟩ := hvkrng b hb; hz ▸ (helem d z).trans (Nat.mul_le_mul_left _ (hpow ke))
  exact (hqA _).1.mono ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (by enc_len [encThresholdPRFWordInput_apply, hσ_enc, hvk_enc]) _)).trans (hC M))

/-- **Asymptotic word-level ROM threshold DDH-PRF pseudorandomness step under `DDH`** (original
asymptotic formulation over `PrimeOrderGroupFamily` after [NaorPinkasReingold1999] and
[BonehShoup2023], Sections 10.11 & 22.5.2; DKG and Chaum-Pedersen DLEQ proofs on partial replies
remain tracked in `#5684` and `#5770`): for any prime-order group family satisfying `F.DDH setup`
and polynomial-time `parties` and `corrupt` schedules whose corrupted nodes are distinct, validated
(`1 ≤ x < F.order d`), and number `threshold d` on `setup n`, `thresholdPRFWordRealGame` and
`thresholdPRFWordIdealGame` are indistinguishable against all uniform strict oracle-PPT
adversaries. -/
theorem DDH.indistinguishable_thresholdPRFWord {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup)
    {parties corrupt : F.Desc → List ℕ} {threshold : F.Desc → ℕ}
    (hparties : ComputableInPolyTime parties F.encDesc (encList encNat))
    (hcorrupt : ComputableInPolyTime corrupt F.encDesc (encList encNat))
    (hvalid : ∀ n, ∀ d ∈ (setup n).support,
      (corrupt d).length = threshold d ∧
      (∀ x ∈ corrupt d, 1 ≤ x ∧ x < F.order d) ∧
      (corrupt d).Nodup) :
    Game.Indistinguishable
      (thresholdPRFWordRealGame F setup parties threshold corrupt)
      (thresholdPRFWordIdealGame F setup parties threshold corrupt)
      ThresholdPRFWordAdversary.IsOraclePPT := by
  intro A hA
  obtain ⟨C, deg, hQ⟩ := exists_query_poly_bound F hparties hcorrupt hA
  obtain ⟨K, hK⟩ := exists_mul_pow_div_two_pow_add_le deg
  have _ := hDDH _ (isPPT_thresholdPRFToDDHWord F hparties hcorrupt hA)
  have _ := hDDH.negligible_expected_inv_order
  let ε (n : ℕ) : ℝ≥0 := ((2 * C * K * (n + 1) ^ deg : ℕ) : ℝ≥0) / 2 ^ n
  have _ : Negligible ε := by
    simpa only [ε, div_eq_mul_inv, one_div, one_mul] using
      negligible_one_div_two_pow.polynomiallyBounded_mul
        (show PolynomiallyBounded (fun n => 2 * C * K * (n + 1) ^ deg) by fun_prop)
  negligible using fun n =>
    advantage_thresholdPRFWordRealGame_idealGame_le F setup parties threshold corrupt A n
      (fun d => C * (n + (F.encDesc d).length + 1) ^ deg) (ε n) (hvalid n)
      (fun d _ => hQ n d) fun d _ => by
        simpa only [ε, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using
          hK (2 * C) n (F.encDesc d).length

end SecurityProof

end Cslib.Crypto.Protocols.ThresholdPRF
