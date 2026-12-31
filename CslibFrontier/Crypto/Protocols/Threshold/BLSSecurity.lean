/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Feldman
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.ModPoly
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiscreteLog.Interpolation
import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
import CslibFrontier.Crypto.Protocols.Threshold.BLS
import CslibFrontier.Crypto.Protocols.Threshold.Coalition
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.List.GetD

/-!
# Asymptotic Static-Corruption Threshold BLS EUF-CMA Security from Co-CDH

This module provides a computable, uniform strict oracle-PPT word-level reduction
(`threshToSingleBLSWordForger`, certified by `isOraclePPT_threshToSingleBLSWordForger`) and
asymptotic static-corruption unforgeability steps (`CoCDH.staticPerMessageFreshThreshBLSEUFCMA`
for arbitrary coalitions `|corrupt n| ≤ threshold n` under per-message freshness, and
`CoCDH.staticThreshBLSEUFCMA` for maximal static coalitions `|corrupt n| = threshold n` under
threshold-quota freshness) for threshold BLS signatures in the random-oracle model under
`PrimeOrderGroupFamily.CoCDH`, reusing `Shamir.zmodShamirParams` (`Shamir.Linear`),
`PrimeOrderGroupFamily.polyMulLinear` (`DiffieHellman.ModPoly`),
`PrimeOrderGroupFamily.dotProductNat` (`DiscreteLog.WordArithmetic`),
`PrimeOrderGroupFamily.lagrangeWeightNat` (`DiscreteLog.Interpolation`),
`PrimeOrderGroupFamily.sampleNonzeroExp` (`DiffieHellman.SampleNonzeroExp`), and
`PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme` (`Pairing.BLSSecurity`) with zero new
hardness assumptions.

## Scope and remaining gaps vs. full Theorems 22.4-22.5 (tracked under #5684 and #5293)

This is a **static-corruption, trusted-dealer asymptotic step**, not full
[BonehShoup2023], Theorems 22.4-22.5 (no `CslibFrontierResults/` registration is claimed here):

* **Trusted Feldman dealing:** `wordThreshBLSEufCmaGame` and `wordThreshBLSQuotaEufCmaGame` sample
  a nonzero master secret `α ← P.G₁.toFamily.sampleNonzeroExp n d` (excluding `α = 0`) and a
  non-degenerate degree-`t` Shamir tail via `sampleShamirTail` (excluding the all-zero constant
  polynomial tail and degree drops when `0 < threshold n`), rather than running a distributed
  key-generation protocol (`Threshold.DKG`). Verification (`threshBLSVerifyDigest`) rejects
  identity public keys, zero digests (`h = 0`), non-canonical signature words, and invalid
  pairings; partial-signing oracles enforce canonical `encProd encNat encBits` framing.
* **Deterministic schedule:** `(description n, numParties n, threshold n, corrupt n)` is fixed as a
  polynomial-time schedule `ThreshBLSSchedule P` (inheriting deterministic `description n` from
  `CoCDH.eufCma_blsNativeROMScheme`), rather than adversary-selected `(N, t)` or randomized group
  generation.
* **Freshness models:** `wordThreshBLSEufCmaGame` / `StaticPerMessageFreshThreshBLSEUFCMA` enforces
  zero-honest-query per-message freshness (strictly weaker than threshold-quota freshness whenever
  `|corrupt n| < threshold n`), whereas `wordThreshBLSQuotaEufCmaGame` / `StaticThreshBLSEUFCMA`
  tracks distinct honest partial signers per message and enforces
  `|(corrupt n)| + |honestPartialSigners m* log| ≤ threshold n` (Attack Game 22.9 quota
  freshness). At maximal static coalitions (`|corrupt n| = threshold n`), both games coincide
  exactly (`wordThreshBLSQuotaGame_eq_of_maximalCorrupt`), yielding
  `CoCDH.staticThreshBLSEUFCMA`; under-threshold quota security (`|corrupt n| < threshold n`)
  remains open.

## Proof structure

1. **Polynomial-time Lagrange interpolation (`lagrangeBasisCoeffsNat`, `simCommitWords`,
   `simPartialSigWord`):** computes both the Feldman monomial-commitment interpolation coefficients
   and partial-signature interpolation weights modulo `q = P.G₀.order d` in polynomial time using
   `PrimeOrderGroupFamily.polyMulLinear`, `PrimeOrderGroupFamily.negModNat`,
   `PrimeOrderGroupFamily.dotProductNat`, `PrimeOrderGroupFamily.extractNat`, and
   `PrimeOrderGroupFamily.lagrangeWeightNat`, reducing each simulated commitment and partial
   signature to two scalar multiplications and one group addition.
2. **Uniform strict oracle-PPT reduction (`threshToSingleBLSWordForger`,
   `isOraclePPT_threshToSingleBLSWordForger`):** extends `cfg.corrupt n` computably to `t` parties
   (`jList`), samples `t` shares via `OracleComp.replicate t (P.G₀.sampleExp n d)`, interpolates
   the `t + 1` Feldman commitment words from the single-signer BLS challenge `pk`, answers all
   `i ∈ jList` locally from `lookupShareMod` (validating canonical `encProd encNat encBits`
   framing), and runs the threshold forger via stateless open oracle substitution
   (`IsOraclePPTOn.isOraclePPTOn_simulate`).
3. **Concrete game-hop bound and asymptotic security
   (`succProbability_wordThreshBLSEufCmaGame_le_bls`, `CoCDH.staticPerMessageFreshThreshBLSEUFCMA`,
   `CoCDH.staticThreshBLSEUFCMA`):** relaxing `threshBLSVerifyDigest` and `corrupt ⊆ jList` costs
   `0`; replacing nonzero `α`, non-degenerate `sampleShamirTail`, and the `t` simulated share draws
   by exact uniform draws incurs total statistical distance at most
   `(2 * cfg.threshold n + 2) / 2 ^ n + 2 / P.G₀.order (cfg.description n)`, while the
   exact-uniform middle games coincide by `Shamir.uniformOfFintype_map_restrict_share`. Applying
   `PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme` and `CoCDH.cdh.negligible_inv_order`
   yields `StaticPerMessageFreshThreshBLSEUFCMA` and (at maximal coalitions)
   `StaticThreshBLSEUFCMA`.
4. **Private exact-law bridge to typed `threshToSingleBLSForger`:** equates the native
   single-signer BLS execution of `threshToSingleBLSWordForger` at every secret key `α` with the
   typed reduction `threshToSingleBLSForger` (at `I = J = jList`) instantiated at the `sampleExp`
   share law for every saved-coin machine realizing `A` on supported `(cfg, n)` inputs.

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.BLS.ThreshBLSSchedule`: deterministic polynomial-time parameter
  schedule.
* `Cslib.Crypto.Protocols.Threshold.BLS.sampleShamirTail`: non-degenerate degree-`t` Shamir tail
  sampler with nonzero leading coefficient.
* `Cslib.Crypto.Protocols.Threshold.BLS.threshBLSVerifyDigest`: word-level threshold BLS verifier
  rejecting identity public keys, zero digests, non-canonical signatures, and invalid pairings.
* `Cslib.Crypto.Protocols.Threshold.BLS.ThreshBLSPublicInput`,
  `Cslib.Crypto.Protocols.Threshold.BLS.encThreshBLSPublicInput`,
  `Cslib.Crypto.Protocols.Threshold.BLS.ThreshBLSOracleOp`,
  `Cslib.Crypto.Protocols.Threshold.BLS.WordThreshBLSForger`,
  `Cslib.Crypto.Protocols.Threshold.BLS.wordThreshBLSOracle`,
  `Cslib.Crypto.Protocols.Threshold.BLS.wordThreshBLSEufCmaGame`,
  `Cslib.Crypto.Protocols.Threshold.BLS.StaticPerMessageFreshThreshBLSEUFCMA`: word-level
  static-corruption per-message-fresh threshold BLS EUF-CMA game and asymptotic security predicate.
* `Cslib.Crypto.Protocols.Threshold.BLS.honestQueriedOn`,
  `Cslib.Crypto.Protocols.Threshold.BLS.honestPartialSigners`,
  `Cslib.Crypto.Protocols.Threshold.BLS.wordThreshBLSQuotaOracle`,
  `Cslib.Crypto.Protocols.Threshold.BLS.wordThreshBLSQuotaEufCmaGame`,
  `Cslib.Crypto.Protocols.Threshold.BLS.StaticThreshBLSEUFCMA`: threshold-quota-fresh word-level
  static-corruption EUF-CMA game and asymptotic security predicate.
* `Cslib.Crypto.Protocols.Threshold.BLS.threshToSingleBLSWordForger`: explicit uniform strict
  oracle-PPT reduction from static-corruption threshold BLS to single-signer native BLS.

## Main results

* `Cslib.Crypto.Protocols.Threshold.BLS.mem_support_sampleShamirTail`,
  `Cslib.Crypto.Protocols.Threshold.BLS.closeTo_sampleShamirTail_uniform`,
  `Cslib.Crypto.Protocols.Threshold.BLS.threshBLSVerifyDigest_encode_eq_true_iff`: support and
  statistical closeness of `sampleShamirTail` and exact acceptance characterization of
  `threshBLSVerifyDigest`.
* `Cslib.Crypto.Protocols.Threshold.BLS.isOraclePPT_threshToSingleBLSWordForger`: uniform strict
  oracle-PPT certificate for `threshToSingleBLSWordForger`.
* `Cslib.Crypto.Protocols.Threshold.BLS.succProbability_wordThreshBLSEufCmaGame_le_bls`:
  concrete bound `Succ_thresh ≤ Succ_BLS + (2 * threshold n + 2) / 2 ^ n + 2 / order`.
* `Cslib.Crypto.Protocols.Threshold.BLS.runWith_quota_bind_eq_of_maximal`,
  `Cslib.Crypto.Protocols.Threshold.BLS.wordThreshBLSQuotaGame_eq_of_maximalCorrupt`:
  exact game identity between threshold-quota freshness and per-message freshness at maximal static
  coalitions `|corrupt n| = threshold n`.
* `Cslib.Crypto.Protocols.Threshold.BLS.CoCDH.staticPerMessageFreshThreshBLSEUFCMA`,
  `Cslib.Crypto.Protocols.Threshold.BLS.CoCDH.staticThreshBLSEUFCMA`: asymptotic static-corruption
  trusted-dealer threshold BLS EUF-CMA security from `PrimeOrderGroupFamily.CoCDH`.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 15.5.1 (pp. 627-629, single-signer BLS), Section 22.1.1 (pp. 928-929, Lemma 22.1 /
  Corollary 22.2), and Section 22.2 (pp. 937-938, threshold BLS).
* A. Boldyreva, *Threshold Signatures, Multisignatures and Blind Signatures Based on the
  Gap-Diffie-Hellman-Group Signature Scheme*, PKC 2003 (historical provenance; proceedings pages
  not directly verified).
-/

public section

namespace Cslib.Crypto.Protocols.Threshold.BLS

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Cslib.Crypto.Protocols.SecretSharing
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

/-! ### Parameter schedule and computable coalition extension -/

/-- Deterministic polynomial-time parameter schedule for static-corruption threshold BLS:
group descriptions `description n`, party counts `numParties n`, Shamir thresholds `threshold n`,
and duplicate-free static corrupt coalitions `corrupt n` (`|corrupt n| ≤ threshold n < numParties n
< P.G₀.order (description n)`). Party counts and thresholds are unary polynomial-time computable
(`encUnary`) so the reduction can iterate over `t` shares and `N` parties in polynomial time. -/
structure ThreshBLSSchedule (P : PairingGroupFamily) where
  /-- Pairing group description at security parameter `n`. -/
  description : ℕ → P.G₀.Desc
  /-- Total number of parties `N` at security parameter `n`. -/
  numParties : ℕ → ℕ
  /-- Shamir polynomial degree `t` (authorized coalitions have size `≥ t + 1`). -/
  threshold : ℕ → ℕ
  /-- Duplicate-free list of statically corrupted party indices `< numParties n`. -/
  corrupt : ℕ → List ℕ
  /-- The threshold is strictly less than the number of parties. -/
  threshold_lt_numParties : ∀ n, threshold n < numParties n
  /-- The party count is strictly below the prime group order so `1, …, N` are distinct nonzero
  elements of `ZMod q`. -/
  numParties_lt_order : ∀ n, numParties n < P.G₀.order (description n)
  /-- The corrupted party list has no duplicate indices. -/
  corrupt_nodup : ∀ n, (corrupt n).Nodup
  /-- Every corrupted index is a valid party `< numParties n`. -/
  corrupt_lt : ∀ n, ∀ i ∈ corrupt n, i < numParties n
  /-- At most `threshold n` parties are corrupted. -/
  corrupt_length_le : ∀ n, (corrupt n).length ≤ threshold n
  /-- The group description schedule is polynomial-time computable from unary `n`. -/
  computableInPolyTime_description :
    ComputableInPolyTime description encUnary P.G₀.encDesc
  /-- The party count is polynomial-time computable in unary from unary `n`. -/
  computableInPolyTime_numParties :
    ComputableInPolyTime numParties encUnary encUnary
  /-- The threshold is polynomial-time computable in unary from unary `n`. -/
  computableInPolyTime_threshold :
    ComputableInPolyTime threshold encUnary encUnary
  /-- The corrupted party list is polynomial-time computable from unary `n`. -/
  computableInPolyTime_corrupt :
    ComputableInPolyTime corrupt encUnary (encList encNat)

/-- Convert a list of party indices `< N` into a `Finset (Fin N)`. -/
private def listToFinsetFin (N : ℕ) (l : List ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N => l.contains i.val

private theorem mem_listToFinsetFin {N : ℕ} {l : List ℕ} {i : Fin N} :
    i ∈ listToFinsetFin N l ↔ i.val ∈ l := by
  simp [listToFinsetFin, List.contains_eq_mem]

private theorem card_listToFinsetFin {N : ℕ} {l : List ℕ} (hnd : l.Nodup)
    (hlt : ∀ i ∈ l, i < N) :
    (listToFinsetFin N l).card = l.length := by
  have hbij : (listToFinsetFin N l).card = l.toFinset.card :=
    Finset.card_bij (fun i _ => i.val)
      (fun i hi => List.mem_toFinset.mpr (mem_listToFinsetFin.mp hi))
      (fun _ _ _ _ h => Fin.ext h)
      (fun x hx => ⟨⟨x, hlt x (List.mem_toFinset.mp hx)⟩,
        mem_listToFinsetFin.mpr (List.mem_toFinset.mp hx), rfl⟩)
  rw [hbij, List.toFinset_card_of_nodup hnd]

private theorem subset_extendCorruptList_finset {N t : ℕ} (corrupt : List ℕ) :
    listToFinsetFin N corrupt ⊆ listToFinsetFin N (extendCorruptList N t corrupt) := fun _ hi =>
  mem_listToFinsetFin.mpr (List.mem_append_left _ (mem_listToFinsetFin.mp hi))

private theorem extendCorruptList_cfg {P : PairingGroupFamily} (cfg : ThreshBLSSchedule P) (n : ℕ) :
    let jList := extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)
    jList.Nodup ∧ (∀ j ∈ jList, j < cfg.numParties n) ∧ jList.length = cfg.threshold n :=
  ⟨extendCorruptList_nodup (cfg.corrupt_nodup n),
    fun _ h => extendCorruptList_lt (cfg.corrupt_lt n) h,
    extendCorruptList_length (cfg.threshold_lt_numParties n).le (cfg.corrupt_length_le n)⟩

private theorem card_extendCorruptList_finset {P : PairingGroupFamily}
    (cfg : ThreshBLSSchedule P) (n : ℕ) :
    letI : Fact (P.G₀.order (cfg.description n)).Prime := ⟨P.G₀.prime_order _⟩
    (listToFinsetFin (cfg.numParties n)
      (extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n))).card =
      (Shamir.zmodShamirParams (cfg.threshold_lt_numParties n)
        (cfg.numParties_lt_order n)).threshold := by
  obtain ⟨hnd, hlt, hjlen⟩ := extendCorruptList_cfg cfg n
  rw [card_listToFinsetFin hnd hlt, hjlen]
  rfl

/-! ### Computable polynomial-time Lagrange basis coefficients and group interpolation -/

/-- Monic numerator polynomial `∏_{y ∈ nodes, y ≢ x (mod q)} (X - y)` as a coefficient list
modulo `q`, built with `PrimeOrderGroupFamily.polyMulLinear` and `negModNat`. -/
private def lagrangeBasisNumMod (q : ℕ) (nodes : List ℕ) (x : ℕ) : List ℕ :=
  ((nodes.filter fun y => !(y % q == x % q)).map (PrimeOrderGroupFamily.negModNat q)).foldl
    (fun cs c => PrimeOrderGroupFamily.polyMulLinear q c cs) [1 % q]

/-- Inverse denominator `∏_{y ∈ nodes, y ≢ x (mod q)} (x - y)⁻¹` modulo `q`. -/
private def lagrangeBasisInvDenomMod (q : ℕ) (nodes : List ℕ) (x : ℕ) : ℕ :=
  (nodes.filter fun y => !(y % q == x % q)).foldl
    (fun acc y => acc * PrimeOrderGroupFamily.extractNat q x 1 y 0 % q) 1

/-- Coefficient list modulo `q` of the Lagrange basis polynomial of node `x` among `nodes`. -/
private def lagrangeBasisCoeffsNat (q : ℕ) (nodes : List ℕ) (x : ℕ) : List ℕ :=
  let inv := lagrangeBasisInvDenomMod q nodes x
  (lagrangeBasisNumMod q nodes x).map fun c => c * inv % q

private theorem ofCoeffList_lagrangeBasisNumMod {q : ℕ} [Fact q.Prime] (nodes : List ℕ) (x : ℕ) :
    Polynomial.ofCoeffList ((lagrangeBasisNumMod q nodes x).map (Nat.cast : ℕ → ZMod q)) =
      ((nodes.filter fun y => !(y % q == x % q)).map fun y : ℕ =>
        Polynomial.X - Polynomial.C (y : ZMod q)).prod := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  rw [lagrangeBasisNumMod, PrimeOrderGroupFamily.ofCoeffList_foldl_polyMulLinear]
  simp only [List.map_cons, List.map_nil, ZMod.natCast_mod, Nat.cast_one,
    Polynomial.ofCoeffList_cons, Polynomial.ofCoeffList_nil, map_one, mul_zero, add_zero, mul_one,
    List.map_map, Function.comp_def, PrimeOrderGroupFamily.negModNat_natCast, map_neg,
    sub_eq_add_neg]

private theorem foldl_lagrangeBasisInvDenomMod {q : ℕ} [Fact q.Prime] {l : List ℕ} {x : ℕ}
    (hl : ∀ y ∈ l, (y : ZMod q) ≠ x) (acc : ℕ) :
    ((l.foldl (fun acc y => acc * PrimeOrderGroupFamily.extractNat q x 1 y 0 % q) acc : ℕ) :
        ZMod q) =
      acc * (l.map fun y : ℕ => ((x : ZMod q) - y)⁻¹).prod := by
  induction l generalizing acc with
  | nil => simp
  | cons y tl ih =>
    rw [List.foldl_cons, ih (fun z hz => hl z (List.mem_cons_of_mem y hz)), List.map_cons,
      List.prod_cons, ZMod.natCast_mod, Nat.cast_mul,
      PrimeOrderGroupFamily.extractNat_cast (Ne.symm (hl y List.mem_cons_self))]
    simp [mul_assoc]

private theorem ofCoeffList_lagrangeBasisCoeffsNat {q : ℕ} [Fact q.Prime] {nodes : List ℕ}
    (hnodes : (nodes.map (Nat.cast : ℕ → ZMod q)).Nodup) {x : ℕ} (hx : x ∈ nodes) :
    Polynomial.ofCoeffList ((lagrangeBasisCoeffsNat q nodes x).map (Nat.cast : ℕ → ZMod q)) =
      Lagrange.basis nodes.toFinset (Nat.cast : ℕ → ZMod q) x := by
  have hscale (cs : List ℕ) (inv : ℕ) :
      Polynomial.ofCoeffList ((cs.map fun c => c * inv % q).map (Nat.cast : ℕ → ZMod q)) =
        Polynomial.C (inv : ZMod q) * Polynomial.ofCoeffList (cs.map (Nat.cast : ℕ → ZMod q)) := by
    induction cs with
    | nil => simp
    | cons c tl ih =>
      simp only [List.map_cons, Polynomial.ofCoeffList_cons, ZMod.natCast_mod, Nat.cast_mul,
        map_mul, ih]
      ring
  let others := nodes.filter fun y => !(y % q == x % q)
  have hne : ∀ y ∈ others, (y : ZMod q) ≠ x := fun y hy h => by
    have hfilt := (List.mem_filter.mp hy).2
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hfilt
    exact hfilt ((ZMod.natCast_eq_natCast_iff' y x q).mp h)
  have htoFinset : others.toFinset = nodes.toFinset.erase x := by
    ext y
    simp only [others, List.mem_toFinset, List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne,
      Finset.mem_erase, ne_eq]
    exact ⟨fun ⟨hy, hmod⟩ => ⟨fun h => hmod (h ▸ rfl), hy⟩,
      fun ⟨hyx, hy⟩ => ⟨hy, fun hmod => hyx (List.inj_on_of_nodup_map hnodes hy hx
        ((ZMod.natCast_eq_natCast_iff' y x q).mpr hmod))⟩⟩
  rw [lagrangeBasisCoeffsNat, hscale, ofCoeffList_lagrangeBasisNumMod, lagrangeBasisInvDenomMod,
    foldl_lagrangeBasisInvDenomMod hne 1, Nat.cast_one, one_mul,
    ← List.prod_toFinset _ (hnodes.of_map.filter _),
    ← List.prod_toFinset _ (hnodes.of_map.filter _), htoFinset, map_prod,
    ← Finset.prod_mul_distrib, Lagrange.basis]
  exact Finset.prod_congr rfl fun _ _ => rfl

private theorem lagrangeBasisCoeffsNat_getD_cast {q : ℕ} [Fact q.Prime] {nodes : List ℕ}
    (hnodes : (nodes.map (Nat.cast : ℕ → ZMod q)).Nodup) {x : ℕ} (hx : x ∈ nodes) (k : ℕ) :
    ((lagrangeBasisCoeffsNat q nodes x).getD k 0 : ZMod q) =
      (Lagrange.basis nodes.toFinset (Nat.cast : ℕ → ZMod q) x).coeff k := by
  rw [← ofCoeffList_lagrangeBasisCoeffsNat hnodes hx, Polynomial.coeff_ofCoeffList]
  simpa [Nat.cast_zero] using
    (List.getD_map (l := lagrangeBasisCoeffsNat q nodes x) (n := k) (d := 0)
      (Nat.cast : ℕ → ZMod q)).symm

/-- Compute the `k`-th simulated Feldman commitment word in `G₁` from `pkWord`, `allNodes`,
`jNodes`, and `σList`. -/
private def simCommitWordAt (P : PairingGroupFamily) (d : P.G₀.Desc) (pkWord : List Bool)
    (allNodes jNodes σList : List ℕ) (k : ℕ) : List Bool :=
  let q := P.G₀.order d
  let c0 := (lagrangeBasisCoeffsNat q allNodes 0).getD k 0
  let c1 := PrimeOrderGroupFamily.dotProductNat q
    (jNodes.map fun node => (lagrangeBasisCoeffsNat q allNodes node).getD k 0) σList
  P.G₁.add (d, P.G₁.smul (d, c0, pkWord),
    P.G₁.smul (d, c1, P.G₁.encode d (P.G₁.generator d)))

/-- Compute the `t + 1` simulated Feldman commitment words `[C_0, …, C_t]` in `G₁`. -/
private def simCommitWords (P : PairingGroupFamily) (d : P.G₀.Desc) (t : ℕ) (pkWord : List Bool)
    (jList σList : List ℕ) : List (List Bool) :=
  let jNodes := jList.map (· + 1)
  let allNodes := 0 :: jNodes
  (List.range (t + 1)).map fun k => simCommitWordAt P d pkWord allNodes jNodes σList k

/-- Simulate party `i`'s partial signature word in `G₀` from the full signature word `σFullWord`,
hash word `hWord`, and simulated shares `(jList, σList)`. -/
private def simPartialSigWord (P : PairingGroupFamily) (d : P.G₀.Desc) (jList σList : List ℕ)
    (σFullWord hWord : List Bool) (i : ℕ) : List Bool :=
  let q := P.G₀.order d
  let jNodes := jList.map (· + 1)
  let allNodes := 0 :: jNodes
  let w0 := PrimeOrderGroupFamily.lagrangeWeightNat q allNodes 0 (i + 1)
  let wH := PrimeOrderGroupFamily.dotProductNat q
    (jNodes.map fun node => PrimeOrderGroupFamily.lagrangeWeightNat q allNodes node (i + 1)) σList
  P.G₀.add (d, P.G₀.smul (d, w0, σFullWord), P.G₀.smul (d, wH, hWord))

/-- Look up party `i`'s simulated share modulo `q` in `pairs = jList.zip σList`. -/
private def lookupShareMod (q : ℕ) (pairs : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  match pairs.find? fun p => p.1 == i with
  | some p => p.2 % q
  | none => 0

/-! ### Polynomial-time certificates for Lagrange basis coefficients and simulation helpers -/

@[local fun_prop]
private theorem computableInPolyTime_lagrangeBasisNumMod {F : PrimeOrderGroupFamily}
    {α : Type} {input : α ↪ List Bool}
    {d : α → F.Desc} {nodes : α → List ℕ} {x : α → ℕ}
    (hd : ComputableInPolyTime d input F.encDesc)
    (hnodes : ComputableInPolyTime nodes input (encList encNat))
    (hx : ComputableInPolyTime x input encNat) :
    ComputableInPolyTime (fun a => lagrangeBasisNumMod (F.order (d a)) (nodes a) (x a))
      input (encList encNat) := by
  have _ := F.computableInPolyTime_order
  exact PrimeOrderGroupFamily.computableInPolyTime_foldl_polyMulLinear
    (by realize_ppt) (by realize_ppt) (by realize_ppt)

@[local fun_prop]
private theorem computableInPolyTime_lagrangeBasisInvDenomMod {F : PrimeOrderGroupFamily}
    {α : Type} {input : α ↪ List Bool}
    {d : α → F.Desc} {nodes : α → List ℕ} {x : α → ℕ}
    (hd : ComputableInPolyTime d input F.encDesc)
    (hnodes : ComputableInPolyTime nodes input (encList encNat))
    (hx : ComputableInPolyTime x input encNat) :
    ComputableInPolyTime (fun a => lagrangeBasisInvDenomMod (F.order (d a)) (nodes a) (x a))
      input encNat := by
  have _ := F.computableInPolyTime_order
  refine ComputableInPolyTime.foldlWith_nat_le
    (par := fun a => (d a, x a))
    (list := fun a => (nodes a).filter fun y => !(y % F.order (d a) == x a % F.order (d a)))
    (init := fun _ => 1) (bound := fun a => F.order (d a))
    (step := fun p acc y =>
      acc * PrimeOrderGroupFamily.extractNat (F.order p.1) p.2 1 y 0 % F.order p.1)
    (by realize_ppt) (by realize_ppt) (.const 1) (by realize_ppt) (by realize_ppt)
    (fun a => (F.prime_order (d a)).one_lt.le) fun a _ _ _ _ =>
      (Nat.mod_lt _ (F.prime_order (d a)).pos).le

@[local fun_prop]
private theorem computableInPolyTime_lagrangeBasisCoeffsNat {F : PrimeOrderGroupFamily}
    {α : Type} {input : α ↪ List Bool}
    {d : α → F.Desc} {nodes : α → List ℕ} {x : α → ℕ}
    (hd : ComputableInPolyTime d input F.encDesc)
    (hnodes : ComputableInPolyTime nodes input (encList encNat))
    (hx : ComputableInPolyTime x input encNat) :
    ComputableInPolyTime (fun a => lagrangeBasisCoeffsNat (F.order (d a)) (nodes a) (x a))
      input (encList encNat) := by
  have _ := F.computableInPolyTime_order
  realize_ppt [lagrangeBasisCoeffsNat]

/-! ### Algebraic agreement of word-level simulation with Feldman commitments and Shamir shares -/

private theorem allNodes_nodup_cast {q : ℕ} [Fact q.Prime] {N : ℕ} (hNq : N < q)
    {jList : List ℕ} (hnd : jList.Nodup) (hlt : ∀ j ∈ jList, j < N) :
    ((0 :: jList.map (· + 1)).map (Nat.cast : ℕ → ZMod q)).Nodup := by
  rw [List.map_cons, List.nodup_cons, List.map_map]
  constructor
  · intro hmem
    obtain ⟨j, hj, hzero⟩ := List.mem_map.mp hmem
    have hltq : j + 1 < q := by have := hlt j hj; omega
    have hv := congrArg ZMod.val (by simpa using hzero : ((j + 1 : ℕ) : ZMod q) = 0)
    rw [ZMod.val_natCast_of_lt hltq, ZMod.val_zero] at hv
    omega
  · refine hnd.map_on fun a ha b hb hab => ?_
    have haq : a + 1 < q := by have := hlt a ha; omega
    have hbq : b + 1 < q := by have := hlt b hb; omega
    have hv := congrArg ZMod.val (by simpa using hab : ((a + 1 : ℕ) : ZMod q) = (b + 1 : ℕ))
    rw [ZMod.val_natCast_of_lt haq, ZMod.val_natCast_of_lt hbq] at hv
    omega

private theorem lagrangeBasis_allNodes_eq_insertNone {q : ℕ} [Fact q.Prime] {N t : ℕ}
    (ht : t < N) (hNq : N < q) {jList : List ℕ} (hlt : ∀ j ∈ jList, j < N) :
    let params := Shamir.zmodShamirParams (p := q) ht hNq
    let J := listToFinsetFin N jList
    let allNodes := 0 :: jList.map (· + 1)
    Lagrange.basis allNodes.toFinset (Nat.cast : ℕ → ZMod q) 0 =
      Lagrange.basis (Finset.insertNone J) params.pointOrZero none ∧
    ∀ j : Fin N, j ∈ J →
      Lagrange.basis allNodes.toFinset (Nat.cast : ℕ → ZMod q) (j.val + 1) =
        Lagrange.basis (Finset.insertNone J) params.pointOrZero (some j) := by
  intro params J allNodes
  let toNode : Option (Fin N) → ℕ
    | none => 0
    | some i => i.val + 1
  have htoNode_inj : Function.Injective toNode := by
    rintro (_ | a) (_ | b) h <;> simp_all [toNode, Fin.ext_iff]
  have hpoint (o : Option (Fin N)) : (toNode o : ZMod q) = params.pointOrZero o := by
    cases o <;> simp [toNode, params]
  have hbij : ∀ o ∈ Finset.insertNone J, toNode o ∈ allNodes.toFinset := by
    rintro (_ | j) ho
    · simp [toNode, allNodes]
    · simp only [toNode, allNodes, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset,
        List.mem_map]
      exact Or.inr ⟨j.val, mem_listToFinsetFin.mp (Finset.some_mem_insertNone.mp ho), rfl⟩
  have hbasis (o : Option (Fin N)) (ho : o ∈ Finset.insertNone J) :
      Lagrange.basis allNodes.toFinset (Nat.cast : ℕ → ZMod q) (toNode o) =
        Lagrange.basis (Finset.insertNone J) params.pointOrZero o := by
    simp only [Lagrange.basis]
    symm
    refine Finset.prod_bij (fun o' _ => toNode o')
      (fun o' ho' => by
        rw [Finset.mem_erase] at ho' ⊢
        exact ⟨fun h => ho'.1 (htoNode_inj h), hbij o' ho'.2⟩)
      (fun _ _ _ _ h => htoNode_inj h)
      (fun y hy => by
        rw [Finset.mem_erase] at hy
        rcases List.mem_cons.mp (List.mem_toFinset.mp hy.2) with rfl | hmem
        · exact ⟨none,
            Finset.mem_erase.mpr ⟨fun h => hy.1 (h ▸ rfl), Finset.none_mem_insertNone⟩, rfl⟩
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem
          exact ⟨some ⟨j, hlt j hj⟩, Finset.mem_erase.mpr ⟨fun h => hy.1 (h ▸ rfl),
            Finset.some_mem_insertNone.mpr (mem_listToFinsetFin.mpr hj)⟩, rfl⟩)
      fun o' _ => by rw [hpoint o, hpoint o']
  exact ⟨hbasis none Finset.none_mem_insertNone,
    fun j hj => hbasis (some j) (Finset.some_mem_insertNone.mpr hj)⟩

private theorem sum_jList_eq_finset_sum {N : ℕ} {M : Type*} [AddCommMonoid M]
    {jList : List ℕ} (hnd : jList.Nodup) (hlt : ∀ j ∈ jList, j < N) (f : Fin N → M) :
    (jList.map fun j => if hj : j < N then f ⟨j, hj⟩ else 0).sum =
      ∑ j ∈ listToFinsetFin N jList, f j := by
  rw [← List.sum_toFinset _ hnd]
  refine Finset.sum_bij (fun j hj => ⟨j, hlt j (List.mem_toFinset.mp hj)⟩)
    (fun j hj => mem_listToFinsetFin.mpr (List.mem_toFinset.mp hj))
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun j hj => ⟨j.val, List.mem_toFinset.mpr (mem_listToFinsetFin.mp hj), rfl⟩)
    fun j hj => by simp [hlt j (List.mem_toFinset.mp hj)]

/-- Shared basis-weight identity for both commitment and partial-signature simulation: relates
`wNat 0` and `dotProductNat q ((jList.map (· + 1)).map wNat) σList` to the Lagrange basis
polynomials on `Finset.insertNone (listToFinsetFin N jList)`. -/
private theorem dotProductNat_jNodes_basis_cast {q N t : ℕ} [Fact q.Prime]
    (ht : t < N) (hNq : N < q) {jList σList : List ℕ}
    (hnd : jList.Nodup) (hlt : ∀ j ∈ jList, j < N)
    (hjlen : jList.length = t) (hσlen : σList.length = t)
    (α : ZMod q) (r : Shamir.Randomness (Shamir.zmodShamirParams (p := q) ht hNq))
    (hσ : ∀ idx (h1 : idx < jList.length) (h2 : idx < σList.length),
      (σList[idx] : ZMod q) =
        Shamir.share (Shamir.zmodShamirParams (p := q) ht hNq) r α
          ⟨jList[idx], hlt _ (List.getElem_mem h1)⟩)
    (wNat : ℕ → ℕ) (φ : Polynomial (ZMod q) → ZMod q)
    (hw : ∀ x ∈ 0 :: jList.map (· + 1),
      (wNat x : ZMod q) =
        φ (Lagrange.basis (0 :: jList.map (· + 1)).toFinset (Nat.cast : ℕ → ZMod q) x)) :
    let params := Shamir.zmodShamirParams (p := q) ht hNq
    let J := listToFinsetFin N jList
    (wNat 0 : ZMod q) = φ (Lagrange.basis (Finset.insertNone J) params.pointOrZero none) ∧
    (PrimeOrderGroupFamily.dotProductNat q ((jList.map (· + 1)).map wNat) σList : ZMod q) =
      ∑ j ∈ J, φ (Lagrange.basis (Finset.insertNone J) params.pointOrZero (some j)) *
        Shamir.share params r α j := by
  intro params J
  obtain ⟨hb0, hbj⟩ := lagrangeBasis_allNodes_eq_insertNone (q := q) ht hNq hlt
  refine ⟨by rw [hw 0 List.mem_cons_self, hb0], ?_⟩
  rw [PrimeOrderGroupFamily.dotProductNat_cast]
  have hzip : (((jList.map (· + 1)).map wNat).zip σList).map
      (fun p => (p.1 : ZMod q) * p.2) =
      jList.map fun j =>
        if hj : j < N then
          φ (Lagrange.basis (Finset.insertNone J) params.pointOrZero (some ⟨j, hj⟩)) *
            Shamir.share params r α ⟨j, hj⟩
        else 0 := by
    apply List.ext_getElem (by simp [hjlen, hσlen])
    intro idx h1 h2
    have h1' : idx < jList.length := by simpa using h2
    have h2' : idx < σList.length := by omega
    have hmem : jList[idx] + 1 ∈ 0 :: jList.map (· + 1) :=
      List.mem_cons_of_mem 0 (List.mem_map_of_mem (List.getElem_mem h1'))
    simp only [List.getElem_map, List.getElem_zip, hlt _ (List.getElem_mem h1'), ↓reduceDIte,
      hw _ hmem, hbj ⟨jList[idx], hlt _ (List.getElem_mem h1')⟩
        (mem_listToFinsetFin.mpr (List.getElem_mem h1')), hσ idx h1' h2', params, J]
  rw [hzip]
  exact sum_jList_eq_finset_sum hnd hlt fun j =>
    φ (Lagrange.basis (Finset.insertNone J) params.pointOrZero (some j)) *
      Shamir.share params r α j

private theorem simCommitWords_eq_commit (P : PairingGroupFamily) (d : P.G₀.Desc)
    {N t : ℕ} (ht : t < N) (hNq : N < P.G₀.order d)
    {jList : List ℕ} (hnd : jList.Nodup) (hlt : ∀ j ∈ jList, j < N) (hjlen : jList.length = t)
    (α : ZMod (P.G₀.order d))
    (r : letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
      Shamir.Randomness (Shamir.zmodShamirParams ht hNq))
    {σList : List ℕ} (hσlen : σList.length = t)
    (hσ : ∀ idx (h1 : idx < jList.length) (h2 : idx < σList.length),
      letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
      (σList[idx] : ZMod (P.G₀.order d)) =
        Shamir.share (Shamir.zmodShamirParams ht hNq) r α
          ⟨jList[idx], hlt _ (List.getElem_mem h1)⟩) :
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    simCommitWords P d t (P.G₁.encode d (α • P.G₁.generator d)) jList σList =
      List.ofFn fun k : Fin (t + 1) =>
        P.G₁.encode d
          (Shamir.Feldman.commit (Shamir.zmodShamirParams ht hNq) (P.G₁.generator d) r α k) := by
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  apply List.ext_getElem (by simp [simCommitWords])
  intro k _ hk2
  simp only [List.length_ofFn] at hk2
  obtain ⟨hc0, hc1⟩ := dotProductNat_jNodes_basis_cast ht hNq hnd hlt hjlen hσlen α r hσ
    (fun node => (lagrangeBasisCoeffsNat (P.G₀.order d) (0 :: jList.map (· + 1)) node).getD k 0)
    (fun p => p.coeff k) fun x hx =>
      lagrangeBasisCoeffsNat_getD_cast (allNodes_nodup_cast hNq hnd hlt) hx k
  simp only [simCommitWords, simCommitWordAt, List.getElem_map, List.getElem_range,
    List.getElem_ofFn, P.G₁.smul_encode, P.G₁.add_encode, hc0, hc1, Finset.sum_smul, ← mul_smul]
  have hres := Shamir.Feldman.interpCoeffCommit_eq_coeff_smul (Shamir.zmodShamirParams ht hNq)
    (by rw [card_listToFinsetFin hnd hlt, hjlen]; rfl) (P.G₁.generator d) α r ⟨k, hk2⟩
  simp only [Shamir.Feldman.interpCoeffCommit, ← mul_smul] at hres
  exact congrArg (P.G₁.encode d) hres

private theorem simPartialSigWord_eq_share (P : PairingGroupFamily) (d : P.G₀.Desc)
    {N t : ℕ} (ht : t < N) (hNq : N < P.G₀.order d)
    {jList : List ℕ} (hnd : jList.Nodup) (hlt : ∀ j ∈ jList, j < N) (hjlen : jList.length = t)
    (α : ZMod (P.G₀.order d))
    (r : letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
      Shamir.Randomness (Shamir.zmodShamirParams ht hNq))
    {σList : List ℕ} (hσlen : σList.length = t)
    (hσ : ∀ idx (h1 : idx < jList.length) (h2 : idx < σList.length),
      letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
      (σList[idx] : ZMod (P.G₀.order d)) =
        Shamir.share (Shamir.zmodShamirParams ht hNq) r α
          ⟨jList[idx], hlt _ (List.getElem_mem h1)⟩)
    (h : P.G₀.Carrier d) (i : Fin N) :
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    simPartialSigWord P d jList σList (P.G₀.encode d (α • h)) (P.G₀.encode d h) i.val =
      P.G₀.encode d (Shamir.share (Shamir.zmodShamirParams ht hNq) r α i • h) := by
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨hw0, hwH⟩ := dotProductNat_jNodes_basis_cast ht hNq hnd hlt hjlen hσlen α r hσ
    (fun node => PrimeOrderGroupFamily.lagrangeWeightNat (P.G₀.order d)
      (0 :: jList.map (· + 1)) node (i.val + 1))
    (fun p => p.eval ((Shamir.zmodShamirParams (p := P.G₀.order d) ht hNq).point i)) fun x hx => by
      simpa only [Shamir.point_zmodShamirParams] using
        PrimeOrderGroupFamily.lagrangeWeightNat_cast_eq_eval_basis
          (allNodes_nodup_cast hNq hnd hlt) hx (i.val + 1)
  simp only [simPartialSigWord, P.G₀.smul_encode, P.G₀.add_encode, hw0, hwH, Finset.sum_smul,
    mul_smul]
  exact congrArg (P.G₀.encode d) (Shamir.share_smul_eq_eval_basis_smul_add_sum
    (Shamir.zmodShamirParams ht hNq) r α
    (by rw [card_listToFinsetFin hnd hlt, hjlen]; rfl) i h).symm

private theorem lookupShareMod_zip_eq {q : ℕ} [Fact q.Prime] {jList σList : List ℕ}
    (hnd : jList.Nodup) (hlen : jList.length = σList.length)
    {idx : ℕ} (h1 : idx < jList.length) (h2 : idx < σList.length) :
    (lookupShareMod q (jList.zip σList) jList[idx] : ZMod q) = (σList[idx] : ZMod q) := by
  have hmem : (jList[idx], σList[idx]) ∈ jList.zip σList := by
    rw [List.mem_iff_getElem]
    exact ⟨idx, by simp [hlen, h2], by simp [List.getElem_zip]⟩
  have hsome : (jList.zip σList).find? (fun p => p.1 == jList[idx]) =
      some (jList[idx], σList[idx]) := by
    cases hfind : (jList.zip σList).find? (fun p => p.1 == jList[idx]) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hfind (jList[idx], σList[idx]) hmem
      simp at this
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hfind
      have hp_eq : p.1 = jList[idx] :=
        beq_iff_eq.mp (List.find?_some (p := fun p : ℕ × ℕ => p.1 == jList[idx]) hfind)
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hp_mem
      have hk1 : k < jList.length := by simp at hk; omega
      have hk2 : k < σList.length := by omega
      have hp1 : jList[k] = jList[idx] := by
        have := congrArg Prod.fst hget
        simpa [List.getElem_zip] using this.trans hp_eq
      have hki : k = idx := (List.Nodup.getElem_inj_iff hnd).mp hp1
      subst hki
      have : p = (jList[k], σList[k]) := by simpa [List.getElem_zip] using hget.symm
      rw [this]
  simp [lookupShareMod, hsome, ZMod.natCast_mod]

/-! ### Word-level static-corruption threshold BLS EUF-CMA game -/

/-- Public input `(1ⁿ, d, commitments, corruptShares)` given to a word-level static-corruption
threshold BLS forger. -/
structure ThreshBLSPublicInput (P : PairingGroupFamily) where
  /-- Security parameter, encoded in unary. -/
  secParam : ℕ
  /-- Pairing group description `d`. -/
  groupParameters : P.G₀.Desc
  /-- Encoded Feldman commitments `[C_0, …, C_t]` in `G₁`. -/
  commitments : List (List Bool)
  /-- Static corrupt coalition's Shamir shares modulo `P.G₀.order d`, in `cfg.corrupt n` order. -/
  corruptShares : List ℕ

/-- Canonical framed encoding of `ThreshBLSPublicInput`: `(1ⁿ, d, commitments, corruptShares)`
with unary `secParam`, `P.G₀.encDesc`, `encList encBits`, and `encList encNat`. -/
enc_structure encThreshBLSPublicInput (P : PairingGroupFamily) : ThreshBLSPublicInput P where
  secParam : encUnary,
  groupParameters : P.G₀.encDesc,
  commitments : (encList encBits),
  corruptShares : (encList encNat)

/-- Oracle channels of the word-level static-corruption threshold BLS EUF-CMA game. -/
inductive ThreshBLSOracleOp where
  /-- Partial-signing oracle taking `encProd encNat encBits (i, m)`. -/
  | partialSign
  /-- Random oracle `H : List Bool → G₀`. -/
  | hash
  deriving DecidableEq

/-- Constructive finite enumeration of `ThreshBLSOracleOp`. -/
instance instFinEnumThreshBLSOracleOp : FinEnum ThreshBLSOracleOp :=
  FinEnum.ofList [.partialSign, .hash] fun op => by cases op <;> simp

/-- A word-level static-corruption threshold BLS forger receiving `(n, d, commitments,
corruptShares)` with adaptive oracle access to `partialSign` and `hash`, outputting a candidate
`(message, signature)` word pair. -/
abbrev WordThreshBLSForger (P : PairingGroupFamily) : Type :=
  ℕ → P.G₀.Desc → List (List Bool) → List ℕ →
    FunctionOracleComp ThreshBLSOracleOp (List Bool × List Bool)

/-- A `WordThreshBLSForger` is uniform strict oracle-PPT when one oracle-PPT program handles
`encThreshBLSPublicInput P` and outputs `encProd encBits encBits`. -/
@[expose] def WordThreshBLSForger.IsOraclePPT {P : PairingGroupFamily}
    (A : WordThreshBLSForger P) : Prop :=
  IsOraclePPTOn (encThreshBLSPublicInput P) (encProd encBits encBits)
    (fun x => A x.secParam x.groupParameters x.commitments x.corruptShares)

/-- Non-degenerate Shamir tail sampler of degree `t`: returns `[]` when `t = 0`, and otherwise
draws `t - 1` lower coefficients via `F.sampleExp n d` followed by a nonzero leading coefficient
via `F.sampleNonzeroExp n d`, excluding the all-zero constant polynomial tail and every degree
drop. -/
@[expose] noncomputable def sampleShamirTail (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ℕ → ProbComp (List ℕ)
  | 0 => pure []
  | t + 1 => do
      let lower ← OracleComp.replicate t (F.sampleExp n d)
      let lead ← F.sampleNonzeroExp n d
      return lower ++ [lead]

/-- Support characterization for `sampleShamirTail`: every output list has length `t`, and whenever
`0 < t`, its leading coefficient at index `t - 1` casts to a nonzero element of `ZMod (F.order d)`
(so the all-zero tail `List.replicate t 0` never lies in support). -/
theorem mem_support_sampleShamirTail (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {t : ℕ} {rNats : List ℕ} (hr : rNats ∈ (ProbComp.eval (sampleShamirTail F n d t)).support) :
    rNats.length = t ∧
      ∀ (_ : 0 < t), (rNats.getD (t - 1) 0 : ZMod (F.order d)) ≠ 0 := by
  cases t with
  | zero =>
    supp_cases hr [sampleShamirTail]
    exact ⟨rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | succ t =>
    supp_cases hr [sampleShamirTail] with ⟨lower, hlow, lead, hlead, rfl⟩
    have hlen : lower.length = t := (ProbComp.mem_support_replicate_iff ..).mp hlow |>.1
    refine ⟨by simp [hlen], fun _ => ?_⟩
    have hget : (lower ++ [lead]).getD t 0 = lead := by
      simp [List.getD_eq_getElem?_getD, hlen]
    simpa only [Nat.add_sub_cancel, hget] using F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hlead

/-- `sampleShamirTail F n d t` (cast coordinatewise to `Fin t → ZMod (F.order d)`) lies within
statistical distance `t / 2 ^ n + (F.order d)⁻¹` of exact uniform on `Fin t → ZMod (F.order d)`. -/
theorem closeTo_sampleShamirTail_uniform (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (t : ℕ) :
    CloseTo
      ((ProbComp.eval (sampleShamirTail F n d t)).map
        fun rNats (k : Fin t) => (rNats.getD k.val 0 : ZMod (F.order d)))
      (PMF.uniformOfFintype (Fin t → ZMod (F.order d)))
      ((t : ℝ≥0) / 2 ^ n + (F.order d : ℝ≥0)⁻¹ : ℝ≥0) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  refine Game.closeTo_iff_forall_advantage_bind_le.mpr fun test => ?_
  rw [PMF.bind_map]
  cases t with
  | zero =>
    have hunif : PMF.uniformOfFintype (Fin 0 → ZMod (F.order d)) = PMF.pure Fin.elim0 := by
      ext f
      have hf : f = Fin.elim0 := funext fun k => Fin.elim0 k
      simp [hf, PMF.uniformOfFintype_apply, PMF.pure_apply]
    simp only [sampleShamirTail, ProbComp.eval_pure, PMF.pure_bind, Function.comp_apply]
    rw [show (fun k : Fin 0 => (([] : List ℕ).getD k.val 0 : ZMod (F.order d))) = Fin.elim0 from
      funext fun k => Fin.elim0 k, hunif, PMF.pure_bind, Game.advantage_self]
    exact zero_le
  | succ t =>
    let q := F.order d
    let e : (Fin t → ZMod q) × ZMod q ≃ (Fin (t + 1) → ZMod q) :=
      { toFun := fun p j => if hj : j.val < t then p.1 ⟨j.val, hj⟩ else p.2
        invFun := fun f => (fun j => f j.castSucc, f (Fin.last t))
        left_inv := fun ⟨lo, hi⟩ => Prod.ext (funext fun j => by simp [j.isLt]) (by simp)
        right_inv := fun f => funext fun j => by
          by_cases hj : j.val < t
          · simp [hj]
          · have hlt := j.isLt
            have hlast : j = Fin.last t := Fin.ext (show j.val = t by omega)
            simp [hlast] }
    have hL : (ProbComp.eval (sampleShamirTail F n d (t + 1))).bind
          (test ∘ fun rNats (j : Fin (t + 1)) => (rNats.getD j.val 0 : ZMod q)) =
        (PMF.iid (ProbComp.eval (F.sampleExp n d)) t).bind fun a =>
          (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun lead =>
            test (e (fun i => (a i : ZMod q), (lead : ZMod q))) := by
      simp only [sampleShamirTail, ProbComp.eval_bind, ProbComp.eval_pure,
        ProbComp.eval_replicate_iid, pmf_norm, Function.comp_def]
      refine PMF.bind_congr_on_support _ _ _ fun a _ =>
        PMF.bind_congr_on_support _ _ _ fun lead _ => congrArg test (funext fun j => ?_)
      by_cases hj : j.val < t
      · simp [e, hj, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (show j.val < (List.ofFn a).length by simpa using hj)]
      · have hlt := j.isLt
        have hjEq : j.val = t := by omega
        simp [e, hjEq, List.getD_eq_getElem?_getD]
    have hR : (PMF.uniformOfFintype (Fin (t + 1) → ZMod q)).bind test =
        (PMF.iid (PMF.uniformOfFintype (ZMod q)) t).bind fun lo =>
          (PMF.uniformOfFintype (ZMod q)).bind fun hi => test (e (lo, hi)) := by
      rw [PMF.iid_uniformOfFintype]
      relabel_uniform e.symm
      exact congrArg test (e.apply_symm_apply _).symm
    rw [hL, hR]
    have h1 := F.advantage_bind_iid_sampleExp_le n d t fun lo =>
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun lead => test (e (lo, (lead : ZMod q)))
    have h2 : Game.advantage
        ((PMF.iid (PMF.uniformOfFintype (ZMod q)) t).bind fun lo =>
          (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun lead => test (e (lo, (lead : ZMod q))))
        ((PMF.iid (PMF.uniformOfFintype (ZMod q)) t).bind fun lo =>
          (PMF.uniformOfFintype (ZMod q)).bind fun hi => test (e (lo, hi))) ≤
        (q : ℝ≥0)⁻¹ + 1 / 2 ^ n := by
      peel_binds lo
      exact F.advantage_bind_sampleNonzeroExp_le n d fun hi => test (e (lo, hi))
    refine (Game.advantage_triangle _ _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    rw [Nat.cast_add, Nat.cast_one, add_div]
    ring

/-- Sampling a nonzero master secret `F.sampleNonzeroExp n d` and a non-degenerate Shamir tail
`sampleShamirTail F n d t` changes any game's winning probability by at most
`(t + 1) / 2 ^ n + 2 / F.order d` relative to exact uniform `(α, r)` on
`ZMod (F.order d) × (Fin t → ZMod (F.order d))`. -/
private theorem advantage_bind_sampleNonzeroKey_tail_le (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (t : ℕ) (k : ZMod (F.order d) → (Fin t → ZMod (F.order d)) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun αNat =>
        (ProbComp.eval (sampleShamirTail F n d t)).bind fun rNats =>
          k (αNat : ZMod (F.order d)) fun j => (rNats.getD j.val 0 : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (Fin t → ZMod (F.order d))).bind fun r => k α r) ≤
      ((t + 1 : ℕ) : ℝ≥0) / 2 ^ n + 2 * (F.order d : ℝ≥0)⁻¹ := by
  let k0 : ZMod (F.order d) → Game := fun α =>
    (ProbComp.eval (sampleShamirTail F n d t)).bind fun rNats =>
      k α fun j => (rNats.getD j.val 0 : ZMod (F.order d))
  refine (Game.advantage_triangle _
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind k0) _).trans
    ((add_le_add (d := (t : ℝ≥0) / 2 ^ n + (F.order d : ℝ≥0)⁻¹)
      (F.advantage_bind_sampleNonzeroExp_le n d k0) ?_).trans_eq ?_)
  · peel_binds α
    simpa only [PMF.bind_map, Function.comp_def] using
      Game.advantage_bind_le_of_closeTo (closeTo_sampleShamirTail_uniform F n d t) (k α)
  · rw [Nat.cast_add, Nat.cast_one, add_div]
    ring

/-- Word-level threshold BLS verification against a random-oracle digest `h : P.G₀.Carrier d`:
rejects identity public keys (`pk = P.G₁.encode d 0`), zero digests (`h = 0`), non-canonical
signature words (`P.isElem₀ (d, sig) = false`), and signatures failing the pairing equation
`e(h, pk) = e(sig, g₁)`. -/
@[expose] def threshBLSVerifyDigest (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pk : List Bool) (h : P.G₀.Carrier d) (sig : List Bool) : Bool :=
  (pk != P.G₁.encode d 0) && (P.G₀.encode d h != P.G₀.encode d 0) && P.isElem₀ (d, sig) &&
    decide (P.pairEncoded (d, P.G₀.encode d h, pk) =
      P.pairEncoded (d, sig, P.G₁.encode d (P.G₁.generator d)))

/-- Exact acceptance characterization of `threshBLSVerifyDigest` for any canonical `G₁` public key
`P.G₁.encode d (α • P.G₁.generator d)`: accepts iff `α ≠ 0`, `h ≠ 0`, and
`sig = P.G₀.encode d (α • h)`. In particular, zero digests `h = 0`, zero keys `α = 0`, and the
zero signature `P.G₀.encode d 0` are universally rejected. -/
theorem threshBLSVerifyDigest_encode_eq_true_iff (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) (h : P.G₀.Carrier d) (sig : List Bool) :
    threshBLSVerifyDigest P d (P.G₁.encode d (α • P.G₁.generator d)) h sig = true ↔
      α ≠ 0 ∧ h ≠ 0 ∧ sig = P.G₀.encode d (α • h) := by
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hpk : (P.G₁.encode d (α • P.G₁.generator d) != P.G₁.encode d 0) = true ↔ α ≠ 0 := by
    simp only [bne_iff_ne, ne_eq, (P.G₁.encode_injective d).eq_iff, smul_eq_zero,
      P.G₁.generator_ne_zero d, or_false]
  have hh : (P.G₀.encode d h != P.G₀.encode d 0) = true ↔ h ≠ 0 := by
    simp only [bne_iff_ne, ne_eq, (P.G₀.encode_injective d).eq_iff]
  constructor
  · intro hok
    simp only [threshBLSVerifyDigest, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hα, hh0⟩, his⟩, hpair⟩ := hok
    obtain ⟨σ, _, hσ⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem his
    change P.G₀.Carrier d at σ
    dsimp only [DecodablePairingGroupFamily.toDecodableG₀] at hσ
    rw [← hσ, P.pairEncoded_encode, P.pairEncoded_encode, (P.GT.encode_injective d).eq_iff] at hpair
    have hσeq : σ = α • h :=
      P.pair_right_generator_injective d (by simpa [map_smul] using hpair.symm)
    exact ⟨hpk.mp hα, hh.mp hh0, hσeq ▸ hσ.symm⟩
  · rintro ⟨hα, hh0, rfl⟩
    simp only [threshBLSVerifyDigest, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hpk.mpr hα, hh.mpr hh0⟩, P.toDecodableG₀.isElem_encode d (α • h)⟩, ?_⟩
    simp [P.pairEncoded_encode, map_smul]

/-- Stateful oracle for the word-level static-corruption per-message-fresh threshold BLS EUF-CMA
game: hash queries consult `ROMSignature.oracle (P.G₀.Carrier d)`; partial-signing queries decode
`(i, m)` via `(Decoder.nat.pair Decoder.bits).decode`, require canonical `encProd encNat encBits`
framing and `i < N` (returning `[]` without modifying state otherwise), and otherwise return
`P.G₀.encode d (share_i • H(m))`, logging `m` iff `i ∉ corrupt`. -/
@[expose] noncomputable def wordThreshBLSOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {N t : ℕ} (ht : t < N) (hNq : N < P.G₀.order d)
    (corrupt : List ℕ) (α : ZMod (P.G₀.order d))
    (r : letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
      Shamir.Randomness (Shamir.zmodShamirParams ht hNq)) :
    ThreshBLSOracleOp × List Bool →
      StateT (List (List Bool × P.G₀.Carrier d) × List (List Bool)) PMF (List Bool)
  | (.hash, m), (cache, signed) => do
      let (h, cache') ← ROMSignature.oracle (P.G₀.Carrier d) m cache
      return (P.G₀.encode d h, (cache', signed))
  | (.partialSign, payload), (cache, signed) =>
      let decoded := (Decoder.nat.pair Decoder.bits).decode payload
      if encProd encNat encBits decoded == payload then
        if hi : decoded.1 < N then do
          let (h, cache') ← ROMSignature.oracle (P.G₀.Carrier d) decoded.2 cache
          let s :=
            letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
            Shamir.share (Shamir.zmodShamirParams ht hNq) r α ⟨decoded.1, hi⟩
          let signed' := if corrupt.contains decoded.1 then signed else decoded.2 :: signed
          return (P.G₀.encode d (s • h), (cache', signed'))
        else
          PMF.pure ([], (cache, signed))
      else
        PMF.pure ([], (cache, signed))

/-- Distinct honest party indices queried on `target` in a quota-tracking oracle log. -/
@[expose] def honestQueriedOn {α : Type*} [BEq α] (target : α) (log : List (ℕ × α)) : Finset ℕ :=
  (log.filterMap fun p => if p.2 == target then some p.1 else none).toFinset

/-- Distinct honest party indices queried on message `m` in a quota-tracking partial-signing log. -/
@[expose] def honestPartialSigners (m : List Bool) (log : List (ℕ × List Bool)) : Finset ℕ :=
  honestQueriedOn m log

/-- Stateful quota-tracking oracle for threshold BLS: enforces canonical `encProd encNat encBits`
framing and `i < N`, returning `P.G₀.encode d (share_i • H(m))` and recording `(i, m)` whenever
`i ∉ corrupt`. -/
@[expose] noncomputable def wordThreshBLSQuotaOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {N t : ℕ} (ht : t < N) (hNq : N < P.G₀.order d)
    (corrupt : List ℕ) (α : ZMod (P.G₀.order d))
    (r : letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
      Shamir.Randomness (Shamir.zmodShamirParams ht hNq)) :
    ThreshBLSOracleOp × List Bool →
      StateT (List (List Bool × P.G₀.Carrier d) × List (ℕ × List Bool)) PMF (List Bool)
  | (.hash, m), (cache, log) => do
      let (h, cache') ← ROMSignature.oracle (P.G₀.Carrier d) m cache
      return (P.G₀.encode d h, (cache', log))
  | (.partialSign, payload), (cache, log) =>
      let decoded := (Decoder.nat.pair Decoder.bits).decode payload
      if encProd encNat encBits decoded == payload then
        if hi : decoded.1 < N then do
          let (h, cache') ← ROMSignature.oracle (P.G₀.Carrier d) decoded.2 cache
          let s :=
            letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
            Shamir.share (Shamir.zmodShamirParams ht hNq) r α ⟨decoded.1, hi⟩
          let log' := if corrupt.contains decoded.1 then log else (decoded.1, decoded.2) :: log
          return (P.G₀.encode d (s • h), (cache', log'))
        else
          PMF.pure ([], (cache, log))
      else
        PMF.pure ([], (cache, log))

/-- Fixed-secret, fixed-Shamir-tail execution of the relaxed single-signer-compatible word-level
threshold BLS game (logging only honest queries outside `extendCorruptList` and using
`blsNativeROMScheme.verify`). -/
private noncomputable def wordThreshBLSEufCmaAt (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))]
    (A : WordThreshBLSForger P.toPairingGroupFamily) (n : ℕ)
    (α : ZMod (P.G₀.order (cfg.description n)))
    (r : letI : Fact (P.G₀.order (cfg.description n)).Prime := ⟨P.G₀.prime_order _⟩
      Shamir.Randomness (Shamir.zmodShamirParams (cfg.threshold_lt_numParties n)
        (cfg.numParties_lt_order n))) : Game :=
  let d := cfg.description n
  letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let params := Shamir.zmodShamirParams (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n)
  let jList := extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)
  let C := Shamir.Feldman.commit params (P.G₁.generator d) r α
  let commitWords := List.ofFn fun k : Fin (cfg.threshold n + 1) => P.G₁.encode d (C k)
  let corruptShares := (cfg.corrupt n).map fun i =>
    if hi : i < cfg.numParties n then (Shamir.share params r α ⟨i, hi⟩).val else 0
  (ProbOracleComp.runWith
      (wordThreshBLSOracle P.toPairingGroupFamily d (cfg.threshold_lt_numParties n)
        (cfg.numParties_lt_order n) jList α r)
      (A n d commitWords corruptShares) ([], [])).bind fun ⟨⟨mStar, sigStar⟩, ⟨cache, signed⟩⟩ =>
    ((OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
      ((P.blsNativeROMScheme n d).verify (P.G₁.encode d (α • P.G₁.generator d)) mStar sigStar)).run
      cache).map fun ⟨verified, _⟩ => verified && !signed.contains mStar

/-- **Static-corruption word-level per-message-fresh threshold BLS EUF-CMA game** (trusted Feldman
dealer, deterministic schedule `cfg`, zero-honest-query per-message freshness; intermediate step
toward [BonehShoup2023], §22.2, tracked under `#5684`). Samples a nonzero master secret
`α ← P.G₁.toFamily.sampleNonzeroExp n d` and a non-degenerate degree-`t` Shamir tail via
`sampleShamirTail`, publishes the encoded Feldman commitments and corrupt shares, runs `A` with
adaptive partial-signing (`wordThreshBLSOracle`, enforcing canonical `encProd encNat encBits`
framing) and random-oracle queries, and accepts iff `(m*, σ*)` passes `threshBLSVerifyDigest`
(rejecting zero digests and identity keys) and `m*` was never queried to an honest partial signer
(`i ∉ cfg.corrupt n`). When `(cfg.corrupt n).length < cfg.threshold n`, this freshness rule is
strictly weaker than threshold-quota freshness (`wordThreshBLSQuotaEufCmaGame`). -/
@[expose] noncomputable def wordThreshBLSEufCmaGame (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))]
    (A : WordThreshBLSForger P.toPairingGroupFamily) (n : ℕ) : Game :=
  let d := cfg.description n
  letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let params := Shamir.zmodShamirParams (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n)
  (ProbComp.eval (P.G₁.toFamily.sampleNonzeroExp n d)).bind fun αNat =>
    (ProbComp.eval (sampleShamirTail P.G₀ n d (cfg.threshold n))).bind fun rNats =>
      let α : ZMod (P.G₀.order d) := αNat
      let r : Shamir.Randomness params := fun k => (rNats.getD k.val 0 : ZMod (P.G₀.order d))
      let C := Shamir.Feldman.commit params (P.G₁.generator d) r α
      let commitWords := List.ofFn fun k : Fin (cfg.threshold n + 1) => P.G₁.encode d (C k)
      let corruptShares := (cfg.corrupt n).map fun i =>
        if hi : i < cfg.numParties n then (Shamir.share params r α ⟨i, hi⟩).val else 0
      (ProbOracleComp.runWith
          (wordThreshBLSOracle P.toPairingGroupFamily d (cfg.threshold_lt_numParties n)
            (cfg.numParties_lt_order n) (cfg.corrupt n) α r)
          (A n d commitWords corruptShares) ([], [])).bind
        fun ⟨⟨mStar, sigStar⟩, ⟨cache, signed⟩⟩ =>
        (ROMSignature.oracle (P.G₀.Carrier d) mStar cache).map fun ⟨h, _⟩ =>
          threshBLSVerifyDigest P d (P.G₁.encode d (α • P.G₁.generator d)) h sigStar &&
            !signed.contains mStar

/-- **Static-corruption trusted-dealer per-message-freshness threshold BLS EUF-CMA security**
(trusted Feldman dealing, fixed deterministic schedule `cfg`, zero-honest-query per-message
freshness, random-oracle model; tracked under `#5684` and `#5293`, not full [BonehShoup2023],
Theorems 22.4-22.5): every uniform strict oracle-PPT `WordThreshBLSForger` wins
`wordThreshBLSEufCmaGame P cfg A n` with negligible probability. -/
@[expose] def StaticPerMessageFreshThreshBLSEUFCMA (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))] : Prop :=
  ∀ A : WordThreshBLSForger P.toPairingGroupFamily, A.IsOraclePPT →
    Negligible fun n => Game.succProbability (wordThreshBLSEufCmaGame P cfg A n)

/-- **Static-corruption word-level threshold-quota BLS EUF-CMA game** (trusted Feldman dealer,
deterministic schedule `cfg`, Attack Game 22.9 threshold-quota freshness in the random-oracle
model): identical to `wordThreshBLSEufCmaGame` except partial-signing queries log `(i, m)` for
honest `i ∉ cfg.corrupt n` and a forgery `(m*, σ*)` is fresh iff
`(cfg.corrupt n).length + (honestPartialSigners m* log).card ≤ cfg.threshold n`. -/
@[expose] noncomputable def wordThreshBLSQuotaEufCmaGame (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))]
    (A : WordThreshBLSForger P.toPairingGroupFamily) (n : ℕ) : Game :=
  let d := cfg.description n
  letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let params := Shamir.zmodShamirParams (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n)
  (ProbComp.eval (P.G₁.toFamily.sampleNonzeroExp n d)).bind fun αNat =>
    (ProbComp.eval (sampleShamirTail P.G₀ n d (cfg.threshold n))).bind fun rNats =>
      let α : ZMod (P.G₀.order d) := αNat
      let r : Shamir.Randomness params := fun k => (rNats.getD k.val 0 : ZMod (P.G₀.order d))
      let C := Shamir.Feldman.commit params (P.G₁.generator d) r α
      let commitWords := List.ofFn fun k : Fin (cfg.threshold n + 1) => P.G₁.encode d (C k)
      let corruptShares := (cfg.corrupt n).map fun i =>
        if hi : i < cfg.numParties n then (Shamir.share params r α ⟨i, hi⟩).val else 0
      (ProbOracleComp.runWith
          (wordThreshBLSQuotaOracle P.toPairingGroupFamily d (cfg.threshold_lt_numParties n)
            (cfg.numParties_lt_order n) (cfg.corrupt n) α r)
          (A n d commitWords corruptShares) ([], [])).bind
        fun ⟨⟨mStar, sigStar⟩, ⟨cache, log⟩⟩ =>
        (ROMSignature.oracle (P.G₀.Carrier d) mStar cache).map fun ⟨h, _⟩ =>
          threshBLSVerifyDigest P d (P.G₁.encode d (α • P.G₁.generator d)) h sigStar &&
            decide ((cfg.corrupt n).length + (honestPartialSigners mStar log).card ≤
              cfg.threshold n)

/-- **Static-corruption trusted-dealer threshold-quota BLS EUF-CMA security** (trusted Feldman
dealing, fixed deterministic schedule `cfg`, Attack Game 22.9 threshold-quota freshness
`|corrupt n| + |honestPartialSigners m* log| ≤ threshold n`, random-oracle model): every uniform
strict oracle-PPT `WordThreshBLSForger` wins `wordThreshBLSQuotaEufCmaGame P cfg A n` with
negligible probability. -/
@[expose] def StaticThreshBLSEUFCMA (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))] : Prop :=
  ∀ A : WordThreshBLSForger P.toPairingGroupFamily, A.IsOraclePPT →
    Negligible fun n => Game.succProbability (wordThreshBLSQuotaEufCmaGame P cfg A n)

private theorem runWith_quotaOracle_map_filter {P : PairingGroupFamily} {d : P.G₀.Desc}
    [Fintype (P.G₀.Carrier d)] {N t : ℕ} {ht : t < N} {hNq : N < P.G₀.order d}
    {corrupt mask : List ℕ} (hsub : ∀ i ∈ corrupt, i ∈ mask) (α : ZMod (P.G₀.order d))
    (r : letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
      Shamir.Randomness (Shamir.zmodShamirParams ht hNq))
    (prog : FunctionOracleComp ThreshBLSOracleOp (List Bool × List Bool)) :
    (ProbOracleComp.runWith (wordThreshBLSQuotaOracle P d ht hNq corrupt α r) prog ([], [])).map
        (fun ⟨a, cache, log⟩ =>
          (a, (cache, (log.filter fun p => !mask.contains p.1).map Prod.snd))) =
      ProbOracleComp.runWith (wordThreshBLSOracle P d ht hNq mask α r) prog ([], []) :=
  ProbOracleComp.runWith_map_state
    (wordThreshBLSQuotaOracle P d ht hNq corrupt α r)
    (wordThreshBLSOracle P d ht hNq mask α r)
    (represent := fun s => (s.1, (s.2.filter fun p => !mask.contains p.1).map Prod.snd))
    (fun ⟨op, word⟩ ⟨cache, log⟩ => by
      cases op with
      | hash => simp [wordThreshBLSQuotaOracle, wordThreshBLSOracle, pmf_norm]
      | partialSign =>
        simp only [wordThreshBLSQuotaOracle, wordThreshBLSOracle]
        split_ifs with h1 h2 h3 h4 h5
        · simp [pmf_norm]
        · exact absurd (hsub _ (List.contains_iff_mem.mp h3))
            (fun h => h4 (List.contains_iff_mem.mpr h))
        · simp only [List.contains_eq_mem] at h5
          simp [h5, pmf_norm]
        · simp only [List.contains_eq_mem] at h5
          simp [h5, pmf_norm]
        · simp [pmf_norm]
        · simp [pmf_norm])
    prog ([], [])

/-- At maximal static corruption (`k = t`), any quota-tracking oracle whose per-step transition
projects to a per-target oracle via `List.map Prod.snd` induces the exact same game distribution
as the per-target game. -/
theorem runWith_quota_bind_eq_of_maximal {Query : Type} {spec : Query → Type}
    {Cache Proof Target Digest : Type} [BEq Target] [LawfulBEq Target]
    (quotaO : (q : Query) → StateT (Cache × List (ℕ × Target)) PMF (spec q))
    (plainO : (q : Query) → StateT (Cache × List Target) PMF (spec q))
    (hstep : ∀ q s,
      (quotaO q s).map (fun ⟨a, c, l⟩ => (a, (c, l.map Prod.snd))) =
        plainO q (s.1, s.2.map Prod.snd))
    (prog : ProbOracleComp spec (Target × Proof)) (c0 : Cache)
    (post : Target → Cache → PMF Digest) (chk : Target → Proof → Digest → Bool)
    {k t : ℕ} (hk : k = t) :
    (ProbOracleComp.runWith quotaO prog (c0, [])).bind
        (fun ⟨⟨x, pf⟩, ⟨c, log⟩⟩ =>
          (post x c).map fun y =>
            chk x pf y && decide (k + (honestQueriedOn x log).card ≤ t)) =
      (ProbOracleComp.runWith plainO prog (c0, [])).bind
        (fun ⟨⟨x, pf⟩, ⟨c, queried⟩⟩ =>
          (post x c).map fun y => chk x pf y && !queried.contains x) := by
  have hmap : (ProbOracleComp.runWith quotaO prog (c0, [])).map
      (fun (a, s') => (a, (s'.1, s'.2.map Prod.snd))) =
      ProbOracleComp.runWith plainO prog (c0, []) :=
    ProbOracleComp.runWith_map_state quotaO plainO
      (fun s : Cache × List (ℕ × Target) => (s.1, s.2.map Prod.snd)) hstep prog (c0, [])
  rw [← hmap, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨x, pf⟩, ⟨c, log⟩⟩ _ => ?_
  have hfresh : decide (k + (honestQueriedOn x log).card ≤ t) =
      !(log.map Prod.snd).contains x := by
    rw [hk, Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not,
      show t + (honestQueriedOn x log).card ≤ t ↔ (honestQueriedOn x log).card = 0 by omega,
      Finset.card_eq_zero, honestQueriedOn, List.toFinset_eq_empty_iff,
      List.eq_nil_iff_forall_not_mem]
    simp only [List.mem_filterMap, List.mem_map, not_exists, not_and]
    refine ⟨fun h p hp hpx => h p.1 p hp (by simp [hpx]), fun h _ p hp hsome => ?_⟩
    split_ifs at hsome with heq
    exact h p hp (beq_iff_eq.mp heq)
  simp only [Function.comp_def, hfresh]

/-- At maximal static coalitions `(cfg.corrupt n).length = cfg.threshold n`, threshold-quota
freshness and zero-honest-query per-message freshness coincide identically:
`wordThreshBLSQuotaEufCmaGame P cfg A n = wordThreshBLSEufCmaGame P cfg A n`. -/
theorem wordThreshBLSQuotaGame_eq_of_maximalCorrupt
    (P : DecodablePairingGroupFamily) (cfg : ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))]
    (A : WordThreshBLSForger P.toPairingGroupFamily) (n : ℕ)
    (hmax : (cfg.corrupt n).length = cfg.threshold n) :
    wordThreshBLSQuotaEufCmaGame P cfg A n = wordThreshBLSEufCmaGame P cfg A n := by
  unfold wordThreshBLSQuotaEufCmaGame wordThreshBLSEufCmaGame
  peel_binds αNat rNats
  dsimp only [honestPartialSigners]
  refine runWith_quota_bind_eq_of_maximal
    (spec := fun _ : ThreshBLSOracleOp × List Bool => List Bool)
    (wordThreshBLSQuotaOracle P.toPairingGroupFamily (cfg.description n)
      (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n) (cfg.corrupt n)
      (αNat : ZMod (P.G₀.order (cfg.description n))) _)
    (wordThreshBLSOracle P.toPairingGroupFamily (cfg.description n)
      (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n) (cfg.corrupt n)
      (αNat : ZMod (P.G₀.order (cfg.description n))) _) ?_ _ []
    (fun m c => ROMSignature.oracle (P.G₀.Carrier (cfg.description n)) m c)
    (fun _ s y => threshBLSVerifyDigest P (cfg.description n)
      (P.G₁.encode (cfg.description n)
        ((αNat : ZMod (P.G₀.order (cfg.description n))) • P.G₁.generator (cfg.description n)))
      y.1 s) hmax
  rintro ⟨op, _⟩ ⟨_, _⟩
  cases op with
  | hash => simp [wordThreshBLSQuotaOracle, wordThreshBLSOracle, pmf_norm]
  | partialSign =>
    simp only [wordThreshBLSQuotaOracle, wordThreshBLSOracle]
    split_ifs <;> simp [pmf_norm]

/-! ### Explicit uniform strict oracle-PPT reduction to single-signer native BLS -/

/-- Caller context for the stateless open threshold-BLS-to-single-BLS oracle adapter. -/
private structure ThreshToBLSCaller (P : PairingGroupFamily) where
  secParam : ℕ
  groupParameters : P.G₀.Desc
  numParties : ℕ
  corrupt : List ℕ
  jList : List ℕ
  shares : List ℕ
  commitments : List (List Bool)
  corruptShares : List ℕ

private enc_structure encThreshToBLSCaller (P : PairingGroupFamily) : ThreshToBLSCaller P where
  secParam : encUnary,
  groupParameters : P.G₀.encDesc,
  numParties : encNat,
  corrupt : (encList encNat),
  jList : (encList encNat),
  shares : (encList encNat),
  commitments : (encList encBits),
  corruptShares : (encList encNat)

/-- Stateless open oracle handler simulating `ThreshBLSOracleOp` queries from single-signer native
BLS oracle channels (`false` = sign, `true` = hash) and the presampled shares `(jList, shares)`:
validates canonical `encProd encNat encBits` framing and answers every `i ∈ caller.jList` locally
from `lookupShareMod` without querying the external signing oracle. -/
private noncomputable def threshToSingleBLSHandler (P : PairingGroupFamily)
    (caller : ThreshToBLSCaller P) :
    ThreshBLSOracleOp × List Bool → FunctionOracleComp Bool (List Bool)
  | (.hash, m) =>
      List.take (P.G₀.elemLenBound caller.groupParameters) <$> ProbOracleComp.query (true, m)
  | (.partialSign, payload) =>
      let decoded := (Decoder.nat.pair Decoder.bits).decode payload
      let i := decoded.1
      let m := decoded.2
      if encProd encNat encBits decoded == payload then
        if i < caller.numParties then
          let d := caller.groupParameters
          let cap := P.G₀.elemLenBound d
          if caller.jList.contains i then do
            let hWord ← List.take cap <$> ProbOracleComp.query (true, m)
            let s := lookupShareMod (P.G₀.order d) (caller.jList.zip caller.shares) i
            return P.G₀.smul (d, s, hWord)
          else do
            let σFullWord ← List.take cap <$> ProbOracleComp.query (false, m)
            let hWord ← List.take cap <$> ProbOracleComp.query (true, m)
            return simPartialSigWord P d caller.jList caller.shares σFullWord hWord i
        else
          pure []
      else
        pure []

/-- Explicit uniform strict oracle-PPT word-level reduction from static-corruption threshold BLS to
single-signer native BLS (`DecodablePairingGroupFamily.blsNativeROMScheme`): extends
`cfg.corrupt n` computably to `cfg.threshold n` parties, samples `cfg.threshold n` shares via
`P.G₀.sampleExp n d`, interpolates the `cfg.threshold n + 1` simulated Feldman commitments in `G₁`
from the single-signer challenge `pk`, and simulates `A`'s partial-signing and hash oracles via
`ProbOracleComp.simulate`. -/
noncomputable def threshToSingleBLSWordForger (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily)
    (A : WordThreshBLSForger P.toPairingGroupFamily) :
    ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool) :=
  fun n pkWord => do
    let d := cfg.description n
    let t := cfg.threshold n
    let N := cfg.numParties n
    let corrupt := cfg.corrupt n
    let jList := extendCorruptList N t corrupt
    let shares ← ProbOracleComp.sample (OracleComp.replicate t (P.G₀.sampleExp n d))
    let commits := simCommitWords P.toPairingGroupFamily d t pkWord jList shares
    let q := P.G₀.order d
    let corruptShares := (shares.take corrupt.length).map (· % q)
    let caller : ThreshToBLSCaller P.toPairingGroupFamily :=
      ⟨n, d, N, corrupt, jList, shares, commits, corruptShares⟩
    ProbOracleComp.simulate (threshToSingleBLSHandler P.toPairingGroupFamily caller)
      (A n d commits corruptShares)

/-! ### Efficiency certificate for `threshToSingleBLSWordForger` -/

@[local fun_prop]
private theorem computableInPolyTime_simCommitWordAt (P : PairingGroupFamily)
    {α : Type} {input : α ↪ List Bool}
    {d : α → P.G₀.Desc} {pkWord : α → List Bool}
    {allNodes jNodes σList : α → List ℕ} {k : α → ℕ}
    (hd : ComputableInPolyTime d input P.G₀.encDesc)
    (hpk : ComputableInPolyTime pkWord input encBits)
    (hall : ComputableInPolyTime allNodes input (encList encNat))
    (hj : ComputableInPolyTime jNodes input (encList encNat))
    (hσ : ComputableInPolyTime σList input (encList encNat))
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime
      (fun a => simCommitWordAt P (d a) (pkWord a) (allNodes a) (jNodes a) (σList a) (k a))
      input encBits := by
  have _ := P.G₀.computableInPolyTime_order
  have hc0 : ComputableInPolyTime
      (fun a => (lagrangeBasisCoeffsNat (P.G₀.order (d a)) (allNodes a) 0).getD (k a) 0)
      input encNat := by realize_ppt
  have hc1 : ComputableInPolyTime
      (fun a => PrimeOrderGroupFamily.dotProductNat (P.G₀.order (d a))
        ((jNodes a).map fun node =>
          (lagrangeBasisCoeffsNat (P.G₀.order (d a)) (allNodes a) node).getD (k a) 0) (σList a))
      input encNat :=
    PrimeOrderGroupFamily.computableInPolyTime_dotProductNat P.G₀ hd
      (ComputableInPolyTime.mapWithInput hj (by realize_ppt)) hσ
  have hs0 := P.G₁.computableInPolyTime_smul.comp (hd.prod (hc0.prod hpk))
  have hs1 := P.G₁.computableInPolyTime_smul.comp
    (hd.prod (hc1.prod (P.G₁.computableInPolyTime_generator.comp hd)))
  exact P.G₁.computableInPolyTime_add.comp (hd.prod (hs0.prod hs1))

@[local fun_prop]
private theorem computableInPolyTime_simCommitWords (P : PairingGroupFamily)
    {α : Type} {input : α ↪ List Bool}
    {d : α → P.G₀.Desc} {t : α → ℕ} {pkWord : α → List Bool}
    {jList σList : α → List ℕ}
    (hd : ComputableInPolyTime d input P.G₀.encDesc)
    (ht : ComputableInPolyTime t input encUnary)
    (hpk : ComputableInPolyTime pkWord input encBits)
    (hj : ComputableInPolyTime jList input (encList encNat))
    (hσ : ComputableInPolyTime σList input (encList encNat)) :
    ComputableInPolyTime (fun a => simCommitWords P (d a) (t a) (pkWord a) (jList a) (σList a))
      input (encList encBits) := by
  realize_ppt [simCommitWords]

@[local fun_prop]
private theorem computableInPolyTime_simPartialSigWord (P : PairingGroupFamily)
    {α : Type} {input : α ↪ List Bool}
    {d : α → P.G₀.Desc} {jList σList : α → List ℕ}
    {σFullWord hWord : α → List Bool} {i : α → ℕ}
    (hd : ComputableInPolyTime d input P.G₀.encDesc)
    (hj : ComputableInPolyTime jList input (encList encNat))
    (hσ : ComputableInPolyTime σList input (encList encNat))
    (hfull : ComputableInPolyTime σFullWord input encBits)
    (hh : ComputableInPolyTime hWord input encBits)
    (hi : ComputableInPolyTime i input encNat) :
    ComputableInPolyTime
      (fun a => simPartialSigWord P (d a) (jList a) (σList a) (σFullWord a) (hWord a) (i a))
      input encBits := by
  have _ := P.G₀.computableInPolyTime_order
  have _ := P.G₀.computableInPolyTime_smul
  have _ := P.G₀.computableInPolyTime_add
  realize_ppt [simPartialSigWord]

@[local fun_prop]
private theorem computableInPolyTime_lookupShareMod {α : Type} {input : α ↪ List Bool}
    {q : α → ℕ} {pairs : α → List (ℕ × ℕ)} {i : α → ℕ}
    (hq : ComputableInPolyTime q input encNat)
    (hp : ComputableInPolyTime pairs input (encList (encProd encNat encNat)))
    (hi : ComputableInPolyTime i input encNat) :
    ComputableInPolyTime (fun a => lookupShareMod (q a) (pairs a) (i a)) input encNat := by
  realize_ppt [lookupShareMod]

private abbrev encThreshHandlerInput (P : PairingGroupFamily) :=
  encStatelessHandlerCall (encThreshToBLSCaller P) (encFinEnum ThreshBLSOracleOp)

private theorem isOraclePPTOn_threshToSingleBLSHandler (P : PairingGroupFamily) :
    IsOraclePPTOn (encThreshHandlerInput P) encBits
      (fun ⟨caller, req⟩ => threshToSingleBLSHandler P caller req) := by
  have _ := (Decoder.nat.pair Decoder.bits).computableInPolyTime
  have _ := P.G₀.computableInPolyTime_order
  have _ := P.G₀.computableInPolyTime_smul
  realize_oracle_ppt [threshToSingleBLSHandler, encThreshHandlerInput]

/-- `threshToSingleBLSWordForger` is uniform strict oracle-PPT whenever `A` is uniform strict
oracle-PPT. -/
theorem isOraclePPT_threshToSingleBLSWordForger (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily)
    {A : WordThreshBLSForger P.toPairingGroupFamily} (hA : A.IsOraclePPT) :
    IsOraclePPT (encProd encBits encBits) (threshToSingleBLSWordForger P cfg A) := by
  dsimp only [WordThreshBLSForger.IsOraclePPT] at hA
  have _ := cfg.computableInPolyTime_description
  have _ := cfg.computableInPolyTime_numParties
  have _ := cfg.computableInPolyTime_threshold
  have _ := cfg.computableInPolyTime_corrupt
  have _ := ComputableInPolyTime.unary_to_binary.comp cfg.computableInPolyTime_numParties
  have _ := P.G₀.computableInPolyTime_order
  have _ := isOraclePPTOn_threshToSingleBLSHandler P.toPairingGroupFamily
  realize_oracle_ppt [threshToSingleBLSWordForger]

/-! ### Exact single-query simulation and concrete game-hop reduction to native BLS -/

private theorem threshToBls_step_sim (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily) (n : ℕ)
    [Fintype (P.G₀.Carrier (cfg.description n))]
    (α : ZMod (P.G₀.order (cfg.description n)))
    (r : letI : Fact (P.G₀.order (cfg.description n)).Prime := ⟨P.G₀.prime_order _⟩
      Shamir.Randomness (Shamir.zmodShamirParams (cfg.threshold_lt_numParties n)
        (cfg.numParties_lt_order n)))
    (σList : List ℕ) (hσlen : σList.length = cfg.threshold n)
    (hσ : ∀ idx
      (h1 : idx < (extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)).length)
      (h2 : idx < σList.length),
      letI : Fact (P.G₀.order (cfg.description n)).Prime := ⟨P.G₀.prime_order _⟩
      (σList[idx] : ZMod (P.G₀.order (cfg.description n))) =
        Shamir.share (Shamir.zmodShamirParams (cfg.threshold_lt_numParties n)
          (cfg.numParties_lt_order n)) r α
          ⟨(extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n))[idx],
            extendCorruptList_lt (cfg.corrupt_lt n) (List.getElem_mem h1)⟩)
    (commits : List (List Bool)) (corruptShares : List ℕ)
    (q : ThreshBLSOracleOp × List Bool)
    (st : List (List Bool × List Bool) × List (List Bool × P.G₀.Carrier (cfg.description n))) :
    let d := cfg.description n
    let jList := extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)
    let caller : ThreshToBLSCaller P.toPairingGroupFamily :=
      ⟨n, d, cfg.numParties n, cfg.corrupt n, jList, σList, commits, corruptShares⟩
    (ProbOracleComp.runWith (P.blsLoggedWordHandler d α)
        (threshToSingleBLSHandler P.toPairingGroupFamily caller q) st).map
        (fun ⟨a, pairs, cache⟩ => (a, (cache, pairs.map Prod.fst))) =
      wordThreshBLSOracle P.toPairingGroupFamily d (cfg.threshold_lt_numParties n)
        (cfg.numParties_lt_order n) jList α r q (st.2, st.1.map Prod.fst) := by
  intro d jList caller
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨hjnd, hjlt, hjlen⟩ := extendCorruptList_cfg cfg n
  rcases q with ⟨op, word⟩
  cases op with
  | hash =>
    simp only [threshToSingleBLSHandler, wordThreshBLSOracle,
      PairingGroupFamily.blsLoggedWordHandler, runWith_norm, pmf_norm]
    exact PMF.bind_congr_on_support _ _ _ fun ⟨h, _⟩ _ => by
      simp [caller, d, List.take_of_length_le (P.G₀.length_encode_le_elemLenBound d h)]
  | partialSign =>
    simp only [threshToSingleBLSHandler, wordThreshBLSOracle]
    rcases hdec : (Decoder.nat.pair Decoder.bits).decode word with ⟨i, m⟩
    by_cases hcanon : encProd encNat encBits (i, m) = word
    · simp only [hcanon, beq_self_eq_true, ↓reduceIte]
      by_cases hi : i < cfg.numParties n
      · simp only [hi, ↓reduceIte, ↓reduceDIte, caller]
        by_cases hj : jList.contains i
        · simp only [hj, ↓reduceIte, PairingGroupFamily.blsLoggedWordHandler, runWith_norm,
            pmf_norm]
          refine PMF.bind_congr_on_support _ _ _ fun ⟨h, _⟩ _ => ?_
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.contains_iff_mem.mp hj)
          rw [List.take_of_length_le (P.G₀.length_encode_le_elemLenBound d h), P.G₀.smul_encode,
            lookupShareMod_zip_eq (q := P.G₀.order d) hjnd (hjlen.trans hσlen.symm) hidx
              (hσlen.symm ▸ hjlen ▸ hidx),
            hσ idx hidx (hσlen.symm ▸ hjlen ▸ hidx)]
        · simp only [hj, Bool.false_eq_true, ↓reduceIte, PairingGroupFamily.blsLoggedWordHandler,
            runWith_norm, pmf_norm]
          refine PMF.bind_congr_on_support _ _ _ fun ⟨h, cache'⟩ hres => ?_
          have hhit := ROMSignature.run_oracle_of_lookup_eq_some
            ((@RandomOracle.mem_support_memoize_lookup (List Bool) (P.G₀.Carrier d)
              instBEqOfDecidableEq _ _ m _ _ _ hres).1)
          change ((ROMSignature.oracle (P.G₀.Carrier d) m).run cache').bind _ = _
          rw [hhit, PMF.pure_bind]
          simp only [d, List.map_cons,
            List.take_of_length_le (P.G₀.length_encode_le_elemLenBound _ (α • h)),
            List.take_of_length_le (P.G₀.length_encode_le_elemLenBound _ h)]
          rw [simPartialSigWord_eq_share P.toPairingGroupFamily d (cfg.threshold_lt_numParties n)
            (cfg.numParties_lt_order n) hjnd hjlt hjlen α r hσlen hσ h ⟨i, hi⟩]
      · simp [hi, caller, runWith_norm]
    · simp only [beq_eq_false_iff_ne.mpr hcanon, Bool.false_eq_true, ↓reduceIte,
        runWith_norm, pmf_norm]

/-- Per-secret execution equality between `threshToSingleBLSWordForger` (with fixed share list
`σList`) and `wordThreshBLSOracle` (with the interpolated Shamir tail `r`). -/
private theorem runWith_threshToSingleBLS_fixed_eq (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily) (n : ℕ)
    [Fintype (P.G₀.Carrier (cfg.description n))]
    (A : WordThreshBLSForger P.toPairingGroupFamily)
    (α : ZMod (P.G₀.order (cfg.description n))) (σList : List ℕ)
    (hσlen : σList.length = cfg.threshold n) :
    let d := cfg.description n
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    let params := Shamir.zmodShamirParams (cfg.threshold_lt_numParties n)
      (cfg.numParties_lt_order n)
    let jList := extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)
    let J := listToFinsetFin (cfg.numParties n) jList
    let hJcard : J.card = params.threshold := card_extendCorruptList_finset cfg n
    let σJ : J → ZMod (P.G₀.order d) := fun j =>
      (lookupShareMod (P.G₀.order d) (jList.zip σList) j.val.val : ZMod (P.G₀.order d))
    let r := Shamir.interpCoeffs params J hJcard.le α σJ
    let pkWord := P.G₁.encode d (α • P.G₁.generator d)
    let commits := simCommitWords P.toPairingGroupFamily d (cfg.threshold n) pkWord jList σList
    let corruptShares := (σList.take (cfg.corrupt n).length).map (· % P.G₀.order d)
    let caller : ThreshToBLSCaller P.toPairingGroupFamily :=
      ⟨n, d, cfg.numParties n, cfg.corrupt n, jList, σList, commits, corruptShares⟩
    (ProbOracleComp.runWith (P.blsLoggedWordHandler d α)
        (ProbOracleComp.simulate (threshToSingleBLSHandler P.toPairingGroupFamily caller)
          (A n d commits corruptShares)) ([], [])).map
        (fun ⟨a, pairs, cache⟩ => (a, (cache, pairs.map Prod.fst))) =
      ProbOracleComp.runWith
        (wordThreshBLSOracle P.toPairingGroupFamily d (cfg.threshold_lt_numParties n)
          (cfg.numParties_lt_order n) jList α r)
        (A n d
          (List.ofFn fun k : Fin (cfg.threshold n + 1) =>
            P.G₁.encode d (Shamir.Feldman.commit params (P.G₁.generator d) r α k))
          ((cfg.corrupt n).map fun i =>
            if hi : i < cfg.numParties n then (Shamir.share params r α ⟨i, hi⟩).val else 0))
        ([], []) := by
  intro d params jList J hJcard σJ r pkWord commits corruptShares caller
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨hjnd, hjlt, hjlen⟩ := extendCorruptList_cfg cfg n
  have hσ (idx : ℕ) (h1 : idx < jList.length) (h2 : idx < σList.length) :
      (σList[idx] : ZMod (P.G₀.order d)) =
        Shamir.share params r α ⟨jList[idx], hjlt _ (List.getElem_mem h1)⟩ :=
    (lookupShareMod_zip_eq (q := P.G₀.order d) hjnd (by omega) h1 h2).symm.trans
      (Shamir.share_interpCoeffs params J hJcard.le α σJ
        ⟨⟨jList[idx], hjlt _ (List.getElem_mem h1)⟩,
          mem_listToFinsetFin.mpr (List.getElem_mem h1)⟩).symm
  have hcommits : commits = List.ofFn fun k : Fin (cfg.threshold n + 1) =>
      P.G₁.encode d (Shamir.Feldman.commit params (P.G₁.generator d) r α k) :=
    simCommitWords_eq_commit P.toPairingGroupFamily d (cfg.threshold_lt_numParties n)
      (cfg.numParties_lt_order n) hjnd hjlt hjlen α r hσlen hσ
  have hcorShares : corruptShares = (cfg.corrupt n).map fun i =>
      if hi : i < cfg.numParties n then (Shamir.share params r α ⟨i, hi⟩).val else 0 := by
    have hclen : (cfg.corrupt n).length ≤ σList.length := hσlen ▸ cfg.corrupt_length_le n
    apply List.ext_getElem (by simp [corruptShares, Nat.min_eq_left hclen])
    intro idx _ h2
    have hidxC : idx < (cfg.corrupt n).length := by simpa using h2
    simp only [corruptShares, List.getElem_map, List.getElem_take,
      cfg.corrupt_lt n _ (List.getElem_mem hidxC), ↓reduceDIte]
    rw [← ZMod.val_natCast (n := P.G₀.order d) σList[idx],
      hσ idx (hjlen.symm ▸ hσlen ▸ lt_of_lt_of_le hidxC hclen) (lt_of_lt_of_le hidxC hclen)]
    simp [jList, extendCorruptList, List.getElem_append_left hidxC]
  rw [hcommits, hcorShares, ProbOracleComp.runWith_simulate]
  simpa only [List.map_nil] using ProbOracleComp.runWith_map_state _ _
    (represent := fun s => (s.2, s.1.map Prod.fst))
    (fun q s => threshToBls_step_sim P cfg n α r σList hσlen hσ commits corruptShares q s)
    (A n d _ _) ([], [])

private theorem eval_wordEufCmaGame_threshToSingleBLS_eq (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily) (n : ℕ)
    [∀ m, Fintype (P.G₀.Carrier (cfg.description m))]
    (A : WordThreshBLSForger P.toPairingGroupFamily) :
    let d := cfg.description n
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    let params := Shamir.zmodShamirParams (cfg.threshold_lt_numParties n)
      (cfg.numParties_lt_order n)
    let jList := extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)
    let J := listToFinsetFin (cfg.numParties n) jList
    let hJcard : J.card = params.threshold := card_extendCorruptList_finset cfg n
    wordEufCmaGame ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ (P.blsNativeROMScheme n d)
        (threshToSingleBLSWordForger P cfg A n) =
      (ProbComp.eval (P.G₁.toFamily.sampleExp n d)).bind fun αNat =>
        (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) (cfg.threshold n)).bind fun σFin =>
          let α : ZMod (P.G₀.order d) := αNat
          let σJ : J → ZMod (P.G₀.order d) := fun j =>
            (lookupShareMod (P.G₀.order d) (jList.zip (List.ofFn σFin)) j.val.val :
              ZMod (P.G₀.order d))
          wordThreshBLSEufCmaAt P cfg A n α (Shamir.interpCoeffs params J hJcard.le α σJ) := by
  intro d params jList J hJcard
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  simp only [wordEufCmaGame, worldGame, eval_world_worldRealize, pmf_norm]
  rw [show (P.blsNativeROMScheme n d).keyGen = _ from P.G₁.toFamily.eval_schnorrSigKeyGen n d]
  simp only [PMF.bind_map, Function.comp_def]
  peel_binds αNat
  rw [P.runWith_runLogged_routeWord_blsNativeROMScheme n d αNat]
  simp only [threshToSingleBLSWordForger, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbComp.eval_replicate_iid, pmf_norm]
  peel_binds σFin
  dsimp only [wordThreshBLSEufCmaAt, Function.comp_def]
  rw [← runWith_threshToSingleBLS_fixed_eq P cfg n A αNat (List.ofFn σFin) List.length_ofFn,
    PMF.bind_map]
  exact PMF.bind_congr_on_support _ _ _ fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ => rfl

private def equivJ_of_extendCorruptList {N t : ℕ} {jList : List ℕ}
    (hnd : jList.Nodup) (hlt : ∀ j ∈ jList, j < N) (hjlen : jList.length = t) :
    Fin t ≃ listToFinsetFin N jList :=
  { toFun := fun k => ⟨⟨jList[k.val]'(by omega), hlt _ (List.getElem_mem _)⟩,
      mem_listToFinsetFin.mpr (List.getElem_mem _)⟩
    invFun := fun j =>
      ⟨jList.idxOf j.val.val, by
        rw [← hjlen]
        exact List.idxOf_lt_length_of_mem (mem_listToFinsetFin.mp j.property)⟩
    left_inv := fun k => Fin.ext (List.Nodup.idxOf_getElem hnd k.val (by omega))
    right_inv := fun j => Subtype.ext (Fin.ext (List.getElem_idxOf
      (List.idxOf_lt_length_of_mem (mem_listToFinsetFin.mp j.property)))) }

private theorem map_iid_lookupShareMod (P : PairingGroupFamily)
    (cfg : ThreshBLSSchedule P) (n : ℕ) (μ : PMF (ZMod (P.G₀.order (cfg.description n)))) :
    let d := cfg.description n
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    let jList := extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)
    (PMF.iid μ (cfg.threshold n)).map
        (fun (f : Fin (cfg.threshold n) → ZMod (P.G₀.order d))
          (j : listToFinsetFin (cfg.numParties n) jList) =>
          (lookupShareMod (P.G₀.order d) (jList.zip (List.ofFn fun k => (f k).val)) j.val.val :
            ZMod (P.G₀.order d))) =
      PMF.pi fun _ : listToFinsetFin (cfg.numParties n) jList => μ := by
  intro d jList
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨hnd, hlt, hjlen⟩ := extendCorruptList_cfg cfg n
  let e : Fin (cfg.threshold n) ≃ listToFinsetFin (cfg.numParties n) jList :=
    equivJ_of_extendCorruptList hnd hlt hjlen
  have hfun : (fun (f : Fin (cfg.threshold n) → ZMod (P.G₀.order d))
        (j : listToFinsetFin (cfg.numParties n) jList) =>
        (lookupShareMod (P.G₀.order d) (jList.zip (List.ofFn fun k => (f k).val)) j.val.val :
          ZMod (P.G₀.order d))) = fun f j => f (e.symm j) := by
    funext f j
    let idx := (e.symm j).val
    have hidx1 : idx < jList.length := by rw [hjlen]; exact (e.symm j).isLt
    have hidx2 : idx < (List.ofFn fun k : Fin (cfg.threshold n) => (f k).val).length := by
      rw [List.length_ofFn]; exact (e.symm j).isLt
    have hget : jList[idx]'hidx1 = j.val.val := by simp [e, equivJ_of_extendCorruptList, idx]
    rw [← hget, lookupShareMod_zip_eq (q := P.G₀.order d) hnd
      (by rw [hjlen, List.length_ofFn]) hidx1 hidx2]
    simp [idx]
  rw [hfun, PMF.iid_eq_pi]
  exact PMF.pi_map_comp_equiv μ e.symm

private theorem lookupShareMod_ofFn_eq_val (P : PairingGroupFamily)
    (cfg : ThreshBLSSchedule P) (n : ℕ) (σFin : Fin (cfg.threshold n) → ℕ)
    (j : listToFinsetFin (cfg.numParties n)
      (extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n))) :
    let d := cfg.description n
    let jList := extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)
    (lookupShareMod (P.G₀.order d) (jList.zip (List.ofFn σFin)) j.val.val : ZMod (P.G₀.order d)) =
      (lookupShareMod (P.G₀.order d)
        (jList.zip (List.ofFn fun k : Fin (cfg.threshold n) =>
          ((σFin k : ZMod (P.G₀.order d))).val))
        j.val.val : ZMod (P.G₀.order d)) := by
  intro d jList
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨hnd, _, hjlen⟩ := extendCorruptList_cfg cfg n
  obtain ⟨idx, hidx, hjget⟩ := List.mem_iff_getElem.mp (mem_listToFinsetFin.mp j.property)
  have hidx2 : idx < cfg.threshold n := hjlen ▸ hidx
  rw [← hjget,
    lookupShareMod_zip_eq (q := P.G₀.order d) hnd (by rw [hjlen, List.length_ofFn]) hidx
      (by simpa using hidx2),
    lookupShareMod_zip_eq (q := P.G₀.order d) hnd (by rw [hjlen, List.length_ofFn]) hidx
      (by simpa using hidx2)]
  simp

private theorem succProbability_wordThreshBLSEufCmaGame_le_relaxed
    (P : DecodablePairingGroupFamily) (cfg : ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ m, Fintype (P.G₀.Carrier (cfg.description m))]
    (A : WordThreshBLSForger P.toPairingGroupFamily) (n : ℕ) :
    Game.succProbability (wordThreshBLSEufCmaGame P cfg A n) ≤
      Game.succProbability
        ((ProbComp.eval (P.G₁.toFamily.sampleNonzeroExp n (cfg.description n))).bind fun αNat =>
          (ProbComp.eval (sampleShamirTail P.G₀ n (cfg.description n) (cfg.threshold n))).bind
            fun rNats =>
              wordThreshBLSEufCmaAt P cfg A n (αNat : ZMod (P.G₀.order (cfg.description n)))
                fun k => (rNats.getD k.val 0 : ZMod (P.G₀.order (cfg.description n)))) := by
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) (PMF.bind_apply_mono_on_support _ true
    fun _ _ => PMF.bind_apply_mono_on_support _ true fun _ _ => ?_)
  simp only [wordThreshBLSEufCmaAt,
    ← runWith_quotaOracle_map_filter (corrupt := cfg.corrupt n) (fun _ h => h),
    ← runWith_quotaOracle_map_filter (corrupt := cfg.corrupt n)
      (mask := extendCorruptList _ _ _) (fun _ h => List.mem_append_left _ h), PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ => ?_
  simp only [DecodablePairingGroupFamily.blsNativeROMScheme, interp_norm, pmf_norm, PMF.map]
  refine PMF.bind_apply_mono_on_support _ true fun _ _ => ?_
  simp only [PMF.pure_apply, eq_comm (a := true)]
  split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | refine absurd ?_ h2
  simp only [threshBLSVerifyDigest, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, List.mem_map, List.mem_filter, not_exists, not_and] at h1 ⊢
  exact ⟨⟨h1.1.1.2, h1.1.2⟩, fun p hp => h1.2 p ⟨hp.1, fun hc => hp.2 (List.mem_append_left _ hc)⟩⟩

/-- Concrete game-hop reduction bound: `wordThreshBLSEufCmaGame` succeeds with probability at most
`wordEufCmaGame` of `threshToSingleBLSWordForger` against `P.blsNativeROMScheme`, plus
`(2 * cfg.threshold n + 2) / 2 ^ n + 2 / P.G₀.order (cfg.description n)`. -/
theorem succProbability_wordThreshBLSEufCmaGame_le_bls (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ m, Fintype (P.G₀.Carrier (cfg.description m))]
    (A : WordThreshBLSForger P.toPairingGroupFamily) (n : ℕ) :
    (Game.succProbability (wordThreshBLSEufCmaGame P cfg A n) : ℝ) ≤
      (Game.succProbability (wordEufCmaGame
        ⟨P.G₀.encode (cfg.description n), P.G₀.encode_injective _⟩
        (P.blsNativeROMScheme n (cfg.description n))
        (threshToSingleBLSWordForger P cfg A n)) : ℝ) +
        (2 * cfg.threshold n + 2 : ℝ) / 2 ^ n +
        2 / (P.G₀.order (cfg.description n) : ℝ) := by
  let d := cfg.description n
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let t := cfg.threshold n
  let params := Shamir.zmodShamirParams (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n)
  let jList := extendCorruptList (cfg.numParties n) t (cfg.corrupt n)
  let J := listToFinsetFin (cfg.numParties n) jList
  have hJcard : J.card = params.threshold := card_extendCorruptList_finset cfg n
  let relaxedGame : Game := (ProbComp.eval (P.G₁.toFamily.sampleNonzeroExp n d)).bind fun αNat =>
    (ProbComp.eval (sampleShamirTail P.G₀ n d t)).bind fun rNats =>
      wordThreshBLSEufCmaAt P cfg A n (αNat : ZMod (P.G₀.order d))
        fun j : Fin t => (rNats.getD j.val 0 : ZMod (P.G₀.order d))
  let targetGame : Game := wordEufCmaGame ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
    (P.blsNativeROMScheme n d) (threshToSingleBLSWordForger P cfg A n)
  let idealGame : Game := (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
    (PMF.uniformOfFintype (Fin t → ZMod (P.G₀.order d))).bind fun r =>
      wordThreshBLSEufCmaAt P cfg A n α r
  let shareAt : (Fin t → ℕ) → J → ZMod (P.G₀.order d) := fun f j =>
    (lookupShareMod (P.G₀.order d) (jList.zip (List.ofFn f)) j.val.val : ZMod (P.G₀.order d))
  have h01 : Game.advantage relaxedGame idealGame ≤ _ :=
    advantage_bind_sampleNonzeroKey_tail_le P.G₀ n d t (wordThreshBLSEufCmaAt P cfg A n)
  have h12 : Game.advantage idealGame targetGame ≤ ((t + 1 : ℕ) : ℝ≥0) / 2 ^ n := by
    dsimp only [targetGame]
    rw [eval_wordEufCmaGame_threshToSingleBLS_eq P cfg n A, Game.advantage_comm]
    let k1 : ZMod (P.G₀.order d) → Game := fun α =>
      (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) t).bind fun σ =>
        wordThreshBLSEufCmaAt P cfg A n α (Shamir.interpCoeffs params J hJcard.le α (shareAt σ))
    refine (Game.advantage_triangle _
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind k1) _).trans
      ((add_le_add (d := (t : ℝ≥0) / 2 ^ n)
        (P.G₁.toFamily.advantage_bind_sampleExp_le n d k1) ?_).trans_eq ?_)
    · peel_binds α
      let postα := wordThreshBLSEufCmaAt P cfg A n α ∘ Shamir.interpCoeffs params J hJcard.le α
      let kFn : (Fin t → ZMod (P.G₀.order d)) → Game := fun f => postα (shareAt fun k => (f k).val)
      have hmid : (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) t).bind kFn =
          (PMF.uniformOfFintype (Fin t → ZMod (P.G₀.order d))).bind
            (fun r => wordThreshBLSEufCmaAt P cfg A n α r) := by
        rw [show (PMF.iid _ t).bind kFn = _ from
            (PMF.bind_map _ (fun (f : Fin t → ZMod (P.G₀.order d)) => shareAt fun k => (f k).val)
              postα).symm.trans
            (congrArg (·.bind postα) (map_iid_lookupShareMod P.toPairingGroupFamily cfg n _)),
          PMF.pi_uniformOfFintype,
          ← Shamir.uniformOfFintype_map_restrict_share params J hJcard.le α, PMF.bind_map]
        simp_rw [postα, Function.comp_def, Shamir.interpCoeffs_restrict_share params hJcard α]
        rfl
      exact (congrArg (fun g => Game.advantage g _ ≤ _)
        (PMF.bind_congr_on_support _ _ _ fun σFin _ => congrArg postα
          (funext fun j => lookupShareMod_ofFn_eq_val P.toPairingGroupFamily cfg n σFin j))).mpr
        (hmid ▸ P.G₀.advantage_bind_iid_sampleExp_le n d t kFn)
    · rw [Nat.cast_add, Nat.cast_one, add_div, add_comm]
  have hcoe : (Game.advantage relaxedGame targetGame : ℝ) ≤
      (2 * t + 2 : ℝ) / 2 ^ n + 2 / (P.G₀.order d : ℝ) := by
    game_trans idealGame using [h01, h12]
  rw [Game.coe_advantage] at hcoe
  rw [add_assoc]
  exact (NNReal.coe_le_coe.mpr (succProbability_wordThreshBLSEufCmaGame_le_relaxed P cfg A n)).trans
    (sub_le_iff_le_add'.mp (abs_le.mp hcoe).2)

/-! ### Asymptotic static-corruption threshold BLS EUF-CMA security from co-CDH -/

/-- **Static-corruption trusted-dealer per-message-freshness threshold BLS EUF-CMA security from
co-CDH** (trusted Feldman dealing with nonzero master key and non-degenerate Shamir tail,
deterministic polynomial-time parameter schedule `cfg`, zero-honest-query per-message freshness,
random-oracle model; tracked under `#5684` and `#5293`, not full [BonehShoup2023], Theorems
22.4-22.5): if `P.G₀.CoCDH P.G₁ (fun n => PMF.pure (cfg.description n))` holds, then threshold BLS
satisfies `StaticPerMessageFreshThreshBLSEUFCMA P cfg` against every uniform strict oracle-PPT word
forger, by direct reduction (`threshToSingleBLSWordForger`) to
`PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme`. -/
theorem CoCDH.staticPerMessageFreshThreshBLSEUFCMA (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))]
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (cfg.description n)) :
    StaticPerMessageFreshThreshBLSEUFCMA P cfg := by
  have hdescPB : PolynomiallyBounded fun n => (P.G₀.encDesc (cfg.description n)).length :=
    polynomiallyBounded_iff_le.mpr (by
      simpa only [encUnary_apply, List.length_replicate] using
        cfg.computableInPolyTime_description.polyBounded_length.exists_le)
  have htPB : PolynomiallyBounded cfg.threshold :=
    polynomiallyBounded_iff_le.mpr (by
      simpa only [encUnary_apply, List.length_replicate] using
        cfg.computableInPolyTime_threshold.polyBounded_length.exists_le)
  have hEuf := PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme P hCoCDH hdescPB
  have hinv := hCoCDH.cdh.negligible_inv_order
  intro A hA
  have hneg := hEuf.negligible (threshToSingleBLSWordForger P cfg A)
    (isOraclePPT_threshToSingleBLSWordForger P cfg hA)
  negligible using fun n => succProbability_wordThreshBLSEufCmaGame_le_bls P cfg A n

/-- **Static-corruption trusted-dealer threshold-quota BLS EUF-CMA security from co-CDH at maximal
static coalitions** (trusted Feldman dealing with nonzero master key and non-degenerate Shamir
tail, deterministic schedule `cfg` with `(cfg.corrupt n).length = cfg.threshold n`, Attack Game
22.9 threshold-quota freshness, random-oracle model): under `P.G₀.CoCDH P.G₁`, every uniform strict
oracle-PPT word forger wins `wordThreshBLSQuotaEufCmaGame P cfg A n` with negligible probability.
-/
theorem CoCDH.staticThreshBLSEUFCMA (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))]
    (hmax : ∀ n, (cfg.corrupt n).length = cfg.threshold n)
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (cfg.description n)) :
    StaticThreshBLSEUFCMA P cfg := by
  intro A hA
  exact (CoCDH.staticPerMessageFreshThreshBLSEUFCMA P cfg hCoCDH A hA).congr fun n => by
    rw [wordThreshBLSQuotaGame_eq_of_maximalCorrupt P cfg A n (hmax n)]

/-! ### Private exact per-key law bridge to typed `threshToSingleBLSForger` -/

/-- Route a `ThreshBLSOracleOp` query from a word machine into the typed threshold BLS oracle
specification `(Fin N × List Bool) ⊕ List Bool`, returning `[]` without making any oracle call on
out-of-range party indices `N ≤ i`. -/
private def routeThreshQuery (P : PairingGroupFamily) (d : P.G₀.Desc) (N : ℕ) :
    ThreshBLSOracleOp → List Bool →
      OracleComp (ROMSignature.ForgerSpec (Fin N × List Bool) (List Bool)
        (P.G₀.Carrier d) (P.G₀.Carrier d)) (List Bool)
  | .hash, m =>
      P.G₀.encode d <$> OracleComp.query
        (spec := ROMSignature.ForgerSpec (Fin N × List Bool) (List Bool)
          (P.G₀.Carrier d) (P.G₀.Carrier d)) (.inr m)
  | .partialSign, payload =>
      let decoded := (Decoder.nat.pair Decoder.bits).decode payload
      if encProd encNat encBits decoded == payload then
        if hi : decoded.1 < N then
          P.G₀.encode d <$> OracleComp.query
            (spec := ROMSignature.ForgerSpec (Fin N × List Bool) (List Bool)
              (P.G₀.Carrier d) (P.G₀.Carrier d)) (.inl (⟨decoded.1, hi⟩, decoded.2))
        else
          pure []
      else
        pure []

/-- Explicit-coin typed `ThreshBLSForger` obtained by replaying a coin-tape machine `machine` on
the encoded `ThreshBLSPublicInput`, routing its queries through `routeThreshQuery`, and decoding its
final signature word via `(P.decode₀ d ·).getD 0`. -/
private noncomputable def savedCoinThreshForger (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control ThreshBLSOracleOp)
    (c deg budget n : ℕ) :
    let d := cfg.description n
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    ThreshBLSForger P.toPairingGroupFamily d
      (Shamir.zmodShamirParams (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n))
      (listToFinsetFin (cfg.numParties n)
        (extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n))) where
  Coins := List Bool
  coins := BitString.uniformList budget
  forge C corruptShares coins :=
    let d := cfg.description n
    let jList := extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)
    let commitWords := List.ofFn fun idx => P.G₁.encode d (C idx)
    let corruptShareNats := (cfg.corrupt n).map fun i =>
      if hi : i < cfg.numParties n then
        if hmem : (⟨i, hi⟩ : Fin (cfg.numParties n)) ∈ listToFinsetFin (cfg.numParties n) jList then
          (corruptShares ⟨⟨i, hi⟩, hmem⟩).val
        else 0
      else 0
    let input := encThreshBLSPublicInput P.toPairingGroupFamily
      ⟨n, d, commitWords, corruptShareNats⟩
    (fun outWord =>
      let decoded := (Decoder.bits.pair Decoder.bits).decode outWord
      (decoded.1, (P.decode₀ d decoded.2).getD 0)) <$>
      machine.runCoins (routeThreshQuery P.toPairingGroupFamily d (cfg.numParties n))
        (coins.take (c * (input.length + 1) ^ deg)) input

private theorem run_routeThreshQuery_eq_wordThreshOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {N t : ℕ} (ht : t < N) (hNq : N < P.G₀.order d)
    (corrupt : List ℕ) (α : ZMod (P.G₀.order d))
    (r : letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
      Shamir.Randomness (Shamir.zmodShamirParams ht hNq))
    (op : ThreshBLSOracleOp) (word : List Bool)
    (st : List (List Bool × P.G₀.Carrier d) × List (List Bool)) :
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    (OracleComp.interpret
        (threshBLSHandler P d (Shamir.zmodShamirParams ht hNq) (listToFinsetFin N corrupt) α r)
        (routeThreshQuery P d N op word)).run st =
      wordThreshBLSOracle P d ht hNq corrupt α r (op, word) st := by
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  cases op with
  | hash =>
    simp only [routeThreshQuery, wordThreshBLSOracle, threshBLSHandler, interp_norm]
    simp [StateT.run, Bind.bind, Pure.pure, Functor.map, pmf_norm]
  | partialSign =>
    simp only [routeThreshQuery, wordThreshBLSOracle]
    by_cases hcanon : encProd encNat encBits ((Decoder.nat.pair Decoder.bits).decode word) = word
    · simp only [hcanon, beq_self_eq_true, ↓reduceIte]
      by_cases hi : ((Decoder.nat.pair Decoder.bits).decode word).1 < N
      · simp only [hi, ↓reduceDIte, interp_norm, threshBLSHandler]
        simp only [StateT.run, Bind.bind, Pure.pure, Functor.map, pmf_norm, mem_listToFinsetFin,
          List.contains_eq_mem, decide_eq_true_eq]
      · simp only [hi, ↓reduceDIte, interp_norm]
        rfl
    · simp only [beq_eq_false_iff_ne.mpr hcanon, Bool.false_eq_true, ↓reduceIte, interp_norm]
      rfl

private theorem runWith_runCoins_routeThreshQuery (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {N t : ℕ} (ht : t < N) (hNq : N < P.G₀.order d)
    (corrupt : List ℕ) (α : ZMod (P.G₀.order d))
    (r : letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
      Shamir.Randomness (Shamir.zmodShamirParams ht hNq))
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control ThreshBLSOracleOp)
    (tape input : List Bool) :
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    (ProbOracleComp.runWith
      (wordThreshBLSOracle P.toPairingGroupFamily d ht hNq corrupt α r)
      (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) tape input) ([], [])).map
        (fun ⟨outWord, st⟩ =>
          let decoded := (Decoder.bits.pair Decoder.bits).decode outWord
          ((decoded.1, (P.decode₀ d decoded.2).getD 0), st)) =
      (OracleComp.interpret
        (threshBLSHandler P.toPairingGroupFamily d (Shamir.zmodShamirParams ht hNq)
          (listToFinsetFin N corrupt) α r)
        ((fun outWord =>
            let decoded := (Decoder.bits.pair Decoder.bits).decode outWord
            (decoded.1, (P.decode₀ d decoded.2).getD 0)) <$>
          machine.runCoins (routeThreshQuery P.toPairingGroupFamily d N) tape input)).run
        ([], []) := by
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let rawProg := machine.runCoins
    (fun op w => OracleComp.query (spec := fun _ : ThreshBLSOracleOp × List Bool => List Bool)
      (op, w))
    tape input
  rw [show machine.runCoins (fun op w => ProbOracleComp.query (op, w)) tape input =
      OracleComp.interpret (fun req => ProbOracleComp.query req) rawProg by
      simp only [rawProg, MultiTapePTM.interpret_runCoins, OracleComp.interpret_query],
    show machine.runCoins (routeThreshQuery P.toPairingGroupFamily d N) tape input =
      OracleComp.interpret (fun req => routeThreshQuery P.toPairingGroupFamily d N req.1 req.2)
        rawProg by
      simp only [rawProg, MultiTapePTM.interpret_runCoins, OracleComp.interpret_query],
    ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_interpret,
    OracleComp.interpret_map, StateT.run_map, OracleComp.interpret_interpret]
  congr 3
  funext ⟨op, w⟩ st
  rw [ProbOracleComp.interpret_query]
  exact (run_routeThreshQuery_eq_wordThreshOracle P.toPairingGroupFamily d ht hNq corrupt α r
    op w st).symm

/-- Exact per-key `PMF` law equality linking the certified word-level reduction
`threshToSingleBLSWordForger` to the typed reduction `threshToSingleBLSForger` instantiated at the
`sampleExp` share law and `savedCoinThreshForger`: for every secret key `α`, every saved-coin
machine `(machine, c, deg)` realizing `A` (`IsOraclePPTOn.exists_savedCoins`), and every coin
budget `budget` bounding `c * (input.length + 1) ^ deg` across supported `(cfg, n)` inputs
(`commits.length = cfg.threshold n + 1` with `commits ⊆ range (P.G₁.encode d)` and
`corruptShares.length = (cfg.corrupt n).length` with entries `< P.G₀.order d`), running
`threshToSingleBLSWordForger` in the native BLS world and decoding the candidate signature word
equals running `threshToSingleBLSForger` in the typed BLS world (`P.blsTypedROMScheme d`). -/
private theorem runWith_threshToSingleBLSWordForger_eq_typed (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily)
    (A : WordThreshBLSForger P.toPairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control ThreshBLSOracleOp)
    (c deg budget n : ℕ) [Fintype (P.G₀.Carrier (cfg.description n))]
    (hrun : ∀ (x : ThreshBLSPublicInput P.toPairingGroupFamily) (Store : Type)
      (oracle : ThreshBLSOracleOp × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle
        (encProd encBits encBits <$>
          A x.secParam x.groupParameters x.commitments x.corruptShares) s =
        (BitString.uniformList
          (c * ((encThreshBLSPublicInput P.toPairingGroupFamily x).length + 1) ^ deg)).bind
          fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) coins
                (encThreshBLSPublicInput P.toPairingGroupFamily x)) s)
    (hbudget : ∀ (commits : List (List Bool)) (corruptShares : List ℕ),
      commits.length = cfg.threshold n + 1 →
      (∀ w ∈ commits, w ∈ Set.range (P.G₁.encode (cfg.description n))) →
      corruptShares.length = (cfg.corrupt n).length →
      (∀ s ∈ corruptShares, s < P.G₀.order (cfg.description n)) →
      c * ((encThreshBLSPublicInput P.toPairingGroupFamily
        ⟨n, cfg.description n, commits, corruptShares⟩).length + 1) ^ deg ≤ budget)
    (α : ZMod (P.G₀.order (cfg.description n))) :
    (ProbOracleComp.runWith
        (forgerWorldImpl (P.blsNativeROMScheme n (cfg.description n))
          (P.G₁.toFamily.encScalar (cfg.description n) α))
        (runLoggedForger (routeWordProgram
          ⟨P.G₀.encode (cfg.description n), P.G₀.encode_injective (cfg.description n)⟩
          (threshToSingleBLSWordForger P cfg A n
            (P.G₁.encode (cfg.description n) (α • P.G₁.generator (cfg.description n))))))
        []).map
        (fun ⟨⟨msig, pairs⟩, cache⟩ =>
          ((msig.1, (P.decode₀ (cfg.description n) msig.2).getD 0), cache, pairs.map Prod.fst)) =
      (threshToSingleBLSForger P.toPairingGroupFamily (cfg.description n)
          (@Shamir.zmodShamirParams (cfg.threshold n) (cfg.numParties n)
            (P.G₀.order (cfg.description n)) ⟨P.G₀.prime_order (cfg.description n)⟩
            (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n))
          (listToFinsetFin (cfg.numParties n)
            (extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)))
          (J := listToFinsetFin (cfg.numParties n)
            (extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)))
          Finset.Subset.rfl
          (savedCoinThreshForger P cfg machine c deg budget n)
          ((ProbComp.eval (P.G₀.sampleExp n (cfg.description n))).map
            (Nat.cast : ℕ → ZMod (P.G₀.order (cfg.description n))))).coins.bind fun coins =>
        (OracleComp.interpret
          (ROMSignature.handler (P.blsTypedROMScheme (cfg.description n)) α)
          ((threshToSingleBLSForger P.toPairingGroupFamily (cfg.description n)
            (@Shamir.zmodShamirParams (cfg.threshold n) (cfg.numParties n)
              (P.G₀.order (cfg.description n)) ⟨P.G₀.prime_order (cfg.description n)⟩
              (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n))
            (listToFinsetFin (cfg.numParties n)
              (extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)))
            (J := listToFinsetFin (cfg.numParties n)
              (extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)))
            Finset.Subset.rfl
            (savedCoinThreshForger P cfg machine c deg budget n)
            ((ProbComp.eval (P.G₀.sampleExp n (cfg.description n))).map
              (Nat.cast : ℕ → ZMod (P.G₀.order (cfg.description n))))).forge
            (α • P.G₁.generator (cfg.description n)) coins)).run ([], []) := by
  let d := cfg.description n
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let params := Shamir.zmodShamirParams (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n)
  let jList := extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)
  let J := listToFinsetFin (cfg.numParties n) jList
  let shareLaw := (ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d))
  have hJcard : J.card = params.threshold := card_extendCorruptList_finset cfg n
  rw [run_threshToSingleBLSForger_eq P.toPairingGroupFamily d params J (J := J)
      Finset.Subset.rfl hJcard _ shareLaw α,
    P.runWith_runLogged_routeWord_blsNativeROMScheme n d α]
  simp only [threshToSingleBLSWordForger, savedCoinThreshForger, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbComp.eval_replicate_iid, pmf_norm]
  have hpi : (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) (cfg.threshold n)).map
      (fun σFin (j : J) => (lookupShareMod (P.G₀.order d)
        (jList.zip (List.ofFn σFin)) j.val.val : ZMod (P.G₀.order d))) =
      PMF.pi fun _ : J => shareLaw := by
    rw [← map_iid_lookupShareMod P.toPairingGroupFamily cfg n, PMF.iid_map, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun σFin => funext fun j =>
      lookupShareMod_ofFn_eq_val P.toPairingGroupFamily cfg n σFin j)
  simp_rw [← hpi, PMF.bind_map]
  pmf_swap with σFin
  dsimp only [Function.comp_def]
  let σJ : J → ZMod (P.G₀.order d) := fun j =>
    (lookupShareMod (P.G₀.order d) (jList.zip (List.ofFn σFin)) j.val.val : ZMod (P.G₀.order d))
  let r := Shamir.interpCoeffs params J hJcard.le α σJ
  let Store := List (List Bool × P.G₀.Carrier d) × List (List Bool)
  let post : (List Bool × List Bool) × Store → _ := fun ⟨⟨m, sig⟩, st⟩ =>
    ((m, (P.decode₀ d sig).getD 0), st)
  let postW : List Bool × Store → _ := fun ⟨w, st⟩ =>
    let dec := (Decoder.bits.pair Decoder.bits).decode w
    ((dec.1, (P.decode₀ d dec.2).getD 0), st)
  have hcomp : postW ∘ Prod.map (encProd encBits encBits) id = post := funext fun ⟨⟨_, _⟩, _⟩ => by
    simp only [Function.comp_def, Prod.map, id_eq, post, postW, (Decoder.bits.pair _).decode_enc]
  refine (PMF.map_comp .. ▸ congrArg (PMF.map post) (runWith_threshToSingleBLS_fixed_eq P cfg n
    A α (List.ofFn σFin) List.length_ofFn)).trans ?_
  rw [← hcomp, ← PMF.map_comp, ← ProbOracleComp.runWith_map, hrun ⟨n, d, _, _⟩ _ _ _,
    ← BitString.uniformList_take (hbudget _ _ List.length_ofFn
      (fun _ hw => match List.mem_ofFn.mp hw with | ⟨_, h⟩ => ⟨_, h⟩)
      (List.length_map _) fun _ hs => by
        obtain ⟨_, -, rfl⟩ := List.mem_map.mp hs
        split_ifs
        · exact ZMod.val_lt _
        · exact (P.G₀.prime_order d).pos),
    PMF.bind_map, PMF.map_bind]
  peel_binds coins
  have hcorMatch : ((cfg.corrupt n).map fun i => if hi : i < cfg.numParties n then
        if hmem : (⟨i, hi⟩ : Fin _) ∈ J then (σJ ⟨⟨i, hi⟩, hmem⟩).val else 0 else 0) =
      (cfg.corrupt n).map fun i =>
        if hi : i < cfg.numParties n then (Shamir.share params r α ⟨i, hi⟩).val else 0 :=
    List.map_congr_left fun i hiC => by
      have hiJ : (⟨i, cfg.corrupt_lt n i hiC⟩ : Fin (cfg.numParties n)) ∈ J :=
        subset_extendCorruptList_finset (cfg.corrupt n) (mem_listToFinsetFin.mpr hiC)
      simp only [cfg.corrupt_lt n i hiC, hiJ, ↓reduceDIte, r]
      exact congrArg ZMod.val (Shamir.share_interpCoeffs params J hJcard.le α σJ _).symm
  rw [hcorMatch]
  exact runWith_runCoins_routeThreshQuery P d (cfg.threshold_lt_numParties n)
    (cfg.numParties_lt_order n) jList α r machine _ _

/-- Non-vacuity check: every `A.IsOraclePPT` supplies a saved-coin machine `(machine, c, deg)` and
coin budget `budget` discharging the hypotheses of `runWith_threshToSingleBLSWordForger_eq_typed`
at every `(P, cfg, n)`. -/
example (P : DecodablePairingGroupFamily) (cfg : ThreshBLSSchedule P.toPairingGroupFamily)
    (n : ℕ) [Fintype (P.G₀.Carrier (cfg.description n))]
    (A : WordThreshBLSForger P.toPairingGroupFamily) (hA : A.IsOraclePPT) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM k Bool Control ThreshBLSOracleOp) (c deg budget : ℕ),
      ∀ α : ZMod (P.G₀.order (cfg.description n)),
        (ProbOracleComp.runWith
            (forgerWorldImpl (P.blsNativeROMScheme n (cfg.description n))
              (P.G₁.toFamily.encScalar (cfg.description n) α))
            (runLoggedForger (routeWordProgram
              ⟨P.G₀.encode (cfg.description n), P.G₀.encode_injective (cfg.description n)⟩
              (threshToSingleBLSWordForger P cfg A n
                (P.G₁.encode (cfg.description n) (α • P.G₁.generator (cfg.description n))))))
            []).map
            (fun ⟨⟨msig, pairs⟩, cache⟩ =>
              ((msig.1, (P.decode₀ (cfg.description n) msig.2).getD 0), cache,
                pairs.map Prod.fst)) =
          (threshToSingleBLSForger P.toPairingGroupFamily (cfg.description n)
              (@Shamir.zmodShamirParams (cfg.threshold n) (cfg.numParties n)
                (P.G₀.order (cfg.description n)) ⟨P.G₀.prime_order (cfg.description n)⟩
                (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n))
              (listToFinsetFin (cfg.numParties n)
                (extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)))
              (J := listToFinsetFin (cfg.numParties n)
                (extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)))
              Finset.Subset.rfl
              (savedCoinThreshForger P cfg machine c deg budget n)
              ((ProbComp.eval (P.G₀.sampleExp n (cfg.description n))).map
                (Nat.cast : ℕ → ZMod (P.G₀.order (cfg.description n))))).coins.bind fun coins =>
            (OracleComp.interpret
              (ROMSignature.handler (P.blsTypedROMScheme (cfg.description n)) α)
              ((threshToSingleBLSForger P.toPairingGroupFamily (cfg.description n)
                (@Shamir.zmodShamirParams (cfg.threshold n) (cfg.numParties n)
                  (P.G₀.order (cfg.description n)) ⟨P.G₀.prime_order (cfg.description n)⟩
                  (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n))
                (listToFinsetFin (cfg.numParties n)
                  (extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)))
                (J := listToFinsetFin (cfg.numParties n)
                  (extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)))
                Finset.Subset.rfl
                (savedCoinThreshForger P cfg machine c deg budget n)
                ((ProbComp.eval (P.G₀.sampleExp n (cfg.description n))).map
                  (Nat.cast : ℕ → ZMod (P.G₀.order (cfg.description n))))).forge
                (α • P.G₁.generator (cfg.description n)) coins)).run ([], []) := by
  obtain ⟨k, Control, hfin, machine, c, deg, _, hrun⟩ := hA.exists_savedCoins
  let d := cfg.description n
  let b₁ := P.G₁.toFamily.elemLenBound d
  let b₂ := (encNat (P.G₀.order d)).length
  let lenBound := 2 * n + 2 + 2 * (P.G₀.encDesc d).length + 2 +
    2 * ((cfg.threshold n + 1) * (2 * b₁ + 1)) + 2 + (cfg.corrupt n).length * (2 * b₂ + 1)
  refine ⟨k, Control, hfin, machine, c, deg, c * (lenBound + 1) ^ deg, fun α =>
    runWith_threshToSingleBLSWordForger_eq_typed P cfg A machine c deg _ n hrun ?_ α⟩
  intro commits corruptShares hclen hcmem hslen hslt
  have h1 : (encList encBits commits).length ≤ (cfg.threshold n + 1) * (2 * b₁ + 1) :=
    length_encList_le_mul encBits hclen.le fun w hw => by
      obtain ⟨g, rfl⟩ := hcmem w hw
      exact P.G₁.toFamily.length_encode_le_elemLenBound d g
  have h2 : (encList encNat corruptShares).length ≤ (cfg.corrupt n).length * (2 * b₂ + 1) :=
    length_encList_le_mul encNat hslen.le fun s hs => length_encNat_mono (hslt s hs).le
  refine Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ ?_) deg)
  enc_len [encThreshBLSPublicInput_apply, lenBound, d]

end Cslib.Crypto.Protocols.Threshold.BLS
