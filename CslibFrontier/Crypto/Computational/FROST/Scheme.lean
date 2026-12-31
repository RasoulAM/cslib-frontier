/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Polynomial.Modular
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.DiscreteLog.Interpolation
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Crypto.Computational.SchnorrProtocol
public import CslibFrontier.Crypto.Protocols.FROST
public import CslibFrontier.Foundations.Control.Monad.Memoize
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level FROST threshold Schnorr signature scheme

This module gives the word-level algorithms, polynomial-time / strict-PPT certificates, and
Shamir-threshold completeness bridges for **FROST** (Komlo and Goldberg, SAC 2020) over a
`PrimeOrderGroupFamily`, connecting directly to the algebraic core in
`Cslib.Crypto.Protocols.FROST` and
`CslibFrontier/Crypto/Computational/DiscreteLog/Interpolation.lean`.

## Scope and model

* Party identities are natural numbers `0, …, parties - 1` evaluated at Shamir points
  `1, …, parties` modulo the group order `q = F.order d` (requiring `parties < q`), matching
  `lagrangeWeightNat` in `CslibFrontier.Crypto.Computational.DiscreteLog.Interpolation`.
* Here `threshold` denotes the minimum quorum size (`1 ≤ threshold ≤ parties`), so the Shamir
  sharing polynomial has degree `< threshold` (that is, `threshold - 1` in `Shamir.Params`).
* Honest key generation (`frostKeyGen`) draws the secret constant term and (for `threshold ≥ 2`)
  the leading Shamir coefficient via `PrimeOrderGroupFamily.sampleNonzeroExp` (nonzero scalars in
  `{1, ..., q - 1}`, approximately uniform up to the `1 / 2 ^ n` modular-reduction bias quantified
  by `PrimeOrderGroupFamily.closeTo_sampleNonzeroExp_units`), draws the `threshold - 2` middle
  coefficients via `PrimeOrderGroupFamily.sampleExp` (approximately uniform in `{0, ..., q - 1}` up
  to `1 / 2 ^ n` bias), and draws the fallback public key on invalid parameters via
  `PrimeOrderGroupFamily.nonzeroSigKeyGen`. Forcing `c_{t-1} ≠ 0` departs from unconstrained Shamir
  secret sharing (RFC 9591, Appendix C.1), trading exact `(threshold - 1)`-secrecy for exact degree
  `threshold - 1` at a `1 / q` statistical-distance cost.
* Honest signing nonces `(d_i, e_i)` in `frostSignSession` are drawn via
  `PrimeOrderGroupFamily.sampleNonzeroExp` in the same way (nonzero scalars in `{1, ..., q - 1}`,
  within statistical distance `1 / 2 ^ n` of uniform units).
* Random-oracle queries `H_bind` and `H_sig` are multiplexed onto a single shared word random
  oracle via explicit domain-separation tags `false` (`frostBindPayload`) and `true`
  (`frostSigPayload`).
* Incoming corrupted round-1 commitments in a signing session and individual shares in
  `frostVerifyShareWord` are validated using an external polynomial-time group-membership predicate
  `isElem : F.Desc × List Bool → Bool` characterizing `Set.range (F.encode d)`.
* Aggregate verification (`frostVerifyWord`, RFC 9591 Section 6 / Appendix B with Section 3.1
  canonical scalar validation) does not yet take an `isElem` predicate: callers must supply a
  canonical public key `pk ∈ Set.range (F.encode d)` because `pk != F.encode d 0` rejects only the
  canonical identity word, not trailing-zero aliases, `[]`, or non-subgroup encodings (adding an
  `isElem (d, pk)` parameter to `frostVerifyWord` is tracked under `#5293`). Both
  `vk = F.encode d 0` (in `frostVerifyShareWord`) and `R = F.encode d 0` (in `frostVerifyWord`)
  remain accepted because both occur in honest support (`f(i + 1) = 0` and
  `∑ (D_i + ρ_i • E_i) = 0`), preserving probability-1 completeness (unlike RFC 9591 Section 3.1
  `SerializeElement`/`DeserializeElement`).
* The signing oracle `frostSignSession` models a **single-round, session-scoped non-concurrent**
  trusted-dealer FROST signing query `(quorum, msg, corruptCommits)` returning all honest partial
  commitments and partial signatures at once. Static-corruption single-round EUF-CMA security
  (Shamir equivocation, two-pass forking reduction, and the reduction from
  `PrimeOrderGroupFamily.DiscreteLog`) plus interactive two-round / concurrent ROS sessions and
  Pedersen DKG setup are deferred to follow-up layers tracked under `#5293`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.FROSTCommitWord`, `FROSTSignReq`, `FROSTShareReply`,
  `decFROSTCommitWord`, `decFROSTSignReq`, `encFROSTSignReply`: word-level wire and interface types
  with encodings and total decoders.
* `Cslib.Crypto.PrimeOrderGroupFamily.frostBindPayload`, `frostSigPayload`: domain-separated
  and injective random-oracle inputs for binding factors and signature challenges.
* `Cslib.Crypto.PrimeOrderGroupFamily.frostLagrangeWeight`: word-level Shamir Lagrange weights.
* `Cslib.Crypto.PrimeOrderGroupFamily.frostParamsValid`, `frostKeyGen`, `frostCommitPair`,
  `frostCommitValid`, `frostBoundCommitWord`, `frostGroupCommitWord`, `frostPartialSignWord`,
  `frostVerifyShareWord`, `frostAggregateWord`, `frostVerifyWord`, `frostSignSession`: word-level
  FROST algorithms and certificates.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_frostKeyGen`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isOraclePPTOn_frostVerifyWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isOraclePPTOn_frostSignSession`: native strict PPT /
  oracle-PPT certificates.
* `Cslib.Crypto.PrimeOrderGroupFamily.frostKeyGen_pk_ne_zero`,
  `Cslib.Crypto.PrimeOrderGroupFamily.frostKeyGen_invalid_params_empty_shares`,
  `Cslib.Crypto.PrimeOrderGroupFamily.frostKeyGen_not_constant_shares`,
  `Cslib.Crypto.PrimeOrderGroupFamily.frostVerifyShareWord_eq_false_of_noncanonical_scalar`,
  `Cslib.Crypto.PrimeOrderGroupFamily.frostVerifyShareWord_eq_false_of_invalid_commit`,
  `Cslib.Crypto.PrimeOrderGroupFamily.frostVerifyWord_noncanonical_eq_false`,
  `Cslib.Crypto.PrimeOrderGroupFamily.frostSignSession_rejects_malformed_req`,
  `Cslib.Crypto.PrimeOrderGroupFamily.frostSignSession_honest_commits_nonidentity`:
  canonical scalar/framing rejection, non-identity commitment and public-key invariants, and
  parameter-validity / non-constant sharing guarantees.
* `Cslib.Crypto.PrimeOrderGroupFamily.frost_honest_completeness`: honest key generation,
  quorum signing, aggregation, and aggregate verification accept with probability `1` against the
  lazy shared ROM.

## References

* C. Komlo, I. Goldberg, *FROST: Flexible Round-Optimized Schnorr Threshold Signatures*, SAC 2020
  (§§2.1, 4 for quorum and Shamir interpolation setup; §6.1 for correctness).
* RFC 9591, *The Flexible Round-Optimized Schnorr Threshold (FROST) Protocol for Two-Round
  Schnorr Signatures*, Section 3.1 (prime-order group serialization), Section 5 (two-round signing
  protocol), Section 6 and Appendix B (prime-order Schnorr signature verification), and Appendix C.1
  (Shamir secret sharing) (<https://www.rfc-editor.org/rfc/rfc9591.html>).
* D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6, Section 22.1.
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Protocols Turing.MultiTapeTM
open Cslib.Crypto.Protocols.FROST Cslib.Crypto.Protocols.SecretSharing

/-! ### 1. Wire types, decoders, and domain-separated ROM payloads -/

/-- Word-level FROST round-1 commitment pair `(D_i, E_i)`. -/
structure FROSTCommitWord where
  /-- Encoded hiding commitment `D_i = d_i • g`. -/
  D : List Bool
  /-- Encoded binding commitment `E_i = e_i • g`. -/
  E : List Bool
  deriving DecidableEq

/-- Framing encoding of `FROSTCommitWord`. -/
enc_structure encFROSTCommitWord : FROSTCommitWord where
  D : encBits, E : encBits

/-- Total polynomial-time decoder for `FROSTCommitWord`. -/
def decFROSTCommitWord : Decoder encFROSTCommitWord :=
  (Decoder.bits.pair Decoder.bits).map
    (fun p => ⟨p.1, p.2⟩) (fun c => (c.D, c.E)) (fun _ => rfl) (fun _ => rfl)

/-- Binary prefix-free framing encoding of a `(party, commitment)` association list
(`encList (encProd encNat encFROSTCommitWord)`), encoding pairs in order with length and field
delimiters for `ComputableInPolyTime` parsing. -/
abbrev encFROSTCommitMap : List (ℕ × FROSTCommitWord) ↪ List Bool :=
  encList (encProd encNat encFROSTCommitWord)

/-- Word-level FROST signing session request `(quorum, msg, corruptCommits)`. -/
structure FROSTSignReq where
  /-- Participating signer party indices. -/
  quorum : List ℕ
  /-- Message word to sign. -/
  msg : List Bool
  /-- Round-1 commitments supplied by statically corrupted signers. -/
  corruptCommits : List (ℕ × FROSTCommitWord)

/-- Framing encoding of `FROSTSignReq`. -/
enc_structure encFROSTSignReq : FROSTSignReq where
  quorum : (encList encNat), msg : encBits, corruptCommits : encFROSTCommitMap

/-- Total polynomial-time decoder for `FROSTSignReq`. -/
def decFROSTSignReq : Decoder encFROSTSignReq :=
  (Decoder.nat.list.pair
    (Decoder.bits.pair (Decoder.nat.pair decFROSTCommitWord).list)).map
    (fun (q, m, cc) => ⟨q, m, cc⟩)
    (fun r => (r.quorum, r.msg, r.corruptCommits))
    (fun _ => rfl) (fun _ => rfl)

/-- Word-level honest signer reply `(party, commit, response)`. -/
structure FROSTShareReply where
  /-- Honest signer party index. -/
  party : ℕ
  /-- Honest signer's round-1 commitment pair `(D_i, E_i)`. -/
  commit : FROSTCommitWord
  /-- Encoded partial signature scalar `z_i`. -/
  response : List Bool

/-- Framing encoding of `FROSTShareReply`. -/
enc_structure encFROSTShareReply : FROSTShareReply where
  party : encNat, commit : encFROSTCommitWord, response : encBits

/-- Framing encoding of an optional list of honest `FROSTShareReply` values returned by
`frostSignSession`: wire layout `none ↦ []`, `some rs ↦ true :: encList encFROSTShareReply rs`. -/
abbrev encFROSTSignReply : Option (List FROSTShareReply) ↪ List Bool :=
  encSilentOption (encList encFROSTShareReply)

variable (F : PrimeOrderGroupFamily)

/-- Domain-separated input to `H_bind(i, msg, B)` with prefix tag `false`. Includes `(d, pk)`
and full commitment list `B`. -/
def frostBindPayload (d : F.Desc) (pk : List Bool) (i : ℕ) (msg : List Bool)
    (B : List (ℕ × FROSTCommitWord)) : List Bool :=
  false :: encProd F.encDesc
    (encProd encBits (encProd encNat
      (encProd encBits encFROSTCommitMap)))
    (d, pk, i, msg, B)

/-- Domain-separated input to `H_sig(R, pk, msg)` with prefix tag `true`. -/
def frostSigPayload (d : F.Desc) (R pk msg : List Bool) : List Bool :=
  true :: encProd F.encDesc (encProd encBits (encProd encBits encBits)) (d, R, pk, msg)

@[simp]
theorem frostBindPayload_ne_frostSigPayload (d d' : F.Desc) (pk pk' R : List Bool) (i : ℕ)
    (msg msg' : List Bool) (B : List (ℕ × FROSTCommitWord)) :
    F.frostBindPayload d pk i msg B ≠ F.frostSigPayload d' R pk' msg' := by
  simp [frostBindPayload, frostSigPayload]

theorem frostBindPayload_injective {d₁ d₂ : F.Desc} {pk₁ pk₂ msg₁ msg₂ : List Bool} {i₁ i₂ : ℕ}
    {B₁ B₂ : List (ℕ × FROSTCommitWord)}
    (h : F.frostBindPayload d₁ pk₁ i₁ msg₁ B₁ = F.frostBindPayload d₂ pk₂ i₂ msg₂ B₂) :
    d₁ = d₂ ∧ pk₁ = pk₂ ∧ i₁ = i₂ ∧ msg₁ = msg₂ ∧ B₁ = B₂ := by
  simpa [frostBindPayload, Prod.ext_iff] using h

theorem frostSigPayload_injective {d₁ d₂ : F.Desc} {R₁ R₂ pk₁ pk₂ msg₁ msg₂ : List Bool}
    (h : F.frostSigPayload d₁ R₁ pk₁ msg₁ = F.frostSigPayload d₂ R₂ pk₂ msg₂) :
    d₁ = d₂ ∧ R₁ = R₂ ∧ pk₁ = pk₂ ∧ msg₁ = msg₂ := by
  simpa [frostSigPayload, Prod.ext_iff] using h

@[fun_prop]
theorem computableInPolyTime_frostBindPayload {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {pk msg : α → List Bool} {i : α → ℕ}
    {B : α → List (ℕ × FROSTCommitWord)}
    (hd : ComputableInPolyTime d enc F.encDesc) (hpk : ComputableInPolyTime pk enc encBits)
    (hi : ComputableInPolyTime i enc encNat) (hmsg : ComputableInPolyTime msg enc encBits)
    (hB : ComputableInPolyTime B enc encFROSTCommitMap) :
    ComputableInPolyTime (fun a => F.frostBindPayload (d a) (pk a) (i a) (msg a) (B a))
      enc encBits := by
  realize_ppt [frostBindPayload]

@[fun_prop]
theorem computableInPolyTime_frostSigPayload {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {R pk msg : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hR : ComputableInPolyTime R enc encBits)
    (hpk : ComputableInPolyTime pk enc encBits) (hmsg : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun a => F.frostSigPayload (d a) (R a) (pk a) (msg a))
      enc encBits := by
  realize_ppt [frostSigPayload]

/-! ### 2. Shamir Lagrange weights and node distinctness -/

/-- Word-level Lagrange weight at `0` for signer `i` in `quorum` over Shamir points `j + 1`. -/
def frostLagrangeWeight (q : ℕ) (quorum : List ℕ) (i : ℕ) : ℕ :=
  lagrangeWeightNat q (quorum.map (· + 1)) (i + 1) 0

@[fun_prop]
theorem computableInPolyTime_frostLagrangeWeight {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {quorum : α → List ℕ} {i : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hquorum : ComputableInPolyTime quorum enc (encList encNat))
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun a => frostLagrangeWeight (F.order (d a)) (quorum a) (i a))
      enc encNat :=
  computableInPolyTime_lagrangeWeightNat hd (by realize_ppt) (by realize_ppt) (.const 0)

theorem shamirNodes_nodup_zmod {q : ℕ} {nodes : List ℕ}
    (hnodup : nodes.Nodup) (hlt : ∀ j ∈ nodes, j < q) :
    ((nodes.map (· + 1)).map (Nat.cast : ℕ → ZMod q)).Nodup := by
  rw [List.map_map, List.nodup_map_iff_inj_on hnodup]
  intro a ha b hb hab
  have heq : a % q = b % q := (ZMod.natCast_eq_natCast_iff' a b q).mp
    (add_right_cancel (by simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one] using hab))
  rwa [Nat.mod_eq_of_lt (hlt a ha), Nat.mod_eq_of_lt (hlt b hb)] at heq

/-! ### 3. Word-level FROST algorithms and certificates -/

/-- Parameter validity predicate for word-level FROST key generation and signing: requires
`1 ≤ threshold ≤ parties < F.order d` so the threshold is positive, the quorum size is feasible,
and party evaluation points `1, …, parties` stay distinct from `0` modulo `F.order d`. -/
def frostParamsValid (d : F.Desc) (parties threshold : ℕ) : Bool :=
  decide (1 ≤ threshold) && decide (threshold ≤ parties) && decide (parties < F.order d)

/-- `frostParamsValid` holds iff `1 ≤ threshold ≤ parties < F.order d`. -/
theorem frostParamsValid_iff (d : F.Desc) (parties threshold : ℕ) :
    F.frostParamsValid d parties threshold = true ↔
      1 ≤ threshold ∧ threshold ≤ parties ∧ parties < F.order d := by
  simp only [frostParamsValid, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- `frostParamsValid` is computable in polynomial time from unary `parties`, `threshold`. -/
@[fun_prop]
theorem computableInPolyTime_frostParamsValid {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {parties threshold : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hp : ComputableInPolyTime parties enc encUnary)
    (ht : ComputableInPolyTime threshold enc encUnary) :
    ComputableInPolyTime (fun a => F.frostParamsValid (d a) (parties a) (threshold a))
      enc encBool := by
  have _ : ComputableInPolyTime (fun a => decide (1 ≤ threshold a)) enc encBool :=
    ComputableInPolyTime.unary_le' (.const 1) ht
  have _ : ComputableInPolyTime (fun a => decide (threshold a ≤ parties a)) enc encBool :=
    ComputableInPolyTime.unary_le' ht hp
  have _ : ComputableInPolyTime (fun a => decide (parties a < F.order (d a))) enc encBool :=
    ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp hp) (F.computableInPolyTime_order.comp hd)
  realize_ppt [frostParamsValid]

/-- Honest Shamir-threshold FROST key generation on `(n, d, parties, threshold)`: when
`F.frostParamsValid d parties threshold` (`1 ≤ threshold ≤ parties < F.order d`), samples a
nonzero master secret `c₀ ∈ {1, …, q - 1}` via `F.sampleNonzeroExp` and, for `threshold ≥ 2`,
`threshold - 2` approximately uniform (up to `1 / 2 ^ n` bias) middle coefficients via
`F.sampleExp` together with a nonzero leading coefficient `c_{t-1} ∈ {1, …, q - 1}` via
`F.sampleNonzeroExp` so `sk ≠ 0` and the sharing polynomial `f` has exact degree `threshold - 1`
(never constant when `2 ≤ threshold`), returning `(pk, vks, shares)` with `pk = f(0) • g`,
`shares = [f(1), …, f(parties)]`, and `vks = [f(1) • g, …, f(parties) • g]`.
On invalid parameters (`threshold = 0`, `parties < threshold`, or `F.order d ≤ parties`), draws a
fresh nonzero `pk` via `F.nonzeroSigKeyGen` with empty `vks = []` and `shares = []` so neither
`pk = encode d 0` nor wraparound share leakage occurs. -/
noncomputable def frostKeyGen (n : ℕ) (d : F.Desc) (parties threshold : ℕ) :
    ProbComp (List Bool × List (List Bool) × List ℕ) := do
  if F.frostParamsValid d parties threshold then
    let c0 ← F.sampleNonzeroExp n d
    let coeffs ←
      (if threshold = 1 then
        pure [c0]
      else do
        let mid ← OracleComp.replicate (threshold - 2) (F.sampleExp n d)
        let cLast ← F.sampleNonzeroExp n d
        pure (c0 :: (mid ++ [cLast])))
    let sk := coeffs.headD 0 % F.order d
    let pk := F.smul (d, sk, F.encode d (F.generator d))
    let shares := (List.range parties).map fun i =>
      Polynomial.evalCoeffListMod (F.order d) (i + 1) coeffs
    let vks := shares.map fun s => F.smul (d, s, F.encode d (F.generator d))
    return (pk, vks, shares)
  else
    let (pk, _) ← F.nonzeroSigKeyGen n d
    return (pk, [], [])

theorem isPPTOn_frostKeyGen :
    IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encUnary encUnary)))
      (encProd encBits (encProd (encList encBits) (encList encNat)))
      (fun p : ℕ × F.Desc × ℕ × ℕ => F.frostKeyGen p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let E := encProd encUnary (encProd F.encDesc (encProd encUnary encUnary))
  unfold frostKeyGen
  refine IsPPTOn.ite (by realize_ppt) ?_ ?_
  · refine (F.isPPTOn_sampleNonzeroExp (encIn := E) (by fun_prop) (by fun_prop)).bind_with ?_
    let E1 := encProd E encNat
    have hcoeffs : IsPPTOn E1 (encList encNat) (fun s : (ℕ × F.Desc × ℕ × ℕ) × ℕ =>
        if s.1.2.2.2 = 1 then pure [s.2]
        else do
          let mid ← OracleComp.replicate (s.1.2.2.2 - 2) (F.sampleExp s.1.1 s.1.2.1)
          let cLast ← F.sampleNonzeroExp s.1.1 s.1.2.1
          pure (s.2 :: (mid ++ [cLast]))) := by
      have hcond : ComputableInPolyTime (fun s : (ℕ × F.Desc × ℕ × ℕ) × ℕ =>
          decide (s.1.2.2.2 = 1)) E1 encBool :=
        ComputableInPolyTime.decide_eq' (encA := E1) (encB := encUnary) (by fun_prop) (.const 1)
      refine IsPPTOn.ite hcond (by realize_ppt) ?_
      have hsub : ComputableInPolyTime (fun s : (ℕ × F.Desc × ℕ × ℕ) × ℕ => s.1.2.2.2 - 2)
          E1 encUnary :=
        ComputableInPolyTime.unary_sub' (by fun_prop) (.const 2)
      have hrep : IsPPTOn E1 (encList encNat)
          (fun s : (ℕ × F.Desc × ℕ × ℕ) × ℕ =>
            OracleComp.replicate (s.1.2.2.2 - 2) (F.sampleExp s.1.1 s.1.2.1)) :=
        IsPPTOn.replicate (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)) hsub
      refine hrep.bind_with ?_
      refine (F.isPPTOn_sampleNonzeroExp (by fun_prop) (by fun_prop)).bind_with ?_
      realize_ppt
    refine hcoeffs.bind_with ?_
    realize_ppt
  · realize_ppt

/-- Every public key in the support of `frostKeyGen` is non-identity (`pk ≠ F.encode d 0`),
including on invalid `(parties, threshold)` inputs such as `threshold = 0`. -/
theorem frostKeyGen_pk_ne_zero (n : ℕ) (d : F.Desc) (parties threshold : ℕ)
    {pk : List Bool} {vks : List (List Bool)} {shares : List ℕ}
    (hkey : (pk, vks, shares) ∈ (ProbComp.eval (F.frostKeyGen n d parties threshold)).support) :
    pk ≠ F.encode d 0 := by
  by_cases hpv : F.frostParamsValid d parties threshold = true
  · supp_cases hkey [frostKeyGen, hpv, ↓reduceIte]
    rename_i c0 hc0 coeffs hcoeffs
    have hlt := (F.mem_support_sampleNonzeroExp n d hc0).2
    have hhead : coeffs.headD 0 = c0 := by
      split_ifs at hcoeffs
      · supp_cases hcoeffs
        rfl
      · supp_cases hcoeffs
        rfl
    rw [hhead, Nat.mod_eq_of_lt hlt, F.smul_encode]
    exact fun h => F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hc0
      (F.smul_generator_injective d ((F.encode_injective d h).trans (zero_smul _ _).symm))
  · supp_cases hkey [frostKeyGen, Bool.eq_false_iff.mpr hpv, Bool.false_eq_true, ↓reduceIte]
    rename_i p hp
    obtain ⟨α, hα, hpk, -⟩ := F.mem_support_eval_nonzeroSigKeyGen n d hp
    rw [hpk]
    exact fun h => hα
      (F.smul_generator_injective d ((F.encode_injective d h).trans (zero_smul _ _).symm))

/-- On invalid parameters (`F.frostParamsValid d parties threshold = false`, e.g., `threshold = 0`,
`parties < threshold`, or `F.order d ≤ parties`), `frostKeyGen` emits no shares or verification
keys and never emits the identity public key. -/
theorem frostKeyGen_invalid_params_empty_shares (n : ℕ) (d : F.Desc) (parties threshold : ℕ)
    (hinv : F.frostParamsValid d parties threshold = false)
    {pk : List Bool} {vks : List (List Bool)} {shares : List ℕ}
    (hkey : (pk, vks, shares) ∈ (ProbComp.eval (F.frostKeyGen n d parties threshold)).support) :
    pk ≠ F.encode d 0 ∧ vks = [] ∧ shares = [] := by
  refine ⟨F.frostKeyGen_pk_ne_zero n d parties threshold hkey, ?_⟩
  supp_cases hkey [frostKeyGen, hinv, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl⟩

/-- Word-level round-1 commitment pair `(d • g, e • g)`. -/
def frostCommitPair (d : F.Desc) (dNonce eNonce : ℕ) : FROSTCommitWord :=
  ⟨F.smul (d, dNonce % F.order d, F.encode d (F.generator d)),
    F.smul (d, eNonce % F.order d, F.encode d (F.generator d))⟩

theorem frostCommitPair_encode (d : F.Desc) (dNonce eNonce : ℕ) :
    F.frostCommitPair d dNonce eNonce =
      let cp := commitNonces (F.generator d) (⟨dNonce, eNonce⟩ : NoncePair (F.order d))
      ⟨F.encode d cp.D, F.encode d cp.E⟩ := by
  simp [frostCommitPair, commitNonces, F.smul_encode]

@[fun_prop]
theorem computableInPolyTime_frostCommitPair {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {dNonce eNonce : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hdn : ComputableInPolyTime dNonce enc encNat)
    (hen : ComputableInPolyTime eNonce enc encNat) :
    ComputableInPolyTime (fun a => F.frostCommitPair (d a) (dNonce a) (eNonce a))
      enc encFROSTCommitWord := by
  realize_ppt [frostCommitPair]

/-- Validate that a FROST round-1 commitment pair `(D_i, E_i)` consists of canonical non-identity
group-element encodings accepted by `isElem`. -/
def frostCommitValid (isElem : F.Desc × List Bool → Bool) (d : F.Desc)
    (cp : FROSTCommitWord) : Bool :=
  isElem (d, cp.D) && (cp.D != F.encode d 0) &&
    isElem (d, cp.E) && (cp.E != F.encode d 0)

/-- On canonical encoded commitments, `frostCommitValid` holds iff both elements are
non-identity. -/
theorem frostCommitValid_encode_iff {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (d : F.Desc) (cp : CommitPair (F.Carrier d)) :
    F.frostCommitValid isElem d ⟨F.encode d cp.D, F.encode d cp.E⟩ = true ↔
      cp.D ≠ 0 ∧ cp.E ≠ 0 := by
  simp only [frostCommitValid, Bool.and_eq_true, (hmem d _).mpr ⟨cp.D, rfl⟩,
    (hmem d _).mpr ⟨cp.E, rfl⟩, true_and, and_true, bne_iff_ne, ne_eq,
    (F.encode_injective d).eq_iff]

/-- `frostCommitValid` is computable in polynomial time when `isElem` is. -/
@[fun_prop]
theorem computableInPolyTime_frostCommitValid {α : Type} {enc : α ↪ List Bool}
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    {d : α → F.Desc} {cp : α → FROSTCommitWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hcp : ComputableInPolyTime cp enc encFROSTCommitWord) :
    ComputableInPolyTime (fun a => F.frostCommitValid isElem (d a) (cp a)) enc encBool := by
  realize_ppt [frostCommitValid]

/-- Word-level bound commitment `D + rho • E`. -/
def frostBoundCommitWord (d : F.Desc) (cp : FROSTCommitWord) (rho : ℕ) : List Bool :=
  F.add (d, cp.D, F.smul (d, rho, cp.E))

theorem frostBoundCommitWord_encode (d : F.Desc) (cp : CommitPair (F.Carrier d)) (rho : ℕ) :
    F.frostBoundCommitWord d ⟨F.encode d cp.D, F.encode d cp.E⟩ rho =
      F.encode d (boundCommit cp (rho : ZMod (F.order d))) := by
  simp [frostBoundCommitWord, boundCommit, F.smul_encode, F.add_encode]

/-- Totalized aggregate group commitment word `∑ (D_i + rho_i • E_i)` over pairs `(commit, rho)`.
Guards every step with `isElem` so `ComputableInPolyTime` holds on arbitrary input words while
matching exact group addition on canonical inputs; non-canonical pairs are skipped (treated as `0`)
and must be rejected upfront by `frostCorruptCommitsValid` / `frostVerifyShareWord`. -/
def frostGroupCommitWord (isElem : F.Desc × List Bool → Bool) (d : F.Desc)
    (items : List (FROSTCommitWord × ℕ)) : List Bool :=
  items.foldl (fun acc (cp, rho) =>
    if isElem (d, cp.D) && isElem (d, cp.E) then
      F.add (d, acc, F.frostBoundCommitWord d cp rho)
    else acc) (F.encode d 0)

theorem computableInPolyTime_frostGroupCommitWord {α : Type} {enc : α ↪ List Bool}
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    {d : α → F.Desc} {items : α → List (FROSTCommitWord × ℕ)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hitems : ComputableInPolyTime items enc (encList (encProd encFROSTCommitWord encNat))) :
    ComputableInPolyTime (fun a => F.frostGroupCommitWord isElem (d a) (items a)) enc encBits := by
  obtain ⟨c, k, hlen⟩ := F.exists_length_encode_le
  refine (ComputableInPolyTime.foldlWith_spec
    (encP := F.encDesc) (encA := encProd encFROSTCommitWord encNat) (encL := encList _)
    (encB := encBits)
    (step := fun d acc item =>
      if isElem (d, item.1.D) && isElem (d, item.1.E) then
        F.add (d, acc, F.frostBoundCommitWord d item.1 item.2)
      else acc)
    hd hitems (F.computableInPolyTime_encode_zero hd) (by realize_ppt [frostBoundCommitWord])
    (fun a _ state => state ∈ Set.range (F.encode (d a)))
    (fun _ => ⟨0, rfl⟩) ?_
    (size := fun a => c * ((F.encDesc (d a)).length + 1) ^ k)
    (by growth_poly) (fun a _ _ _ ⟨g, hg⟩ => by simpa [← hg] using hlen (d a) g)).1
  rintro a _ _ ⟨⟨D, E⟩, rho⟩ _ ⟨g, rfl⟩
  by_cases hvalid : isElem (d a, D) && isElem (d a, E)
  · obtain ⟨Dg, rfl⟩ := (hmem _ _).mp (Bool.and_eq_true_iff.mp hvalid).1
    obtain ⟨Eg, rfl⟩ := (hmem _ _).mp (Bool.and_eq_true_iff.mp hvalid).2
    exact ⟨g + (Dg + (rho : ZMod (F.order (d a))) • Eg),
      by simp [hvalid, frostBoundCommitWord, F.smul_encode, F.add_encode]⟩
  · exact ⟨g, by simp [hvalid]⟩

theorem frostGroupCommitWord_encode {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (d : F.Desc) (items : List (CommitPair (F.Carrier d) × ℕ)) :
    F.frostGroupCommitWord isElem d
        (items.map fun p => ((⟨F.encode d p.1.D, F.encode d p.1.E⟩ : FROSTCommitWord), p.2)) =
      F.encode d (items.map fun p => boundCommit p.1 (p.2 : ZMod (F.order d))).sum := by
  suffices ∀ init : F.Carrier d,
      (items.map fun p => ((⟨F.encode d p.1.D, F.encode d p.1.E⟩ : FROSTCommitWord), p.2)).foldl
        (fun acc (cp, rho) =>
          if isElem (d, cp.D) && isElem (d, cp.E) then
            F.add (d, acc, F.frostBoundCommitWord d cp rho)
          else acc) (F.encode d init) =
        F.encode d (init + (items.map fun p => boundCommit p.1 (p.2 : ZMod (F.order d))).sum) by
    simpa [frostGroupCommitWord] using this 0
  induction items with
  | nil => simp
  | cons item rest ih =>
    intro init
    simp only [List.map_cons, List.foldl_cons, (hmem d _).mpr ⟨item.1.D, rfl⟩,
      (hmem d _).mpr ⟨item.1.E, rfl⟩, Bool.and_self, ↓reduceIte, frostBoundCommitWord_encode,
      F.add_encode, List.sum_cons]
    simpa [add_assoc] using ih (init + boundCommit item.1 (item.2 : ZMod (F.order d)))

/-- Word-level partial signature `((d + e * ρ + λ * s * c) % q).bits`. -/
def frostPartialSignWord (d : F.Desc) (dNonce eNonce rho lam share c : ℕ) : List Bool :=
  ((dNonce + eNonce * rho + lam * share * c) % F.order d).bits

@[fun_prop]
theorem computableInPolyTime_frostPartialSignWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {dN eN rho lam share c : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hdn : ComputableInPolyTime dN enc encNat)
    (hen : ComputableInPolyTime eN enc encNat) (hrho : ComputableInPolyTime rho enc encNat)
    (hlam : ComputableInPolyTime lam enc encNat) (hsh : ComputableInPolyTime share enc encNat)
    (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun a => F.frostPartialSignWord (d a) (dN a) (eN a) (rho a) (lam a)
      (share a) (c a)) enc encBits := by
  realize_ppt [frostPartialSignWord]

theorem frostPartialSignWord_encode (d : F.Desc) (dNonce eNonce rho lam share c : ℕ) :
    F.frostPartialSignWord d dNonce eNonce rho lam share c =
      F.encScalar d (partialSign (⟨dNonce, eNonce⟩ : NoncePair (F.order d))
        rho lam share c) := by
  simp only [frostPartialSignWord, encScalar, Function.Embedding.coeFn_mk, encNat_apply,
    partialSign, effectiveNonce, ← ZMod.val_natCast, Nat.cast_add, Nat.cast_mul]

/-- Word-level individual share verification reusing `F.encodeSchnorrVerify`: checks that
`(cp.D, cp.E)` are canonical non-identity group elements (`frostCommitValid`), `vk` is a canonical
group element (`isElem`), `zWord` is a canonical scalar encoding below `F.order d`, and
`boundCommit cp rho = z • g - (c * lam) • vk`. -/
def frostVerifyShareWord (isElem : F.Desc × List Bool → Bool) (d : F.Desc)
    (cp : FROSTCommitWord) (rho lam c : ℕ) (vk zWord : List Bool) : Bool :=
  F.frostCommitValid isElem d cp && isElem (d, vk) &&
    ((ofBits zWord % F.order d).bits == zWord) &&
    F.encodeSchnorrVerify d vk (F.frostBoundCommitWord d cp rho) ((c * lam).bits) zWord

theorem frostVerifyShareWord_encode_iff {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (d : F.Desc) (cp : CommitPair (F.Carrier d))
    (rho lam c : ℕ) (vk : F.Carrier d) (z : ZMod (F.order d)) :
    F.frostVerifyShareWord isElem d ⟨F.encode d cp.D, F.encode d cp.E⟩ rho lam c (F.encode d vk)
        z.val.bits = true ↔
      cp.D ≠ 0 ∧ cp.E ≠ 0 ∧ verifyShare (F.generator d) cp rho lam c vk z := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  simp only [frostVerifyShareWord, Bool.and_eq_true, F.frostCommitValid_encode_iff hmem,
    (hmem d _).mpr ⟨vk, rfl⟩, and_true, ofBits_bits, Nat.mod_eq_of_lt z.val_lt, beq_self_eq_true,
    frostBoundCommitWord_encode, F.encodeSchnorrVerify_encode, decide_eq_true_eq,
    (F.encode_injective d).eq_iff, ZMod.natCast_zmod_val, Nat.cast_mul, verifyShare,
    eq_sub_iff_add_eq, and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => eq_comm

/-- `frostVerifyShareWord` rejects any share response `zWord` whose binary value is not in
`{0, …, F.order d - 1}` or is not canonically encoded without trailing zeros. -/
theorem frostVerifyShareWord_eq_false_of_noncanonical_scalar
    (isElem : F.Desc × List Bool → Bool) (d : F.Desc) (cp : FROSTCommitWord) (rho lam c : ℕ)
    (vk zWord : List Bool) (hbad : F.order d ≤ ofBits zWord ∨ (ofBits zWord).bits ≠ zWord) :
    F.frostVerifyShareWord isElem d cp rho lam c vk zWord = false := by
  have hne : ((ofBits zWord % F.order d).bits == zWord) = false := by
    refine beq_false_of_ne fun h => ?_
    rcases hbad with hge | hnc
    · have hval := congrArg ofBits h
      rw [ofBits_bits] at hval
      have hlt : ofBits zWord % F.order d < F.order d := Nat.mod_lt _ (F.prime_order d).pos
      omega
    · have hval := congrArg ofBits h
      rw [ofBits_bits] at hval
      exact hnc (hval ▸ h)
  simp only [frostVerifyShareWord, hne, Bool.and_false, Bool.false_and]

/-- `frostVerifyShareWord` rejects any commitment pair failing `frostCommitValid` (non-canonical,
non-subgroup, or identity commitments). -/
theorem frostVerifyShareWord_eq_false_of_invalid_commit
    (isElem : F.Desc × List Bool → Bool) (d : F.Desc) (cp : FROSTCommitWord) (rho lam c : ℕ)
    (vk zWord : List Bool) (hbad : F.frostCommitValid isElem d cp = false) :
    F.frostVerifyShareWord isElem d cp rho lam c vk zWord = false := by
  simp only [frostVerifyShareWord, hbad, Bool.false_and]

/-- Word-level aggregate signature `(R, (∑ z_i) % q)` encoded as `encProd encBits encBits`. -/
def frostAggregateWord (d : F.Desc) (R : List Bool) (zs : List (List Bool)) : List Bool :=
  let sumZ := zs.foldl (fun acc zw => (acc + ofBits zw) % F.order d) 0
  encProd encBits encBits (R, sumZ.bits)

theorem frostAggregateWord_encode (d : F.Desc) (R : F.Carrier d) (zs : List (ZMod (F.order d))) :
    F.frostAggregateWord d (F.encode d R) (zs.map fun z => z.val.bits) =
      let sig : Sig (F.Carrier d) (F.order d) := ⟨R, zs.sum⟩
      encProd encBits encBits (F.encode d sig.R, F.encScalar d sig.z) := by
  have hfold (acc : ℕ) (hacc : acc < F.order d) :
      (zs.map fun z => z.val.bits).foldl (fun a zw => (a + ofBits zw) % F.order d) acc =
        ((acc : ZMod (F.order d)) + zs.sum).val := by
    induction zs generalizing acc with
    | nil => simp [ZMod.val_natCast_of_lt hacc]
    | cons z rest ih =>
      rw [List.map_cons, List.foldl_cons, ih _ (Nat.mod_lt _ (F.prime_order d).pos)]
      simp [ofBits_bits, add_assoc]
  simp [frostAggregateWord, encScalar, encNat_apply, hfold 0 (F.prime_order d).pos]

/-- Word-level FROST verification in the ROM (RFC 9591, Section 6 and Appendix B for prime-order
Schnorr verification; Section 3.1 for canonical scalar encoding): checks `pk != F.encode d 0`,
canonical framing `encProd encBits encBits (R, z)`, and canonical scalar `z < F.order d`, then
queries `H_sig(R, pk, msg)` truncated to `width` bits and checks `F.encodeSchnorrVerify`.
Callers must supply a canonical public key `pk ∈ Set.range (F.encode d)`: the guard
`pk != F.encode d 0` rejects only the canonical identity word (not trailing-zero aliases, `[]`, or
non-subgroup keys; adding an `isElem (d, pk)` parameter to `frostVerifyWord` is tracked under
`#5293`). Both `vk = F.encode d 0` (in `frostVerifyShareWord`) and `R = F.encode d 0` (here) remain
accepted because both occur in honest support (`f(i + 1) = 0` and `∑ (D_i + ρ_i • E_i) = 0`),
preserving probability-1 completeness (unlike RFC 9591 Section 3.1
`SerializeElement`/`DeserializeElement`). -/
def frostVerifyWord (d : F.Desc) (width : ℕ) (pk msg sig : List Bool) :
    FunctionOracleComp Unit Bool := do
  let tz := (Decoder.bits.pair Decoder.bits).decode sig
  if pk != F.encode d 0 && encProd encBits encBits tz == sig &&
      ((ofBits tz.2 % F.order d).bits == tz.2) then
    let c ← List.take width <$> ProbOracleComp.query ((), F.frostSigPayload d tz.1 pk msg)
    return F.encodeSchnorrVerify d pk tz.1 c tz.2
  else
    return false

theorem isOraclePPTOn_frostVerifyWord :
    IsOraclePPTOn
      (encProd F.encDesc (encProd encUnary (encProd encBits (encProd encBits encBits))))
      encBool (fun p : F.Desc × ℕ × List Bool × List Bool × List Bool =>
        F.frostVerifyWord p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have _ : ComputableInPolyTime
      (fun w : List Bool => encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode w))
      encBits encBits :=
    (Decoder.bits.pair Decoder.bits).computableInPolyTime.encoding_comp
  unfold frostVerifyWord
  exact IsOraclePPTOn.ite (by realize_ppt) (by realize_ppt) (by realize_ppt)

theorem frostVerifyWord_encode_eq (d : F.Desc) (width : ℕ) (pk : F.Carrier d) (hpk : pk ≠ 0)
    (msg : List Bool) (sig : Sig (F.Carrier d) (F.order d)) {Store : Type}
    (handler : Unit × List Bool → StateT Store PMF (List Bool)) (st : Store)
    (cBits : List Bool) (store' : Store)
    (hdet : handler ((), F.frostSigPayload d (F.encode d sig.R) (F.encode d pk) msg) st =
      PMF.pure (cBits, store')) :
    ProbOracleComp.runWith handler
        (F.frostVerifyWord d width (F.encode d pk) msg
          (encProd encBits encBits (F.encode d sig.R, F.encScalar d sig.z))) st =
      PMF.pure
        (decide (verify (F.generator d)
          (fun R' pk' m' =>
            if R' = sig.R ∧ pk' = pk ∧ m' = msg then
              (ofBits (cBits.take width) : ZMod (F.order d))
            else 0)
          pk msg sig), store') := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hpkNe : (F.encode d pk != F.encode d 0) = true :=
    bne_iff_ne.mpr fun h => hpk (F.encode_injective d h)
  simp only [frostVerifyWord, (Decoder.bits.pair Decoder.bits).decode_enc, encScalar,
    Function.Embedding.coeFn_mk, encNat_apply, hpkNe, beq_self_eq_true, ofBits_bits,
    Nat.mod_eq_of_lt sig.z.val_lt, Bool.and_self, ↓reduceIte, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, hdet,
    _root_.PMF.pure_map, _root_.PMF.pure_bind, Prod.map, id_eq]
  congr 2
  simp only [F.encodeSchnorrVerify_encode, (F.encode_injective d).eq_iff, ofBits_bits,
    ZMod.natCast_zmod_val, verify, ↓reduceIte, and_self, eq_sub_iff_add_eq, eq_comm]

/-- `frostVerifyWord` short-circuits to `false` (without querying the random oracle) whenever `pk`
is the group identity, `sig` is not canonically framed as `encProd encBits encBits`, or its decoded
scalar fails the canonical `< F.order d` check. -/
theorem frostVerifyWord_noncanonical_eq_false (d : F.Desc) (width : ℕ) (pk msg sig : List Bool)
    {Store : Type} (handler : Unit × List Bool → StateT Store PMF (List Bool)) (st : Store)
    (hbad :
      let tz := (Decoder.bits.pair Decoder.bits).decode sig
      pk = F.encode d 0 ∨ encProd encBits encBits tz ≠ sig ∨
        F.order d ≤ ofBits tz.2 ∨ (ofBits tz.2).bits ≠ tz.2) :
    ProbOracleComp.runWith handler (F.frostVerifyWord d width pk msg sig) st =
      PMF.pure (false, st) := by
  have hcond :
      (let tz := (Decoder.bits.pair Decoder.bits).decode sig
       pk != F.encode d 0 && encProd encBits encBits tz == sig &&
         ((ofBits tz.2 % F.order d).bits == tz.2)) = false := by
    dsimp only at hbad ⊢
    rcases hbad with rfl | hframe | hge | hnc
    · simp only [bne_self_eq_false, Bool.false_and]
    · simp only [beq_false_of_ne hframe, Bool.and_false, Bool.false_and]
    · have hne : ((ofBits ((Decoder.bits.pair Decoder.bits).decode sig).2 % F.order d).bits ==
          ((Decoder.bits.pair Decoder.bits).decode sig).2) = false := by
        refine beq_false_of_ne fun h => ?_
        have hval := congrArg ofBits h
        rw [ofBits_bits] at hval
        have hlt := Nat.mod_lt (ofBits ((Decoder.bits.pair Decoder.bits).decode sig).2)
          (F.prime_order d).pos
        omega
      simp only [hne, Bool.and_false]
    · have hne : ((ofBits ((Decoder.bits.pair Decoder.bits).decode sig).2 % F.order d).bits ==
          ((Decoder.bits.pair Decoder.bits).decode sig).2) = false := by
        refine beq_false_of_ne fun h => ?_
        have hval := congrArg ofBits h
        rw [ofBits_bits] at hval
        exact hnc (hval ▸ h)
      simp only [hne, Bool.and_false]
  simp only [frostVerifyWord]
  dsimp only at hcond
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure]

/-! ### 4. Session-scoped non-concurrent signing oracle and completeness -/

/-- Check that `1 ≤ threshold`, `quorum` has no duplicates, every index lies below `parties`, and
its size is in `[threshold, parties]`. -/
def frostQuorumValid (parties threshold : ℕ) (quorum : List ℕ) : Bool :=
  decide (1 ≤ threshold) &&
    quorum.all (fun i => decide (quorum.count i = 1) && decide (i < parties)) &&
    decide (threshold ≤ quorum.length) && decide (quorum.length ≤ parties)

theorem frostQuorumValid_iff (parties threshold : ℕ) (quorum : List ℕ) :
    frostQuorumValid parties threshold quorum = true ↔
      1 ≤ threshold ∧ quorum.Nodup ∧ (∀ i ∈ quorum, i < parties) ∧
        threshold ≤ quorum.length ∧ quorum.length ≤ parties := by
  simp only [frostQuorumValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.nodup_iff_count_eq_one, forall_and, and_assoc]

@[fun_prop]
theorem computableInPolyTime_frostQuorumValid {α : Type} {enc : α ↪ List Bool}
    {parties threshold : α → ℕ} {quorum : α → List ℕ}
    (hp : ComputableInPolyTime parties enc encUnary)
    (ht : ComputableInPolyTime threshold enc encUnary)
    (hq : ComputableInPolyTime quorum enc (encList encNat)) :
    ComputableInPolyTime (fun a => frostQuorumValid (parties a) (threshold a) (quorum a))
      enc encBool := by
  realize_ppt [frostQuorumValid]

/-- Look up party `i`'s commitment pair in `corruptCommits`. -/
def frostLookupCommit (corruptCommits : List (ℕ × FROSTCommitWord)) (i : ℕ) : FROSTCommitWord :=
  (corruptCommits.lookup i).getD ⟨[], []⟩

@[fun_prop]
theorem computableInPolyTime_frostLookupCommit {α : Type} {enc : α ↪ List Bool}
    {cc : α → List (ℕ × FROSTCommitWord)} {i : α → ℕ}
    (hcc : ComputableInPolyTime cc enc encFROSTCommitMap)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun a => frostLookupCommit (cc a) (i a)) enc encFROSTCommitWord := by
  realize_ppt [frostLookupCommit]

/-- Validate that every corrupted party `i ∈ quorum` (`corrupt.contains i`) has a canonical
non-identity group commitment pair in `corruptCommits` accepted by `frostCommitValid`. -/
def frostCorruptCommitsValid (isElem : F.Desc × List Bool → Bool) (d : F.Desc)
    (corrupt quorum : List ℕ) (corruptCommits : List (ℕ × FROSTCommitWord)) : Bool :=
  quorum.all fun i =>
    if corrupt.contains i then
      match corruptCommits.lookup i with
      | some cp => F.frostCommitValid isElem d cp
      | none => false
    else true

@[fun_prop]
theorem computableInPolyTime_frostCorruptCommitsValid {α : Type} {enc : α ↪ List Bool}
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    {d : α → F.Desc} {corrupt quorum : α → List ℕ}
    {cc : α → List (ℕ × FROSTCommitWord)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hq : ComputableInPolyTime quorum enc (encList encNat))
    (hcc : ComputableInPolyTime cc enc encFROSTCommitMap) :
    ComputableInPolyTime
      (fun a => F.frostCorruptCommitsValid isElem (d a) (corrupt a) (quorum a) (cc a))
      enc encBool := by
  realize_ppt [frostCorruptCommitsValid]

/-- Assemble the round-1 commitment list `B` over `quorum` from corrupted commitments and honest
nonces. -/
def frostSessionCommitsB (d : F.Desc) (quorum corrupt : List ℕ)
    (corruptCommits : List (ℕ × FROSTCommitWord))
    (honestNonces : List (ℕ × ℕ × ℕ)) : List (ℕ × FROSTCommitWord) :=
  quorum.map fun i =>
    if corrupt.contains i then (i, frostLookupCommit corruptCommits i)
    else (honestNonces.lookup i).elim (i, ⟨[], []⟩)
      fun de => (i, F.frostCommitPair d de.1 de.2)

@[fun_prop]
theorem computableInPolyTime_frostSessionCommitsB {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {quorum corrupt : α → List ℕ}
    {cc : α → List (ℕ × FROSTCommitWord)} {hn : α → List (ℕ × ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hq : ComputableInPolyTime quorum enc (encList encNat))
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hcc : ComputableInPolyTime cc enc encFROSTCommitMap)
    (hhn : ComputableInPolyTime hn enc (encList (encProd encNat (encProd encNat encNat)))) :
    ComputableInPolyTime
      (fun a => F.frostSessionCommitsB (d a) (quorum a) (corrupt a) (cc a) (hn a))
      enc encFROSTCommitMap := by
  realize_ppt [frostSessionCommitsB]

/-- Compute the honest signer partial-signature replies for `commitsB` and `rhoNats`. -/
def frostSessionReplies (d : F.Desc) (quorum corrupt shares : List ℕ)
    (commitsB : List (ℕ × FROSTCommitWord)) (honestNonces : List (ℕ × ℕ × ℕ))
    (rhoNats : List ℕ) (cNat : ℕ) : List FROSTShareReply :=
  ((commitsB.zip rhoNats).filter fun ((i, _), _) => !corrupt.contains i).map
    fun ((i, cp), rho) =>
      (honestNonces.lookup i).elim ⟨i, cp, []⟩ fun (dNonce, eNonce) =>
        ⟨i, cp, F.frostPartialSignWord d dNonce eNonce rho
          (frostLagrangeWeight (F.order d) quorum i) (shares.getD i 0) cNat⟩

@[fun_prop]
theorem computableInPolyTime_frostSessionReplies {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {quorum corrupt shares : α → List ℕ}
    {commitsB : α → List (ℕ × FROSTCommitWord)} {hn : α → List (ℕ × ℕ × ℕ)}
    {rhoNats : α → List ℕ} {cNat : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hq : ComputableInPolyTime quorum enc (encList encNat))
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc (encList encNat))
    (hcom : ComputableInPolyTime commitsB enc encFROSTCommitMap)
    (hhn : ComputableInPolyTime hn enc (encList (encProd encNat (encProd encNat encNat))))
    (hrho : ComputableInPolyTime rhoNats enc (encList encNat))
    (hc : ComputableInPolyTime cNat enc encNat) :
    ComputableInPolyTime (fun a => F.frostSessionReplies (d a) (quorum a) (corrupt a)
      (shares a) (commitsB a) (hn a) (rhoNats a) (cNat a))
      enc (encList encFROSTShareReply) := by
  unfold frostSessionReplies
  simp_rw [List.getD_eq_getElem?_getD]
  realize_ppt

/-- Non-concurrent single-call FROST signing session oracle:
decodes `(quorum, msg, corruptCommits)` via `decFROSTSignReq`, checks canonical `encFROSTSignReq`
framing, parameter validity (`1 ≤ threshold ≤ parties < F.order d`), non-identity canonical `pk`,
quorum validity, and non-identity canonical corrupted commitments, samples fresh nonzero nonces in
`{1, …, F.order d - 1}` for honest parties `i ∈ quorum \ corrupt`, queries `H_bind` for every
participant in `quorum`, queries `H_sig`, and returns honest `(i, (D_i, E_i), z_i)` replies
wrapped in `encSilentOption`. -/
noncomputable def frostSignSession (isElem : F.Desc × List Bool → Bool)
    (n : ℕ) (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool)
    (corrupt : List ℕ) (shares : List ℕ) (reqWord : List Bool) :
    FunctionOracleComp Unit (List Bool) := do
  let req := decFROSTSignReq.decode reqWord
  if encFROSTSignReq req == reqWord && F.frostParamsValid d parties threshold &&
      isElem (d, pk) && (pk != F.encode d 0) &&
      frostQuorumValid parties threshold req.quorum &&
      F.frostCorruptCommitsValid isElem d corrupt req.quorum req.corruptCommits then
    let honest := req.quorum.filter fun i => !corrupt.contains i
    let honestNonces ← ProbOracleComp.sample
      (honest.mapM fun i => do
        let dN ← F.sampleNonzeroExp n d
        let eN ← F.sampleNonzeroExp n d
        return (i, dN, eN))
    let commitsB := F.frostSessionCommitsB d req.quorum corrupt req.corruptCommits honestNonces
    let rhoBits ← req.quorum.mapM fun i =>
      List.take width <$> ProbOracleComp.query
        ((), F.frostBindPayload d pk i req.msg commitsB)
    let rhoNats := rhoBits.map ofBits
    let R := F.frostGroupCommitWord isElem d ((commitsB.map Prod.snd).zip rhoNats)
    let cBits ← List.take width <$> ProbOracleComp.query
      ((), F.frostSigPayload d R pk req.msg)
    let replies := F.frostSessionReplies d req.quorum corrupt shares commitsB honestNonces rhoNats
      (ofBits cBits)
    return encSilentOption (encList encFROSTShareReply) (some replies)
  else
    return encSilentOption (encList encFROSTShareReply) none

theorem isOraclePPTOn_frostSignSession {α : Type} {enc : α ↪ List Bool}
    {isElem : F.Desc × List Bool → Bool}
    {n : α → ℕ} {d : α → F.Desc} {parties threshold width : α → ℕ}
    {pk : α → List Bool} {corrupt shares : α → List ℕ} {reqWord : α → List Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hp : ComputableInPolyTime parties enc encUnary)
    (ht : ComputableInPolyTime threshold enc encUnary)
    (hw : ComputableInPolyTime width enc encUnary)
    (hpk : ComputableInPolyTime pk enc encBits)
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc (encList encNat))
    (hreq : ComputableInPolyTime reqWord enc encBits) :
    IsOraclePPTOn enc encBits (fun a =>
      F.frostSignSession isElem (n a) (d a) (parties a) (threshold a) (width a)
        (pk a) (corrupt a) (shares a) (reqWord a)) := by
  have _ : ComputableInPolyTime (fun w : List Bool => encFROSTSignReq (decFROSTSignReq.decode w))
      encBits encBits :=
    decFROSTSignReq.computableInPolyTime.encoding_comp
  unfold frostSignSession
  refine IsOraclePPTOn.ite (by realize_ppt) ?_ (by realize_ppt)
  let E₃ := encProd enc (encList (encProd encNat (encProd encNat encNat)))
  have hsamp : IsPPTOn enc (encList (encProd encNat (encProd encNat encNat)))
      (fun a => ((decFROSTSignReq.decode (reqWord a)).quorum.filter
        fun i => !(corrupt a).contains i).mapM fun i => do
          let dN ← F.sampleNonzeroExp (n a) (d a)
          let eN ← F.sampleNonzeroExp (n a) (d a)
          return (i, dN, eN)) := by
    have _ : IsPPTOn (encProd enc encNat) encNat (fun x : α × ℕ =>
        F.sampleNonzeroExp (n x.1) (d x.1)) :=
      F.isPPTOn_sampleNonzeroExp (hn.comp (by fun_prop)) (hd.comp (by fun_prop))
    have _ : IsPPTOn (encProd (encProd enc encNat) encNat) encNat (fun x : (α × ℕ) × ℕ =>
        F.sampleNonzeroExp (n x.1.1) (d x.1.1)) :=
      F.isPPTOn_sampleNonzeroExp (hn.comp (by fun_prop)) (hd.comp (by fun_prop))
    realize_ppt
  refine hsamp.isOraclePPTOn.bind_with ?_
  have hbind : ComputableInPolyTime (fun s : α × List (ℕ × ℕ × ℕ) =>
      let req := decFROSTSignReq.decode (reqWord s.1)
      let commitsB := F.frostSessionCommitsB (d s.1) req.quorum (corrupt s.1) req.corruptCommits s.2
      req.quorum.map fun i => F.frostBindPayload (d s.1) (pk s.1) i req.msg commitsB)
      E₃ (encList encBits) := by realize_ppt
  have hrho := IsOraclePPTOn.mapM_query_take () hbind (hw.comp (ComputableInPolyTime.fst enc _))
  simp only [List.mapM_map, Function.comp_def] at hrho
  refine hrho.bind_with ?_
  have _ : ComputableInPolyTime
      (fun p : F.Desc × List (FROSTCommitWord × ℕ) => F.frostGroupCommitWord isElem p.1 p.2)
      (encProd F.encDesc (encList (encProd encFROSTCommitWord encNat))) encBits :=
    F.computableInPolyTime_frostGroupCommitWord hisElem hmem (by fun_prop) (by fun_prop)
  realize_ppt

/-- `frostSignSession` rejects any request word that is not canonically framed by `encFROSTSignReq`
with zero random-oracle queries. -/
theorem frostSignSession_rejects_malformed_req (isElem : F.Desc × List Bool → Bool)
    (n : ℕ) (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool)
    (corrupt shares : List ℕ) (reqWord : List Bool)
    {Store : Type} (handler : Unit × List Bool → StateT Store PMF (List Bool)) (st : Store)
    (hbad : encFROSTSignReq (decFROSTSignReq.decode reqWord) ≠ reqWord) :
    ProbOracleComp.runWith handler
        (F.frostSignSession isElem n d parties threshold width pk corrupt shares reqWord) st =
      PMF.pure (encFROSTSignReply none, st) := by
  simp only [frostSignSession, beq_false_of_ne hbad, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, ProbOracleComp.runWith_pure]

/-- Completeness helper: key tuple support characterization for `frostKeyGen` on valid inputs. -/
private theorem frostKeyGen_mem_support {n : ℕ} {d : F.Desc} {parties threshold : ℕ}
    (hpv : F.frostParamsValid d parties threshold = true)
    {pk : List Bool} {vks : List (List Bool)} {shares : List ℕ}
    (hkey : (pk, vks, shares) ∈ (ProbComp.eval (F.frostKeyGen n d parties threshold)).support) :
    ∃ coeffs : List ℕ, coeffs.length = threshold ∧
      let f : Polynomial (ZMod (F.order d)) := Polynomial.ofCoeffList (coeffs.map Nat.cast)
      (2 ≤ threshold → f.coeff (threshold - 1) ≠ 0) ∧
      pk = F.encode d (f.eval 0 • F.generator d) ∧
      shares.length = parties ∧
      (∀ i < parties, (shares.getD i 0 : ZMod (F.order d)) = f.eval (i + 1 : ZMod (F.order d))) ∧
      vks = shares.map fun (s : ℕ) => F.encode d ((s : ZMod (F.order d)) • F.generator d) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  obtain ⟨h1t, -, -⟩ := (F.frostParamsValid_iff d parties threshold).mp hpv
  supp_cases hkey [frostKeyGen, hpv, ↓reduceIte]
  rename_i c0 _ coeffs hcoeffs
  have hspec : coeffs.length = threshold ∧
      (2 ≤ threshold → (coeffs.getD (threshold - 1) 0 : ZMod (F.order d)) ≠ 0) := by
    split_ifs at hcoeffs with ht1
    · supp_cases hcoeffs
      exact ⟨by simp [ht1], fun h2 => absurd ht1 (by omega)⟩
    · supp_cases hcoeffs
      rename_i mid hmid cLast hcLast
      have hmidLen := ((ProbComp.mem_support_replicate_iff _ _ _).mp hmid).1
      refine ⟨by simp only [List.length_cons, List.length_append, List.length_nil, hmidLen]
                 omega, fun h2 => ?_⟩
      have hidx : threshold - 1 = mid.length + 1 := by omega
      have hget : (c0 :: (mid ++ [cLast])).getD (threshold - 1) 0 = cLast := by
        rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
          List.getElem?_append_right (le_refl _), Nat.sub_self]
        rfl
      rw [hget]
      exact F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hcLast
  obtain ⟨hlen, hlead⟩ := hspec
  refine ⟨coeffs, hlen, ?_, ?_, by simp,
    fun i hi => by simp [List.getD_eq_getElem?_getD, hi, Polynomial.natCast_evalCoeffListMod],
    by simp [F.smul_encode]⟩
  · intro h2
    rw [Polynomial.coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_map]
    have hlt : threshold - 1 < coeffs.length := by omega
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.map_some,
      Option.getD_some] using hlead h2
  · rw [Polynomial.ofCoeffList_eq_C_headD_add_X_mul_tail]
    cases coeffs with
    | nil =>
      simp only [List.length_nil] at hlen
      omega
    | cons a as => simp [F.smul_encode]

/-- For valid thresholds `2 ≤ threshold ≤ parties < F.order d`, `frostKeyGen` never outputs a
constant share vector `List.replicate parties a` (ruling out constant sharing polynomials that
would leak the master secret to a single party, by sampling `c_{t-1} ∈ {1, …, q - 1}` at a
`1 / q` statistical-distance departure from unconstrained Shamir sharing in RFC 9591
Appendix C.1). -/
theorem frostKeyGen_not_constant_shares (n : ℕ) (d : F.Desc) (parties threshold : ℕ)
    (ht2 : 2 ≤ threshold) (htp : threshold ≤ parties) (hp : parties < F.order d)
    (pk : List Bool) (vks : List (List Bool)) (a : ℕ) :
    (pk, vks, List.replicate parties a) ∉
      (ProbComp.eval (F.frostKeyGen n d parties threshold)).support := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  intro hkey
  have hpv : F.frostParamsValid d parties threshold = true :=
    (F.frostParamsValid_iff d parties threshold).mpr ⟨by omega, htp, hp⟩
  obtain ⟨coeffs, hlen, hlead, -, -, hsh, -⟩ := F.frostKeyGen_mem_support hpv hkey
  set f : Polynomial (ZMod (F.order d)) := Polynomial.ofCoeffList (coeffs.map Nat.cast)
  set g : Polynomial (ZMod (F.order d)) := f - Polynomial.C (a : ZMod (F.order d))
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hcoeff : g.coeff (threshold - 1) = f.coeff (threshold - 1) := by
      simp only [g, Polynomial.coeff_sub, Polynomial.coeff_C,
        show threshold - 1 ≠ 0 by omega, ↓reduceIte, sub_zero]
    rw [hg0, Polynomial.coeff_zero] at hcoeff
    exact hlead ht2 hcoeff.symm
  have hdeg : g.natDegree ≤ threshold - 1 := by
    have hfdeg : f.natDegree ≤ threshold - 1 := by
      have hnd := Polynomial.natDegree_ofCoeffList_le
        (coeffs.map (Nat.cast : ℕ → ZMod (F.order d)))
      rw [List.length_map, hlen] at hnd
      exact hnd
    exact (Polynomial.natDegree_sub_le f (Polynomial.C _)).trans
      (max_le hfdeg (by simp))
  let pts : List (ZMod (F.order d)) :=
    ((List.range parties).map (· + 1)).map (Nat.cast : ℕ → ZMod (F.order d))
  have hnodup : pts.Nodup :=
    shamirNodes_nodup_zmod List.nodup_range fun j hj => (List.mem_range.mp hj).trans hp
  have hroot : ∀ x ∈ pts, x ∈ g.roots := by
    intro x hx
    rw [Polynomial.mem_roots hg_ne, Polynomial.IsRoot]
    simp only [pts, List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hsi := hsh i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate,
      ite_eq_left_iff.mpr fun h => absurd hi h, Option.getD_some] at hsi
    simp only [g, Polynomial.eval_sub, Polynomial.eval_C, Nat.cast_add, Nat.cast_one, ← hsi,
      sub_self]
  have hcard : parties ≤ g.roots.card := by
    have hle : pts.toFinset.card ≤ g.roots.toFinset.card :=
      Finset.card_le_card fun x hx => Multiset.mem_toFinset.mpr (hroot x (List.mem_toFinset.mp hx))
    have hpts : pts.toFinset.card = parties := by
      rw [List.toFinset_card_of_nodup hnodup]
      simp [pts]
    exact hpts ▸ hle.trans (Multiset.toFinset_card_le g.roots)
  have hbound : g.roots.card ≤ g.natDegree := Polynomial.card_roots' g
  omega

private theorem sum_lagrange_shares_eq_sk (d : F.Desc) {parties threshold : ℕ}
    (hp : parties < F.order d) {coeffs : List ℕ} (hlen : coeffs.length = threshold)
    {quorum : List ℕ} (hq : frostQuorumValid parties threshold quorum = true) :
    (quorum.map fun i =>
      (frostLagrangeWeight (F.order d) quorum i : ZMod (F.order d)) *
        (Polynomial.ofCoeffList (coeffs.map (Nat.cast : ℕ → ZMod (F.order d)))).eval
          (i + 1 : ZMod (F.order d))).sum =
      (Polynomial.ofCoeffList (coeffs.map (Nat.cast : ℕ → ZMod (F.order d)))).eval 0 := by
  obtain ⟨_, hnodup, hlt, hthresh, _⟩ := (frostQuorumValid_iff parties threshold quorum).mp hq
  have hdeg : (Polynomial.ofCoeffList (coeffs.map (Nat.cast : ℕ → ZMod (F.order d)))).degree <
      (quorum.map (· + 1)).length := by
    rcases coeffs with _ | ⟨c, cs⟩
    · simp
    · have hnd := Polynomial.natDegree_ofCoeffList_le
        ((c :: cs).map (Nat.cast : ℕ → ZMod (F.order d)))
      simp only [List.length_map, List.length_cons] at hnd hlen ⊢
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (by omega))
  simpa only [Nat.cast_zero, List.map_map, Function.comp_def, frostLagrangeWeight, Nat.cast_add,
    Nat.cast_one] using
    (eval_eq_sum_lagrangeWeightNat_mul_eval (q := F.order d)
      (shamirNodes_nodup_zmod hnodup fun j hj => (hlt j hj).trans hp) hdeg 0).symm

/-- Lazy `width`-bit uniform random oracle for FROST correctness proofs, built on
`Cslib.memoize`. -/
noncomputable def frostLazyROM (width : ℕ) :
    Unit × List Bool → StateT (List (List Bool × BitString width)) PMF (List Bool) :=
  fun q st =>
    (Cslib.memoize (fun _ => PMF.uniformOfFintype (BitString width)) q.2 st).map
      (Prod.map List.ofFn id)

private theorem runWith_mapM_query_spec {width : ℕ} {α : Type} (qs : List α)
    (f : α → List Bool) {anws : List (List Bool)}
    {st st' : List (List Bool × BitString width)}
    (h : (anws, st') ∈ (ProbOracleComp.runWith (frostLazyROM width)
      (qs.mapM fun i => List.take width <$> ProbOracleComp.query ((), f i)) st).support) :
    ∃ bs : List (BitString width),
      anws = bs.map List.ofFn ∧
      bs.length = qs.length ∧
      (∀ p ∈ qs.zip bs, st'.lookup (f p.1) = some p.2) ∧
      ∀ k v, st.lookup k = some v → st'.lookup k = some v := by
  induction qs generalizing anws st with
  | nil =>
    supp_cases h [List.mapM_nil, ProbOracleComp.runWith_pure]
    exact ⟨[], rfl, rfl, by simp, fun _ _ => id⟩
  | cons q qs ih =>
    supp_cases h [List.mapM_cons, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, frostLazyROM, Prod.map, id_eq]
    rename_i p₁ hb p₂ hrest
    obtain ⟨hlq, hpres₁, -⟩ := Cslib.RandomOracle.mem_support_memoize_lookup _ _ hb
    obtain ⟨bs, hbs, hlen, hlkp, hpres₂⟩ := ih hrest
    refine ⟨p₁.1 :: bs, by simp [hbs, List.take_of_length_le], congrArg Nat.succ hlen,
      fun p hp => (List.mem_cons.mp hp).elim (fun h => h.symm ▸ hpres₂ _ _ hlq) (hlkp p),
      fun k v hk => hpres₂ k v (hpres₁ k v hk)⟩

private theorem honestNonces_lookup_mem {n : ℕ} {d : F.Desc} {qs : List ℕ} (hnodup : qs.Nodup)
    {nonces : List (ℕ × ℕ × ℕ)}
    (h : nonces ∈ (ProbComp.eval (qs.mapM fun i => do
      let dN ← F.sampleNonzeroExp n d
      let eN ← F.sampleNonzeroExp n d
      return (i, dN, eN))).support) :
    ∀ i ∈ qs, ∃ dN eN, nonces.lookup i = some (dN, eN) ∧
      (dN : ZMod (F.order d)) ≠ 0 ∧ (eN : ZMod (F.order d)) ≠ 0 := by
  induction qs generalizing nonces with
  | nil => simp
  | cons q qs ih =>
    supp_cases h [List.mapM_cons]
    rename_i dN hdN eN heN rest hrest
    rintro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨dN, eN, by simp [List.lookup],
        F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hdN,
        F.natCast_ne_zero_of_mem_sampleNonzeroExp n d heN⟩
    · have hne : (i == q) = false :=
        beq_false_of_ne fun heq => (List.nodup_cons.mp hnodup).1 (heq ▸ hi)
      simpa [List.lookup, hne] using ih (List.nodup_cons.mp hnodup).2 hrest i hi

/-- Every honest reply emitted by `frostSignSession` carries non-identity commitments `(D_i, E_i)`
(ruling out zero nonces `(0, 0)` and identity commitment aliasing in honest signing support). -/
theorem frostSignSession_honest_commits_nonidentity {isElem : F.Desc × List Bool → Bool}
    (n : ℕ) (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool)
    (corrupt shares : List ℕ) (reqWord : List Bool)
    {Store : Type} (handler : Unit × List Bool → StateT Store PMF (List Bool))
    {st st' : Store} {replies : List FROSTShareReply}
    (hsig : (encFROSTSignReply (some replies), st') ∈
      (ProbOracleComp.runWith handler
        (F.frostSignSession isElem n d parties threshold width pk corrupt shares reqWord)
        st).support) :
    ∀ r ∈ replies, r.commit.D ≠ F.encode d 0 ∧ r.commit.E ≠ F.encode d 0 := by
  dsimp only [frostSignSession] at hsig
  split_ifs at hsig with hguard
  · have hq :
        frostQuorumValid parties threshold (decFROSTSignReq.decode reqWord).quorum = true := by
      simp only [Bool.and_eq_true] at hguard
      exact hguard.1.2
    have hnodup : ((decFROSTSignReq.decode reqWord).quorum.filter
        fun i => !corrupt.contains i).Nodup :=
      ((frostQuorumValid_iff ..).mp hq).2.1.filter _
    supp_cases hsig [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure]
    rename_i nonces hnonces _ _ _ _ hrepEq
    have hrep := Option.some.inj (encFROSTSignReply.injective hrepEq)
    subst hrep
    have hlk := honestNonces_lookup_mem F hnodup hnonces
    intro r hr
    simp only [frostSessionReplies, List.mem_map, List.mem_filter] at hr
    rcases hr with ⟨⟨⟨i, cp⟩, rho⟩, ⟨hmemZip, hnotCorr⟩, rfl⟩
    have hmemB := List.of_mem_zip hmemZip
    simp only [frostSessionCommitsB, List.mem_map] at hmemB
    rcases hmemB.1 with ⟨j, hjq, hjEq⟩
    have hjNotCorr : corrupt.contains j = false := by
      by_cases hc : corrupt.contains j = true
      · simp only [hc, ↓reduceIte, Prod.mk.injEq] at hjEq
        rw [← hjEq.1, hc] at hnotCorr
        cases hnotCorr
      · exact Bool.eq_false_iff.mpr hc
    have hjHon : j ∈ (decFROSTSignReq.decode reqWord).quorum.filter
        fun k => !corrupt.contains k :=
      List.mem_filter.mpr ⟨hjq, by simp only [hjNotCorr, Bool.not_false]⟩
    obtain ⟨dN, eN, hlj, hdNe, heNe⟩ := hlk j hjHon
    simp only [hjNotCorr, Bool.false_eq_true, ↓reduceIte, hlj, Option.elim_some,
      Prod.mk.injEq] at hjEq
    rcases hjEq with ⟨rfl, rfl⟩
    simp only [hlj, Option.elim_some, frostCommitPair_encode, commitNonces, ne_eq,
      (F.encode_injective d).eq_iff]
    exact ⟨fun h => hdNe (F.smul_generator_injective d (h.trans (zero_smul _ _).symm)),
      fun h => heNe (F.smul_generator_injective d (h.trans (zero_smul _ _).symm))⟩
  · supp_cases hsig [ProbOracleComp.runWith_pure]

private theorem frostSession_commits_replies_spec {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d)) (d : F.Desc) {parties : ℕ}
    (quorum fullQuorum shares : List ℕ) (vks : List (List Bool)) (coeffs : List ℕ)
    (hvks : vks = shares.map fun (s : ℕ) => F.encode d ((s : ZMod (F.order d)) • F.generator d))
    (hshLen : shares.length = parties) (hlt : ∀ i ∈ quorum, i < parties)
    (hsh : ∀ i < parties, (shares.getD i 0 : ZMod (F.order d)) =
      (Polynomial.ofCoeffList (coeffs.map Nat.cast)).eval (i + 1 : ZMod (F.order d)))
    (nonces : List (ℕ × ℕ × ℕ))
    (hnonces : ∀ i ∈ quorum, ∃ dN eN, nonces.lookup i = some (dN, eN) ∧
      (dN : ZMod (F.order d)) ≠ 0 ∧ (eN : ZMod (F.order d)) ≠ 0)
    (rhoNats : List ℕ) (hlen : rhoNats.length = quorum.length) (cNat : ℕ) :
    let f : Polynomial (ZMod (F.order d)) := Polynomial.ofCoeffList (coeffs.map Nat.cast)
    let aggCommits := (quorum.zip rhoNats).map fun p =>
      let de := (nonces.lookup p.1).getD (0, 0)
      (commitNonces (F.generator d) (⟨de.1, de.2⟩ : NoncePair (F.order d)), p.2)
    let partials := (quorum.zip rhoNats).map fun p =>
      let de := (nonces.lookup p.1).getD (0, 0)
      partialSign (⟨de.1, de.2⟩ : NoncePair (F.order d))
        p.2 (frostLagrangeWeight (F.order d) fullQuorum p.1) (shares.getD p.1 0) cNat
    let commitsB := F.frostSessionCommitsB d quorum [] [] nonces
    let replies := F.frostSessionReplies d fullQuorum [] shares commitsB nonces rhoNats cNat
    replies.map FROSTShareReply.party = quorum ∧
      replies.map (fun r => (r.party, r.commit)) = commitsB ∧
      (commitsB.map Prod.snd).zip rhoNats =
        aggCommits.map (fun p => ((⟨F.encode d p.1.D, F.encode d p.1.E⟩ : FROSTCommitWord), p.2)) ∧
      replies.map FROSTShareReply.response = partials.map (fun z => z.val.bits) ∧
      (∀ p ∈ replies.zip rhoNats, F.frostVerifyShareWord isElem d p.1.commit p.2
        (frostLagrangeWeight (F.order d) fullQuorum p.1.party) cNat
        (vks.getD p.1.party []) p.1.response = true) ∧
      partials.sum • F.generator d =
        (aggCommits.map fun p => boundCommit p.1 (p.2 : ZMod (F.order d))).sum +
          (cNat : ZMod (F.order d)) • ((quorum.map fun i =>
            (frostLagrangeWeight (F.order d) fullQuorum i : ZMod (F.order d)) *
              f.eval (i + 1 : ZMod (F.order d))).sum • F.generator d) := by
  induction quorum generalizing rhoNats with
  | nil => simp [frostSessionCommitsB, frostSessionReplies]
  | cons q qs ih =>
    rcases rhoNats with _ | ⟨rho, rs⟩
    · simp at hlen
    · obtain ⟨dN, eN, hq, hdNe, heNe⟩ := hnonces q List.mem_cons_self
      obtain ⟨ihp, ihcB, ih₁, ih₂, ih₃, ih₄⟩ := ih (fun i hi => hlt i (List.mem_cons_of_mem _ hi))
        (fun i hi => hnonces i (List.mem_cons_of_mem _ hi)) rs (Nat.succ.inj hlen)
      simp only [frostSessionCommitsB, frostSessionReplies, List.map_cons, List.contains_nil,
        Bool.false_eq_true, ↓reduceIte, hq, Option.elim_some, List.zip_cons_cons,
        List.filter_cons, Bool.not_false, frostCommitPair_encode, frostPartialSignWord_encode,
        encScalar, Function.Embedding.coeFn_mk, encNat_apply, Option.getD_some,
        List.mem_cons, List.sum_cons, add_smul, smul_add] at ihp ihcB ih₁ ih₂ ih₃ ih₄ ⊢
      refine ⟨congrArg _ ihp, congrArg _ ihcB, congrArg _ ih₁, congrArg _ ih₂,
        fun p hp => hp.elim (fun heq => ?_) (ih₃ p), ?_⟩
      · subst heq
        rw [show vks.getD q [] =
              F.encode d ((shares.getD q 0 : ZMod (F.order d)) • F.generator d) by
          simp [hvks, List.getD_eq_getElem?_getD, hshLen, hlt q List.mem_cons_self]]
        exact (F.frostVerifyShareWord_encode_iff hmem d _ rho _ cNat _ _).mpr
          ⟨fun h => hdNe (F.smul_generator_injective d (h.trans (zero_smul _ _).symm)),
            fun h => heNe (F.smul_generator_injective d (h.trans (zero_smul _ _).symm)),
            verifyShare_partialSign _ (⟨dN, eN⟩ : NoncePair (F.order d)) rho _ _ cNat⟩
      · rw [ih₄]
        simp only [hsh q (hlt q List.mem_cons_self), partialSign, effectiveNonce, commitNonces,
          boundCommit, add_smul, ← mul_smul]
        rw [mul_comm (rho : ZMod (F.order d)), mul_comm _ (cNat : ZMod (F.order d))]
        abel_nf

/-- Honest quorum signing, ROM-bound share verification, commitment/share aggregation, and
aggregate Schnorr verification accept with probability `1` in the lazy shared ROM: every reply's
binding factor `rhoBits` matches `store'.lookup (frostBindPayload ...)`, each share verifies under
that exact ROM binding factor, `R` equals `frostGroupCommitWord` aggregated from those replies and
binding factors, and `frostVerifyWord` accepts the aggregated signature. -/
theorem frost_honest_completeness {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (n : ℕ) (d : F.Desc) (parties threshold width : ℕ)
    (hp : parties < F.order d)
    {pk : List Bool} {vks : List (List Bool)} {shares : List ℕ}
    (hkey : (pk, vks, shares) ∈ (ProbComp.eval (F.frostKeyGen n d parties threshold)).support)
    {quorum : List ℕ} (hq : frostQuorumValid parties threshold quorum = true)
    (msg : List Bool) {store : List (List Bool × BitString width)}
    {repliesWord : List Bool} {store' : List (List Bool × BitString width)}
    (hsig : (repliesWord, store') ∈
      (ProbOracleComp.runWith (frostLazyROM width)
        (F.frostSignSession isElem n d parties threshold width pk [] shares
          (encFROSTSignReq ⟨quorum, msg, []⟩)) store).support) :
    ∃ (replies : List FROSTShareReply) (rhoBits : List (BitString width))
      (R : F.Carrier d) (c : BitString width),
      repliesWord = encSilentOption (encList encFROSTShareReply) (some replies) ∧
      replies.map FROSTShareReply.party = quorum ∧
      rhoBits.length = replies.length ∧
      (∀ p ∈ replies.zip rhoBits,
        store'.lookup
            (F.frostBindPayload d pk p.1.party msg
              (replies.map fun r => (r.party, r.commit))) = some p.2 ∧
          F.frostVerifyShareWord isElem d p.1.commit (ofBits (List.ofFn p.2))
            (frostLagrangeWeight (F.order d) quorum p.1.party)
            (ofBits (List.ofFn c)) (vks.getD p.1.party []) p.1.response = true) ∧
      F.encode d R = F.frostGroupCommitWord isElem d
        ((replies.zip rhoBits).map fun p => (p.1.commit, ofBits (List.ofFn p.2))) ∧
      store'.lookup (F.frostSigPayload d (F.encode d R) pk msg) = some c ∧
      ProbOracleComp.runWith (frostLazyROM width)
          (F.frostVerifyWord d width pk msg
            (F.frostAggregateWord d (F.encode d R)
              (replies.map FROSTShareReply.response))) store' =
        PMF.pure (true, store') := by
  obtain ⟨h1t, hnodup, hlt, hthresh, hqlen⟩ := (frostQuorumValid_iff parties threshold quorum).mp hq
  have hpv := (F.frostParamsValid_iff d parties threshold).mpr ⟨h1t, hthresh.trans hqlen, hp⟩
  have hpkNe' := F.frostKeyGen_pk_ne_zero n d parties threshold hkey
  obtain ⟨coeffs, hclen, -, rfl, hshLen, hsh, hvks⟩ := F.frostKeyGen_mem_support hpv hkey
  dsimp only [frostSignSession] at hsig
  supp_cases hsig [decFROSTSignReq.decode_enc, beq_self_eq_true, hpv, (hmem d _).mpr ⟨_, rfl⟩,
    bne_iff_ne.mpr hpkNe', hq,
    show F.frostCorruptCommitsValid isElem d [] quorum [] = true by simp [frostCorruptCommitsValid],
    List.contains_nil, ↓reduceIte, Bool.not_false, List.filter_true, Bool.and_self,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, frostLazyROM, Prod.map, id_eq]
  rename_i nonces hnonces' p₁ hrho p₂ hc
  rcases p₁ with ⟨rhoRaw, st₁⟩
  rcases p₂ with ⟨c, stRaw'⟩
  dsimp only at hrho hc ⊢
  obtain ⟨hlookSig, hpresSig, -⟩ := Cslib.RandomOracle.mem_support_memoize_lookup _ _ hc
  obtain ⟨rhoBits, rfl, hrhoLen, hlkpBind, -⟩ := runWith_mapM_query_spec quorum _ hrho
  have htake : List.take width (List.ofFn c) = List.ofFn c := List.take_of_length_le (by simp)
  rw [htake]
  set rhoNats := rhoBits.map (ofBits ∘ List.ofFn)
  have hrhoEq : (rhoBits.map List.ofFn).map ofBits = rhoNats := List.map_map
  obtain ⟨hparties, hcommitsB, hcB, hrp, hverShares, hsum⟩ :=
    F.frostSession_commits_replies_spec hmem d quorum quorum shares vks coeffs hvks hshLen hlt hsh
      nonces (honestNonces_lookup_mem F hnodup hnonces') rhoNats (by simp [rhoNats, hrhoLen])
      (ofBits (List.ofFn c))
  set replies := F.frostSessionReplies d quorum [] shares
    (F.frostSessionCommitsB d quorum [] [] nonces) nonces rhoNats (ofBits (List.ofFn c))
  set R : F.Carrier d := ((quorum.zip rhoNats).map fun p =>
    let de := (nonces.lookup p.1).getD (0, 0)
    boundCommit (commitNonces (F.generator d) (⟨de.1, de.2⟩ : NoncePair (F.order d)))
      (p.2 : ZMod (F.order d))).sum
  have hRword : F.frostGroupCommitWord isElem d
      ((F.frostSessionCommitsB d quorum [] [] nonces).map Prod.snd |>.zip rhoNats) =
      F.encode d R := by
    rw [hcB, frostGroupCommitWord_encode F hmem]
    simp [R, List.map_map, Function.comp_def]
  rw [hrhoEq, hRword] at hlookSig
  refine ⟨replies, rhoBits, R, c, by rw [hrhoEq], hparties,
    by rw [hrhoLen, ← hparties, List.length_map], fun p hp => ⟨?_, ?_⟩, ?_, hlookSig, ?_⟩
  · rw [hcommitsB]
    refine hpresSig _ _ (hlkpBind (p.1.party, p.2) ?_)
    rw [← hparties, List.zip_map_left]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  · refine hverShares (p.1, ofBits (List.ofFn p.2)) ?_
    rw [List.zip_map_right]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  · rw [← hRword, ← hcommitsB, List.map_map, List.zip_map_left, List.zip_map_right, List.map_map]
    rfl
  · rw [hrp, frostAggregateWord_encode,
      F.frostVerifyWord_encode_eq d width _ (fun h => hpkNe' (congrArg (F.encode d) h)) msg ⟨R, _⟩
        (frostLazyROM width) stRaw' (List.ofFn c) stRaw'
        (by simp [frostLazyROM, Cslib.memoize_of_some _ _ _ c hlookSig])]
    dsimp only at hsum
    rw [sum_lagrange_shares_eq_sk F d hp hclen hq] at hsum
    congr 2
    simpa only [verify, decide_eq_true_eq, ↓reduceIte, and_self, htake, R, List.map_map,
      Function.comp_def] using hsum

end Cslib.Crypto.PrimeOrderGroupFamily
