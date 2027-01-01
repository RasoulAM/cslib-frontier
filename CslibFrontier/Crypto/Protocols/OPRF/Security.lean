/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Memoize
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle.RunState
public import CslibFrontier.Computability.Probabilistic.UniformNat.ModIndex
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Protocols.OPRF.Scheme
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import Mathlib.Data.FinEnum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.RandomOracle.LazyRO
import CslibFrontier.Languages.Probabilistic.UniformNat.LowerBound
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Standalone non-interactive ROM PRF security of 2HashDH and OPRF2 deviating-sender bounds

Building on `CslibFrontier/Crypto/Protocols/OPRF/Scheme.lean`, this module formalizes the
standalone non-interactive random-oracle pseudorandomness of `F'(k, x) := H'(x, k • H(x))`
([BonehShoup2023], Section 11.6.3, eq. (11.21), pp. 454-456) and its certified strict-PPT
reduction to standard Computational Diffie-Hellman (`CDH`) ([BonehShoup2023], Exercise 11.3,
p. 458), together with the validated word-level deviating-sender output randomness bound for
`OPRF2` (p. 456).

## Scope

`OPRFWordPRF` captures non-interactive ROM PRF security of the underlying keyed function
`F'(k, x) = H'(x, k • H(x))` keyed by `kp.secretKey` without (`includePK = false`, passing
`pk = []`, underlying `OPRF1`) or with (`includePK = true`, passing `pk = F.encode d (k • g)`,
underlying `OPRF2`) a published public key. `OPRFOp` exposes only `.hashIn`, `.hashOut`, and
`.eval` (`oprfPRFWordRealGame` invokes only `oprfKeyGenWord` from
`CslibFrontier/Crypto/Protocols/OPRF/Scheme.lean`).
Interactive `OPRF1`/`OPRF2` protocol execution (`oprfBlind1Word`, `oprfSenderEvalWord`,
`oprfUnblind1Word`), a blind-evaluation oracle `v ↦ k • v`, receiver-view exposure of the
intermediate element `k • H(x)`, and malicious-receiver one-more protocol security (which requires
one-more Diffie-Hellman / OMDH, [BonehShoup2023] pp. 455-456, rather than standard CDH) are
explicitly out of scope here.

* **Non-interactive ROM PRF game (`oprfPRFWordRealGame`, `oprfPRFWordIdealGame`, `OPRFWordPRF`):**
  models a fair-coin word distinguisher given `(n, d, pk)` (`pk = F.encode d (k • g)` when
  `includePK = true`, and `pk = []` when `includePK = false`, still keyed by `kp.secretKey`) and
  oracle access `OPRFOp` to `.hashIn` (`H`), `.hashOut` (`H'`), and `.eval` (`F'(k, ·)` in real
  vs. an independent random function `R(·)` in ideal).
* **Concrete single-parameter CDH reduction (`oprfPRFConcreteError`,
  `oprfPRFConcreteError_mono`, `oprfPRFConcreteError_lt_one`, `advantage_oprfPRFWord_le`):** using
  eager-versus-lazy random-oracle presampling (`RandomOracle.eval_link_roEagerPkg_eq_roLazyPkg`)
  for `H`-queries, `CloseTo` uniform-exponent hops, and
  `ProbOracleComp.closeTo_runWith_of_untilBad_inv`, every `Q`-query distinguisher admits an
  explicit quantitative advantage bound over EVERY setup, including fixed single-curve suites such
  as P-256, P-384, Ristretto255, and BLS12-381 G1 with constant RFC 9497 output lengths.
  Fixed-curve callers should combine `advantage_oprfPRFWord_le` with
  `DecodablePrimeOrderGroupFamily.succProbability_cdhWordGame_le_cdhGame` and
  `oprfPRFConcreteError_lt_one`.
* **Asymptotic recovery and fixed-curve sharpness (`WordCDH.oprfWordPRF`, `CDH.oprfWordPRF`,
  `oprfIdentityHashDistinguisher`, `expected_inv_order_le_two_mul_advantage_oprfPRFWord`,
  `not_oprfWordPRF_of_order_le`):** on growing-order families where expected inverse group order
  and CDH advantage are negligible, asymptotic non-interactive `OPRFWordPRF` follows from standard
  `CDH`/`WordCDH` with zero novel hardness assumptions; conversely, the 2-query strict oracle-PPT
  distinguisher `oprfIdentityHashDistinguisher` achieves advantage at least `(2 * q)⁻¹` whenever
  `H([])` hits the identity, refuting asymptotic `OPRFWordPRF` on every bounded-order or
  single-curve family and confirming sharpness of the inverse-order floor in
  `oprfPRFConcreteError`.
* **Deviating-sender `OPRF2` security (`oprf2_deviating_sender_hit_le`,
  `closeTo_oprf2_deviating_sender_rom_eval`):** over a `DecodablePrimeOrderGroupFamily`, for any
  arbitrary word-level sender reply function `senderReply : List Bool → List Bool` applied to
  `st.requestWord` (which may selectively answer honestly, deviate within the subgroup, or emit
  malformed/non-subgroup words rejected as `none` by `oprfUnblind2Word`) and any `vWord`-adaptive
  query list or `H'` cache of length at most `Q`, a wrong unblinded output hits the adaptive query
  list with probability at most `Q / (F.order d - 1) + 2 / 2 ^ n`, and the joint distribution of
  `(st.requestWord, evalOut)` is within `Q / (F.order d - 1) + 2 / 2 ^ n` of the ideal
  abort/honest/fresh-uniform distribution.

## Main definitions

* `Cslib.Crypto.Protocols.OPRF.OPRFOp`: ROM OPRF adversary oracle operations (`.hashIn`, `.hashOut`,
  `.eval`).
* `Cslib.Crypto.Protocols.OPRF.OPRFCDHState`: memoization-cache state for `oprfCDHHandler`.
* `Cslib.Crypto.Protocols.OPRF.encOPRFPRFInput`: input encoding `(n, d, pk)` for ROM OPRF
  distinguishers.
* `Cslib.Crypto.Protocols.OPRF.oprfPRFWordRealGame`,
  `Cslib.Crypto.Protocols.OPRF.oprfPRFWordIdealGame`,
  `Cslib.Crypto.Protocols.OPRF.OPRFWordPRF`: fair-coin word-level ROM PRF games and security notion.
* `Cslib.Crypto.Protocols.OPRF.oprfToCDHWord`: certified strict-PPT reduction from `OPRFWordPRF` to
  word-level `WordCDH`.
* `Cslib.Crypto.Protocols.OPRF.oprfPRFConcreteError`: concrete single-parameter OPRF ROM advantage
  error surface.
* `Cslib.Crypto.Protocols.OPRF.oprfIdentityHashDistinguisher`: 2-query uniform strict oracle-PPT
  distinguisher matching `H'([], encode d 0)` against `eval([])`.

## Main results

* `Cslib.Crypto.Protocols.OPRF.isPPTOn_oprfToCDHWord`: uniform strict-PPT certificate for
  `oprfToCDHWord`.
* `Cslib.Crypto.Protocols.OPRF.oprfPRFConcreteError_mono`,
  `Cslib.Crypto.Protocols.OPRF.oprfPRFConcreteError_lt_one`,
  `Cslib.Crypto.Protocols.OPRF.advantage_oprfPRFWord_le`: concrete single-parameter bounds and
  `< 1` regime threshold applying to every setup including fixed concrete curves (combine with
  `DecodablePrimeOrderGroupFamily.succProbability_cdhWordGame_le_cdhGame` for typed CDH).
* `Cslib.Crypto.Protocols.OPRF.WordCDH.oprfWordPRF`,
  `Cslib.Crypto.Protocols.OPRF.CDH.oprfWordPRF`: asymptotic `OPRFWordPRF` on growing-order
  families from `WordCDH` and typed `CDH`.
* `Cslib.Crypto.Protocols.OPRF.isOraclePPTOn_oprfIdentityHashDistinguisher`,
  `Cslib.Crypto.Protocols.OPRF.expected_inv_order_le_two_mul_advantage_oprfPRFWord`,
  `Cslib.Crypto.Protocols.OPRF.inv_two_mul_order_le_advantage_oprfPRFWord`,
  `Cslib.Crypto.Protocols.OPRF.not_oprfWordPRF_of_order_le`: 2-query inverse-order sharpness lower
  bound and bounded-order / fixed-curve asymptotic impossibility of `OPRFWordPRF`.
* `Cslib.Crypto.Protocols.OPRF.oprf2_deviating_sender_hit_le`,
  `Cslib.Crypto.Protocols.OPRF.closeTo_oprf2_deviating_sender_rom_eval`: `OPRF2` deviating-sender
  output randomness bounds over `DecodablePrimeOrderGroupFamily`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 11.6.3 (eq. (11.21), `OPRF1`, `OPRF2`, pp. 454–456) and
  Exercise 11.3 (p. 458).
-/

public section

namespace Cslib.Crypto.Protocols.OPRF

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Oracle interface, games, and security definition -/

/-- Oracle operations available to a non-interactive ROM PRF distinguisher against
`F'(k, x) = H'(x, k • H(x))`: `hashIn` queries `H : {0,1}^* → G`, `hashOut` queries
`H' : {0,1}^* × G → {0,1}^ℓ` (on words), and `eval` queries the direct evaluation oracle
`x ↦ H'(x, k • H(x))` (real) or `R(x)` (ideal). Does not provide an interactive blind-evaluation
oracle `v ↦ k • v` or expose the intermediate group element `k • H(x)`. -/
inductive OPRFOp where
  /-- Evaluate the hash-to-group random oracle `H(x)`. -/
  | hashIn
  /-- Evaluate the output random oracle `H'(q)` (`(x, w)` framed via `encProd encBits encBits`). -/
  | hashOut
  /-- Evaluate the OPRF oracle at `x`. -/
  | eval
  deriving DecidableEq

instance : FinEnum OPRFOp :=
  FinEnum.ofList [.hashIn, .hashOut, .eval] (by intro x; cases x <;> simp)

/-- Word encoding of ROM OPRF distinguisher inputs `(n, d, pk)`. -/
abbrev encOPRFPRFInput (F : PrimeOrderGroupFamily) :
    (ℕ × F.Desc × List Bool) ↪ List Bool :=
  encProd encUnary (encProd F.encDesc encBits)

/-- Fair-coin group-element word sampler `F.encode d ((e : ZMod (F.order d)) • F.generator d)` with
`e ← F.sampleExp n d`. -/
@[expose] noncomputable def oprfSampleGroupWord (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ProbComp (List Bool) :=
  (fun e => F.smul (d, e, F.encode d (F.generator d))) <$> F.sampleExp n d

/-- Real ROM OPRF oracle handler using lazy association-list memoization: `.hashIn` queries
`H(x)` (`cH`), `.hashOut` queries `H'(q)` (`cH'`), and `.eval` returns `H'(encProd (x, k • H(x)))`
updating both `cH` and `cH'`. -/
@[expose] noncomputable def oprfPRFRealHandler (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen k : ℕ) (req : OPRFOp × List Bool) :
    StateT (List (List Bool × List Bool) × List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun (cH, cH') =>
    match req.1 with
    | .hashIn => do
      let (hWord, cH₁) ← memoize (fun _ => oprfSampleGroupWord F n d) req.2 cH
      return (hWord, (cH₁, cH'))
    | .hashOut => do
      let (y, cH₁') ← memoize (fun _ => BitString.sampleList outLen) req.2 cH'
      return (y, (cH, cH₁'))
    | .eval => do
      let (hWord, cH₁) ← memoize (fun _ => oprfSampleGroupWord F n d) req.2 cH
      let wWord := F.smul (d, k, hWord)
      let qWord := encProd encBits encBits (req.2, wWord)
      let (y, cH₁') ← memoize (fun _ => BitString.sampleList outLen) qWord cH'
      return (y, (cH₁, cH₁'))

/-- Ideal ROM OPRF oracle handler using three independent lazy random oracles (`cH`, `cH'`,
`cEval`). An `.eval` query evaluates a fresh independent random function `R(x)` (`cEval`). -/
@[expose] noncomputable def oprfPRFIdealHandler (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen : ℕ) (req : OPRFOp × List Bool) :
    StateT (List (List Bool × List Bool) × List (List Bool × List Bool) ×
        List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun (cH, cH', cEval) =>
    match req.1 with
    | .hashIn => do
      let (hWord, cH₁) ← memoize (fun _ => oprfSampleGroupWord F n d) req.2 cH
      return (hWord, (cH₁, cH', cEval))
    | .hashOut => do
      let (y, cH₁') ← memoize (fun _ => BitString.sampleList outLen) req.2 cH'
      return (y, (cH, cH₁', cEval))
    | .eval => do
      let (y, cEval₁) ← memoize (fun _ => BitString.sampleList outLen) req.2 cEval
      return (y, (cH, cH', cEval₁))

/-- Real non-interactive ROM PRF game for `F'(k, x) = H'(x, k • H(x))` ([BonehShoup2023],
eq. (11.21), pp. 454-456, and Exercise 11.3, p. 458): draws `d ← setup n` and key pair
`kp ← oprfKeyGenWord F n d`, passes `pk = kp.publicKey` (`includePK = true`, with published public
key `u = k • g`) or `pk = []` (`includePK = false`, without published public key, still keyed by
`kp.secretKey`), and runs `adversary` against `oprfPRFRealHandler`. Does not invoke interactive
blinding/evaluation/unblinding or expose `v ↦ k • v` or `k • H(x)`. -/
@[expose] noncomputable def oprfPRFWordRealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (includePK : Bool) (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let kp ← oprfKeyGenWord F n d
    let pk := if includePK then kp.publicKey else []
    Prod.fst <$> ((adversary (n, d, pk)).runState fun q =>
      oprfPRFRealHandler F n d (outLen n) kp.secretKey q).run ([], [])

/-- Ideal non-interactive ROM PRF game: draws `d ← setup n` and key pair
`kp ← oprfKeyGenWord F n d`, passes `pk` as in `oprfPRFWordRealGame`, and runs `adversary` against
the independent random function `.eval` of `oprfPRFIdealHandler`. -/
@[expose] noncomputable def oprfPRFWordIdealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (includePK : Bool) (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let kp ← oprfKeyGenWord F n d
    let pk := if includePK then kp.publicKey else []
    Prod.fst <$> ((adversary (n, d, pk)).runState fun q =>
      oprfPRFIdealHandler F n d (outLen n) q).run ([], [], [])

/-- Standalone non-interactive word-level ROM PRF security of `F'(k, x) = H'(x, k • H(x))`
([BonehShoup2023], §11.6.3, eq. (11.21), and §11.8, Exercise 11.3): every uniform strict
oracle-PPT adversary has negligible advantage distinguishing the real `F'(k, x)` game
(`oprfPRFWordRealGame`) from the ideal random-function game (`oprfPRFWordIdealGame`). Both modes
are keyed by `kp.secretKey`: `includePK = true` publishes `u = k • g` (underlying `OPRF2`) and
`includePK = false` passes `pk = []` without a published public key (underlying `OPRF1`).
Interactive blind evaluation (`v ↦ k • v`), `k • H(x)` receiver-view leakage, and OMDH-based
malicious-receiver `OPRF1`/`OPRF2` protocol security are out of scope. -/
@[expose] def OPRFWordPRF (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (includePK : Bool) (outLen : ℕ → ℕ) : Prop :=
  ∀ adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp Bool,
    IsOraclePPTOn (encOPRFPRFInput F) encBool adversary →
      Negligible fun n =>
        Game.advantage (oprfPRFWordRealGame F setup includePK outLen adversary n)
          (oprfPRFWordIdealGame F setup includePK outLen adversary n)

/-! ### Certified strict-PPT CDH reduction (`oprfToCDHWord`) -/

/-- State of the CDH reduction's simulated oracle caches: `cH` stores blinding exponents for `H`,
`cH'` caches `H'`, and `cEval` caches ideal `.eval` replies. -/
@[ext] structure OPRFCDHState where
  /-- Memoized blinding exponents for `.hashIn` queries. -/
  cH : List (List Bool × ℕ)
  /-- Memoized outputs for `.hashOut` queries. -/
  cH' : List (List Bool × List Bool)
  /-- Memoized outputs for `.eval` queries. -/
  cEval : List (List Bool × List Bool)
  deriving DecidableEq

private enc_structure encOPRFCDHState : OPRFCDHState where
  cH : (encMemoCache encBits encNat),
  cH' : (encMemoCache encBits encBits),
  cEval : (encMemoCache encBits encBits)

/-- CDH reduction's simulated oracle handler for `OPRFOp`: answers `.hashIn` by sampling
`r ← F.sampleNonzeroExp n d` (memoized as `(x, r)` in `cH`) and returning `r • vWord`, `.hashOut`
via `cH'`, and `.eval` by populating `cH` identically and returning a fresh random value from
`cEval`. -/
@[expose] noncomputable def oprfCDHHandler (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen : ℕ) (vWord : List Bool) (req : OPRFOp × List Bool) :
    StateT OPRFCDHState ProbComp (List Bool) :=
  fun st =>
    match req.1 with
    | .hashIn =>
      (fun (r, cH₁) => (F.smul (d, r, vWord), ⟨cH₁, st.cH', st.cEval⟩)) <$>
        memoize (fun _ => F.sampleNonzeroExp n d) req.2 st.cH
    | .hashOut =>
      (fun (y, cH₁') => (y, ⟨st.cH, cH₁', st.cEval⟩)) <$>
        memoize (fun _ => BitString.sampleList outLen) req.2 st.cH'
    | .eval => do
      let (_, cH₁) ← memoize (fun _ => F.sampleNonzeroExp n d) req.2 st.cH
      (fun (y, cEval₁) => (y, ⟨cH₁, st.cH', cEval₁⟩)) <$>
        memoize (fun _ => BitString.sampleList outLen) req.2 st.cEval

/-- Dispatching `oprfCDHHandler` on `.hashIn` memoizes a nonzero exponent in `cH` and returns
`r • vWord`. -/
@[simp, scoped grind =]
theorem oprfCDHHandler_hashIn (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen : ℕ) (vWord x : List Bool) (st : OPRFCDHState) :
    oprfCDHHandler F n d outLen vWord (.hashIn, x) st =
      (fun (r, cH₁) => (F.smul (d, r, vWord), ⟨cH₁, st.cH', st.cEval⟩)) <$>
        memoize (fun _ => F.sampleNonzeroExp n d) x st.cH := rfl

/-- Dispatching `oprfCDHHandler` on `.hashOut` memoizes `BitString.sampleList` in `cH'`. -/
@[simp, scoped grind =]
theorem oprfCDHHandler_hashOut (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen : ℕ) (vWord q : List Bool) (st : OPRFCDHState) :
    oprfCDHHandler F n d outLen vWord (.hashOut, q) st =
      (fun (y, cH₁') => (y, ⟨st.cH, cH₁', st.cEval⟩)) <$>
        memoize (fun _ => BitString.sampleList outLen) q st.cH' := rfl

/-- Dispatching `oprfCDHHandler` on `.eval` populates `cH` and memoizes `BitString.sampleList` in
`cEval`. -/
@[simp, scoped grind =]
theorem oprfCDHHandler_eval (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen : ℕ) (vWord x : List Bool) (st : OPRFCDHState) :
    oprfCDHHandler F n d outLen vWord (.eval, x) st =
      (do let (_, cH₁) ← memoize (fun _ => F.sampleNonzeroExp n d) x st.cH
          (fun (y, cEval₁) => (y, ⟨cH₁, st.cH', cEval₁⟩)) <$>
            memoize (fun _ => BitString.sampleList outLen) x st.cEval) := rfl

/-- Explicit word-level CDH reduction ([BonehShoup2023], Exercise 11.3, p. 458): on CDH challenge
`(d, uWord, vWord)`, returns `F.encode d 0` immediately if `vWord = F.encode d 0`; otherwise runs
`adversary (n, d, pk)` against `oprfCDHHandler`, picks a uniformly sampled entry index `idx` from
`cH'`, decodes `q = encProd encBits encBits (x, w)` via `(undelimit q, dropDelimited q)`, looks up
the blinding factor `r` for `x` in `cH`, and outputs `F.smul (d, invExpNat F d r, w)`. -/
@[expose] noncomputable def oprfToCDHWord (F : PrimeOrderGroupFamily) (includePK : Bool)
    (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp Bool)
    (n : ℕ) (inst : F.Desc × List Bool × List Bool) : ProbComp (List Bool) :=
  let (d, uWord, vWord) := inst
  if vWord == F.encode d 0 then
    return F.encode d 0
  else do
    let pk := if includePK then uWord else []
    let (_, st) ←
      ((adversary (n, d, pk)).runState fun req =>
        oprfCDHHandler F n d (outLen n) vWord req).run ⟨[], [], []⟩
    let idx ← ProbComp.sampleModIndex n st.cH'.length
    let qWord := (st.cH'.getD idx ([], [])).1
    let xWord := undelimit qWord
    let wWord := dropDelimited qWord
    match st.cH.lookup xWord with
    | some r => return F.smul (d, invExpNat F d r, wWord)
    | none => return F.encode d 0

private def extractOPRFCDH (F : PrimeOrderGroupFamily) (d : F.Desc)
    (st : OPRFCDHState) (idx : ℕ) : List Bool :=
  let qWord := (st.cH'.getD idx ([], [])).1
  (st.cH.find? (fun entry => undelimit qWord == entry.1)).elim (F.encode d 0) fun entry =>
    F.smul (d, invExpNat F d entry.2, dropDelimited qWord)

private theorem extractOPRFCDH_eq (F : PrimeOrderGroupFamily) (d : F.Desc)
    (st : OPRFCDHState) (idx : ℕ) :
    extractOPRFCDH F d st idx =
      match st.cH.lookup (undelimit (st.cH'.getD idx ([], [])).1) with
      | some r => F.smul (d, invExpNat F d r, dropDelimited (st.cH'.getD idx ([], [])).1)
      | none => F.encode d 0 := by
  simp only [extractOPRFCDH, List.lookup_eq_map_find?]
  cases st.cH.find? (fun entry => undelimit (st.cH'.getD idx ([], [])).1 == entry.1) <;> rfl

private theorem isPPTOn_oprfCDHHandlerStep {F : PrimeOrderGroupFamily}
    {outLen : ℕ → ℕ} (hout : ComputableInPolyTime outLen encUnary encUnary) :
    IsPPTOn (encProd F.encWordCDHInput (encProd (encProd (encFinEnum OPRFOp) encBits)
        encOPRFCDHState)) (encProd encBits encOPRFCDHState) fun p =>
      oprfCDHHandler F p.1.1 p.1.2.1 (outLen p.1.1) p.1.2.2.2 p.2.1 p.2.2 := by
  let enc := encProd F.encWordCDHInput
    (encProd (encProd (encFinEnum OPRFOp) encBits) encOPRFCDHState)
  have hop : ComputableInPolyTime (fun p : (ℕ × F.Desc × List Bool × List Bool) ×
      (OPRFOp × List Bool) × OPRFCDHState => p.2.1.1) enc (encFinEnum OPRFOp) := by polytime
  have h1 : IsPPTOn enc (encProd encBits encOPRFCDHState) fun p =>
      (fun rc : ℕ × List (List Bool × ℕ) =>
        (F.smul (p.1.2.1, rc.1, p.1.2.2.2), ⟨rc.2, p.2.2.cH', p.2.2.cEval⟩)) <$>
        memoize (fun _ => F.sampleNonzeroExp p.1.1 p.1.2.1) p.2.1.2 p.2.2.cH := by ppt
  have h2 : IsPPTOn enc (encProd encBits encOPRFCDHState) fun p =>
      (fun yc : List Bool × List (List Bool × List Bool) =>
        (yc.1, ⟨p.2.2.cH, yc.2, p.2.2.cEval⟩)) <$>
        memoize (fun _ => BitString.sampleList (outLen p.1.1)) p.2.1.2 p.2.2.cH' := by ppt
  have h3 : IsPPTOn enc (encProd encBits encOPRFCDHState) fun p =>
      (memoize (fun _ => F.sampleNonzeroExp p.1.1 p.1.2.1) p.2.1.2 p.2.2.cH).bind fun rcH =>
        (fun yc : List Bool × List (List Bool × List Bool) =>
          (yc.1, ⟨rcH.2, p.2.2.cH', yc.2⟩)) <$>
          memoize (fun _ => BitString.sampleList (outLen p.1.1)) p.2.1.2 p.2.2.cEval := by ppt
  refine (IsPPTOn.cond (hop.beq (.const .hashIn)) h1
    (IsPPTOn.cond (hop.beq (.const .hashOut)) h2 h3)).congr fun ⟨⟨_, _, _, _⟩, ⟨op, _⟩, _⟩ => ?_
  cases op <;> simp

private theorem memoize_encBits_size_le {β : Type} (encV : β ↪ List Bool) (samp : ProbComp β)
    (req : List Bool) (c : List (List Bool × β)) (B : ℕ)
    (hc : ∀ e ∈ c, (encV e.2).length ≤ B)
    (hs : ∀ y ∈ (ProbComp.eval samp).support, (encV y).length ≤ B)
    {v : β} {c₁ : List (List Bool × β)}
    (hm : (v, c₁) ∈ (ProbComp.eval (memoize (fun _ => samp) req c)).support) :
    (encV v).length ≤ B ∧ (∀ e ∈ c₁, (encV e.2).length ≤ B) ∧
      (encMemoCache encBits encV c₁).length ≤
        (encMemoCache encBits encV c).length + (4 * req.length + 2 * B + 3) := by
  rw [ProbComp.eval_memoize] at hm
  obtain ⟨hv, hc₁, hg⟩ := memoize_call_size_le encBits encV (fun _ => ProbComp.eval samp)
    req c B hc hs (v, c₁) hm
  rw [encBits_apply] at hg
  dsimp only at hg
  exact ⟨hv, hc₁, by omega⟩

private theorem oprfCDHHandler_size_bounds {F : PrimeOrderGroupFamily}
    {outLen : ℕ → ℕ} (hout : ComputableInPolyTime outLen encUnary encUnary) :
    ∃ (bU maxVal : ℕ × F.Desc × List Bool × List Bool → ℕ),
      ComputableInPolyTime maxVal F.encWordCDHInput encUnary ∧
      (∀ (a : ℕ × F.Desc × List Bool × List Bool) (req : OPRFOp × List Bool) (st : OPRFCDHState),
        ((∀ e ∈ st.cH, (encNat e.2).length ≤ bU a) ∧
          (∀ e ∈ st.cH', e.2.length ≤ maxVal a) ∧
          (∀ e ∈ st.cEval, e.2.length ≤ maxVal a)) →
        ∀ res ∈ (ProbComp.eval (oprfCDHHandler F a.1 a.2.1 (outLen a.1) a.2.2.2 req st)).support,
          ((∀ e ∈ res.2.cH, (encNat e.2).length ≤ bU a) ∧
            (∀ e ∈ res.2.cH', e.2.length ≤ maxVal a) ∧
            (∀ e ∈ res.2.cEval, e.2.length ≤ maxVal a)) ∧
          res.1.length ≤ 16 * req.2.length + 6 * maxVal a + 16 ∧
          (encOPRFCDHState res.2).length ≤ (encOPRFCDHState st).length +
            (16 * req.2.length + 6 * maxVal a + 16)) := by
  have hunit : IsPPTOn F.encWordCDHInput encNat (fun a => F.sampleNonzeroExp a.1 a.2.1) := by ppt
  have hsmulP : IsPPTOn (encProd F.encWordCDHInput encNat) encBits
      (fun p => pure (F.smul (p.1.2.1, p.2, p.1.2.2.2))) := by ppt
  obtain ⟨cU, dU, hlenU⟩ := hunit.length_le
  obtain ⟨cS, dS, hlenS⟩ := hsmulP.length_le
  let bU (a : ℕ × F.Desc × List Bool × List Bool) := cU * ((F.encWordCDHInput a).length + 1) ^ dU
  let bS (a : ℕ × F.Desc × List Bool × List Bool) :=
    cS * (2 * (F.encWordCDHInput a).length + bU a + 2) ^ dS
  let maxVal (a : ℕ × F.Desc × List Bool × List Bool) := bU a + bS a + outLen a.1
  refine ⟨bU, maxVal, ?_, ?_⟩
  · have hA : ComputableInPolyTime (fun a => (F.encWordCDHInput a).length)
        F.encWordCDHInput encUnary := by polytime
    let addP {f g} (hf : ComputableInPolyTime f F.encWordCDHInput encUnary)
        (hg : ComputableInPolyTime g F.encWordCDHInput encUnary) :=
      ComputableInPolyTime.unary_add.comp (hf.prod hg)
    let polyP c d {f} (hf : ComputableInPolyTime f F.encWordCDHInput encUnary) :=
      ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const c).prod ((ComputableInPolyTime.unary_pow d).comp hf))
    have hbU := polyP cU dU (addP hA (.const 1))
    have hbS := polyP cS dS (addP (addP (ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const 2).prod hA)) hbU) (.const 2))
    exact addP (addP hbU hbS) (hout.comp (.fst _ _))
  intro a ⟨op, req⟩ st ⟨h1, h2, h3⟩ ⟨reply, st'⟩ hmem
  have hS : ∀ r, (encNat r).length ≤ bU a → (F.smul (a.2.1, r, a.2.2.2)).length ≤ bS a :=
    fun r hr => (hlenS (a, r) _ (by simp [ProbComp.eval_pure])).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
        have : (encProd F.encWordCDHInput encNat (a, r)).length ≤
          2 * (F.encWordCDHInput a).length + bU a + 1 := by enc_len
        omega) _))
  have hB : ∀ y ∈ (ProbComp.eval (BitString.sampleList (outLen a.1))).support,
      (encBits y).length ≤ maxVal a := fun y hy => by
    have := BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hy)
    simp only [encBits_apply, maxVal]
    omega
  rcases op with _ | _ | _
  · supp_cases hmem [oprfCDHHandler_hashIn] with ⟨⟨r, cH₁⟩, hmr, rfl, rfl⟩
    obtain ⟨hr, hcH₁, hg⟩ := memoize_encBits_size_le encNat _ req st.cH (bU a) h1 (hlenU a) hmr
    have hsm := hS r hr
    refine ⟨⟨hcH₁, h2, h3⟩, by dsimp only [maxVal]; omega, ?_⟩
    simp only [encOPRFCDHState_apply, maxVal] at hg ⊢
    enc_len
  · supp_cases hmem [oprfCDHHandler_hashOut] with ⟨⟨y, cH₁'⟩, hmy, rfl, rfl⟩
    obtain ⟨hy, hcH₁', hg⟩ := memoize_encBits_size_le encBits _ req st.cH' (maxVal a) h2 hB hmy
    refine ⟨⟨h1, hcH₁', h3⟩, by dsimp only [encBits_apply] at hy ⊢; omega, ?_⟩
    simp only [encOPRFCDHState_apply]
    enc_len
  · supp_cases hmem [oprfCDHHandler_eval] with ⟨⟨r, cH₁⟩, hmr, ⟨y, cEval₁⟩, hmy, rfl, rfl⟩
    obtain ⟨_, hcH₁, hgH⟩ := memoize_encBits_size_le encNat _ req st.cH (bU a) h1 (hlenU a) hmr
    obtain ⟨hy, hcEval₁, hgE⟩ := memoize_encBits_size_le encBits _ req st.cEval (maxVal a) h3 hB hmy
    refine ⟨⟨hcH₁, h2, hcEval₁⟩, by dsimp only [encBits_apply] at hy ⊢; omega, ?_⟩
    simp only [encOPRFCDHState_apply, maxVal] at hgH hgE ⊢
    enc_len

/-- `oprfToCDHWord` is uniform strict PPT whenever `outLen` is computable in polynomial time
(in unary) and `adversary` is uniform strict oracle-PPT. -/
@[program_certificate]
theorem isPPTOn_oprfToCDHWord {F : PrimeOrderGroupFamily} {includePK : Bool}
    {outLen : ℕ → ℕ} (hout : ComputableInPolyTime outLen encUnary encUnary)
    {adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp Bool}
    (hA : IsOraclePPTOn (encOPRFPRFInput F) encBool adversary) :
    IsPPTOn F.encWordCDHInput encBits
      (fun x => oprfToCDHWord F includePK outLen adversary x.1 x.2) := by
  obtain ⟨bU, maxVal, hmaxVal, hbounds⟩ := oprfCDHHandler_size_bounds (F := F) hout
  let encS := encProd F.encWordCDHInput (encProd encBool encOPRFCDHState)
  let prepare (a : ℕ × F.Desc × List Bool × List Bool) : ℕ × F.Desc × List Bool :=
    (a.1, a.2.1, if includePK then a.2.2.1 else [])
  have hprep : ComputableInPolyTime prepare F.encWordCDHInput (encOPRFPRFInput F) := by
    cases includePK <;> dsimp only [prepare, Bool.false_eq_true, ↓reduceIte] <;> polytime
  have hrun : IsPPTOn F.encWordCDHInput (encProd encBool encOPRFCDHState) fun a =>
      ((adversary (prepare a)).runState fun req =>
        oprfCDHHandler F a.1 a.2.1 (outLen a.1) a.2.2.2 req).run ⟨[], [], []⟩ :=
    hA.isPPTOn_runState (operationEncoding := encFinEnum OPRFOp)
      (resources := fun a (q : List Bool) => 16 * q.length + 6 * maxVal a + 16)
      hprep (isPPTOn_oprfCDHHandlerStep hout) (.const (⟨[], [], []⟩ : OPRFCDHState))
      (fun a st => (∀ e ∈ st.cH, (encNat e.2).length ≤ bU a) ∧
        (∀ e ∈ st.cH', e.2.length ≤ maxVal a) ∧ (∀ e ∈ st.cEval, e.2.length ≤ maxVal a))
      (by simp) (by polytime) hbounds
  have hidx : IsPPTOn encS encUnary
      fun p : (ℕ × F.Desc × List Bool × List Bool) × (Bool × OPRFCDHState) =>
        ProbComp.sampleModIndex p.1.1 p.2.2.cH'.length :=
    isPPTOn_sampleModIndex (by polytime)
      (ComputableInPolyTime.length_list' (encA := encProd encBits encBits) (by polytime))
  have hextract : ComputableInPolyTime
      (fun q : ((ℕ × F.Desc × List Bool × List Bool) × (Bool × OPRFCDHState)) × ℕ =>
        extractOPRFCDH F q.1.1.2.1 q.1.2.2 q.2) (encProd encS encUnary) encBits := by
    realize_ppt [extractOPRFCDH]
  have hmain : IsPPTOn F.encWordCDHInput encBits fun a =>
      if a.2.2.2 == F.encode a.2.1 0 then return F.encode a.2.1 0
      else do
        let r ← ((adversary (prepare a)).runState fun req =>
          oprfCDHHandler F a.1 a.2.1 (outLen a.1) a.2.2.2 req).run ⟨[], [], []⟩
        let idx ← ProbComp.sampleModIndex a.1 r.2.cH'.length
        return extractOPRFCDH F a.2.1 r.2 idx := by realize_ppt
  refine hmain.congr fun a => ?_
  by_cases hzero : a.2.2.2 == F.encode a.2.1 0
  · simp only [oprfToCDHWord, hzero, ↓reduceIte]
  · simp only [oprfToCDHWord, prepare, hzero, Bool.false_eq_true, ↓reduceIte, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun idx => ?_))
    rw [extractOPRFCDH_eq]
    cases r.2.cH.lookup (undelimit (r.2.cH'.getD idx ([], [])).1) <;> simp [pmf_norm]

/-! ### Hybrid game-hopping reduction to CDH -/

section Hybrid

private def oprfSplitPair? (q : List Bool) : Option (List Bool × List Bool) :=
  let p := (undelimit q, dropDelimited q)
  if encProd encBits encBits p = q then some p else none

@[local grind =]
private theorem oprfSplitPair?_encPair (x w : List Bool) :
    oprfSplitPair? (encProd encBits encBits (x, w)) = some (x, w) := by
  simp only [oprfSplitPair?, encProd_apply, encBits_apply, undelimit_delimit_append,
    dropDelimited_delimit_append, ↓reduceIte]

private theorem eq_encPair_of_oprfSplitPair?_eq_some {q : List Bool} {p : List Bool × List Bool}
    (h : oprfSplitPair? q = some p) : q = encProd encBits encBits p := by
  grind [oprfSplitPair?]

private theorem closeTo_answer_of_closeTo {Query Value : Type} [DecidableEq Query]
    {μ ν : PMF Value} {ε : ℝ≥0∞} (h : CloseTo μ ν ε) (q : Query)
    (cache : RandomOracle.Cache (fun _ : Query => Value)) :
    CloseTo (RandomOracle.answer (fun _ => μ) q cache)
      (RandomOracle.answer (fun _ => ν) q cache) ε := by
  cases hc : cache q with
  | some v =>
    simpa only [RandomOracle.answer_of_some _ _ _ _ hc] using (CloseTo.refl _).mono bot_le
  | none =>
    simpa only [RandomOracle.answer_of_none _ _ _ hc] using h.map _

private theorem answer_map_cache {α β : Type} (f : α → β) (hDist : PMF α) (x : List Bool)
    (c : RandomOracle.Cache (fun _ : List Bool => α)) :
    (RandomOracle.answer (fun _ => hDist) x c).map
        (fun (h, c₁) => (f h, fun y => (c₁ y).map f)) =
      RandomOracle.answer (fun _ => hDist.map f) x (fun y => (c y).map f) := by
  cases hc : c x with
  | none =>
    rw [RandomOracle.answer_of_none _ _ _ hc,
      RandomOracle.answer_of_none _ _ _ (by simp [hc]), PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · hDist) (funext fun h => Prod.ext rfl (funext fun y => ?_))
    by_cases hy : y = x <;> simp [Function.update, hy]
  | some h =>
    rw [RandomOracle.answer_of_some _ _ _ _ hc,
      RandomOracle.answer_of_some _ _ _ (f h) (by simp [hc]), PMF.pure_map]

private theorem eval_memoize_map_ofList_map {α β : Type} (f : α → β) (samp : ProbComp α)
    (x : List Bool) (c : List (List Bool × α)) :
    (ProbComp.eval (memoize (fun _ => samp) x c)).map
        (fun (h, c₁) => (f h, fun y => (c₁.lookup y).map f)) =
      RandomOracle.answer (fun _ => (ProbComp.eval samp).map f) x
        (fun y => (c.lookup y).map f) := by
  change _ = RandomOracle.answer _ x (fun y => (RandomOracle.ofList c y).map f)
  rw [ProbComp.eval_memoize, ← answer_map_cache f (ProbComp.eval samp) x (RandomOracle.ofList c),
    ← RandomOracle.memoize_map_ofList, PMF.map_comp]
  rfl

private theorem answer_step_cases {α β : Type} [DecidableEq α] (μ : PMF β) (x : α)
    (c : α → Option β) {y : β} {c₁ : α → Option β}
    (hm : (y, c₁) ∈ (RandomOracle.answer (fun _ => μ) x c).support) :
    (c x = none ∧ c₁ = Function.update c x (some y)) ∨ (c x = some y ∧ c₁ = c) := by
  cases hc : c x with
  | none =>
    rw [RandomOracle.answer_of_none _ _ _ hc] at hm
    supp_cases hm with ⟨v, _, rfl, rfl⟩
    exact Or.inl ⟨rfl, rfl⟩
  | some v =>
    rw [RandomOracle.answer_of_some _ _ _ _ hc] at hm
    supp_cases hm
    exact Or.inr ⟨rfl, rfl⟩

private theorem answer_step_self {α β : Type} [DecidableEq α] {μ : PMF β} {x : α}
    {c c₁ : α → Option β} {y : β}
    (hm : (y, c₁) ∈ (RandomOracle.answer (fun _ => μ) x c).support) : c₁ x = some y := by
  rcases answer_step_cases _ _ _ hm with ⟨_, rfl⟩ | ⟨h, rfl⟩ <;> simp_all [Function.update]

private theorem answer_step_mono {α β : Type} [DecidableEq α] {μ : PMF β} {x : α}
    {c c₁ : α → Option β} {y : β}
    (hm : (y, c₁) ∈ (RandomOracle.answer (fun _ => μ) x c).support)
    {z : α} {v : β} (hz : c z = some v) : c₁ z = some v := by
  rcases answer_step_cases _ _ _ hm with ⟨hc, rfl⟩ | ⟨_, rfl⟩
  · grind [Function.update_apply]
  · exact hz

private theorem answer_step_mono_isSome {α β : Type} [DecidableEq α] {μ : PMF β} {x : α}
    {c c₁ : α → Option β} {y : β}
    (hm : (y, c₁) ∈ (RandomOracle.answer (fun _ => μ) x c).support)
    {z : α} (hz : (c z).isSome = true) : (c₁ z).isSome = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hz
  simp [answer_step_mono hm hv]

private abbrev BitsCache := RandomOracle.Cache (fun _ : List Bool => List Bool)
private abbrev emptyC {α : Type} : RandomOracle.Cache (fun _ : List Bool => α) := fun _ => none

variable (F : PrimeOrderGroupFamily) (d : F.Desc)

private abbrev ElemCache := RandomOracle.Cache (fun _ : List Bool => F.Carrier d)
private noncomputable abbrev unifExp := PMF.uniformOfFintype (ZMod (F.order d))

private abbrev oprfPK (includePK : Bool) (k : ZMod (F.order d)) : List Bool :=
  if includePK then F.encode d (k • F.generator d) else []

private abbrev IsValidPK (pk : List Bool) : Prop :=
  pk = [] ∨ ∃ x : F.Carrier d, pk = F.encode d x

private theorem isValidPK_oprfPK (includePK : Bool) (k : ZMod (F.order d)) :
    IsValidPK F d (oprfPK F d includePK k) := by
  cases includePK <;> simp [IsValidPK, oprfPK]

private noncomputable abbrev oprfCDHWinProb (includePK : Bool) (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp Bool)
    (n : ℕ) (a b : ZMod (F.order d)) : ℝ≥0∞ :=
  ((ProbComp.eval (oprfToCDHWord F includePK outLen adversary n
    (d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)))).map
    (fun guess => decide (guess = F.encode d ((a * b) • F.generator d)))) true

private noncomputable abbrev oprfExpCDHWin (includePK : Bool) (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp Bool) (n : ℕ) : ℝ≥0∞ :=
  ∑' a : ZMod (F.order d), unifExp F d a *
    ∑' b : ZMod (F.order d), unifExp F d b * oprfCDHWinProb F d includePK outLen adversary n a b

private noncomputable def oprfRealHandlerOf {α : Type} (enc mulK : α → List Bool)
    (outLen : ℕ) (hDist : PMF α) (req : OPRFOp × List Bool) :
    StateT (RandomOracle.Cache (fun _ : List Bool => α) × BitsCache) PMF (List Bool) :=
  fun (cH, cH') =>
    match req.1 with
    | .hashIn =>
      (fun (h, cH₁) => (enc h, (cH₁, cH'))) <$> RandomOracle.answer (fun _ => hDist) req.2 cH
    | .hashOut =>
      (fun (y, cH₁') => (y, (cH, cH₁'))) <$>
        RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cH'
    | .eval =>
      (RandomOracle.answer (fun _ => hDist) req.2 cH).bind fun (h, cH₁) =>
        (fun (y, cH₁') => (y, (cH₁, cH₁'))) <$>
          RandomOracle.answer (fun _ => BitString.uniformList outLen)
            (encProd encBits encBits (req.2, mulK h)) cH'

private noncomputable abbrev oprfRealElemHandler (k : ZMod (F.order d)) (outLen : ℕ)
    (hDist : PMF (F.Carrier d)) :=
  oprfRealHandlerOf (F.encode d) (fun h => F.encode d (k • h)) outLen hDist

private noncomputable def oprfIdealLazyHandlerOf {α : Type} (enc : α → List Bool)
    (outLen : ℕ) (hDist : PMF α) (req : OPRFOp × List Bool) :
    StateT (RandomOracle.Cache (fun _ : List Bool => α) × BitsCache × BitsCache) PMF
      (List Bool) :=
  fun (cH, cH', cEval) =>
    match req.1 with
    | .hashIn =>
      (fun (h, cH₁) => (enc h, (cH₁, cH', cEval))) <$>
        RandomOracle.answer (fun _ => hDist) req.2 cH
    | .hashOut =>
      (fun (y, cH₁') => (y, (cH, cH₁', cEval))) <$>
        RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cH'
    | .eval =>
      (fun (y, cEval₁) => (y, (cH, cH', cEval₁))) <$>
        RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cEval

private noncomputable def oprfIdealElemHandler (outLen : ℕ) (hDist : PMF (F.Carrier d))
    (req : OPRFOp × List Bool) : StateT (ElemCache F d × BitsCache × BitsCache) PMF (List Bool) :=
  fun (cH, cH', cEval) =>
    match req.1 with
    | .hashIn =>
      (fun (h, cH₁) => (F.encode d h, (cH₁, cH', cEval))) <$>
        RandomOracle.answer (fun _ => hDist) req.2 cH
    | .hashOut =>
      (fun (y, cH₁') => (y, (cH, cH₁', cEval))) <$>
        RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cH'
    | .eval =>
      (RandomOracle.answer (fun _ => hDist) req.2 cH).bind fun (_, cH₁) =>
        (fun (y, cEval₁) => (y, (cH₁, cH', cEval₁))) <$>
          RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cEval

private noncomputable def oprfElemSampDist (n : ℕ) : PMF (F.Carrier d) :=
  (ProbComp.eval (F.sampleExp n d)).map fun e : ℕ => (e : ZMod (F.order d)) • F.generator d

private noncomputable def oprfElemUnifDist : PMF (F.Carrier d) :=
  (unifExp F d).map fun e => e • F.generator d

private theorem map_encode_oprfElemSampDist (n : ℕ) :
    (oprfElemSampDist F d n).map (F.encode d) = ProbComp.eval (oprfSampleGroupWord F n d) := by
  simp only [oprfElemSampDist, oprfSampleGroupWord, pmf_norm, F.smul_encode]

private theorem closeTo_oprfElemUnif_samp (n : ℕ) :
    CloseTo (oprfElemUnifDist F d) (oprfElemSampDist F d n) (1 / 2 ^ n : ℝ≥0∞) := by
  simpa only [oprfElemUnifDist, oprfElemSampDist, pmf_norm] using
    F.closeTo_map_uniform_sampleExp n d (fun e => e • F.generator d)

private theorem runWith_realList_eq_realElem (n outLen kExp : ℕ)
    (prog : FunctionOracleComp OPRFOp Bool) :
    (ProbComp.eval ((prog.runState fun req =>
        oprfPRFRealHandler F n d outLen kExp req).run ([], []))).map Prod.fst =
      (ProbOracleComp.runWith (oprfRealElemHandler F d kExp outLen (oprfElemSampDist F d n)) prog
        (emptyC, emptyC)).map Prod.fst := by
  let funcH := oprfRealHandlerOf id (fun w => F.smul (d, kExp, w)) outLen
    (ProbComp.eval (oprfSampleGroupWord F n d))
  have hlist := ProbOracleComp.runWith_map_state
    (fun req s => ProbComp.eval (oprfPRFRealHandler F n d outLen kExp req s)) funcH
    (fun s : List (List Bool × List Bool) × List (List Bool × List Bool) =>
      (RandomOracle.ofList s.1, RandomOracle.ofList s.2))
    (fun ⟨op, req⟩ ⟨cH, cH'⟩ => by
      rcases op with _ | _ | _
      · simp [oprfPRFRealHandler, funcH, oprfRealHandlerOf, ProbComp.eval_memoize, pmf_norm,
          ← RandomOracle.memoize_map_ofList]
      · simp [oprfPRFRealHandler, funcH, oprfRealHandlerOf, ProbComp.eval_memoize,
          BitString.eval_sampleList, pmf_norm, ← RandomOracle.memoize_map_ofList]
      · simp only [oprfPRFRealHandler, funcH, oprfRealHandlerOf, ProbComp.eval_memoize,
          BitString.eval_sampleList, pmf_norm, ← RandomOracle.memoize_map_ofList]
        exact congrArg (PMF.bind _) (funext fun _ => rfl)) prog ([], [])
  have helem := ProbOracleComp.runWith_map_state
    (oprfRealElemHandler F d kExp outLen (oprfElemSampDist F d n)) funcH
    (fun s : ElemCache F d × BitsCache => (fun y => (s.1 y).map (F.encode d), s.2))
    (fun ⟨op, req⟩ ⟨cH, cH'⟩ => by
      rcases op with _ | _ | _
      · simp only [oprfRealHandlerOf, funcH, pmf_norm, ← map_encode_oprfElemSampDist,
          ← answer_map_cache (F.encode d), id_eq]
      · simp [oprfRealHandlerOf, funcH, pmf_norm]
      · simp only [oprfRealHandlerOf, funcH, pmf_norm, ← map_encode_oprfElemSampDist,
          ← answer_map_cache (F.encode d)]
        exact congrArg (PMF.bind _) (funext fun _ => by simp [F.smul_encode]))
    prog (emptyC, emptyC)
  rw [ProbOracleComp.eval_runState]
  simpa only [pmf_norm] using (congrArg (PMF.map Prod.fst) hlist).trans
    (congrArg (PMF.map Prod.fst) helem).symm

private noncomputable def oprfIdealElemPkg (outLen : ℕ) :
    OraclePkg (RandomOracle.ROSpec (List Bool) (F.Carrier d))
      (fun _ : OPRFOp × List Bool => List Bool)
      (Oracle.Table (List Bool) (List Bool) × Oracle.Table (List Bool) (List Bool)) :=
  ⟨fun ⟨op, x⟩ ⟨t₁, t₂⟩ =>
    let getB t := ProbOracleComp.sample
      ((RandomOracle.roLazy (fun _ => BitString.sampleList outLen) (.get x)).run t)
    match op with
    | .hashIn => (fun h => (F.encode d h, (t₁, t₂))) <$>
        ProbOracleComp.query (RandomOracle.ROQuery.get x)
    | .hashOut => (fun (y, t₁') => (y, (t₁', t₂))) <$> getB t₁
    | .eval => ProbOracleComp.query (RandomOracle.ROQuery.sample x) >>= fun _ =>
        (fun (y, t₂') => (y, (t₁, t₂'))) <$> getB t₂⟩

private theorem runWith_idealElem_eq_idealElemLazy (outLen : ℕ) (hSamp : ProbComp (F.Carrier d))
    {α : Type} (prog : FunctionOracleComp OPRFOp α)
    (cH : ElemCache F d) (cH' cEval : BitsCache) :
    (ProbOracleComp.runWith (oprfIdealElemHandler F d outLen hSamp.eval) prog
        (cH, cH', cEval)).map Prod.fst =
      (ProbOracleComp.runWith (oprfIdealLazyHandlerOf (F.encode d) outLen hSamp.eval) prog
        (cH, cH', cEval)).map Prod.fst := by
  let P := oprfIdealElemPkg F d outLen
  let Q (b : Bool) := if b then RandomOracle.roEagerPkg (fun _ : List Bool => hSamp)
    else RandomOracle.roLazyPkg fun _ : List Bool => hSamp
  let H (b : Bool) := if b then oprfIdealElemHandler F d outLen hSamp.eval
    else oprfIdealLazyHandlerOf (F.encode d) outLen hSamp.eval
  have hrep (b : Bool) := ProbOracleComp.runWith_map_fst_of_represent
    (fun q s => ProbComp.eval (((P.link (Q b)).toOracle q).run s)) (H b)
    (fun s => (s.2.toCache, s.1.1.toCache, s.1.2.toCache))
    (fun ⟨op, x⟩ ⟨⟨t₁, t₂⟩, tH⟩ => by
      rw [OraclePkg.toOracle_link, OraclePkg.run_attach]
      change (ProbComp.eval ((fun x => (x.1.1, (x.1.2, x.2))) <$>
        ((P.handle (op, x) (t₁, t₂)).runState (Q b).toOracle).run tH)).map _ = _
      cases b <;> rcases op with _ | _ | _ <;>
        simp [P, Q, H, oprfIdealElemPkg, oprfIdealElemHandler, oprfIdealLazyHandlerOf,
          RandomOracle.eval_roLazy_get_eq_answer, RandomOracle.eval_roEager_sample_eq_answer,
          BitString.eval_sampleList, pmf_norm])
    prog ((⟨cH'⟩, ⟨cEval⟩), ⟨cH⟩)
  have hEL := RandomOracle.eval_link_roEagerPkg_eq_roLazyPkg (fun _ => hSamp) P prog
    (⟨cH'⟩, ⟨cEval⟩) ⟨cH⟩
  simp only [ProbComp.eval_map, ProbOracleComp.eval_runState] at hEL
  exact (hrep true).symm.trans (hEL.trans (hrep false))

private theorem runWith_idealList_eq_idealElem (n outLen : ℕ)
    (prog : FunctionOracleComp OPRFOp Bool) :
    (ProbComp.eval ((prog.runState fun req =>
        oprfPRFIdealHandler F n d outLen req).run ([], [], []))).map Prod.fst =
      (ProbOracleComp.runWith (oprfIdealElemHandler F d outLen (oprfElemSampDist F d n)) prog
        (emptyC, emptyC, emptyC)).map Prod.fst := by
  let funcH := oprfIdealLazyHandlerOf id outLen (ProbComp.eval (oprfSampleGroupWord F n d))
  have hlist := ProbOracleComp.runWith_map_state
    (fun req s => ProbComp.eval (oprfPRFIdealHandler F n d outLen req s)) funcH
    (fun s : List (List Bool × List Bool) × List (List Bool × List Bool) ×
        List (List Bool × List Bool) =>
      (RandomOracle.ofList s.1, RandomOracle.ofList s.2.1, RandomOracle.ofList s.2.2))
    (fun ⟨op, req⟩ ⟨cH, cH', cEval⟩ => by
      rcases op with _ | _ | _ <;>
        simp [oprfPRFIdealHandler, funcH, oprfIdealLazyHandlerOf, ProbComp.eval_memoize,
          BitString.eval_sampleList, pmf_norm, ← RandomOracle.memoize_map_ofList]) prog ([], [], [])
  have helem := ProbOracleComp.runWith_map_state
    (oprfIdealLazyHandlerOf (F.encode d) outLen (oprfElemSampDist F d n)) funcH
    (fun s : ElemCache F d × BitsCache × BitsCache =>
      (fun y => (s.1 y).map (F.encode d), s.2.1, s.2.2))
    (fun ⟨op, req⟩ ⟨cH, cH', cEval⟩ => by
      rcases op with _ | _ | _ <;>
        simp [oprfIdealLazyHandlerOf, funcH, pmf_norm, ← map_encode_oprfElemSampDist,
          ← answer_map_cache (F.encode d)]) prog (emptyC, emptyC, emptyC)
  have hsamp : oprfElemSampDist F d n =
      ProbComp.eval ((fun e : ℕ => (e : ZMod (F.order d)) • F.generator d) <$> F.sampleExp n d) :=
    (ProbComp.eval_map _ _).symm
  rw [ProbOracleComp.eval_runState, hsamp, runWith_idealElem_eq_idealElemLazy, ← hsamp]
  simpa only [pmf_norm] using (congrArg (PMF.map Prod.fst) hlist).trans
    (congrArg (PMF.map Prod.fst) helem).symm

private abbrev OPRFCoupledState := ElemCache F d × BitsCache × BitsCache × Bool

private def oprfHitAt (k : ZMod (F.order d)) (cH : ElemCache F d) (qWord : List Bool) : Bool :=
  match oprfSplitPair? qWord with
  | some (x, w) =>
    match cH x with
    | some h => decide (w = F.encode d (k • h))
    | none => false
  | none => false

private def oprfCombinedH' (k : ZMod (F.order d)) (cH : ElemCache F d) (cH' cEval : BitsCache)
    (qWord : List Bool) : Option (List Bool) :=
  match cH' qWord with
  | some y => some y
  | none =>
    match oprfSplitPair? qWord with
    | some (x, w) =>
      match cH x with
      | some h => if w = F.encode d (k • h) then cEval x else none
      | none => none
    | none => none

private def oprfCoupledInv {F : PrimeOrderGroupFamily} {d : F.Desc}
    (st : OPRFCoupledState F d) : Prop :=
  ∀ x, (st.2.2.1 x).isSome → (st.1 x).isSome

private noncomputable def oprfCoupledIdealHandler (k : ZMod (F.order d)) (outLen : ℕ)
    (req : OPRFOp × List Bool) : StateT (OPRFCoupledState F d) PMF (List Bool) :=
  fun (cH, cH', cEval, bad) =>
    match req.1 with
    | .hashIn =>
      (RandomOracle.answer (fun _ => oprfElemUnifDist F d) req.2 cH).map fun (h, cH₁) =>
        let q := encProd encBits encBits (req.2, F.encode d (k • h))
        (F.encode d h, (cH₁, cH', cEval, bad || (cH' q).isSome))
    | .hashOut =>
      let bad₁ := bad || oprfHitAt F d k cH req.2
      (RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cH').map
        fun (y, cH₁') => (y, (cH, cH₁', cEval, bad₁))
    | .eval =>
      (RandomOracle.answer (fun _ => oprfElemUnifDist F d) req.2 cH).bind fun (h, cH₁) =>
        let q := encProd encBits encBits (req.2, F.encode d (k • h))
        let bad₁ := bad || (cH' q).isSome
        (RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cEval).map
          fun (y, cEval₁) => (y, (cH₁, cH', cEval₁, bad₁))

private noncomputable def oprfCoupledRealHandler (k : ZMod (F.order d)) (outLen : ℕ)
    (req : OPRFOp × List Bool) : StateT (OPRFCoupledState F d) PMF (List Bool) :=
  fun (cH, cH', cEval, bad) =>
    match req.1 with
    | .hashIn =>
      (RandomOracle.answer (fun _ => oprfElemUnifDist F d) req.2 cH).map fun (h, cH₁) =>
        let q := encProd encBits encBits (req.2, F.encode d (k • h))
        (F.encode d h, (cH₁, cH', cEval, bad || (cH' q).isSome))
    | .hashOut =>
      let bad₁ := bad || oprfHitAt F d k cH req.2
      match oprfCombinedH' F d k cH cH' cEval req.2 with
      | some y => PMF.pure (y, (cH, Function.update cH' req.2 (some y), cEval, bad₁))
      | none =>
        (BitString.uniformList outLen).map fun y =>
          (y, (cH, Function.update cH' req.2 (some y), cEval, bad₁))
    | .eval =>
      (RandomOracle.answer (fun _ => oprfElemUnifDist F d) req.2 cH).bind fun (h, cH₁) =>
        let q := encProd encBits encBits (req.2, F.encode d (k • h))
        let bad₁ := bad || (cH' q).isSome
        match cH' q with
        | some y => PMF.pure (y, (cH₁, cH', Function.update cEval req.2 (some y), bad₁))
        | none =>
          (RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cEval).map
            fun (y, cEval₁) => (y, (cH₁, cH', cEval₁, bad₁))

private theorem oprfCombinedH'_eq_of_hashIn {F : PrimeOrderGroupFamily} {d : F.Desc}
    {k : ZMod (F.order d)} {cH cH₁ : ElemCache F d} {cH' cEval : BitsCache} {x : List Bool}
    {h : F.Carrier d} (hx : oprfCoupledInv (cH, cH', cEval, false))
    (hcH₁ : (h, cH₁) ∈ (RandomOracle.answer (fun _ => oprfElemUnifDist F d) x cH).support) :
    oprfCombinedH' F d k cH₁ cH' cEval = oprfCombinedH' F d k cH cH' cEval := by
  funext qWord
  rcases answer_step_cases _ _ _ hcH₁ with ⟨hc, rfl⟩ | ⟨_, rfl⟩
  · have := hx x
    cases hcE : cEval x <;> grind [oprfCombinedH', Function.update_apply]
  · rfl

private theorem oprfCombinedH'_update_hashOut {F : PrimeOrderGroupFamily} {d : F.Desc}
    {k : ZMod (F.order d)} (cH : ElemCache F d) (cH' cEval : BitsCache) (qWord y : List Bool) :
    oprfCombinedH' F d k cH (Function.update cH' qWord (some y)) cEval =
      Function.update (oprfCombinedH' F d k cH cH' cEval) qWord (some y) := by
  funext q
  grind [oprfCombinedH', Function.update_apply]

private theorem oprfCombinedH'_eval_ne {F : PrimeOrderGroupFamily} {d : F.Desc}
    {k : ZMod (F.order d)} {cH cH₁ : ElemCache F d} {cH' cEval : BitsCache} {x y qWord : List Bool}
    {h : F.Carrier d} (hq : qWord ≠ encProd encBits encBits (x, F.encode d (k • h)))
    (hcH_step : (cH x = none ∧ cH₁ = Function.update cH x (some h)) ∨
      (cH x = some h ∧ cH₁ = cH)) :
    oprfCombinedH' F d k cH₁ cH' (Function.update cEval x (some y)) qWord =
      oprfCombinedH' F d k cH cH' cEval qWord := by
  rcases hcH_step with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;>
    cases hsp : oprfSplitPair? qWord with
    | none => grind [oprfCombinedH']
    | some p =>
      have hp := eq_encPair_of_oprfSplitPair?_eq_some hsp
      grind [oprfCombinedH', Function.update_apply]

private theorem oprfCombinedH'_eval_none {F : PrimeOrderGroupFamily} {d : F.Desc}
    {k : ZMod (F.order d)} {cH cH₁ : ElemCache F d} {cH' cEval : BitsCache} {x y : List Bool}
    {h : F.Carrier d} (hnone : cH' (encProd encBits encBits (x, F.encode d (k • h))) = none)
    (hcH_step : (cH x = none ∧ cH₁ = Function.update cH x (some h)) ∨
      (cH x = some h ∧ cH₁ = cH)) :
    oprfCombinedH' F d k cH₁ cH' (Function.update cEval x (some y)) =
      Function.update (oprfCombinedH' F d k cH cH' cEval)
        (encProd encBits encBits (x, F.encode d (k • h))) (some y) := by
  funext qWord
  by_cases hq : qWord = encProd encBits encBits (x, F.encode d (k • h))
  · subst hq
    rcases hcH_step with ⟨_, rfl⟩ | ⟨h1, rfl⟩ <;>
      grind [oprfCombinedH', Function.update_apply]
  · rw [Function.update_of_ne hq]
    exact oprfCombinedH'_eval_ne hq hcH_step

private theorem oprfCombinedH'_eval_some {F : PrimeOrderGroupFamily} {d : F.Desc}
    {k : ZMod (F.order d)} {cH cH₁ : ElemCache F d} {cH' cEval : BitsCache} {x y : List Bool}
    {h : F.Carrier d} (hsome : cH' (encProd encBits encBits (x, F.encode d (k • h))) = some y)
    (hcH_step : (cH x = none ∧ cH₁ = Function.update cH x (some h)) ∨
      (cH x = some h ∧ cH₁ = cH)) :
    oprfCombinedH' F d k cH₁ cH' (Function.update cEval x (some y)) =
      oprfCombinedH' F d k cH cH' cEval := by
  funext qWord
  by_cases hq : qWord = encProd encBits encBits (x, F.encode d (k • h))
  · subst hq
    grind [oprfCombinedH']
  · exact oprfCombinedH'_eval_ne hq hcH_step

private theorem oprfCombinedH'_eq_of_hit_false {F : PrimeOrderGroupFamily} {d : F.Desc}
    {k : ZMod (F.order d)} {cH : ElemCache F d} {cH' cEval : BitsCache} {q : List Bool}
    (hhf : oprfHitAt F d k cH q = false) :
    oprfCombinedH' F d k cH cH' cEval q = cH' q := by
  grind [oprfCombinedH', oprfHitAt]

private theorem oprfCoupledInv_update_cEval {F : PrimeOrderGroupFamily} {d : F.Desc}
    {cH cH₁ : ElemCache F d} {cH' cEval : BitsCache} {req y : List Bool} {h : F.Carrier d}
    {b b' : Bool} (hst : oprfCoupledInv (cH, cH', cEval, b))
    (hh : (h, cH₁) ∈ (RandomOracle.answer (fun _ => oprfElemUnifDist F d) req cH).support) :
    oprfCoupledInv (cH₁, cH', Function.update cEval req (some y), b') := by
  intro x hx
  by_cases hxq : x = req
  · subst hxq
    simp [answer_step_self hh]
  · exact answer_step_mono_isSome hh (hst x (by simpa [Function.update, hxq] using hx))

private theorem oprfCoupledRealHandler_inv (k : ZMod (F.order d)) (outLen : ℕ) :
    ∀ (req : OPRFOp × List Bool) (st : OPRFCoupledState F d), oprfCoupledInv st →
      ∀ res ∈ (oprfCoupledRealHandler F d k outLen req st).support, oprfCoupledInv res.2 := by
  rintro ⟨op, req⟩ ⟨cH, cH', cEval, bad⟩ hst ⟨ans, cH₁, cH₁', cEval₁, bad₁⟩ hmem
  rcases op with _ | _ | _
  · supp_cases hmem [oprfCoupledRealHandler] with ⟨⟨h, cH₀⟩, hh, _, rfl, rfl, rfl, _⟩
    exact fun x hx => answer_step_mono_isSome hh (hst x hx)
  · simp only [oprfCoupledRealHandler] at hmem
    cases hc : oprfCombinedH' F d k cH cH' cEval req <;> supp_cases hmem [hc] <;> exact hst
  · supp_cases hmem [oprfCoupledRealHandler] with ⟨⟨h, cH₀⟩, hh, hmem2⟩
    cases hc' : cH' (encProd encBits encBits (req, F.encode d (k • h))) with
    | some y =>
      supp_cases hmem2 [hc'] with ⟨_, rfl, rfl, rfl, _⟩
      exact oprfCoupledInv_update_cEval hst hh
    | none =>
      supp_cases hmem2 [hc'] with ⟨⟨y, cEval₀⟩, hy, _, rfl, rfl, rfl, _⟩
      rcases answer_step_cases _ _ _ hy with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact oprfCoupledInv_update_cEval hst hh
      · exact fun x hx => answer_step_mono_isSome hh (hst x hx)

private theorem runWith_coupledReal_eq_realElem (k : ZMod (F.order d)) (outLen : ℕ)
    (prog : FunctionOracleComp OPRFOp Bool) :
    (ProbOracleComp.runWith (oprfCoupledRealHandler F d k outLen) prog
        (emptyC, emptyC, emptyC, false)).map Prod.fst =
      (ProbOracleComp.runWith (oprfRealElemHandler F d k outLen (oprfElemUnifDist F d)) prog
        (emptyC, emptyC)).map Prod.fst := by
  let repr (st : OPRFCoupledState F d) : ElemCache F d × BitsCache :=
    (st.1, oprfCombinedH' F d k st.1 st.2.1 st.2.2.1)
  have hstep : ∀ req (st : OPRFCoupledState F d), oprfCoupledInv st →
      (oprfCoupledRealHandler F d k outLen req st).map (fun (a, s') => (a, repr s')) =
      oprfRealElemHandler F d k outLen (oprfElemUnifDist F d) req (repr st) := by
    intro ⟨op, req⟩ ⟨cH, cH', cEval, bad⟩ hst
    rcases op with _ | _ | _ <;>
      simp only [oprfCoupledRealHandler, oprfRealHandlerOf, repr, pmf_norm]
    · exact Cslib.Probability.PMF.map_congr_on_support _ _ _ fun ⟨h, cH₁⟩ hh =>
        Prod.ext rfl (Prod.ext rfl (oprfCombinedH'_eq_of_hashIn hst hh))
    · cases hc : oprfCombinedH' F d k cH cH' cEval req with
      | some y =>
        rw [RandomOracle.answer_of_some _ _ _ _ hc, PMF.pure_map, PMF.pure_map,
          oprfCombinedH'_update_hashOut, ← hc, Function.update_eq_self]
      | none =>
        rw [RandomOracle.answer_of_none _ _ _ hc, PMF.map_comp, PMF.map_comp]
        simp only [Function.comp_def, oprfCombinedH'_update_hashOut]
    · refine PMF.bind_congr_on_support _ _ _ fun ⟨h, cH₁⟩ hh => ?_
      have hcH_step := answer_step_cases _ _ _ hh
      cases hc' : cH' (encProd encBits encBits (req, F.encode d (k • h))) with
      | some y =>
        have hcomb : oprfCombinedH' F d k cH cH' cEval
            (encProd encBits encBits (req, F.encode d (k • h))) = some y := by
          grind [oprfCombinedH']
        rw [RandomOracle.answer_of_some _ _ _ _ hcomb, PMF.pure_map, PMF.pure_map,
          oprfCombinedH'_eval_some hc' hcH_step]
      | none =>
        cases hev : cEval req with
        | some y =>
          rcases hcH_step with ⟨hc0, _⟩ | ⟨hc0, rfl⟩
          · exact absurd (hst req (by simp [hev])) (by simp [hc0])
          · have hcomb : oprfCombinedH' F d k cH₁ cH' cEval
                (encProd encBits encBits (req, F.encode d (k • h))) = some y := by
              grind [oprfCombinedH']
            simp only [RandomOracle.answer_of_some _ _ _ _ hev,
              RandomOracle.answer_of_some _ _ _ _ hcomb, pmf_norm]
        | none =>
          have hcomb : oprfCombinedH' F d k cH cH' cEval
              (encProd encBits encBits (req, F.encode d (k • h))) = none := by
            rcases hcH_step with ⟨hc0, _⟩ | ⟨hc0, _⟩ <;> grind [oprfCombinedH']
          simp only [RandomOracle.answer_of_none _ _ _ hev,
            RandomOracle.answer_of_none _ _ _ hcomb, pmf_norm,
            oprfCombinedH'_eval_none hc' hcH_step]
  have hmain := ProbOracleComp.runWith_map_state_of_invariant _ _ repr oprfCoupledInv
    (fun q s hs a s' hmem => oprfCoupledRealHandler_inv F d k outLen q s hs (a, s') hmem)
    hstep prog (emptyC, emptyC, emptyC, false) (fun x hx => by simp at hx)
  have hrepr0 : repr (emptyC, emptyC, emptyC, false) = (emptyC, emptyC) :=
    Prod.ext rfl (funext fun x => by grind [oprfCombinedH'])
  simpa only [hrepr0, pmf_norm] using congrArg (PMF.map Prod.fst) hmain

private theorem oprfCoupledIdealHandler_inv (k : ZMod (F.order d)) (outLen : ℕ) :
    ∀ (req : OPRFOp × List Bool) (st : OPRFCoupledState F d), oprfCoupledInv st →
      ∀ res ∈ (oprfCoupledIdealHandler F d k outLen req st).support, oprfCoupledInv res.2 := by
  rintro ⟨op, req⟩ ⟨cH, cH', cEval, bad⟩ hst ⟨ans, cH₁, cH₁', cEval₁, bad₁⟩ hmem
  rcases op with _ | _ | _
  · supp_cases hmem [oprfCoupledIdealHandler] with ⟨⟨h, cH₀⟩, hh, _, rfl, _, rfl, _⟩
    exact fun x hx => answer_step_mono_isSome hh (hst x hx)
  · supp_cases hmem [oprfCoupledIdealHandler] with ⟨⟨y, cH₀'⟩, _, _, rfl, _, rfl, _⟩
    exact hst
  · supp_cases hmem [oprfCoupledIdealHandler] with
      ⟨⟨h, cH₀⟩, hh, ⟨y, cEval₀⟩, hy, _, rfl, _, rfl, _⟩
    rcases answer_step_cases _ _ _ hy with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact oprfCoupledInv_update_cEval hst hh
    · exact fun x hx => answer_step_mono_isSome hh (hst x hx)

private theorem coupled_apply_eq_zero_of_bad_true {F : PrimeOrderGroupFamily} {d : F.Desc}
    {μ : PMF (List Bool × OPRFCoupledState F d)} {a : List Bool} {s' : OPRFCoupledState F d}
    (hb' : s'.2.2.2 = false) (h : ∀ res ∈ μ.support, res.2.2.2.2 = true) :
    μ (a, s') = 0 :=
  (PMF.apply_eq_zero_iff _ _).mpr fun hm => by
    have := h _ hm
    simp [hb'] at this

private theorem oprfCoupledIdealHandler_agree (k : ZMod (F.order d)) (outLen : ℕ) :
    ∀ (req : OPRFOp × List Bool) (st : OPRFCoupledState F d), oprfCoupledInv st →
      ¬st.2.2.2 = true → ∀ a (s' : OPRFCoupledState F d), ¬s'.2.2.2 = true →
        oprfCoupledIdealHandler F d k outLen req st (a, s') =
          oprfCoupledRealHandler F d k outLen req st (a, s') := by
  rintro ⟨op, req⟩ ⟨cH, cH', cEval, bad⟩ _ hnb a s' hnb'
  have hb' : s'.2.2.2 = false := Bool.eq_false_iff.mpr hnb'
  obtain rfl : bad = false := Bool.eq_false_iff.mpr hnb
  rcases op with _ | _ | _
  · rfl
  · by_cases hhit : oprfHitAt F d k cH req = true
    · rw [coupled_apply_eq_zero_of_bad_true hb' fun _ hmem => by
          supp_cases hmem [oprfCoupledIdealHandler, hhit]
          rfl,
        coupled_apply_eq_zero_of_bad_true hb' fun _ hmem => by
          simp only [oprfCoupledRealHandler, hhit, Bool.or_true] at hmem
          cases hc : oprfCombinedH' F d k cH cH' cEval req <;> supp_cases hmem [hc] <;> rfl]
    · have hhf : oprfHitAt F d k cH req = false := Bool.eq_false_iff.mpr hhit
      have hcomb := oprfCombinedH'_eq_of_hit_false (cH' := cH') (cEval := cEval) hhf
      cases hc : cH' req with
      | some y =>
        have hupd : Function.update cH' req (some y) = cH' := hc ▸ Function.update_eq_self req cH'
        simp [oprfCoupledIdealHandler, oprfCoupledRealHandler, hhf, hcomb, hc,
          RandomOracle.answer_of_some _ _ _ _ hc, hupd]
      | none =>
        simp only [oprfCoupledIdealHandler, oprfCoupledRealHandler, hhf, hcomb, hc,
          RandomOracle.answer_of_none _ _ _ hc, pmf_norm]
  · simp only [oprfCoupledIdealHandler, oprfCoupledRealHandler, PMF.bind_apply]
    refine tsum_congr fun ⟨h, cH₁⟩ => congrArg _ ?_
    cases hc' : cH' (encProd encBits encBits (req, F.encode d (k • h))) with
    | none => simp
    | some y =>
      simp only [Option.isSome_some, Bool.or_true]
      rw [coupled_apply_eq_zero_of_bad_true hb' fun _ hmem => by supp_cases hmem; rfl,
        coupled_apply_eq_zero_of_bad_true hb' fun _ hmem => by supp_cases hmem; rfl]

private theorem closeTo_coupledIdeal_coupledReal (k : ZMod (F.order d)) (outLen : ℕ)
    (prog : FunctionOracleComp OPRFOp Bool) :
    CloseTo
      (ProbOracleComp.runWith (oprfCoupledIdealHandler F d k outLen) prog
        (emptyC, emptyC, emptyC, false))
      (ProbOracleComp.runWith (oprfCoupledRealHandler F d k outLen) prog
        (emptyC, emptyC, emptyC, false))
      ((ProbOracleComp.runWith (oprfCoupledIdealHandler F d k outLen) prog
        (emptyC, emptyC, emptyC, false)).toOuterMeasure {x | x.2.2.2.2 = true}) :=
  ProbOracleComp.closeTo_runWith_of_untilBad_inv
    (oprfCoupledIdealHandler F d k outLen) (oprfCoupledRealHandler F d k outLen)
    oprfCoupledInv (fun st => st.2.2.2 = true)
    (fun req st hst _ a s' hmem _ =>
      oprfCoupledIdealHandler_inv F d k outLen req st hst (a, s') hmem)
    (fun ⟨op, req⟩ ⟨cH, cH', cEval, bad⟩ hbad ⟨_, _, _, _, _⟩ hx => by
      obtain rfl : bad = true := hbad
      rcases op with _ | _ | _ <;> supp_cases hx [oprfCoupledIdealHandler] <;> simp)
    (oprfCoupledIdealHandler_agree F d k outLen) prog (fun x hx => by simp at hx) (by simp)

private def oprfElemWin (k : ZMod (F.order d)) (cH : ElemCache F d) (cH' : BitsCache) : Prop :=
  ∃ x h, cH x = some h ∧ (cH' (encProd encBits encBits (x, F.encode d (k • h)))).isSome

private theorem oprfCoupledIdeal_bad_imp_win (k : ZMod (F.order d)) (outLen : ℕ)
    (prog : FunctionOracleComp OPRFOp Bool) :
    ∀ res ∈ (ProbOracleComp.runWith (oprfCoupledIdealHandler F d k outLen) prog
        (emptyC, emptyC, emptyC, false)).support,
      res.2.2.2.2 = true → oprfElemWin F d k res.2.1 res.2.2.1 := by
  rintro ⟨resB, resSt⟩ hres
  refine ProbOracleComp.runWith_invariant (oprfCoupledIdealHandler F d k outLen)
    (fun st => st.2.2.2 = true → oprfElemWin F d k st.1 st.2.1) (fun ⟨op, req⟩
      ⟨cH, cH', cEval, bad⟩ hst a ⟨cH₁, cH₁', cEval₁, bad₁⟩ hmem hbad₁ => ?_) prog _ (by simp)
    resB resSt hres
  have hhash : ∀ {h cH₀},
      (h, cH₀) ∈ (RandomOracle.answer (fun _ => oprfElemUnifDist F d) req cH).support →
      (bad || (cH' (encProd encBits encBits (req, F.encode d (k • h)))).isSome) = true →
      oprfElemWin F d k cH₀ cH' := fun hh hbd => by
    rcases Bool.or_eq_true_iff.mp hbd with hb | hhit
    · obtain ⟨x, hx, h1, h2⟩ := hst hb
      exact ⟨x, hx, answer_step_mono hh h1, h2⟩
    · exact ⟨req, _, answer_step_self hh, hhit⟩
  rcases op with _ | _ | _
  · supp_cases hmem [oprfCoupledIdealHandler] with ⟨⟨h, cH₀⟩, hh, _, rfl, rfl, rfl, hbd⟩
    exact hhash hh (hbd.trans hbad₁)
  · supp_cases hmem [oprfCoupledIdealHandler] with ⟨⟨y, cH₀'⟩, hh', _, rfl, rfl, rfl, hbd⟩
    rcases Bool.or_eq_true_iff.mp (hbd.trans hbad₁) with hb | hhit
    · obtain ⟨x, hx, h1, h2⟩ := hst hb
      exact ⟨x, hx, h1, answer_step_mono_isSome hh' h2⟩
    · cases hsp : oprfSplitPair? req with
      | none => simp [oprfHitAt, hsp] at hhit
      | some p =>
        cases hcH : cH p.1 with
        | none => simp [oprfHitAt, hsp, hcH] at hhit
        | some h =>
          simp only [oprfHitAt, hsp, hcH, decide_eq_true_eq] at hhit
          refine ⟨p.1, h, hcH, ?_⟩
          dsimp only
          rw [← hhit, ← eq_encPair_of_oprfSplitPair?_eq_some hsp, answer_step_self hh']
          rfl
  · supp_cases hmem [oprfCoupledIdealHandler] with
      ⟨⟨h, cH₀⟩, hh, ⟨y, cEval₀⟩, _, _, rfl, rfl, rfl, hbd⟩
    exact hhash hh (hbd.trans hbad₁)

private theorem runWith_coupledIdeal_map_eq_idealElem (k : ZMod (F.order d)) (outLen : ℕ)
    (prog : FunctionOracleComp OPRFOp Bool) :
    (ProbOracleComp.runWith (oprfCoupledIdealHandler F d k outLen) prog
        (emptyC, emptyC, emptyC, false)).map (fun (b, st) => (b, (st.1, st.2.1, st.2.2.1))) =
      ProbOracleComp.runWith (oprfIdealElemHandler F d outLen (oprfElemUnifDist F d)) prog
        (emptyC, emptyC, emptyC) := by
  refine ProbOracleComp.runWith_map_state _ _
    (fun st : OPRFCoupledState F d => (st.1, st.2.1, st.2.2.1))
    (fun ⟨op, req⟩ ⟨cH, cH', cEval, bad⟩ => ?_) prog _
  rcases op with _ | _ | _ <;> simp [oprfCoupledIdealHandler, oprfIdealElemHandler, pmf_norm]

private noncomputable def oprfElemCDHDist (n : ℕ) (b : ZMod (F.order d)) : PMF (F.Carrier d) :=
  (ProbComp.eval (F.sampleNonzeroExp n d)).map fun r : ℕ =>
    ((r : ZMod (F.order d)) * b) • F.generator d

private theorem closeTo_oprfElemUnif_cdhDist (n : ℕ) {b : ZMod (F.order d)} (hb : b ≠ 0) :
    CloseTo (oprfElemUnifDist F d) (oprfElemCDHDist F d n b)
      ((F.order d : ℝ≥0∞)⁻¹ + (1 / 2 ^ n : ℝ≥0∞)) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let mulU : (ZMod (F.order d))ˣ ≃ (ZMod (F.order d))ˣ := Equiv.mulRight (Units.mk0 b hb)
  let mid : PMF (F.Carrier d) := (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
    fun ρ : (ZMod (F.order d))ˣ => ((ρ : ZMod (F.order d)) * b) • F.generator d
  have heq : (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
      (fun ρ : (ZMod (F.order d))ˣ => (ρ : ZMod (F.order d)) • F.generator d) = mid := by
    dsimp only [mid]
    relabel_uniform ← mulU with ρ
  have h1 : CloseTo (oprfElemUnifDist F d) mid ((F.order d : ℝ≥0∞)⁻¹) := by
    rw [← heq]
    simpa only [oprfElemUnifDist, pmf_norm] using
      (closeTo_uniformOfFintype_zmod_units (F.order d)).map (fun e => e • F.generator d)
  have h2 : CloseTo mid (oprfElemCDHDist F d n b) (1 / 2 ^ n : ℝ≥0∞) := by
    simpa only [mid, oprfElemCDHDist, pmf_norm, ENNReal.coe_div (pow_ne_zero n two_ne_zero),
      ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat] using
      (F.closeTo_sampleNonzeroExp_units n d).symm.map
        (fun z : ZMod (F.order d) => (z * b) • F.generator d)
  exact h1.trans h2

private noncomputable def oprfCDHRun (n outLen : ℕ) (vWord : List Bool)
    (prog : FunctionOracleComp OPRFOp Bool) : PMF (Bool × OPRFCDHState) :=
  ProbComp.eval ((prog.runState fun req => oprfCDHHandler F n d outLen vWord req).run ⟨[], [], []⟩)

private theorem oprfCDHRun_cH_nonzero (n outLen : ℕ) (vWord : List Bool)
    (prog : FunctionOracleComp OPRFOp Bool) :
    ∀ res ∈ (oprfCDHRun F d n outLen vWord prog).support,
      ∀ e ∈ res.2.cH, (e.2 : ZMod (F.order d)) ≠ 0 := by
  rintro ⟨resB, resSt⟩ hres
  rw [oprfCDHRun, ProbOracleComp.eval_runState] at hres
  refine ProbOracleComp.runWith_invariant
    (fun req s => ProbComp.eval (oprfCDHHandler F n d outLen vWord req s))
    (fun st : OPRFCDHState => ∀ e ∈ st.cH, (e.2 : ZMod (F.order d)) ≠ 0)
    (fun ⟨op, req⟩ ⟨cH, cH', cEval⟩ hst a st' hmem => ?_) prog _ (by simp)
    resB resSt hres
  have hkeep := fun {r₀ : ℕ} {c₀ : List (List Bool × ℕ)}
      (hm : (r₀, c₀) ∈ (ProbComp.eval
        (memoize (fun _ => F.sampleNonzeroExp n d) req cH)).support) =>
    (RandomOracle.memoize_invariant (fun _ => ProbComp.eval (F.sampleNonzeroExp n d))
      (fun _ (r : ℕ) => (r : ZMod (F.order d)) ≠ 0) req cH hst
      (fun r hr => F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hr) (r₀, c₀)
      (by rwa [ProbComp.eval_memoize] at hm)).2
  rcases op with _ | _ | _
  · supp_cases hmem [oprfCDHHandler_hashIn] with ⟨⟨r, cH₀⟩, hh, _, rfl⟩
    exact hkeep hh
  · supp_cases hmem [oprfCDHHandler_hashOut] with ⟨_, _, _, rfl⟩
    exact hst
  · supp_cases hmem [oprfCDHHandler_eval] with ⟨⟨r, cH₀⟩, hh, _, _, _, rfl⟩
    exact hkeep hh

private theorem runWith_cdhRun_map_eq_idealElem (n outLen : ℕ) (b : ZMod (F.order d))
    (prog : FunctionOracleComp OPRFOp Bool) :
    (oprfCDHRun F d n outLen (F.encode d (b • F.generator d)) prog).map
        (fun (bit, st) => (bit,
          (fun x => (st.cH.lookup x).map
            (fun r : ℕ => ((r : ZMod (F.order d)) * b) • F.generator d),
           RandomOracle.ofList st.cH', RandomOracle.ofList st.cEval))) =
      ProbOracleComp.runWith (oprfIdealElemHandler F d outLen (oprfElemCDHDist F d n b)) prog
        (emptyC, emptyC, emptyC) := by
  let toElem : ℕ → F.Carrier d := fun r => ((r : ZMod (F.order d)) * b) • F.generator d
  let repr (st : OPRFCDHState) :=
    (fun x => (st.cH.lookup x).map toElem, RandomOracle.ofList st.cH', RandomOracle.ofList st.cEval)
  rw [oprfCDHRun, ProbOracleComp.eval_runState]
  refine ProbOracleComp.runWith_map_state _ _ repr (fun ⟨op, req⟩ ⟨cH, cH', cEval⟩ => ?_) prog _
  rcases op with _ | _ | _
  · simp only [oprfCDHHandler_hashIn, oprfIdealElemHandler, oprfElemCDHDist, pmf_norm]
    rw [← eval_memoize_map_ofList_map toElem (F.sampleNonzeroExp n d) req cH, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun ⟨r, cH₁⟩ => by
      simp [toElem, F.smul_encode, mul_smul, repr])
  · simp only [oprfCDHHandler_hashOut, oprfIdealElemHandler, ProbComp.eval_memoize,
      BitString.eval_sampleList, pmf_norm, repr, ← RandomOracle.memoize_map_ofList]
  · simp only [oprfCDHHandler_eval, oprfIdealElemHandler, oprfElemCDHDist, pmf_norm, repr]
    rw [← eval_memoize_map_ofList_map toElem (F.sampleNonzeroExp n d) req cH, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun ⟨_, _⟩ => by
      simp only [ProbComp.eval_memoize, BitString.eval_sampleList,
        ← RandomOracle.memoize_map_ofList, pmf_norm])

private theorem oprfCDHRun_cH'_length_le (n outLen : ℕ) (vWord : List Bool)
    {prog : FunctionOracleComp OPRFOp Bool} {Q : ℕ} (hQ : prog.IsQueryBounded Q) :
    ∀ res ∈ (oprfCDHRun F d n outLen vWord prog).support, res.2.cH'.length ≤ Q := by
  intro res hres
  simpa using ProbOracleComp.measure_runState_le (cost := fun _ => 1) hQ
    (fun req => oprfCDHHandler F n d outLen vWord req)
    (fun st : OPRFCDHState => st.cH'.length) (fun ⟨op, req⟩ ⟨cH, cH', cEval⟩ ⟨a, st'⟩ hm => by
      rcases op with _ | _ | _
      · supp_cases hm [StateT.run, oprfCDHHandler_hashIn] with ⟨_, _, _, rfl⟩
        exact Nat.le_succ _
      · supp_cases hm [StateT.run, oprfCDHHandler_hashOut] with ⟨⟨y, c⟩, hy, _, rfl⟩
        rw [ProbComp.eval_memoize] at hy
        exact RandomOracle.length_le_of_mem_support_memoize _ _ _ hy
      · supp_cases hm [StateT.run, oprfCDHHandler_eval] with ⟨_, _, _, _, _, rfl⟩
        exact Nat.le_succ _) ⟨[], [], []⟩ res hres

private theorem closeTo_oprfRealElem_runWith {F : PrimeOrderGroupFamily} {d : F.Desc}
    {k : ZMod (F.order d)} (outLen : ℕ) {Q : ℕ} {μ ν : PMF (F.Carrier d)} {ε : ℝ≥0∞}
    (hdist : CloseTo μ ν ε) {prog : FunctionOracleComp OPRFOp Bool} (hQ : prog.IsQueryBounded Q) :
    CloseTo
      ((ProbOracleComp.runWith (oprfRealElemHandler F d k outLen μ) prog
        (emptyC, emptyC)).map Prod.fst)
      ((ProbOracleComp.runWith (oprfRealElemHandler F d k outLen ν) prog
        (emptyC, emptyC)).map Prod.fst) ((Q : ℝ≥0∞) * ε) := by
  refine (ProbOracleComp.closeTo_runWith_of_isQueryBounded (fun ⟨op, req⟩ ⟨cH, cH'⟩ => ?_)
    hQ _).map _
  rcases op with _ | _ | _
  · exact (closeTo_answer_of_closeTo hdist req cH).map _
  · exact (CloseTo.refl _).mono bot_le
  · exact (closeTo_answer_of_closeTo hdist req cH).bind_left _

private theorem closeTo_oprfIdealElem_runWith {F : PrimeOrderGroupFamily} {d : F.Desc}
    (outLen : ℕ) {Q : ℕ} {μ ν : PMF (F.Carrier d)} {ε : ℝ≥0∞}
    (hdist : CloseTo μ ν ε) {prog : FunctionOracleComp OPRFOp Bool} (hQ : prog.IsQueryBounded Q) :
    CloseTo
      (ProbOracleComp.runWith (oprfIdealElemHandler F d outLen μ) prog (emptyC, emptyC, emptyC))
      (ProbOracleComp.runWith (oprfIdealElemHandler F d outLen ν) prog (emptyC, emptyC, emptyC))
      ((Q : ℝ≥0∞) * ε) := by
  refine ProbOracleComp.closeTo_runWith_of_isQueryBounded (fun ⟨op, req⟩ ⟨cH, cH', cEval⟩ => ?_)
    hQ _
  rcases op with _ | _ | _
  · exact (closeTo_answer_of_closeTo hdist req cH).map _
  · exact (CloseTo.refl _).mono bot_le
  · exact (closeTo_answer_of_closeTo hdist req cH).bind_left _

private theorem oprf_pk_eq (includePK : Bool) (kExp : ℕ) :
    (if includePK then F.smul (d, kExp, F.encode d (F.generator d)) else []) =
      oprfPK F d includePK (kExp : ZMod (F.order d)) := by
  cases includePK <;> simp [oprfPK, F.smul_encode]

private theorem closeTo_unifExp_sampleNonzeroExp (n : ℕ) :
    CloseTo (unifExp F d)
      ((ProbComp.eval (F.sampleNonzeroExp n d)).map (Nat.cast : ℕ → ZMod (F.order d)))
      ((F.order d : ℝ≥0∞)⁻¹ + (1 / 2 ^ n : ℝ≥0∞)) := by
  have hq0 : (F.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
  simpa only [ENNReal.coe_add, ENNReal.coe_inv hq0, ENNReal.coe_natCast,
    ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
    ENNReal.coe_ofNat] using F.closeTo_sampleNonzeroExp_uniform n d

section Reduction

variable (includePK : Bool) (outLen : ℕ → ℕ)
variable (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp Bool) (n : ℕ)

private theorem oprfToCDHWord_eval_eq {k b : ZMod (F.order d)} (hb : b ≠ 0) :
    oprfCDHWinProb F d includePK outLen adversary n k b =
      ∑' z : Bool × OPRFCDHState,
        oprfCDHRun F d n (outLen n) (F.encode d (b • F.generator d))
          (adversary (n, d, oprfPK F d includePK k)) z *
          ((ProbComp.eval (ProbComp.sampleModIndex n z.2.cH'.length)).bind fun idx =>
            PMF.pure (decide (extractOPRFCDH F d z.2 idx =
              F.encode d ((k * b) • F.generator d)))) true := by
  have hne0 : (F.encode d (b • F.generator d) == F.encode d 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, (F.encode_injective d).eq_iff]
    exact fun h0 => hb (F.smul_generator_injective d (by simpa using h0))
  simp only [oprfCDHWinProb, oprfToCDHWord, oprfPK, hne0, Bool.false_eq_true, ↓reduceIte,
    oprfCDHRun, pmf_norm, PMF.bind_apply]
  refine tsum_congr fun z => congrArg (_ * ·) (tsum_congr fun idx => congrArg (_ * ·) ?_)
  cases h : z.2.cH.lookup (undelimit (z.2.cH'.getD idx ([], [])).1) <;>
    simp only [extractOPRFCDH_eq, h, pmf_norm, PMF.pure_apply]

private theorem oprfCDHState_point_bound (k b : ZMod (F.order d)) (pk : List Bool) {Q : ℕ}
    (hQpk : (adversary (n, d, pk)).IsQueryBounded Q) (z : Bool × OPRFCDHState)
    (hz : z ∈ (oprfCDHRun F d n (outLen n) (F.encode d (b • F.generator d))
      (adversary (n, d, pk))).support)
    (hwin : oprfElemWin F d k (fun x => (z.2.cH.lookup x).map fun r : ℕ =>
      ((r : ZMod (F.order d)) * b) • F.generator d) (RandomOracle.ofList z.2.cH')) :
    1 ≤ (Q : ℝ≥0∞) * ((ProbComp.eval (ProbComp.sampleModIndex n z.2.cH'.length)).bind
      fun idx => PMF.pure (decide (extractOPRFCDH F d z.2 idx =
        F.encode d ((k * b) • F.generator d)))) true + (Q : ℝ≥0∞) / 2 ^ n := by
  rcases z with ⟨bit, st⟩
  rcases hwin with ⟨x, h, hx, hq⟩
  obtain ⟨r, hr_look, hr_eq⟩ := Option.map_eq_some_iff.mp hx
  have hr_nz := oprfCDHRun_cH_nonzero F d n (outLen n) _ _ _ hz (x, r)
    (List.mem_of_lookup_eq_some hr_look)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hq
  obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp (List.mem_of_lookup_eq_some hy)
  have hidx_eq : extractOPRFCDH F d st i = F.encode d ((k * b) • F.generator d) := by
    have hgd : (st.cH'.getD i ([], [])).1 = encProd encBits encBits (x, F.encode d (k • h)) := by
      simpa [List.getD, hi_lt] using congrArg Prod.fst hi_eq
    rw [extractOPRFCDH_eq, hgd, encProd_apply, encBits_apply, encBits_apply,
      undelimit_delimit_append, dropDelimited_delimit_append, hr_look]
    dsimp only
    rw [F.smul_encode, ← hr_eq, natCast_invExpNat hr_nz, smul_smul, smul_smul,
      mul_assoc, mul_left_comm k, ← mul_assoc, inv_mul_cancel₀ hr_nz, one_mul]
  have hterm_le : ProbComp.eval (ProbComp.sampleModNat n st.cH'.length) i ≤
      ((ProbComp.eval (ProbComp.sampleModIndex n st.cH'.length)).bind fun idx =>
        PMF.pure (decide (extractOPRFCDH F d st idx =
          F.encode d ((k * b) • F.generator d)))) true := by
    rw [← ProbComp.sampleModIndex_eq_sampleModNat n (Nat.zero_lt_of_lt hi_lt), PMF.bind_apply]
    simpa [hidx_eq] using le_tsum (fun idx => (ProbComp.eval (ProbComp.sampleModIndex n
      st.cH'.length)) idx * (PMF.pure (decide (extractOPRFCDH F d st idx =
        F.encode d ((k * b) • F.generator d)))) true) i
  have hq_le : (st.cH'.length : ℝ≥0∞) ≤ Q := by
    exact_mod_cast oprfCDHRun_cH'_length_le F d n (outLen n) _ hQpk _ hz
  exact (ProbComp.one_le_mul_eval_sampleModNat_add (w := n) (m := st.cH'.length) hi_lt).trans
    (by gcongr)

private theorem oprfCDHState_win_bound {k b : ZMod (F.order d)} (hb : b ≠ 0) {Q : ℕ}
    (hQ : ∀ pk, IsValidPK F d pk → (adversary (n, d, pk)).IsQueryBounded Q) :
    (ProbOracleComp.runWith (oprfIdealElemHandler F d (outLen n) (oprfElemCDHDist F d n b))
      (adversary (n, d, oprfPK F d includePK k)) (emptyC, emptyC, emptyC)).toOuterMeasure
        {x | oprfElemWin F d k x.2.1 x.2.2.1} ≤
      (Q : ℝ≥0∞) * oprfCDHWinProb F d includePK outLen adversary n k b + (Q : ℝ≥0∞) / 2 ^ n := by
  have hQpk := hQ _ (isValidPK_oprfPK F d includePK k)
  let cdhRun := oprfCDHRun F d n (outLen n) (F.encode d (b • F.generator d))
    (adversary (n, d, oprfPK F d includePK k))
  let guessProb (st : OPRFCDHState) : ℝ≥0∞ :=
    ((ProbComp.eval (ProbComp.sampleModIndex n st.cH'.length)).bind fun idx =>
      PMF.pure (decide (extractOPRFCDH F d st idx =
        F.encode d ((k * b) • F.generator d)))) true
  rw [← runWith_cdhRun_map_eq_idealElem, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply,
    oprfToCDHWord_eval_eq F d includePK outLen adversary n (k := k) hb]
  refine (tsum_le_tsum (g := fun z => (Q : ℝ≥0∞) * (cdhRun z * guessProb z.2) +
      cdhRun z * ((Q : ℝ≥0∞) / 2 ^ n)) fun z => ?_).trans (le_of_eq ?_)
  · by_cases hwin : oprfElemWin F d k (fun x => (z.2.cH.lookup x).map fun r : ℕ =>
        ((r : ZMod (F.order d)) * b) • F.generator d) (RandomOracle.ofList z.2.cH')
    · by_cases hsupp : z ∈ cdhRun.support
      · rw [Set.indicator_of_mem hwin]
        have hpb := oprfCDHState_point_bound F d outLen adversary n k b _ hQpk z hsupp hwin
        exact (mul_one (cdhRun z)).symm.trans_le
          ((mul_le_mul_of_nonneg_left hpb zero_le).trans_eq
            (by rw [mul_add, ← mul_assoc, mul_comm (cdhRun z) (Q : ℝ≥0∞), mul_assoc]))
      · rw [Set.indicator_of_mem hwin, (PMF.apply_eq_zero_iff _ _).mpr hsupp]
        exact zero_le
    · simp [Set.indicator_of_notMem, hwin]
  · rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem closeTo_oprfPRF_real_unif {Q : ℕ}
    (hQ : ∀ pk, IsValidPK F d pk → (adversary (n, d, pk)).IsQueryBounded Q) :
    CloseTo
      ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun kExp =>
        let pk := if includePK then F.smul (d, kExp, F.encode d (F.generator d)) else []
        (ProbComp.eval (((adversary (n, d, pk)).runState fun q =>
          oprfPRFRealHandler F n d (outLen n) kExp q).run ([], []))).map Prod.fst)
      ((unifExp F d).bind fun k =>
        (ProbOracleComp.runWith (oprfRealElemHandler F d k (outLen n) (oprfElemUnifDist F d))
          (adversary (n, d, oprfPK F d includePK k)) (emptyC, emptyC)).map Prod.fst)
      ((F.order d : ℝ≥0∞)⁻¹ + ((Q + 1 : ℕ) : ℝ≥0∞) / 2 ^ n) := by
  simp_rw [oprf_pk_eq, runWith_realList_eq_realElem]
  have h1 := CloseTo.bind (closeTo_unifExp_sampleNonzeroExp F d n).symm fun k _ =>
    closeTo_oprfRealElem_runWith (k := k) (outLen n) (closeTo_oprfElemUnif_samp F d n).symm
      (hQ _ (isValidPK_oprfPK F d includePK k))
  simp only [PMF.bind_map, Function.comp_def] at h1
  exact h1.mono (le_of_eq (by
    simp only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    ring))

private theorem closeTo_oprfPRF_unif_ideal {Q : ℕ}
    (hQ : ∀ pk, IsValidPK F d pk → (adversary (n, d, pk)).IsQueryBounded Q) :
    CloseTo
      ((unifExp F d).bind fun k =>
        (ProbOracleComp.runWith (oprfIdealElemHandler F d (outLen n) (oprfElemUnifDist F d))
          (adversary (n, d, oprfPK F d includePK k)) (emptyC, emptyC, emptyC)).map Prod.fst)
      ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun kExp =>
        let pk := if includePK then F.smul (d, kExp, F.encode d (F.generator d)) else []
        (ProbComp.eval (((adversary (n, d, pk)).runState fun q =>
          oprfPRFIdealHandler F n d (outLen n) q).run ([], [], []))).map Prod.fst)
      ((F.order d : ℝ≥0∞)⁻¹ + ((Q + 1 : ℕ) : ℝ≥0∞) / 2 ^ n) := by
  simp_rw [oprf_pk_eq, runWith_idealList_eq_idealElem]
  have h1 := CloseTo.bind (closeTo_unifExp_sampleNonzeroExp F d n) fun k _ =>
    (closeTo_oprfIdealElem_runWith (outLen n) (closeTo_oprfElemUnif_samp F d n)
      (hQ _ (isValidPK_oprfPK F d includePK k))).map Prod.fst
  simp only [PMF.bind_map, Function.comp_def] at h1
  exact h1.mono (le_of_eq (by
    simp only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    ring))

private theorem oprfElemWin_prob_le_cdh (k : ZMod (F.order d)) {Q : ℕ}
    (hQ : ∀ pk, IsValidPK F d pk → (adversary (n, d, pk)).IsQueryBounded Q) :
    (ProbOracleComp.runWith (oprfIdealElemHandler F d (outLen n) (oprfElemUnifDist F d))
      (adversary (n, d, oprfPK F d includePK k)) (emptyC, emptyC, emptyC)).toOuterMeasure
        {x | oprfElemWin F d k x.2.1 x.2.2.1} ≤
      ((2 * Q : ℕ) : ℝ≥0∞) / 2 ^ n + ((Q + 1 : ℕ) : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ +
        (Q : ℝ≥0∞) * ∑' b : ZMod (F.order d), unifExp F d b *
          oprfCDHWinProb F d includePK outLen adversary n k b := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let μ := ProbOracleComp.runWith (oprfIdealElemHandler F d (outLen n) (oprfElemUnifDist F d))
    (adversary (n, d, oprfPK F d includePK k)) (emptyC, emptyC, emptyC)
  let S : Set (Bool × ElemCache F d × BitsCache × BitsCache) :=
    {x | oprfElemWin F d k x.2.1 x.2.2.1}
  let err : ℝ≥0∞ := 2 * (Q : ℝ≥0∞) / 2 ^ n + (Q : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹
  have hpt : ∀ b : ZMod (F.order d), b ≠ 0 → μ.toOuterMeasure S ≤
      (Q : ℝ≥0∞) * oprfCDHWinProb F d includePK outLen adversary n k b + err := fun b hb => by
    have hclose := closeTo_oprfIdealElem_runWith (outLen n) (closeTo_oprfElemUnif_cdhDist F d n hb)
      (hQ _ (isValidPK_oprfPK F d includePK k)) S
    have hcdh := oprfCDHState_win_bound F d includePK outLen adversary n (k := k) hb hQ
    refine hclose.trans ((add_le_add hcdh le_rfl).trans (le_of_eq ?_))
    dsimp only [err]
    simp only [div_eq_mul_inv]
    ring
  have h0 : ∑' b : ZMod (F.order d), unifExp F d b * (if b = 0 then (1 : ℝ≥0∞) else 0) =
      (F.order d : ℝ≥0∞)⁻¹ := by
    rw [tsum_eq_single (0 : ZMod (F.order d)) (fun b hb => by simp [hb])]
    simp [unifExp, PMF.uniformOfFintype_apply, ZMod.card]
  calc μ.toOuterMeasure S
      = ∑' b : ZMod (F.order d), unifExp F d b * μ.toOuterMeasure S := by
        rw [ENNReal.tsum_mul_right, (unifExp F d).tsum_coe, one_mul]
    _ ≤ ∑' b : ZMod (F.order d), (unifExp F d b * (if b = 0 then (1 : ℝ≥0∞) else 0) +
          ((Q : ℝ≥0∞) * (unifExp F d b * oprfCDHWinProb F d includePK outLen adversary n k b) +
            unifExp F d b * err)) := by
        refine tsum_le_tsum fun b => ?_
        by_cases hb : b = 0
        · simp only [hb, ↓reduceIte, mul_one]
          exact (mul_le_of_le_one_right zero_le (PMF.toOuterMeasure_le_one μ S)).trans le_self_add
        · simp only [hb, ↓reduceIte, mul_zero, zero_add]
          exact (mul_le_mul_of_nonneg_left (hpt b hb) zero_le).trans_eq
            (by rw [mul_add, mul_left_comm])
    _ = _ := by
        simp only [tsum_add, h0, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
          (unifExp F d).tsum_coe, one_mul, err]
        push_cast
        ring

private theorem closeTo_oprfPRF_unif_mid {Q : ℕ}
    (hQ : ∀ pk, IsValidPK F d pk → (adversary (n, d, pk)).IsQueryBounded Q) :
    CloseTo
      ((unifExp F d).bind fun k =>
        (ProbOracleComp.runWith (oprfRealElemHandler F d k (outLen n) (oprfElemUnifDist F d))
          (adversary (n, d, oprfPK F d includePK k)) (emptyC, emptyC)).map Prod.fst)
      ((unifExp F d).bind fun k =>
        (ProbOracleComp.runWith (oprfIdealElemHandler F d (outLen n) (oprfElemUnifDist F d))
          (adversary (n, d, oprfPK F d includePK k)) (emptyC, emptyC, emptyC)).map Prod.fst)
      (((2 * Q : ℕ) : ℝ≥0∞) / 2 ^ n + ((Q + 1 : ℕ) : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ +
        (Q : ℝ≥0∞) * oprfExpCDHWin F d includePK outLen adversary n) := by
  refine (CloseTo.bind_right_tsum (unifExp F d)
    (err := fun k => ((2 * Q : ℕ) : ℝ≥0∞) / 2 ^ n + ((Q + 1 : ℕ) : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ +
      (Q : ℝ≥0∞) * ∑' b : ZMod (F.order d), unifExp F d b *
        oprfCDHWinProb F d includePK outLen adversary n k b) fun k _ => ?_).mono (le_of_eq ?_)
  · let prog := adversary (n, d, oprfPK F d includePK k)
    have hmap := runWith_coupledIdeal_map_eq_idealElem F d k (outLen n) prog
    have hbad_le : (ProbOracleComp.runWith (oprfCoupledIdealHandler F d k (outLen n)) prog
        (emptyC, emptyC, emptyC, false)).toOuterMeasure {x | x.2.2.2.2 = true} ≤
        (ProbOracleComp.runWith (oprfIdealElemHandler F d (outLen n) (oprfElemUnifDist F d)) prog
          (emptyC, emptyC, emptyC)).toOuterMeasure {x | oprfElemWin F d k x.2.1 x.2.2.1} := by
      rw [← hmap, PMF.toOuterMeasure_map_apply]
      exact PMF.toOuterMeasure_mono _ fun x ⟨hbad, hx⟩ =>
        oprfCoupledIdeal_bad_imp_win F d k (outLen n) _ x hx hbad
    have hc := (closeTo_coupledIdeal_coupledReal F d k (outLen n) prog).symm.map Prod.fst
    rw [runWith_coupledReal_eq_realElem,
      show (ProbOracleComp.runWith (oprfCoupledIdealHandler F d k (outLen n)) prog
        (emptyC, emptyC, emptyC, false)).map Prod.fst = _ from by
        simpa [pmf_norm] using congrArg (PMF.map Prod.fst) hmap] at hc
    exact hc.mono (hbad_le.trans (oprfElemWin_prob_le_cdh F d includePK outLen adversary n k hQ))
  · simp_rw [mul_add]
    simp only [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, oprfExpCDHWin]
    congr 2
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun a => mul_left_comm _ _ _

end Reduction

private theorem oprfWordPRF_query_bound {F : PrimeOrderGroupFamily} {Bdesc : ℕ → ℕ}
    (hBdesc : PolynomiallyBounded Bdesc)
    {adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp Bool}
    (hA : IsOraclePPTOn (encOPRFPRFInput F) encBool adversary) :
    ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ (n : ℕ) (d : F.Desc),
      (F.encDesc d).length ≤ Bdesc n → ∀ pk,
        IsValidPK F d pk → (adversary (n, d, pk)).IsQueryBounded (Q n) := by
  obtain ⟨cd, kd, hdesc_le⟩ := polynomiallyBounded_iff_le.mp hBdesc
  obtain ⟨ce, ke, henc_le⟩ := F.exists_length_encode_le
  obtain ⟨ca, da, hQ_raw⟩ := hA.query_bounds
  let Ld (n : ℕ) : ℕ := cd * (n + 1) ^ kd
  let B (n : ℕ) : ℕ := ce * (Ld n + 1) ^ ke
  let Q (n : ℕ) : ℕ := ca * (2 * n + 4 * Ld n + 4 * B n + 8) ^ da
  refine ⟨Q, by dsimp only [Q, B, Ld]; fun_prop, fun n d hd pk hpk => ?_⟩
  have hdesc_n : (F.encDesc d).length ≤ Ld n := hd.trans (hdesc_le n)
  have hpk_le : pk.length ≤ B n := by
    rcases hpk with rfl | ⟨x, rfl⟩
    · simp
    · exact (henc_le d x).trans (by dsimp only [B, Ld]; gcongr)
  have hlen : (encOPRFPRFInput F (n, d, pk)).length + 1 ≤
      2 * n + 4 * Ld n + 4 * B n + 8 := by enc_len [encOPRFPRFInput]
  exact (hQ_raw (n, d, pk)).1.mono (by dsimp only [Q]; gcongr)

end Hybrid

/-! ### Concrete single-parameter bounds and asymptotic recovery -/

/-- Concrete single-parameter OPRF ROM pseudorandomness error surface:
`(4 * Q + 2) / 2 ^ n + (Q + 3) * invOrder + Q * cdhProb`. -/
@[expose] noncomputable def oprfPRFConcreteError (Q n : ℕ) (invOrder cdhProb : ℝ≥0) : ℝ≥0 :=
  ((4 * Q + 2 : ℕ) : ℝ≥0) / 2 ^ n + ((Q + 3 : ℕ) : ℝ≥0) * invOrder + (Q : ℝ≥0) * cdhProb

/-- Monotonicity of `oprfPRFConcreteError` in the query budget, inverse group order, and CDH
success probability. -/
theorem oprfPRFConcreteError_mono {Q₁ Q₂ n : ℕ} {inv₁ inv₂ cdh₁ cdh₂ : ℝ≥0}
    (hQ : Q₁ ≤ Q₂) (hinv : inv₁ ≤ inv₂) (hcdh : cdh₁ ≤ cdh₂) :
    oprfPRFConcreteError Q₁ n inv₁ cdh₁ ≤ oprfPRFConcreteError Q₂ n inv₂ cdh₂ := by
  dsimp only [oprfPRFConcreteError]
  gcongr

/-- Concrete `< 1` parameter-regime certificate for `oprfPRFConcreteError`: whenever
`4 * (4 * Q + 2) ≤ 2 ^ n`, `4 * (Q + 3) * invOrder ≤ 1`, and `2 * Q * cdhProb < 1`, the concrete
OPRF advantage bound is strictly below `1`. -/
theorem oprfPRFConcreteError_lt_one {Q n : ℕ} {invOrder cdhProb : ℝ≥0}
    (hn : 4 * (4 * Q + 2) ≤ 2 ^ n)
    (hord : 4 * ((Q + 3 : ℕ) : ℝ≥0) * invOrder ≤ 1)
    (hcdh : 2 * (Q : ℝ≥0) * cdhProb < 1) :
    oprfPRFConcreteError Q n invOrder cdhProb < 1 := by
  rw [← NNReal.coe_lt_coe]
  dsimp only [oprfPRFConcreteError]
  have h1 : ((4 * Q + 2 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by omega : (4 * Q + 2) * 4 ≤ 1 * 2 ^ n)
  have h2 : ((Q + 3 : ℕ) : ℝ) * (invOrder : ℝ) ≤ 1 / 4 := by
    cast_linarith [hord]
  have h3 : (Q : ℝ) * (cdhProb : ℝ) < 1 / 2 := by
    cast_linarith [hcdh]
  simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
    NNReal.coe_ofNat, NNReal.coe_one]
  linarith

/-- **Concrete single-parameter CDH-to-non-interactive-ROM-PRF advantage bound** for
`F'(k, x) = H'(x, k • H(x))` ([BonehShoup2023], §11.6.3, eq. (11.21) and §11.8, Exercise 11.3,
p. 458): applies to EVERY `PrimeOrderGroupFamily`, EVERY `setup` (including fixed single-curve
suites such as P-256, P-384, Ristretto255, and BLS12-381 G1), EVERY `includePK` (without or with
published public key `u = k • g`), and EVERY `outLen` (including constant RFC 9497 output lengths).
For any distinguisher making at most `Q` `OPRFOp` queries on valid inputs `(n, d, pk)` for
`d ∈ (setup n).support`, its non-interactive PRF advantage is bounded by `oprfPRFConcreteError`.
Interactive blind evaluation (`v ↦ k • v`) and OMDH-based malicious-receiver `OPRF1`/`OPRF2`
protocol security are out of scope. -/
theorem advantage_oprfPRFWord_le (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (includePK : Bool) (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp Bool) (n Q : ℕ)
    (hQ : ∀ d ∈ (setup n).support, ∀ pk,
      (pk = [] ∨ ∃ x : F.Carrier d, pk = F.encode d x) →
        (adversary (n, d, pk)).IsQueryBounded Q) :
    Game.advantage (oprfPRFWordRealGame F setup includePK outLen adversary n)
        (oprfPRFWordIdealGame F setup includePK outLen adversary n) ≤
      oprfPRFConcreteError Q n (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal
        (Game.succProbability (F.cdhWordGame setup
          (oprfToCDHWord F includePK outLen adversary) n)) := by
  rw [← ENNReal.coe_le_coe, ← Game.closeTo_iff_coe_advantage_le]
  have hcdh_true : (Game.succProbability (F.cdhWordGame setup
      (oprfToCDHWord F includePK outLen adversary) n) : ℝ≥0∞) =
      ∑' d : F.Desc, setup n d * oprfExpCDHWin F d includePK outLen adversary n := by
    rw [Game.coe_succProbability_ennreal]
    simp [PrimeOrderGroupFamily.cdhWordGame, Game.withSetup, ProbComp.eval_bind,
      ProbComp.eval_uniform, PMF.bind_apply, PMF.map_apply, oprfExpCDHWin, oprfCDHWinProb,
      unifExp]
  have hinv_eq : ((∑' d : F.Desc, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal : ℝ≥0∞) =
      ∑' d : F.Desc, setup n d * (F.order d : ℝ≥0∞)⁻¹ :=
    ENNReal.coe_toNNReal (F.expected_inv_order_ne_top (setup n))
  simp only [oprfPRFWordRealGame, oprfPRFWordIdealGame, oprfKeyGenWord, Game.withSetup, pmf_norm]
  refine (CloseTo.bind_right_tsum (setup n)
    (err := fun d => ((4 * Q + 2 : ℕ) : ℝ≥0∞) / 2 ^ n +
      ((Q + 3 : ℕ) : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ +
      (Q : ℝ≥0∞) * oprfExpCDHWin F d includePK outLen adversary n) fun d hd => ?_).mono
    (le_of_eq ?_)
  · game_trans using
      [closeTo_oprfPRF_real_unif F d includePK outLen adversary n (hQ d hd),
       closeTo_oprfPRF_unif_mid F d includePK outLen adversary n (hQ d hd),
       closeTo_oprfPRF_unif_ideal F d includePK outLen adversary n (hQ d hd)]
    refine le_of_eq ?_
    simp only [div_eq_mul_inv]
    push_cast
    ring
  · simp_rw [mul_add]
    rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, (setup n).tsum_coe, one_mul]
    simp_rw [mul_left_comm ((setup n) _)]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← hcdh_true, ← hinv_eq]
    dsimp only [oprfPRFConcreteError]
    push_cast [ENNReal.coe_div (pow_ne_zero n two_ne_zero)]
    rfl

/-- **Word-level CDH implies standalone non-interactive ROM PRF security of `F'(k, x)`**
([BonehShoup2023], §11.6.3, eq. (11.21) and §11.8, Exercise 11.3, p. 458): every uniform strict
oracle-PPT distinguisher against the standalone non-interactive ROM PRF
`F'(k, x) = H'(x, k • H(x))` with published public key (`includePK = true`) or without published
public key (`includePK = false`, still keyed by `kp.secretKey`) has negligible advantage under
`WordCDH`, whenever `outLen` is polynomial-time computable in unary and `setup` outputs group
descriptions of polynomially bounded length.

**Model and asymptotic scope:** `OPRFWordPRF` covers only non-interactive `.hashIn`/`.hashOut`/
`.eval` queries; interactive blind evaluation (`v ↦ k • v`), `k • H(x)` receiver-view exposure,
and OMDH-based malicious-receiver `OPRF1`/`OPRF2` protocol security are out of scope. Both
`F.WordCDH setup` and `OPRFWordPRF F setup includePK outLen` require negligible expected inverse
group order (and are provably `False` on fixed single-curve families such as P-256, P-384,
Ristretto255, and BLS12-381 G1; see `not_oprfWordPRF_of_order_le`). On fixed concrete curves, use
the explicit concrete bound `advantage_oprfPRFWord_le` together with `oprfPRFConcreteError_lt_one`
(and `DecodablePrimeOrderGroupFamily.succProbability_cdhWordGame_le_cdhGame` for typed CDH). -/
theorem WordCDH.oprfWordPRF {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {includePK : Bool} {outLen : ℕ → ℕ}
    (hCDH : F.WordCDH setup)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hdesc : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    OPRFWordPRF F setup includePK outLen := by
  intro adversary hA
  obtain ⟨c, k, hdesc_le⟩ := hdesc
  obtain ⟨Q, hQ_poly, hQ_bound⟩ := oprfWordPRF_query_bound
    (PolynomiallyBounded.of_forall_le c k fun _ => le_rfl) hA
  have hcdh_red := hCDH (oprfToCDHWord F includePK outLen adversary)
    (isPPTOn_oprfToCDHWord hout hA)
  have hinv_neg := hCDH.cdh.negligible_expected_inv_order
  have hle : ∀ n, Game.advantage (oprfPRFWordRealGame F setup includePK outLen adversary n)
      (oprfPRFWordIdealGame F setup includePK outLen adversary n) ≤
      (((4 * Q n + 2 : ℕ) : ℝ≥0) / 2 ^ n) +
        ((Q n + 3 : ℕ) : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        (Q n : ℝ≥0) * Game.succProbability (F.cdhWordGame setup
          (oprfToCDHWord F includePK outLen adversary) n) := fun n =>
    advantage_oprfPRFWord_le F setup includePK outLen adversary n (Q n)
      (fun d hd pk hpk => hQ_bound n d (hdesc_le n d hd) pk hpk)
  negligible using hle

/-- **Typed CDH implies standalone non-interactive ROM PRF security of `F'(k, x)`** for every
`DecodablePrimeOrderGroupFamily` ([BonehShoup2023], §11.6.3, eq. (11.21) and §11.8, Exercise 11.3,
p. 458): derived directly from `WordCDH.oprfWordPRF` via `cdh_iff_encoded`.

**Model and asymptotic scope:** Covers standalone non-interactive ROM PRF security without
(`includePK = false`) or with (`includePK = true`) published public key (excluding interactive
blind-evaluation oracles, `k • H(x)` exposure, and OMDH malicious-receiver `OPRF1`/`OPRF2`
protocol security). Applies to growing-order families satisfying `F.toPrimeOrderGroupFamily.CDH
setup`; on fixed concrete curves, use the explicit concrete bound `advantage_oprfPRFWord_le`
together with `F.succProbability_cdhWordGame_le_cdhGame` and `oprfPRFConcreteError_lt_one`. -/
theorem CDH.oprfWordPRF {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {includePK : Bool} {outLen : ℕ → ℕ}
    (hCDH : F.toPrimeOrderGroupFamily.CDH setup)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hdesc : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    OPRFWordPRF F.toPrimeOrderGroupFamily setup includePK outLen :=
  WordCDH.oprfWordPRF ((F.cdh_iff_encoded setup).mp hCDH) hout hdesc

/-! ### Inverse-order sharpness and fixed-curve asymptotic impossibility -/

/-- Two-query uniform strict oracle-PPT distinguisher against `OPRFWordPRF`: queries
`t ← take (outLen n) <$> H'([], F.encode d 0)` and `y ← take (outLen n) <$> eval([])`, and outputs
`y == t`. Whenever `H([])` hits the identity `0` (occurring with probability `≈ (F.order d)⁻¹`),
`k • H([]) = 0` for every key `k` (even nonzero keys), causing `y = t` with probability `1`. -/
@[expose] noncomputable def oprfIdentityHashDistinguisher (F : PrimeOrderGroupFamily)
    (outLen : ℕ → ℕ) : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp Bool
  | (n, d, pk) => do
    let (p, t) ← (fun t => ((n, d, pk), t)) <$> (List.take (outLen n) <$>
      ProbOracleComp.query (OPRFOp.hashOut, encProd encBits encBits ([], F.encode d 0)))
    let (t, y) ← (fun y => (t, y)) <$> (List.take (outLen p.1) <$>
      ProbOracleComp.query (OPRFOp.eval, []))
    pure (y == t)

/-- `oprfIdentityHashDistinguisher F outLen` is uniform strict oracle-PPT whenever `outLen` is
computable in unary polynomial time. -/
theorem isOraclePPTOn_oprfIdentityHashDistinguisher (F : PrimeOrderGroupFamily) {outLen : ℕ → ℕ}
    (hout : ComputableInPolyTime outLen encUnary encUnary) :
    IsOraclePPTOn (encOPRFPRFInput F) encBool (oprfIdentityHashDistinguisher F outLen) := by
  have hzero : ComputableInPolyTime (fun p : ℕ × F.Desc × List Bool => F.encode p.2.1 0)
      (encOPRFPRFInput F) encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_zero (by realize_ppt)
  have hreq₁ : ComputableInPolyTime
      (fun p : ℕ × F.Desc × List Bool => encProd encBits encBits ([], F.encode p.2.1 0))
      (encOPRFPRFInput F) encBits := by realize_ppt
  have hq₁ : IsOraclePPTOn (encOPRFPRFInput F) encBits
      (fun p : ℕ × F.Desc × List Bool => List.take (outLen p.1) <$>
        ProbOracleComp.query (OPRFOp.hashOut, encProd encBits encBits ([], F.encode p.2.1 0))) :=
    IsOraclePPTOn.query_take OPRFOp.hashOut hreq₁ (hout.comp (by realize_ppt))
  have hq₂ : IsOraclePPTOn (encProd (encOPRFPRFInput F) encBits) encBits
      (fun q : (ℕ × F.Desc × List Bool) × List Bool => List.take (outLen q.1.1) <$>
        ProbOracleComp.query (OPRFOp.eval, [])) :=
    IsOraclePPTOn.query_take OPRFOp.eval (by realize_ppt) (hout.comp (by realize_ppt))
  have hret : IsOraclePPTOn (encProd encBits encBits) encBool
      (fun p : List Bool × List Bool => (pure (p.2 == p.1) : FunctionOracleComp OPRFOp Bool)) :=
    (by realize_ppt : ComputableInPolyTime (fun p : List Bool × List Bool => p.2 == p.1)
      (encProd encBits encBits) encBool).isOraclePPTOn
  exact hq₁.keep_input.bind ((hq₂.pair' (by realize_ppt)).bind hret)

section Sharpness

private theorem uniformList_beq_prob (m : ℕ) (t : List Bool) (ht : t.length = m) :
    ((BitString.uniformList m).bind fun y => PMF.pure (y == t)) true = ((2 : ℝ≥0∞) ^ m)⁻¹ := by
  rw [PMF.bind_apply, tsum_eq_single t]
  · simp [BitString.uniformList_apply, ht]
  · intro y hy
    simp [beq_false_of_ne hy]

private theorem eval_ideal_identityHashDistinguisher (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (outLen : ℕ → ℕ) (pk : List Bool) :
    (ProbComp.eval (Prod.fst <$> ((oprfIdentityHashDistinguisher F outLen (n, d, pk)).runState
      fun q => oprfPRFIdealHandler F n d (outLen n) q).run ([], [], []))) true =
      ((2 : ℝ≥0∞) ^ (outLen n))⁻¹ := by
  simp only [oprfIdentityHashDistinguisher, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_map, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_map, StateT.run_pure]
  simp only [StateT.run, oprfPRFIdealHandler, memoize, List.lookup, BitString.eval_sampleList,
    pmf_norm, PMF.bind_apply]
  refine (tsum_congr fun t => ?_).trans (by
    rw [ENNReal.tsum_mul_right, (BitString.uniformList (outLen n)).tsum_coe, one_mul])
  by_cases ht : t.length = outLen n
  · rw [← uniformList_beq_prob (outLen n) t ht, PMF.bind_apply]
    refine congrArg _ (tsum_congr fun y => ?_)
    by_cases hy : y.length = outLen n
    · rw [List.take_of_length_le ht.le, List.take_of_length_le hy.le]
    · simp [BitString.uniformList_apply, hy]
  · simp [BitString.uniformList_apply, ht]

private theorem eval_real_identityHashDistinguisher_eq (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (outLen : ℕ → ℕ) (k : ℕ) (pk : List Bool) :
    ProbComp.eval (Prod.fst <$> ((oprfIdentityHashDistinguisher F outLen (n, d, pk)).runState
      fun q => oprfPRFRealHandler F n d (outLen n) k q).run ([], [])) =
    (BitString.uniformList (outLen n)).bind fun t =>
      (ProbComp.eval (F.sampleExp n d)).bind fun e =>
        if F.smul (d, k, F.smul (d, e, F.encode d (F.generator d))) = F.encode d 0 then
          PMF.pure true
        else (BitString.uniformList (outLen n)).bind fun y => PMF.pure (y == t) := by
  simp only [oprfIdentityHashDistinguisher, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_map, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_map, StateT.run_pure]
  simp only [StateT.run, oprfPRFRealHandler, oprfSampleGroupWord, memoize, List.lookup,
    BitString.eval_sampleList, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun t ht =>
    Probability.PMF.bind_congr_on_support _ _ _ fun e _ => ?_
  by_cases hsm : F.smul (d, k, F.smul (d, e, F.encode d (F.generator d))) = F.encode d 0
  · simp [hsm]
  · have hne : encProd encBits encBits ([],
        F.smul (d, k, F.smul (d, e, F.encode d (F.generator d)))) ≠
        encProd encBits encBits ([], F.encode d 0) :=
      mt (fun h => congrArg Prod.snd ((encProd encBits encBits).injective h)) hsm
    simp only [hsm, ↓reduceIte, beq_false_of_ne hne, BitString.eval_sampleList, pmf_norm]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun y hy => by
      rw [List.take_of_length_le (BitString.mem_support_uniformList_iff.mp ht).le,
        List.take_of_length_le (BitString.mem_support_uniformList_iff.mp hy).le]

private theorem eval_real_identityHashDistinguisher_ge (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (outLen : ℕ → ℕ) (k : ℕ) (pk : List Bool) (hout1 : 1 ≤ outLen n) :
    2 * ((2 : ℝ≥0∞) ^ (outLen n))⁻¹ + (F.order d : ℝ≥0∞)⁻¹ ≤
      2 * (ProbComp.eval (Prod.fst <$> ((oprfIdentityHashDistinguisher F outLen (n, d, pk)).runState
        fun q => oprfPRFRealHandler F n d (outLen n) k q).run ([], []))) true := by
  let r : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ (outLen n))⁻¹
  let μ := ProbComp.eval (F.sampleExp n d)
  have h2r : 2 * r ≤ 1 := (mul_le_mul_right (ENNReal.inv_le_inv.mpr (by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) hout1)) 2).trans
    (ENNReal.mul_inv_le_one 2)
  rw [eval_real_identityHashDistinguisher_eq, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  calc 2 * r + (F.order d : ℝ≥0∞)⁻¹
      ≤ ∑' t, BitString.uniformList (outLen n) t * (2 * r + μ 0) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          exact add_le_add le_rfl (F.inv_order_le_sampleExp_zero n d)
    _ ≤ _ := tsum_le_tsum fun t => by
          by_cases ht : t.length = outLen n
          · rw [mul_left_comm (2 : ℝ≥0∞)]
            gcongr
            rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
            calc 2 * r + μ 0 = ∑' e, (μ e * (2 * r) + if e = 0 then μ 0 else 0) := by
                    rw [tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul, tsum_ite_eq]
              _ ≤ _ := tsum_le_tsum fun e => by
                    rcases eq_or_ne e 0 with rfl | he
                    · simp only [↓reduceIte, F.smul_encode, Nat.cast_zero, zero_smul, smul_zero,
                        PMF.pure_apply_self, mul_one, ← mul_add_one]
                      exact (mul_le_mul_of_nonneg_left (add_le_add h2r le_rfl) zero_le).trans_eq
                        (by ring)
                    · simp only [he, ↓reduceIte, add_zero, mul_left_comm (2 : ℝ≥0∞)]
                      gcongr
                      split_ifs
                      · simpa only [PMF.pure_apply_self] using ENNReal.inv_le_one.mpr
                          (by exact_mod_cast Nat.one_le_pow (outLen n) 2 (by decide))
                      · exact (uniformList_beq_prob (outLen n) t ht).ge
          · simp [BitString.uniformList_apply, ht]

end Sharpness

/-- **Inverse-order sharpness of `OPRFWordPRF`**: whenever `1 ≤ outLen n`, the 2-query strict
oracle-PPT distinguisher `oprfIdentityHashDistinguisher F outLen` achieves advantage at least half
the expected inverse group order. -/
theorem expected_inv_order_le_two_mul_advantage_oprfPRFWord (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (includePK : Bool) (outLen : ℕ → ℕ) (n : ℕ)
    (hout1 : 1 ≤ outLen n) :
    (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      2 * Game.advantage
        (oprfPRFWordRealGame F setup includePK outLen
          (oprfIdentityHashDistinguisher F outLen) n)
        (oprfPRFWordIdealGame F setup includePK outLen
          (oprfIdentityHashDistinguisher F outLen) n) := by
  refine F.expected_inv_order_le_mul_advantage_bind (setup n) _ _ 2 fun d _ => ?_
  simp only [ENNReal.coe_ofNat, ProbComp.eval_bind, PMF.bind_apply,
    eval_ideal_identityHashDistinguisher, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
    ← ENNReal.tsum_mul_left]
  calc 2 * ((2 : ℝ≥0∞) ^ (outLen n))⁻¹ + (F.order d : ℝ≥0∞)⁻¹
      = ∑' kp, (ProbComp.eval (oprfKeyGenWord F n d)) kp *
          (2 * ((2 : ℝ≥0∞) ^ (outLen n))⁻¹ + (F.order d : ℝ≥0∞)⁻¹) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := tsum_le_tsum fun kp => by
        rw [mul_left_comm (2 : ℝ≥0∞)]
        exact mul_le_mul_of_nonneg_left
          (eval_real_identityHashDistinguisher_ge F n d outLen kp.secretKey _ hout1) zero_le

/-- Whenever every supported group in `(setup n).support` has order at most `M` and
`1 ≤ outLen n`, `oprfIdentityHashDistinguisher F outLen` achieves advantage at least `(2 * M)⁻¹`. -/
theorem inv_two_mul_order_le_advantage_oprfPRFWord (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (includePK : Bool) (outLen : ℕ → ℕ) {n M : ℕ}
    (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) (hout1 : 1 ≤ outLen n) :
    ((2 * M : ℕ) : ℝ≥0)⁻¹ ≤
      Game.advantage
        (oprfPRFWordRealGame F setup includePK outLen
          (oprfIdentityHashDistinguisher F outLen) n)
        (oprfPRFWordIdealGame F setup includePK outLen
          (oprfIdentityHashDistinguisher F outLen) n) := by
  have hMpos : 0 < M := by
    obtain ⟨d, hd⟩ := (setup n).support_nonempty
    exact (F.prime_order d).pos.trans_le (hM d hd)
  have h2 := expected_inv_order_le_two_mul_advantage_oprfPRFWord F setup includePK outLen n hout1
  have hinv_enn : (M : ℝ≥0∞)⁻¹ ≤ ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ := by
    calc (M : ℝ≥0∞)⁻¹ = ∑' d, setup n d * (M : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.tsum_mul_right, (setup n).tsum_coe, one_mul]
      _ ≤ _ := tsum_le_tsum fun d => by
          by_cases hd : d ∈ (setup n).support
          · exact mul_le_mul_of_nonneg_left
              (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hM d hd))) zero_le
          · simp [(PMF.apply_eq_zero_iff _ _).mpr hd]
  have hinv_nn : (M : ℝ≥0)⁻¹ ≤ (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (F.expected_inv_order_ne_top (setup n)),
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr hMpos.ne'), ENNReal.coe_natCast]
    exact hinv_enn
  have hmul : (2 : ℝ≥0) * ((2 * M : ℕ) : ℝ≥0)⁻¹ = (M : ℝ≥0)⁻¹ := by
    have hMne : (M : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
    push_cast
    field_simp
  exact le_of_mul_le_mul_left (hmul.le.trans (hinv_nn.trans h2)) (by positivity)

/-- **Bounded-order and fixed-curve asymptotic impossibility of `OPRFWordPRF`**: on any group
family and setup whose supported group orders are uniformly bounded by `M` (in particular, every
single-curve family such as P-256, P-384, Ristretto255, and BLS12-381 G1), `OPRFWordPRF` is
provably `False` for every `includePK` and every unary polytime `outLen` eventually `≥ 1`
(including constant RFC 9497 output lengths). -/
theorem not_oprfWordPRF_of_order_le (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (includePK : Bool) {outLen : ℕ → ℕ}
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hge1 : ∀ᶠ n in Filter.atTop, 1 ≤ outLen n)
    {M : ℕ} (hM : ∀ n, ∀ d ∈ (setup n).support, F.order d ≤ M) :
    ¬ OPRFWordPRF F setup includePK outLen := by
  intro hPRF
  have hMpos : 0 < M := by
    obtain ⟨d, hd⟩ := (setup 0).support_nonempty
    exact (F.prime_order d).pos.trans_le (hM 0 d hd)
  have hneg := hPRF (oprfIdentityHashDistinguisher F outLen)
    (isOraclePPTOn_oprfIdentityHashDistinguisher F hout)
  have hpos : (0 : ℝ≥0) < ((2 * M : ℕ) : ℝ≥0)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast Nat.mul_pos (by decide) hMpos)
  have hlt : ∀ᶠ n in Filter.atTop,
      Game.advantage
        (oprfPRFWordRealGame F setup includePK outLen
          (oprfIdentityHashDistinguisher F outLen) n)
        (oprfPRFWordIdealGame F setup includePK outLen
          (oprfIdentityHashDistinguisher F outLen) n) < ((2 * M : ℕ) : ℝ≥0)⁻¹ := by
    simpa only [pow_zero, one_mul] using (tendsto_order.mp (hneg 0)).2 _ hpos
  obtain ⟨n, h1, h2⟩ := (hlt.and (hge1.mono fun n h1 =>
    inv_two_mul_order_le_advantage_oprfPRFWord F setup includePK outLen (hM n) h1)).exists
  exact not_lt_of_ge h2 h1

/-! ### Deviating-sender `OPRF2` security in the random-oracle model -/

private theorem uniform_units_hit_queries_le (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (k : ZMod (F.order d)) (h : F.Carrier d) (xWord : List Bool) (queries : List (List Bool)) :
    (PMF.uniformOfFintype (ZMod (F.order d))ˣ).toOuterMeasure
      {ρ | encProd encBits encBits (xWord, F.encode d (k • h + ρ • F.generator d)) ∈ queries} ≤
      (queries.length : ℝ≥0∞) / (F.order d - 1 : ℕ) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  let g : (ZMod q)ˣ → List Bool := fun ρ =>
    encProd encBits encBits (xWord, F.encode d (k • h + ρ • F.generator d))
  have hginj : Function.Injective g := fun ρ₁ ρ₂ hρ =>
    Units.ext (F.smul_generator_injective d (by
      have h1 : F.encode d (k • h + ρ₁ • F.generator d) =
          F.encode d (k • h + ρ₂ • F.generator d) := by
        simpa [g] using congrArg dropDelimited hρ
      simpa only [Units.smul_def] using add_left_cancel (F.encode_injective d h1)))
  have hfilt : (Finset.univ.filter fun ρ : (ZMod q)ˣ => g ρ ∈ queries).card ≤ queries.length :=
    ((Finset.card_image_of_injective _ hginj).symm.trans_le (Finset.card_le_card fun w hw => by
      rcases Finset.mem_image.mp hw with ⟨_, hmem, rfl⟩
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hmem).2)).trans
      (List.toFinset_card_le queries)
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hsum : ∑ ρ : (ZMod q)ˣ,
        ({ρ : (ZMod q)ˣ | g ρ ∈ queries}).indicator (PMF.uniformOfFintype (ZMod q)ˣ) ρ =
      ∑ ρ : (ZMod q)ˣ, if g ρ ∈ queries then ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 :=
    Finset.sum_congr rfl fun ρ _ => by
      by_cases hmem : g ρ ∈ queries <;>
        simp [Set.indicator, hmem, PMF.uniformOfFintype_apply, ZMod.card_units_eq_totient,
          Nat.totient_prime Fact.out]
  rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]
  gcongr

/-- **Deviating-sender `OPRF2` adaptive oracle-hit bound** ([BonehShoup2023], §11.6.3 and
Remark 11.3, p. 456): over any `DecodablePrimeOrderGroupFamily`, for any arbitrary word-level
sender reply function `senderReply : List Bool → List Bool` (which may selectively answer honestly,
deviate within the subgroup, or emit malformed/non-subgroup words rejected by `oprfUnblind2Word`)
and any `vWord`-dependent query list `queries : List Bool → List (List Bool)` of length at most
`Q`, the probability that validated `oprfUnblind2Word` outputs a wrong unblinded word
`uWord ≠ F.encode d (k • h)` whose `H'` query `(xWord, uWord)` lands in `queries st.requestWord`
is at most `Q / (F.order d - 1) + 2 / 2 ^ n`. -/
theorem oprf2_deviating_sender_hit_le (F : DecodablePrimeOrderGroupFamily) (n Q : ℕ) (d : F.Desc)
    (k : ZMod (F.order d)) (h : F.Carrier d) (senderReply : List Bool → List Bool)
    (xWord : List Bool) (queries : List Bool → List (List Bool))
    (hQ : ∀ vWord, (queries vWord).length ≤ Q) :
    ((ProbComp.eval (oprfBlind2Word F n d (F.encode d h))).map
      (Option.map fun st =>
        (st.requestWord,
          oprfUnblind2Word F d (F.encode d (k • F.generator d)) st.blindExp st.maskExp
            (senderReply st.requestWord)))).toOuterMeasure
      {p | ∃ vWord uWord, p = some (vWord, some uWord) ∧
        uWord ≠ F.encode d (k • h) ∧
        encProd encBits encBits (xWord, uWord) ∈ queries vWord} ≤
      ((Q : ℝ≥0∞) / (F.order d - 1 : ℕ)) + ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let S : Set (Option (List Bool × Option (List Bool))) :=
    {p | ∃ vWord uWord, p = some (vWord, some uWord) ∧
      uWord ≠ F.encode d (k • h) ∧
      encProd encBits encBits (xWord, uWord) ∈ queries vWord}
  have hj := oprf2_deviating_sender_joint F n d k h senderReply S
  refine hj.trans (add_le_add ?_ le_rfl)
  rw [PMF.toOuterMeasure_bind_apply]
  refine (tsum_le_tsum fun τ => mul_le_mul_of_nonneg_left (a := (PMF.uniformOfFintype _) τ)
    (c := ((Q : ℝ≥0∞) / (F.order d - 1 : ℕ))) ?_ zero_le).trans_eq (by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  dsimp only
  rw [PMF.toOuterMeasure_map_apply]
  cases he : F.isElem (d, senderReply (F.encode d (τ • F.generator d)))
  · simp [S]
  · by_cases hhon :
        senderReply (F.encode d (τ • F.generator d)) = F.encode d (k • τ • F.generator d)
    · simp [S, hhon]
    · have hsub : (fun ρ : (ZMod (F.order d))ˣ =>
          some (F.encode d (τ • F.generator d),
            some (F.encode d (k • h + ρ • F.generator d)))) ⁻¹' S ⊆
          {ρ | encProd encBits encBits (xWord, F.encode d (k • h +
            ρ • F.generator d)) ∈ queries (F.encode d (τ • F.generator d))} := by
        intro ρ hρ
        rcases hρ with ⟨v', u', heq, _, hmem⟩
        cases heq
        exact hmem
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hhon]
      refine ((PMF.uniformOfFintype _).toOuterMeasure.mono hsub).trans
        ((uniform_units_hit_queries_le F d k h xWord
          (queries (F.encode d (τ • F.generator d)))).trans ?_)
      gcongr
      exact hQ (F.encode d (τ • F.generator d))

/-- **Deviating-sender `OPRF2` joint output randomness in the ROM** ([BonehShoup2023], §11.6.3 and
Remark 11.3, p. 456): over any `DecodablePrimeOrderGroupFamily`, for any arbitrary word-level
sender reply function `senderReply : List Bool → List Bool` applied directly to `st.requestWord`
and any `vWord`-adaptive prior `H'` cache `cache : List Bool → List (List Bool × List Bool)` of
length at most `Q`, the joint distribution of `(st.requestWord, evalOut)` from validated
`oprfUnblind2Word` and `RandomOracle.answer` is within statistical distance
`Q / (F.order d - 1) + 2 / 2 ^ n` of the ideal joint law over uniform `τ : ZMod (F.order d)`
(`v = τ • g`, `vWord = F.encode d v`) that aborts with `none` when `senderReply vWord` fails
`F.isElem`, evaluates `H'` at `(xWord, F.encode d (k • h))` when `senderReply vWord = F.encode d
(k • v)`, and draws fresh uniform `BitString.uniformList outLen` otherwise. -/
theorem closeTo_oprf2_deviating_sender_rom_eval (F : DecodablePrimeOrderGroupFamily)
    (n Q outLen : ℕ) (d : F.Desc) (k : ZMod (F.order d)) (h : F.Carrier d)
    (senderReply : List Bool → List Bool) (xWord : List Bool)
    (cache : List Bool → List (List Bool × List Bool))
    (hQ : ∀ vWord, (cache vWord).length ≤ Q) :
    CloseTo
      ((ProbComp.eval (oprfBlind2Word F n d (F.encode d h))).bind fun opt =>
        match opt with
        | none => PMF.pure none
        | some st =>
          match oprfUnblind2Word F d (F.encode d (k • F.generator d)) st.blindExp st.maskExp
              (senderReply st.requestWord) with
          | none => PMF.pure (some (st.requestWord, none))
          | some uWord =>
            (RandomOracle.answer (fun _ => BitString.uniformList outLen)
              (encProd encBits encBits (xWord, uWord))
              (RandomOracle.ofList (cache st.requestWord))).map
              (fun p => some (st.requestWord, some p.1)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ =>
        let v := τ • F.generator d
        let vWord := F.encode d v
        let wWord := senderReply vWord
        if !F.isElem (d, wWord) then
          PMF.pure (some (vWord, none))
        else if wWord = F.encode d (k • v) then
          (RandomOracle.answer (fun _ => BitString.uniformList outLen)
            (encProd encBits encBits (xWord, F.encode d (k • h)))
            (RandomOracle.ofList (cache vWord))).map
            (fun p => some (vWord, some p.1))
        else
          (BitString.uniformList outLen).map fun y => some (vWord, some y))
      (((Q : ℝ≥0∞) / (F.order d - 1 : ℕ)) + ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  let evalJoint : Option (List Bool × Option (List Bool)) →
      PMF (Option (List Bool × Option (List Bool)))
    | none => PMF.pure none
    | some (vWord, none) => PMF.pure (some (vWord, none))
    | some (vWord, some uWord) =>
      (RandomOracle.answer (fun _ => BitString.uniformList outLen)
        (encProd encBits encBits (xWord, uWord))
        (RandomOracle.ofList (cache vWord))).map fun p => some (vWord, some p.1)
  have hstep1 := (oprf2_deviating_sender_joint F n d k h senderReply).bind_left evalJoint
  rw [PMF.bind_map, PMF.bind_bind] at hstep1
  convert (hstep1.trans (CloseTo.bind_right (PMF.uniformOfFintype (ZMod (F.order d)))
    fun τ _ => ?_)).mono (le_of_eq (add_comm _ _)) using 1
  · refine congrArg (PMF.bind _) (funext fun opt => ?_)
    cases opt with
    | none => rfl
    | some st =>
      dsimp only [Function.comp_apply, Option.map_some]
      cases oprfUnblind2Word F d (F.encode d (k • F.generator d)) st.blindExp st.maskExp
          (senderReply st.requestWord) <;> rfl
  · dsimp only
    cases he : F.isElem (d, senderReply (F.encode d (τ • F.generator d)))
    · simp only [Bool.not_false, ↓reduceIte, PMF.bind_map, Function.comp_def, evalJoint,
        PMF.bind_const]
      exact (CloseTo.refl _).mono zero_le
    · by_cases hhon :
          senderReply (F.encode d (τ • F.generator d)) = F.encode d (k • τ • F.generator d)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hhon, PMF.bind_map,
          Function.comp_def, evalJoint, PMF.bind_const]
        exact (CloseTo.refl _).mono zero_le
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hhon, PMF.bind_map,
          Function.comp_def, evalJoint]
        let qs := (cache (F.encode d (τ • F.generator d))).map Prod.fst
        let qOf (ρ : (ZMod (F.order d))ˣ) := encProd encBits encBits
          (xWord, F.encode d (k • h + ρ • F.generator d))
        rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod (F.order d))ˣ)
          ((BitString.uniformList outLen).map fun y =>
            some (F.encode d (τ • F.generator d), some y))]
        refine (CloseTo.bind_right_tsum (PMF.uniformOfFintype (ZMod (F.order d))ˣ)
          (err := fun ρ => if qOf ρ ∈ qs then (1 : ℝ≥0∞) else 0) fun ρ _ => ?_).mono ?_
        · by_cases hmem : qOf ρ ∈ qs
          · simp only [hmem, ↓reduceIte]
            exact fun S => (PMF.toOuterMeasure_le_one _ S).trans le_add_self
          · have hnone :
                (RandomOracle.ofList (cache (F.encode d (τ • F.generator d)))) (qOf ρ) = none :=
              List.lookup_eq_none_iff.mpr fun p hp =>
                bne_iff_ne.mpr fun heq => hmem (List.mem_map.mpr ⟨p, hp, heq.symm⟩)
            simp only [hmem, ↓reduceIte, qOf, RandomOracle.answer_of_none _ _ _ hnone,
              PMF.map_comp, Function.comp_def]
            exact CloseTo.refl _
        · refine (le_of_eq (by
              rw [PMF.toOuterMeasure_apply]
              exact tsum_congr fun ρ => by
                simp only [Set.indicator, Set.mem_ofPred_eq, qOf]
                split_ifs <;> simp)).trans
            ((uniform_units_hit_queries_le F d k h xWord qs).trans ?_)
          rw [List.length_map]
          gcongr
          exact hQ (F.encode d (τ • F.generator d))

end Cslib.Crypto.Protocols.OPRF
