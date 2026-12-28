/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Smolensky.Oracle

/-!
# Collected results: the locality barrier for majority and oracle AC⁰[2] circuits
-/

register_result "chen-et-al-locality-barrier-majority-oracle-ac0-mod2" where
  title := "Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam: polynomial-size constant-depth \
    AC⁰[2] circuits with oracle gates of level-wise bounded fan-in do not compute majority"
  topic := "meta-complexity"
  sources := [
    { paper := ChenHiraharaOliveiraPichRajgopalSanthanam2020,
      theorem := "Proposition 39 (A3O) and Lemma 41",
      locator := "ITCS 2020, Section 5.1.1, pp. 70:26–70:27; Definition 11, p. 70:12; levels, \
        p. 70:34" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Smolensky.eventually_not_computes_majority_of_oracleFanInByLevel,
    Cslib.Circuits.Boolean.Smolensky.exists_lowDegree_approx_modOracle
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against CHOPRS2020 \
    (ITCS 2020, LIPIcs 151:70, Section 5.1.1, Proposition 39 (A3O) and Lemma 41, pp. 70:26-70:27; \
    Definition 11, p. 70:12; p. 70:34): faithful. Circuit model (unbounded fan-in NOT/AND/OR/MOD_2 \
    plus single-oracle gates with level-wise fan-in bounds), asymptotic condition (prod O_i)(ln \
    n)^d = o(sqrt n), explicit O n i >= 1 correction, majority tie convention, and \
    explicit-parameter Lemma 41 match the source and scope. Pinned source: \
    https://drops.dagstuhl.de/storage/00lipics/lipics-vol151-itcs2020/LIPIcs.ITCS.2020.70/\
    LIPIcs.ITCS.2020.70.pdf \
    (LIPIcs 151:70, ITCS 2020, SHA-256 84b1d6b36082fa40)."
  scope := "Unconditional. Circuits over NOT, AND, OR and MOD_2 gates of unbounded fan-in and \
    oracle gates of every arity, all answering one language A (modOracleSignature, \
    modOracleInterpretation 2 A); size counts all gates. The level of a gate is its depth for \
    any cost of the operations charging at least one level for every operation with arguments \
    other than negation (ModOracleOp.IsLevelCost), so negations may count or not and constants \
    may be free; OracleFanInByLevel bounds the fan-in of every oracle gate on level i by O i. \
    Proposition 39 (A3O): for every such cost, constants d and c, and bounds O n i ≥ 1 for \
    1 ≤ i ≤ d with (∏ i ∈ [1, d], O n i)·(ln n)^d = o(√n), at all large lengths n, for every \
    oracle A, no circuit on n inputs of depth at most d in these levels, with at most n^c + c \
    gates and satisfying the bounds, computes majority (true on ties). Lemma 41 with explicit \
    parameters: for every ℓ ≥ 1 the circuit agrees with a function over F₂ of degree at most \
    the product of max ℓ (O i) over its levels, except on at most size·2^n/2^ℓ inputs; the \
    source states degree O(log N)^d times the product of the O i and error below 1/4. The proof \
    of Proposition 39 uses Lemma 40, registered as chen-et-al-majority-low-degree-f2. \
    Deviations: the source's condition \
    ∏ O i ≤ √N/ω(log N)^d is written as the product times (ln n)^d being o(√n); the hypothesis \
    O n i ≥ 1 is explicit, and without it Proposition 39 fails already at d = 2 when every gate \
    counts a level (CslibFrontierTests.OracleCircuits has the circuit of two gates); the source \
    fixes neither a majority convention on ties nor whether negations count toward levels. Not \
    claimed by this entry: the classes [q, ℓ, a]-C of Definition 11, Proposition 39 (A1O) and \
    the other results on the locality barrier in Section 5."
