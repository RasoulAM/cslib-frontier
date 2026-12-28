/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Threshold.IteratedArithmetic

/-!
# Fixed-depth `TC⁰` iterated addition, multiplication, and modular subset products
-/

register_result "tc0-iterated-addition" where
  title := "Iterated integer addition in fixed-depth polynomial-wire TC⁰"
  topic := "circuit complexity"
  sources := [
    { paper := ReifTate1992,
      theorem := "Section 5.1, Lemma 5.1 (iterated sum by constant-depth threshold circuits)",
      locator := "Author PDF (https://users.cs.duke.edu/~reif/paper/tate/thresh.pdf, \
        SHA-256 7790120e), §5.1 Lemma 5.1, p. 6" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Threshold.exists_iteratedAdd_circuit
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source and statement audit by reviewer-t1-1c-shard7 on \
    2026-12-11 at commit 6234d7e3c2 (not human review). Checked iteratedAddVal and \
    exists_iteratedAdd_circuit against ReifTate1992 author PDF \
    (https://users.cs.duke.edu/~reif/paper/tate/thresh.pdf, 13 pp., SHA-256 7790120e), §5.1 \
    Lemma 5.1 (p. 6). SIAM J. Comput. 21(5) pagination and paywalled historical credits \
    ChandraStockmeyerVishkin1984 / Vollmer1999 were not inspected."
  scope := "Nonuniform unweighted threshold circuits over Threshold.signature (tracking both \
    Circuit.size and Circuit.totalFanIn). For all m, w, outW : ℕ, computes the first outW bits of \
    the sum of m unsigned w-bit integers (iteratedAddVal m w) in fixed depth ≤ 14 with explicit \
    polynomial gate and wire bounds via radix-block reduction and depth-3 carry lookahead \
    (historically ChandraStockmeyerVishkin1984; textbook account Vollmer1999, paywalled). \
    ReifTate1992 Lemma 5.1 gives size O(n m^(1+ε)) and depth O(1/ε) for polytime-uniform circuits; \
    the explicit construction here is nonuniform with no uniformity or runtime claim."

register_result "tc0-iterated-multiplication" where
  title := "Nonuniform CRT iterated integer multiplication in fixed-depth TC⁰ and TC0Wires"
  topic := "circuit complexity"
  sources := [
    { paper := ReifTate1992,
      theorem := "Section 5.1, Lemma 5.5 (constant-depth threshold circuit for iterated product; \
        adapted here to exact integer iterated product)",
      locator := "Author PDF (https://users.cs.duke.edu/~reif/paper/tate/thresh.pdf, \
        SHA-256 7790120e), §5.1 Lemma 5.5, pp. 8–9" },
    { paper := BeameCookHoover1986,
      theorem := "Section 5, Theorem 5.3 (CRT iterated integer product)",
      locator := "Author copy of SIAM J. Comput. 15(4):994–1003 \
        (https://homes.cs.washington.edu/~beame/papers/division.pdf, SHA-256 ea9036f7), §5 \
        Theorem 5.3 printed p. 999 (PDF p. 6)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Threshold.exists_iteratedMul_circuit,
    Cslib.Circuits.Boolean.iteratedMulLanguage_mem_TC0Wires,
    Cslib.Circuits.Boolean.iteratedMulLanguage_mem_TC0
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source and statement audit by reviewer-t1-1c-shard7 on \
    2026-12-11 at commit 6234d7e3c2 (not human review). Checked iteratedMulVal, \
    iteratedMulWireBound, iteratedMulLanguage, exists_iteratedMul_circuit, \
    iteratedMulLanguage_mem_TC0Wires, and iteratedMulLanguage_mem_TC0 against ReifTate1992 \
    (https://users.cs.duke.edu/~reif/paper/tate/thresh.pdf, 13 pp., SHA-256 7790120e, §5.1 \
    Lemma 5.5 pp. 8–9) and BeameCookHoover1986 \
    (https://homes.cs.washington.edu/~beame/papers/division.pdf, 10 pp., SHA-256 ea9036f7, \
    §5 Theorem 5.3 printed p. 999 / PDF p. 6; §8 Theorem 8.2's sharpened O(n^5 log^2 n) size \
    bound on p. 1001 is excluded from sources)."
  scope := "Nonuniform unweighted threshold/majority circuits (Threshold.signature, TC0Wires \
    bounding Circuit.totalFanIn, and TC0 bounding Circuit.size). For all m, w, outW : ℕ, \
    exists_iteratedMul_circuit computes the first outW bits of the product of m unsigned w-bit \
    integers (iteratedMulVal m w) in fixed depth ≤ 48 and coarse polynomial gates and wires via \
    the first m * w + 1 primes (Nat.le_card_primesLE_mul_log), discrete-log tables modulo each \
    prime, and CRT reconstruction (following the CRT proof structure of BeameCookHoover1986 §4 \
    Theorem 4.2 and §5 Lemma 5.1 / Theorem 5.2; §8 Theorem 8.2's sharpened O(n^5 log^2 n) size \
    bound is not formalized here). iteratedMulLanguage_mem_TC0Wires and \
    iteratedMulLanguage_mem_TC0 prove TC0Wires / TC0 membership (depth ≤ 52) for the square-block \
    bit-indexed decision encoding iteratedMulLanguage (k = Nat.sqrt (N / 2), rejecting \
    out-of-range bit indices). BeameCookHoover1986 proves P-uniform O(log n)-depth fan-in-2 \
    Boolean circuits and ReifTate1992 proves P-uniform constant-depth threshold circuits (its \
    broader §3 Theorem 3.2 finite-field simulation and Corollary 3.3 analytic-function \
    approximation are not formalized here); the Lean circuit family iteratedMulCircuit is \
    noncomputable and nonuniform with no uniformity or running-time claim."

register_result "tc0-fixed-modulus-subset-product" where
  title := "Fixed-modulus Barrett reduction and fixed-modulus subset products in fixed-depth TC⁰"
  topic := "circuit complexity"
  sources := [
    { paper := ReifTate1992,
      theorem := "Section 5.1, Lemma 5.5 (fixed-modulus reduction and fixed-constant \
        subset-product specialization)",
      locator := "Author PDF (https://srtate.github.io/old/papers/thresh.pdf, SHA-256 \
        c032d1970de7), §5.1 Lemma 5.5, pp. 8-9" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Threshold.exists_modConst_circuit,
    Cslib.Circuits.Boolean.Threshold.exists_modSubsetProd_circuit
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ReifTate1992 \
    author mirror (https://srtate.github.io/old/papers/thresh.pdf, 13 pp., SHA-256 c032d1970de7, \
    Section 5.1 Lemma 5.5 pp. 8-9; original Duke URL \
    https://users.cs.duke.edu/~reif/paper/tate/thresh.pdf from the prior 2026-12-11 check at \
    commit 6234d7e3c2, SHA-256 7790120e, timed out in this pass). Verified delta after dropping \
    (hM : 1 <= M): exists_modConst_circuit and exists_modSubsetProd_circuit remain sound, with M = \
    0 vacuity on Fin (Nat.size 0) and nonuniform/coarse-polynomial/fixed-constant specialization \
    accurately disclosed across title, source_theorem, and scope."
  scope := "Nonuniform unweighted threshold circuits over Threshold.signature with explicit \
    polynomial gate (Circuit.size) and wire (Circuit.totalFanIn) bounds for every modulus M \
    (vacuous when M = 0). exists_modConst_circuit computes P % M on B-bit inputs in fixed depth \
    ≤ 48 via precomputed scaled reciprocal ⌈2^B / M⌉ (the precomputed-reciprocal modular \
    reduction technique of BeameCookHoover1986 §8 Theorem 8.1 proof steps (e), (5)–(6); \
    BeameCookHoover1986 Theorem 8.1 itself is for powering and is not proved here). \
    exists_modSubsetProd_circuit computes a single fixed-modulus subset product \
    x ↦ (α₀ * ∏_{i, x i} α_i) % M in fixed depth ≤ 97, which is the modular-arithmetic core \
    invoked twice in NaorReingold2004 §4.3 Theorem 4.5 (neither full two-subset-product PRF \
    evaluation nor ReifTate1992 §3 Corollary 3.3 variable-divisor division is formalized here). \
    Compared with ReifTate1992 §5.1 Lemma 5.5 (polytime-uniform constant-depth threshold \
    circuits of size O(ε^{-2} (m log p)^{1+ε}) for arbitrary-input ∏_{i=1}^m a_i mod p over \
    prime ℤ_p), this entry proves fixed-modulus reduction and fixed-constant subset products \
    for every modulus M : ℕ (vacuous on Fin (Nat.size 0) when M = 0) with nonuniform circuits \
    and coarse polynomial wire bounds (no uniformity or runtime claim). DDH security is \
    formalized separately in CslibFrontier/Crypto/Computational/NaorReingold/."
