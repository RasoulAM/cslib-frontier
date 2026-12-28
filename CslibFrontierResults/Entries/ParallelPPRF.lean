/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.Nonuniform.RandomToRandom
import CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelCorrect
import CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelEfficiency
import CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelPrivacy
import CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelPseudorandom

/-!
# Privacy of parallel copies of a one-bit programmable PRF with a random pad (Figure 7)
-/

register_result "parallel-pprf" where
  title := "Parallel copies of a one-bit programmable PRF with δ-XOR privacy, XORed with a random \
    pad (Figure 7), have (ℓout·δ)-general functional programming privacy"
  topic := "cryptography"
  sources := [
    { paper := GhoshalZhouShiPeng2025, theorem := "Theorem 5.3 (the privacy claim)",
      locator := "ePrint 2025/300, PDF of 20 February 2025 (46 pp.), Section 5.2, printed p. 14 \
        (PDF p. 17); Figure 7 and the proof in Appendix B.2, printed pp. 30-32 \
        (PDF pp. 33-35); Definitions 4.1 and 4.2, printed pp. 11-12 (PDF pp. 14-15)" }
  ]
  theorems := [
    Cslib.Crypto.ProgrammablePRF.parallel_functionalProgPrivate_of_nonuniformRandomToRandom]
  corollaries := [Cslib.Crypto.ProgrammablePRF.parallel_programmingCorrect,
    Cslib.Crypto.ProgrammablePRF.parallel_generalFunctionalProgPrivate,
    Cslib.Crypto.ProgrammablePRF.parallel_functionalProgPrivateWith,
    Cslib.Crypto.FunctionFamily.NonuniformRandomToRandom.randomToRandom,
    Cslib.Crypto.ProgrammablePRF.parallel_isPPT,
    Cslib.Crypto.ProgrammablePRF.parallel_keySizeBounded,
    Cslib.Crypto.ProgrammablePRF.parallel_pseudorandom]
  review := .recorded
  reviewNote := "Source unavailable: GhoshalZhouShiPeng2025 could not be retrieved (tried ePrint \
    2025/300, which returned HTTP 403 Cloudflare challenge, and paywalled EUROCRYPT 2025 LNCS \
    15607). Not yet verified."
  scope := "Figure 7, as in the paper, for any programmable PRF P with one output bit: ℓout = \
    outLen(λ) independent copies of P whose bits are XORed with a uniform ℓout-bit pad. The \
    hypotheses on P are the paper's, programming correctness and δ-XOR functional programming \
    privacy for an arbitrary δ, with P strict PPT, which the reductions need. Privacy: for every \
    δ′ and every family F of PPT functions that is δ′-random-to-random in the sense of Definition \
    4.1 (F need not preserve length, which Definition 4.2 assumes), there is a strict-PPT \
    simulator, which may depend on F as in Definition 4.2, such that the advantage of every \
    uniform strict-PPT adversary is at most ℓout(λ)·δ(λ) + δ′(λ) plus a negligible function chosen \
    after the adversary, the paper's δ′ + ℓout·δ; this says something only where ℓout·δ + δ′ < 1, \
    which is not assumed. Definition 4.1 is read member by member against the library's \
    non-uniform distinguishers (FunctionFamily.NonuniformRandomToRandom): for every sequence of \
    members whose indices have polynomially bounded encodings, uniform strict-PPT tests with \
    polynomially bounded advice; the bridge FunctionFamily.NonuniformRandomToRandom.randomToRandom \
    derives the chosen-member form FunctionFamily.RandomToRandom that the proof uses (its step \
    Hyb4 → Hyb5), with the same δ′. Programming correctness holds with a negligible error for \
    every polynomially bounded ℓout. The registered theorem is the privacy claim of Theorem 5.3. \
    The theorem's explicit key-size and running-time bounds, O(ℓout·λ) and O(λ·ℓout·log n) bits \
    and O(ℓout·n·log n/δ²)·T_PRG(λ) for a domain of n = 2^ℓin points, are not proved and stay open \
    in #12289. Proved instead are strict PPT and a key-size transfer from P (keys of P of at most \
    k encoded bits give keys of at most ℓout·(4k + 3) + 1); with Figure 2 as formalized, whose \
    programmed keys are quadratic in λ (entry small-domain-pprf), it gives programmed keys of ℓout \
    times a quadratic in λ. Deviations of the privacy claim: the adversaries of the δ-XOR privacy \
    assumed of P and of the privacy concluded are uniform strict PPT, where the paper's are \
    non-uniform, while the distinguishers of Definition 4.1 have polynomially bounded advice; the \
    domain is that of P, where Figure 7 assumes {0, …, n−2}; for privacy, outLen is computable in \
    unary polynomial time, where the paper asks only that ℓout be polynomially bounded; one \
    strict-PPT machine evaluates every member of F from its index (FunctionFamily.IsPPT); the \
    setting deviations of ProgrammablePRF.Basic apply (deterministic evaluation, lengths fixed \
    before the simulator, members named by their index). Programming outputs ⊥ when the \
    programming of some copy does, a case Figure 7 leaves implicit, and a programming point \
    outside the domain makes both privacy experiments output false. The corollaries are \
    programming correctness, which Theorem 5.3 also claims, the chosen-member forms of privacy \
    (one names the simulator; the other is the library's form of Definition 4.2, whose families \
    preserve length), the bridge, strict PPT, the key-size transfer and pseudorandomness, which \
    the paper asserts only by calling Figure 7 a PRF (its caption and Corollary 5.4) and does not \
    prove."
