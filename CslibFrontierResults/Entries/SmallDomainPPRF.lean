/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainCorrect
import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainPseudorandom
import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainRandomSim
import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainSecurity

/-!
# The small-domain programmable PRF of Figure 2 on GGM (Lemma B.1, Theorem 5.1, Corollary 5.2)
-/

register_result "ggm-bin-puncture" where
  title := "Puncturing a GGM key at a uniform ball of a chosen bin is close to a uniform ball"
  topic := "cryptography"
  sources := [
    { paper := GhoshalZhouShiPeng2025, theorem := "Lemma B.1",
      locator := "ePrint 2025/300, PDF of 20 February 2025 (46 pp.), Appendix B.1, printed \
        p. 28 (PDF p. 31); the paper imports it from Boyle, Gilboa, Ishai and Kolobov without \
        proof" }
  ]
  theorems := [Cslib.Crypto.PseudorandomGenerator.ggmBinPuncture]
  review := .recorded
  reviewNote := "Source unavailable: GhoshalZhouShiPeng2025 could not be retrieved (tried ePrint \
    2025/300, which returned HTTP 403 Cloudflare challenge, and paywalled EUROCRYPT 2025 LNCS \
    15607). Not yet verified."
  scope := "The puncturable PRF is the word-level GGM tree of a deterministic polynomial-time \
    pseudorandom generator whose output has at least 2λ bits, evaluated at the m = 2^ballBits(λ) \
    balls padded with zeros to λ bits; a ball's bin among n = 2^binBits(λ) is read from the \
    first binBits(λ) bits of its λ-bit leaf and shifted by a uniform binBits(λ)-bit offset. m is \
    polynomially bounded and binBits and ballBits are computable in unary polynomial time; the \
    paper also bounds n polynomially, which is not needed (where n ≥ 4m the error is at least \
    one). The paper fixes the bin x; here a two-stage adversary chooses it before the key is \
    sampled, and a bin word of the wrong length makes both experiments output false. The real \
    ensemble outputs ⊥ when the bin is empty or when the λ-trial rejection sampler for the ball \
    fails. The error is √(n/m)/2 plus a negligible function chosen after the adversary, half \
    the paper's √(n/m), without the paper's hypothesis m = ω(n log λ); it is below one exactly \
    when m > n/4. The paper's adversaries are non-uniform PPT; here the generator assumption \
    and the conclusion are uniform strict PPT."

register_result "small-domain-pprf" where
  title := "The small-domain programmable PRF of Figure 2 on GGM is a 1/poly-private \
    programmable PRF"
  topic := "cryptography"
  sources := [
    { paper := GhoshalZhouShiPeng2025, theorem := "Theorem 5.1",
      locator := "ePrint 2025/300, PDF of 20 February 2025 (46 pp.), Section 5.1, printed p. 13 \
        (PDF p. 16); proof in Appendix B.1, printed p. 28 (PDF p. 31)" }
  ]
  theorems := [Cslib.Crypto.PseudorandomGenerator.smallDomainPRF_secure]
  corollaries := [Cslib.Crypto.PseudorandomGenerator.smallDomainPRF_xorFunctionalProgPrivate,
    Cslib.Crypto.PseudorandomGenerator.smallDomainPRF_programmingCorrect,
    Cslib.Crypto.PseudorandomGenerator.smallDomainPRF_pseudorandom]
  review := .recorded
  reviewNote := "Source unavailable: GhoshalZhouShiPeng2025 could not be retrieved (tried ePrint \
    2025/300, which returned HTTP 403 Cloudflare challenge, and paywalled EUROCRYPT 2025 LNCS \
    15607). Not yet verified."
  scope := "Figure 2 instantiated only with GGM: both the puncturable PRF and the padding PRF \
    are the word-level GGM tree of a deterministic polynomial-time pseudorandom generator whose \
    output has at least 2λ bits, evaluated on inputs padded with zeros to λ bits, rather than \
    arbitrary secure (puncturable) PRFs. Valid points are the binBits(λ)-bit words other than \
    the all-ones word, with one output bit; with n = 2^binBits(λ) bins and m = 2^ballBits(λ) \
    balls, m is polynomially bounded (and so n, by the next hypothesis), m = ω(n log λ) with \
    log λ rounded down, and binBits and ballBits are computable in unary polynomial time. The \
    conclusion is a conjunction: strict PPT (running times are not stated beyond that), the key \
    sizes of the GGM performance bullets on \
    the padded tree (master keys at most 4λ + 2 + log n encoded bits, programmed keys at most \
    (4λ + 6)·max(λ, log m) + 2λ + 4 + log n, quadratic in λ instead of the paper's O(λ log n)), \
    programming correctness with a negligible error that counts the failure of the λ-trial \
    rejection sampler, pseudorandomness (part of the paper's proof rather than of its \
    statement), and XOR functional programming privacy with error √(n/m)/2, half the paper's \
    √(n/m), which tends to zero under m = ω(n log λ) but is at least one at any λ with \
    m ≤ n/4. Adversaries are uniform strict PPT, where the paper's are non-uniform; a \
    programming point outside the domain makes both privacy experiments output false."

register_result "small-domain-pprf-random-sim" where
  title := "Figure 2 on GGM is XOR-private with a simulator that outputs uniform strings"
  topic := "cryptography"
  sources := [
    { paper := GhoshalZhouShiPeng2025, theorem := "Corollary 5.2",
      locator := "ePrint 2025/300, PDF of 20 February 2025 (46 pp.), Section 5.1, printed p. 13 \
        (PDF p. 16); proved as \"Theorem 5.2\" in Appendix B.1, printed p. 29 (PDF p. 32)" }
  ]
  theorems := [Cslib.Crypto.PseudorandomGenerator.smallDomainPRF_xorProgPrivate_randomSim]
  review := .recorded
  reviewNote := "Source unavailable: GhoshalZhouShiPeng2025 could not be retrieved (tried ePrint \
    2025/300, which returned HTTP 403 Cloudflare challenge, and paywalled EUROCRYPT 2025 LNCS \
    15607). Not yet verified."
  scope := "Figure 2 on GGM as in the entry small-domain-pprf (padded inputs, n = 2^binBits(λ) \
    bins and polynomially bounded m = 2^ballBits(λ) balls, with logarithms computable in unary \
    polynomial time), but without the hypothesis m = ω(n log λ), and so without a polynomial \
    bound on n. The simulator outputs a \
    programmed key of uniform components of fixed lengths: a uniform ballBits(λ)-bit ball padded \
    with zeros to λ bits, λ uniform λ-bit co-path seeds, a uniform λ-bit padding key and a \
    uniform binBits(λ)-bit offset; the paper's \"random string of appropriate length\" is read \
    this way, and the encoded key also carries field framing. The statement certifies that the \
    simulator is strict PPT and bounds the advantage of every uniform strict-PPT adversary by \
    √(n/m)/2 plus a negligible function chosen after the adversary, half the paper's √(n/m); \
    the error is below one exactly when m > n/4. The proof uses Claim B.2 in its selective form \
    (entry ggm-punctured-copath)."
