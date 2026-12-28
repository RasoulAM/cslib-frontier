/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.Commitment.BDLOP.Binding
import CslibFrontier.Crypto.Computational.Commitment.BDLOP.Hiding
import CslibFrontier.Crypto.Computational.Homomorphic.FixedKey.Bootstrapping
import CslibFrontier.Crypto.Computational.Homomorphic.GSW.FullyHomomorphic
import CslibFrontier.Crypto.Computational.Homomorphic.GSW.Security
import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Bootstrapping
import CslibFrontier.Crypto.Computational.LWE.DualRegev.Security
import CslibFrontier.Crypto.Computational.LWE.NormalForm
import CslibFrontier.Crypto.Computational.LWE.Regev.Security
import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.WorstCase
import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Basic
import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Regularity
import CslibFrontier.Crypto.Computational.RLWE.BFV
import CslibFrontier.Crypto.Computational.RLWE.BGV
import CslibFrontier.Crypto.Computational.RLWE.CKKS
import CslibFrontier.Crypto.Computational.RLWE.TFHE
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
import CslibFrontier.Crypto.Protocols.Labrador.Protocol
import CslibFrontier.Crypto.Protocols.PIR.Computational.LWEFamily
import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.SimplePIR
import CslibFrontier.Crypto.Protocols.PKE.MicciancioPeikertCCA.Word

/-!
# Collected results: Lattice cryptography and FHE atlas

Result registry entries covering LWE/Ring-LWE foundations and reductions, lattice trapdoors,
Regev/Dual-Regev/Micciancio–Peikert encryption, GSW/Gentry/BFV/BGV/CKKS/TFHE/Threshold FHE,
BDLOP commitments, LaBRADOR folding, and LWE/SimplePIR computational PIR.
-/

register_result "gsw-serialized-ind-cpa-from-lwe" where
  title := "Serialized GSW encryption achieves IND-CPA security from Decision LWE"
  topic := "cryptography"
  sources := [
    { paper := GentrySahaiWaters2013,
      theorem := unverified,
      locator := "Sections 3.1–3.4" }
  ]
  theorems := [
    Cslib.Crypto.Homomorphic.GSW.indCPA_of_decisionLWE,
    Cslib.Crypto.Homomorphic.GSW.Parameters.indCPA,
    Cslib.Crypto.Homomorphic.GSW.DepthParameters.indCPA
  ]
  review := .recorded
  scope := "Proves single-challenge IND-CPA security against uniform classical strict-PPT \
    adversaries for the actual serialized GSW algorithms under DecisionLWE with centered-binomial \
    error: for general polynomial-time schedules (n, m, w, η) eventually satisfying the leftover-\
    hash margin (n λ + 1) * w λ + 2 * λ ≤ m λ (indCPA_of_decisionLWE), for the concrete numerical \
    family Parameters (n = η = λ + 1, w = 16 + 8 ⌈log₂(λ + 1)⌉), and for the logarithmic-depth \
    family DepthParameters (modulus 2^(16384 * t^2) with t = 1 + ⌈log₂(λ + 2)⌉). Beyond the \
    typed source, LWE.keyGenSerialized applies a distributional A = 0 clamp to a fixed publicly \
    known zero-error fallback key pair (LWE.clampPublicWord n m w [], e_0) in positive \
    dimensions (non-confidential on that single A = 0 event, with GSW.lweDistinguisher \
    pre-composing Encryption.keyDistinguisher with LWE.clampPublicWord), while \
    GSW.encryptSerialized enforces the wire and nonzero check LWE.validPublicWord (exact bit \
    length m * (n + 1) * w and at least one true bit, rejecting empty, wrong-length, and \
    all-zero public-key words with [] without excluding nonzero matrices with a zero column). \
    Does not assert circular security or worst-case lattice reductions."

section
open Cslib.Crypto.Homomorphic.GSW.DepthParameters

register_result "gsw-bootstrappable-leveled-and-fhe" where
  title := "GSW decryption circuits yield bootstrappability, leveled FHE from Decision LWE, \
    and IND-CPA FHE assuming circular security"
  topic := "cryptography"
  sources := [
    { paper := Gentry2009,
      theorem := "Theorem 3 and self-loop FHE construction",
      locator := "Section 2" },
    { paper := GentrySahaiWaters2013,
      theorem := unverified,
      locator := "Sections 3.1–3.4" }
  ]
  theorems := [
    bootstrappable,
    exists_leveled_of_decisionLWE,
    fullyHomomorphic_of_decisionLWE_of_circularSecure
  ]
  review := .recorded
  scope := "Constructs uniformly polynomial-time-generated logarithmic-depth GSW decryption \
    circuits fitting DepthParameters.depthBudget (quasi-polynomial modulus 2^(16384 * t^2) with \
    t = 1 + ⌈log₂(λ + 2)⌉, centered-binomial noise LWE.noiseLaw (width λ) (noise λ) with \
    dimension λ = noise λ = λ + 1, and two-copy NAND augmentation) over the serialized base \
    scheme (where LWE.keyGenSerialized applies a distributional A = 0 clamp to the fixed \
    publicly known zero-error fallback key pair (LWE.clampPublicWord _ _ _ [], e_0) and \
    GSW.encryptSerialized enforces the wire and nonzero check LWE.validPublicWord for exact \
    length and at least one true bit, rejecting empty, wrong-length, or all-zero words with \
    []), certifies Scheme.Bootstrappable, \
    and instantiates Gentry's bootstrapping to obtain IND-CPA leveled FHE under DecisionLWE alone \
    (exists_leveled_of_decisionLWE) and IND-CPA (not circular-secure) fixed-key FHE under \
    DecisionLWE plus one-key Encryption.CircularSecure on the base GSW scheme \
    (fullyHomomorphic_of_decisionLWE_of_circularSecure). Does not assert circular security of the \
    bootstrapped scheme, circuit privacy, or worst-case lattice reductions."

end

register_result "gentry-leveled-homomorphic-bootstrapping" where
  title := "Gentry acyclic leveled homomorphic encryption from any bootstrappable scheme"
  topic := "cryptography"
  sources := [
    { paper := Gentry2009,
      theorem := "Definition 3, Definitions 4-5, and Theorems 3, 4, and 5",
      locator := "STOC '09 PDF (pp. 169-178), Section 1.1 Definition 3 (p. 170, PDF p. 2) and \
        Section 2 Definitions 4-5, Theorems 3-4 (p. 171, PDF p. 3), and Theorem 5 (p. 172, PDF \
        p. 4)" }
  ]
  theorems := [
    Cslib.Crypto.Homomorphic.Leveled.exists_uniform_decrypt_circuits,
    Cslib.Crypto.Homomorphic.Leveled.correct_fixedWidth_indCPA,
    Cslib.Crypto.Homomorphic.Leveled.exists_scheme_of_polynomiallyBounded,
    Cslib.Crypto.Homomorphic.Leveled.schemeFamily_spec
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Gentry2009 \
    (https://www.cs.cmu.edu/~odonnell/hits09/gentry-homomorphic-encryption.pdf, STOC '09, pp. \
    169-178, 10 pp., SHA-256 \
    ac2bf30d3c26c34fbae072080dd17db5f8c931d364703ad8a27a02b54b3b78a8; Section 1.1 Definition 3 \
    p. 170 / PDF p. 2, Section 2 Definitions 4-5 and Theorems 3-4 p. 171 / PDF p. 3, and Theorem \
    5 p. 172 / PDF p. 4): verified all 4 theorems and opened definitions in \
    Homomorphic/Leveled/Bootstrapping.lean and Leveled/Basic.lean; updated sources to cite \
    Definition 3, Definitions 4-5, and Theorems 3-5 with STOC '09 page locators and noted the \
    1-bit fresh-vs-evaluated tag widths and 2 * budget n key-chain length in scope."
  scope := "Given any correct, fixed-width, bootstrappable, IND-CPA homomorphic scheme E with \
    polynomial-time-generated decryption circuits D, constructs the acyclic leveled scheme using \
    a 2 * budget n key chain (from De Morgan-to-NAND compilation and padding) and a 1-bit \
    fresh-vs-evaluated ciphertext tag (yielding budget-independent secret width 3 * secretWidth n \
    + 1 and ciphertext width ciphertextWidth n + 1): proves budget-independent uniformly \
    generated polynomial-size decryption circuits (exists_uniform_decrypt_circuits, when \
    secretWidth is unary poly-time computable), correctness and budget-independent polynomial \
    widths with IND-CPA security via acyclic key chains (correct_fixedWidth_indCPA), coverage of \
    every polynomially bounded depth family (exists_scheme_of_polynomiallyBounded), and joint \
    (n, d) uniform polynomial efficiency across depths (schemeFamily_spec)."

register_result "gentry-fixed-key-circular-fhe-bootstrapping" where
  title := "Fixed-key fully homomorphic encryption from a circular-secure bootstrappable scheme"
  topic := "cryptography"
  sources := [
    { paper := Gentry2009,
      theorem := "Self-loop FHE construction",
      locator := "Section 2" },
    { paper := BonehHaleviHamburgOstrovsky2008,
      theorem := unverified,
      locator := "Section 2.1" }
  ]
  theorems := [
    Cslib.Crypto.Homomorphic.FixedKey.fullyHomomorphic
  ]
  review := .recorded
  scope := "Conditional self-loop bootstrapping theorem: from any correct, fixed-width, \
    bootstrappable, IND-CPA, and Encryption.CircularSecure base scheme E with decryption circuits \
    D, constructs a single fixed-key scheme supporting arbitrary finite Boolean circuits with \
    perfect correctness, unchanged polynomial widths, uniform native efficiency, and IND-CPA \
    security. No circuit privacy is asserted."

register_result "regev-pke-ind-cpa-and-lor-cpa-from-lwe" where
  title := "Serialized Regev public-key encryption achieves IND-CPA and adaptive LoR-CPA from LWE"
  topic := "cryptography"
  sources := [
    { paper := Regev2009,
      theorem := "Section 5 encryption scheme, Claim 5.3, and Lemma 5.4 (power-of-two modulus \
        2^w, composite for w ≥ 2, and centered-binomial noise variant)",
      locator := "May 2, 2009 author PDF, Section 5, printed pp. 31–35 (PDF pp. 31–35)" },
    { paper := Peikert2016,
      theorem := "Section 5.2.1 (Regev's LWE cryptosystem IND-CPA hybrid proof; power-of-two \
        modulus 2^w and centered-binomial noise specialization)",
      locator := "Feb. 17, 2016 author PDF, Section 5.2.1, printed pp. 35–37 (PDF pp. 37–39)" }
  ]
  theorems := [
    Cslib.Crypto.Regev.advantage_game_le,
    Cslib.Crypto.Regev.indCPA_of_decisionLWE,
    Cslib.Crypto.Regev.lorGameSerialized_advantage_le,
    Cslib.Crypto.Regev.lorGameSerialized_advantage_le_two_mul,
    Cslib.Crypto.Regev.lorIndCPA_of_decisionLWE
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; 6-point check on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) against Regev2009 \
    (https://cims.nyu.edu/~regev/papers/qcrypto.pdf, May 2, 2009 author PDF, 37 pp., SHA-256 \
    15cfcb652725246f647a07bf9e993e723daa9207270fb688d342afbf51a0a656: Section 5 scheme pp. \
    31–32, Claim 5.3 p. 33, Lemma 5.4 pp. 34–35; printed = PDF pp.) and Peikert2016 \
    (https://web.eecs.umich.edu/~cpeikert/pubs/lattice-survey.pdf, Feb. 17, 2016 author PDF, \
    90 pp., SHA-256 1a9802b66031a2b863fd498a5de4a71cdb1bd46ac1d47dc1f4a67ae341357488: Section \
    5.2.1 printed pp. 35–37 / PDF pp. 37–39). Checked all five Regev IND-CPA and adaptive \
    LoR-CPA theorems; sources and scope explicitly disclose composite power-of-two modulus 2^w \
    (for w ≥ 2) and centered-binomial noise LWE.noiseLaw (w k) (η k)."
  scope := "For the serialized binary Regev encryption algorithms over power-of-two modulus 2^w \
    (composite for w ≥ 2, vs. Regev 2009 Section 5's prime p) with centered-binomial noise \
    LWE.noiseLaw (w k) (η k) (rather than Regev 2009's rounded Gaussian Ψ̄_α or Peikert 2016's \
    arbitrary error law χ; matching dual-regev-pke-ind-cpa-from-lwe below) and leftover-hash \
    margin (n + 1) * w + 2 * λ ≤ m: beyond the typed sources, LWE.keyGenSerialized applies a \
    distributional A = 0 clamp to the fixed publicly known zero-error fallback key pair \
    (LWE.clampPublicWord n m w [], e_0) for 0 < n (adding 0 < n to generated-key decryption \
    correctness, while Regev.lweDistinguisher, Regev.lorDistinguisherSerialized, and \
    Regev.lorLweDistinguisher pre-compose with LWE.clampPublicWord). Separately, as wire-length \
    checks, Regev.encryptSerialized enforces 0 < m, 0 < w, and publicWord.length = \
    m * (n + 1) * w (rejecting empty or wrong-length words with pure [], while still accepting \
    canonical-length all-zero public-key words), and decryptSerialized returns Option Bool \
    (enforcing 0 < w, secretWord.length = n * w, and ciphertextWord.length = (n + 1) * w). \
    Proves concrete and asymptotic single-challenge IND-CPA \
    (loss 2 plus hidingError = √(2^((n+1)*w) / 2^m)) and adaptive Q-query left-or-right IND-CPA \
    from DecisionLWE with centered-binomial noise LWE.noiseLaw (w k) (η k) via certified uniform \
    strict-PPT reductions: lorGameSerialized_advantage_le bounds by the sum of the false and \
    true distinguisher advantages plus Q * hidingError, while \
    lorGameSerialized_advantage_le_two_mul gives the single-distinguisher factor-2 bound."

register_result "dual-regev-pke-ind-cpa-from-lwe" where
  title := "Serialized Dual-Regev public-key encryption achieves IND-CPA security from LWE"
  topic := "cryptography"
  sources := [
    { paper := GentryPeikertVaikuntanathan2008,
      theorem := "Theorem 7.1 (IND-CPA direction; binary-secret, power-of-two modulus 2^w, \
        centered-binomial noise specialization; anonymity omitted)",
      locator := "Full version (trap_lattice.pdf / ePrint 2007/432), Section 7.1, printed p. 26 \
        (PDF p. 26)" },
    { paper := Peikert2016,
      theorem := "Section 5.2.2 Security statement (unnumbered; power-of-two modulus 2^w and \
        centered-binomial noise specialization)",
      locator := "Feb. 17, 2016 author PDF (lattice-survey.pdf), Section 5.2.2, printed pp. \
        38-39 (PDF pp. 40-41)" }
  ]
  theorems := [
    Cslib.Crypto.DualRegev.advantage_game_le,
    Cslib.Crypto.DualRegev.indCPA_of_decisionLWE
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    GentryPeikertVaikuntanathan2008 \
    (https://web.eecs.umich.edu/~cpeikert/pubs/trap_lattice.pdf, full version / ePrint 2007/432, \
    41 pp., SHA-256 7e747881cddd16b7, Section 7.1 Theorem 7.1 printed p. 26 / PDF p. 26) and \
    Peikert2016 (https://web.eecs.umich.edu/~cpeikert/pubs/lattice-survey.pdf, Feb. 17, 2016 \
    author PDF, 90 pp., SHA-256 \
    1a9802b66031a2b863fd498a5de4a71cdb1bd46ac1d47dc1f4a67ae341357488, Section 5.2.2 printed pp. \
    38-39 / PDF pp. 40-41): verified advantage_game_le and indCPA_of_decisionLWE along with \
    keyGenSerialized_encryptSerialized_correct and isPPT_lweDistinguisher; populated verified \
    source theorems/locators and disclosed in scope the binary secret (vs. GPV 2008 discrete \
    Gaussian), power-of-two modulus 2^w, centered-binomial noise, and omitted anonymity claim."
  scope := "Serializes Dual-Regev public keys (A, u) and ciphertexts (b, c₀) modulo 2^w for the \
    fair-coin strict-PPT algorithms keyGenSerialized and encryptSerialized (proved zero-error \
    decrypt-correct in keyGenSerialized_encryptSerialized_correct under 0 < w and 4 * (m * η + \
    η) < 2^w) and reduces single-challenge IND-CPA security against uniform strict-PPT \
    adversaries via the certified reduction isPPT_lweDistinguisher to (m + 1)-sample DecisionLWE \
    with centered-binomial error LWE.noiseLaw w η (eventual entropy margin w * n + 2 * λ ≤ m), \
    losing at most √(2^(w*n) / 2^m) from key regularity plus twice the DecisionLWE advantage. \
    Uses a binary secret e ∈ {0, 1}^m (matching Peikert 2016 Section 5.2.2, rather than \
    Gentry-Peikert-Vaikuntanathan 2008 Theorem 7.1's discrete Gaussian secret D_{Z^m, r}), \
    power-of-two modulus 2^w, and centered-binomial error (rather than rounded Gaussian Ψ̄_α), \
    and proves IND-CPA without the anonymity claim of Gentry-Peikert-Vaikuntanathan 2008 \
    Theorem 7.1."

register_result "prime-lwe-normal-form-reduction-step" where
  title := "Prime-modulus fixed-batch normal-form LWE reduction step"
  topic := "cryptography"
  sources := [
    { paper := Peikert2016,
      theorem := "Normal-form reduction (prime-modulus fixed-batch step)",
      locator := "Feb. 17, 2016 author PDF, Section 4.2.1, printed p. 23 (PDF p. 25)" }
  ]
  theorems := [
    Cslib.Crypto.PrimeLWE.advantage_errorSecret_le_four_mul_normalDecisionReduction,
    Cslib.Crypto.PrimeLWE.decisionNormalForm_of_primeDecisionLWE,
    Cslib.Crypto.PrimeLWE.succProbability_searchGameErrorSecret_le_four_mul_normalSearchReduction
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; 6-point check on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) against Peikert2016 \
    (https://web.eecs.umich.edu/~cpeikert/pubs/lattice-survey.pdf, Feb. 17, 2016 author PDF, \
    90 pp., SHA-256 1a9802b66031a2b863fd498a5de4a71cdb1bd46ac1d47dc1f4a67ae341357488: Section \
    4.2.1 Normal form, printed p. 23 / PDF p. 25, with syntactic note on printed p. 24 / PDF \
    p. 26). Checked all three PrimeLWE normal-form theorems; title and scope explicitly disclose \
    the prime-modulus fixed-batch factor-4 abort step."
  scope := "Intermediate step after Peikert (2016) Section 4.2.1 using certified uniform strict-\
    PPT leading-block Gauss–Jordan reductions on encMatrix-framed binary words. Material \
    deviations: (1) prime modulus q computable in binary polynomial time rather than arbitrary \
    integer q; (2) single fixed (n + m)-sample batch aborting on singular top n × n blocks with \
    factor-4 loss (invertibility probability ≥ 1/4) rather than oracle sampling until n linearly \
    independent rows are drawn; (3) arbitrary noise law under fixed-sample uniform-secret \
    PrimeDecisionLWE (with concrete factor-4 search bound only; no asymptotic search theorem \
    registered here)."

register_result "prime-lwe-worst-case-search-to-decision-step" where
  title := "Classical prime-modulus LWE good-secret amplification and worst-case \
    search-to-decision step"
  topic := "cryptography"
  sources := [
    { paper := Regev2009,
      theorem := "Lemmas 4.1 and 4.2 (classical prime-modulus step)",
      locator := "May 2, 2009 author PDF, Section 4, printed pp. 30–31 (PDF pp. 30–31)" }
  ]
  theorems := [
    Cslib.Crypto.PrimeLWE.goodSecretFraction_ge_of_advantage,
    Cslib.Crypto.PrimeLWE.exists_worstCaseSolver_of_nonnegl_goodFraction,
    Cslib.Crypto.PrimeLWE.exists_worstCaseSearchSolver_of_not_primeDecisionLWE,
    Cslib.Crypto.PrimeLWE.primeDecisionLWE_of_worstCaseSearch
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; 6-point check on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) against Regev2009 \
    (https://cims.nyu.edu/~regev/papers/qcrypto.pdf, May 2, 2009 author PDF, 37 pp., SHA-256 \
    15cfcb652725246f647a07bf9e993e723daa9207270fb688d342afbf51a0a656: Section 4 Lemmas 4.1 and \
    4.2, printed pp. 30–31 / PDF pp. 30–31). Checked all four PrimeLWE search-to-decision \
    theorems; title and scope explicitly disclose unary poly-time prime q and exclusion of the \
    quantum GapSVP/SIVP reduction."
  scope := "Classical prime-modulus search-to-decision intermediate step for unary polynomial-time \
    n, m, q, t (prime q) against uniform strict-PPT word adversaries with approximate modular \
    sampling: goodSecretFraction_ge_of_advantage proves Markov good-secret density (Lemma 4.1 \
    averaging); exists_worstCaseSolver_of_nonnegl_goodFraction combines distinguisher \
    amplification (amplifyDistinguisherWord, Lemma 4.1) with reduceSearchToDecisionWord (Lemma \
    4.2) to recover every fixed secret with probability ≥ 1 - 2^(-t κ) infinitely often; \
    exists_worstCaseSearchSolver_of_not_primeDecisionLWE and primeDecisionLWE_of_worstCaseSearch \
    derive PrimeDecisionLWE directly via reduceSearchToDecisionWord (without \
    amplifyDistinguisherWord or rerandomizeSearchWord). Does not include Regev's quantum \
    GapSVP/SIVP reduction (#1213, #3673 remain open)."

register_result "micciancio-peikert-gadget-trapdoor-inversion" where
  title := "Micciancio–Peikert gadget trapdoor matrices, syndrome lifting, and deterministic LWE \
    inversion"
  topic := "cryptography"
  sources := [
    { paper := MicciancioPeikert2012,
      theorem := "Algorithms 1–2 and Theorem 5.4 (deterministic infinity-norm part)",
      locator := "IACR ePrint 2011/501, Section 5" }
  ]
  theorems := [
    Cslib.Crypto.LWE.Trapdoor.taggedMatrix_mul_trapdoorTransform,
    Cslib.Crypto.LWE.Trapdoor.isHTagTrapdoor_taggedMatrix,
    Cslib.Crypto.LWE.Trapdoor.taggedMatrix_mulVec_invertSyndrome,
    Cslib.Crypto.LWE.Trapdoor.invertLWESecret_trapdoorLWE,
    Cslib.Crypto.LWE.Trapdoor.invertLWE_trapdoorLWE,
    Cslib.Crypto.LWE.Trapdoor.invertLWE_trapdoorLWE_of_norm_bound,
    Cslib.Crypto.LWE.Trapdoor.mem_support_genTrap,
    Cslib.Crypto.LWE.Trapdoor.eval_genTrapIdeal_eq_uniform
  ]
  review := .recorded
  scope := "Formalizes Micciancio–Peikert H-tag G-trapdoors A = [Abar | H * G - Abar * R] over \
    power-of-two modulus ZMod (2^w) (Definition 5.2 via isHTagTrapdoor_taggedMatrix and Algorithm \
    1 support via mem_support_genTrap), exact syndrome lifting A * [R; I] = H * G, deterministic \
    LWE secret and error inversion under coordinatewise infinity-norm hypotheses (replacing the \
    paper's Euclidean s₁(R) bound), and exact uniformity of the idealized hybrid genTrapIdeal. \
    Does not formalize Gaussian Theorem 5.4, statistical/LWE regularity (proved separately in \
    Trapdoor.Regularity), s₁(R) quality bounds, SampleD, or trapdoor delegation."

register_result "micciancio-peikert-trapdoor-lhl-regularity" where
  title := "Leftover-hash statistical regularity for Micciancio–Peikert gadget trapdoors"
  topic := "cryptography"
  sources := [
    { paper := MicciancioPeikert2012,
      theorem := "Algorithm 1 regularity",
      locator := "IACR ePrint 2011/501, Section 5.2" },
    { paper := GentrySahaiWaters2013,
      theorem := unverified,
      locator := "Section 3.2" }
  ]
  theorems := [
    Cslib.Crypto.LWE.Trapdoor.closeTo_mul_binaryTrapdoor_uniform,
    Cslib.Crypto.LWE.Trapdoor.closeTo_mul_sampleTrapdoorMatrix_uniform,
    Cslib.Crypto.LWE.Trapdoor.closeTo_genTrap_fst_uniform,
    Cslib.Crypto.LWE.Trapdoor.negligible_lhlBound
  ]
  review := .recorded
  scope := "Proves concrete CloseTo statistical regularity within lhlBound n mbar w = \
    (n * w) * √(2^(w*n) / 2^mbar) / 2 (with linear n * w factor, yielding negligibility under \
    mbar ≥ w * n + 2 * κ in negligible_lhlBound) for (Abar, Abar * R) over power-of-two modulus \
    2^w when R has independent uniform binary ({0, 1}) or centered-binomial (1 ≤ η) entries \
    rather than discrete Gaussians, showing genTrap's public matrix is statistically close to \
    uniform. Does not formalize spectral-norm s₁(R) trapdoor quality bounds."

register_result "micciancio-peikert-gaussian-free-cca2-step" where
  title := "Word-level Gaussian-free Micciancio-Peikert trapdoor PKE selective-tag CCA and \
    IND-CCA2 step"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.MP12.wordTagPKE_correct_valid,
    Cslib.Crypto.Protocols.MP12.word_cca2_correct_valid,
    Cslib.Crypto.Protocols.MP12.isEfficient_wordTagPKE,
    Cslib.Crypto.Protocols.MP12.selTagCCA_of_decisionLWE,
    Cslib.Crypto.Protocols.MP12.indcca2_of_decisionLWE
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    MicciancioPeikert2012 (https://web.eecs.umich.edu/~cpeikert/pubs/efftrap.pdf, Sept. 14, 2011 \
    full version matching ePrint 2011/501 pagination, 41 pp., SHA-256 \
    bf1160f088825ed28c343b299f5bc2acdca41cc50293310a03a4506d2fdbdb84, Section 6.3 Lemma 6.2 p. 35 \
    and Theorem 6.3 p. 36), Kiltz2006 \
    (https://homepage.ruhr-uni-bochum.de/Eike.Kiltz/papers/tbe.pdf, TCC 2006 full version, 25 \
    pp., SHA-256 13356332d25729430898dbd0554f9b53e2f6f98e509e820bc2ff80066ba5b5ea, Section 3.2 \
    pp. 5-7 and Section 4.1 Theorem 4.1 p. 9, numbered Theorem 1 in TCC 2006 LNCS 3876), and \
    CanettiHaleviKatz2004 (https://www.cs.umd.edu/~jkatz/papers/id-cca.pdf, EUROCRYPT 2004 full \
    version, 16 pp., SHA-256 1267a620d88db0e97ee37567151c14a4aa6b21ecc6546555b46c3b9b13325986, \
    Section 3 Theorem 1 p. 10): verified all 5 theorems in MicciancioPeikertCCA/Word.lean and \
    reclassified this Gaussian-free single-bit intermediate step to original := true with \
    sources := [] per policy/statements.md Rule 2 (removing the unfaithful MicciancioPeikert2012 \
    Theorem 6.3 polynomial-modulus claim and misattributed CanettiHaleviKatz2004 Theorem 1 \
    IBE-to-CCA citation, while retaining MicciancioPeikert2012 Section 6.3 and Kiltz2006 Section \
    3.2 / Theorem 4.1 as background credit in scope; full Gaussian polynomial-modulus MP12 \
    Theorem 6.3 remains tracked under #5293 and #13172)."
  scope := "Library-original asymptotic word-level intermediate step (motivated by \
    Micciancio-Peikert 2012 Section 6.3, Lemma 6.2 p. 35 and Theorem 6.3 p. 36, and Kiltz 2006 \
    full-version Section 3.2 pp. 5-7 and Section 4.1 Theorem 4.1 p. 9 as background references; \
    claiming no external source-endpoint coverage) for a Dual-Regev, Gaussian-free, single-bit \
    (Bool) variant of Micciancio-Peikert trapdoor encryption over q = 2^w using uniform {0, 1} \
    trapdoors, centered-binomial LWE noise, dyadic-box interval smudging (Negligible (fun κ => \
    1 / 2^b1 κ)), inversion margin 4 * (2^b1 + mbar * η) < 2^w (and 4 * η < 2^w for correctness), \
    leftover-hash margin w * n + 2 * κ ≤ mbar, and Galois-ring FRD matrices from caller-supplied \
    poly-time irreducible 𝔽₂[X] polynomials fCoeffs: certifies exact correctness on valid tags \
    (wordTagPKE_correct_valid, word_cca2_correct_valid, the latter requiring encodeVK to map \
    supported OTS verification keys into valid nonzero n-bit tags, forcing |supp(vk)| < 2^n under \
    injective encodeVK and hence n = ω(log κ) for OneTimeSUFCMA), uniform strict-PPT honest-party \
    efficiency of wordTagPKE (isEfficient_wordTagPKE, with generic tag-based CCA efficiency in \
    TagCHK.Word), WordTagPKE.SelTagCCA under the library's DecisionLWE predicate in the \
    superpolynomial/subexponential modulus-to-noise regime (selTagCCA_of_decisionLWE), and \
    Encryption.INDCCA2 via Kiltz's TBE-to-CCA transform TagPKE.word_indcca2 (Kiltz 2006 full-\
    version Theorem 4.1 p. 9 / TCC 2006 Theorem 1, not Canetti-Halevi-Katz 2004 Theorem 1 \
    IBE-to-CCA) from DecisionLWE plus WordSignatureScheme.OneTimeSUFCMA and poly-time injective \
    encodeVK (indcca2_of_decisionLWE). Interval smudging, hmargin, and unary poly-time η force \
    superpolynomial q / η = 2^w / η (at least quasipolynomial for b1 = Θ((log κ)^2), and \
    exponential 2^Ω(κ) with q ≥ 2^(κ+3) under κ ≤ b1, requiring n = ω(κ) such as n = Θ(κ^2) for \
    subexponential-in-n LWE because n = O(κ) is vulnerable to poly-time lattice reduction), \
    strictly stronger than Micciancio-Peikert 2012 Theorem 6.3's polynomial-modulus LWE. Does not \
    formalize coset encoding or discrete-Gaussian MP12 encryption (#5293, #13172)."

register_result "bfv-rlwe-mul-and-one-time-indistinguishability" where
  title := "BFV Ring-LWE multiplication correctness and one-time fixed-message symmetric \
    indistinguishability"
  topic := "cryptography"
  sources := [
    { paper := Brakerski2012,
      theorem := unverified,
      locator := unverified },
    { paper := FanVercauteren2012,
      theorem := unverified,
      locator := unverified },
    { paper := LyubashevskyPeikertRegev2010,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.RLWE.BFV.decrypt_mul,
    Cslib.Crypto.RLWE.BFV.oneTime_advantage_le,
    Cslib.Crypto.RLWE.BFV.oneTime_indistinguishable_of_moduleLWEWith
  ]
  review := .recorded
  scope := "Formalizes BFV over Negacyclic (ZMod q) d: deterministic algebraic correctness and \
    closed-form worst-case ℓ_∞ noise bounds for rounded integer tensor multiplication and unscaled \
    relinearization under short integer secrets |s| ≤ B_s (decrypt_mul), plus concrete \
    (oneTime_advantage_le) and asymptotic single-ciphertext, fixed-two-message symmetric \
    eavesdropping indistinguishability (no public key, no evaluation keys, no CPA oracle, and no \
    adversary message choice; not full IND-CPA) under rank-1 DecisionModuleLWEWith for arbitrary \
    caller-supplied secret and error laws (including short integer secret laws matching \
    decrypt_mul)."

register_result "bgv-leveled-evaluation-and-one-time-confidentiality" where
  title := "BGV modulus switching, conditional leveled evaluation, and one-time fixed-message \
    confidentiality"
  topic := "cryptography"
  sources := [
    { paper := BrakerskiGentryVaikuntanathan2014,
      theorem := unverified,
      locator := unverified },
    { paper := GentryHaleviSmart2012,
      theorem := unverified,
      locator := unverified },
    { paper := LyubashevskyPeikertRegev2010,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.RLWE.BGV.modSwitch_correct,
    Cslib.Crypto.RLWE.BGV.leveledEval_correct_of_chain,
    Cslib.Crypto.RLWE.BGV.fixedMessage_advantage_le,
    Cslib.Crypto.RLWE.BGV.fixedMessage_of_moduleLWEWith
  ]
  review := .recorded
  scope := "Formalizes Ring-LWE BGV over Z_q[X]/(X^d + 1): deterministic worst-case ℓ_∞ bounds on \
    a shared short integer secret |s| ≤ B_s for residue-preserving modulus switching \
    (modSwitch_correct) and conditional L-level circuit evaluation along a caller-supplied \
    descending modulus chain (leveledEval_correct_of_chain, without a parameter/key-generation \
    family or runtime certificates), plus concrete (fixedMessage_advantage_le) and asymptotic \
    single-ciphertext, fixed-two-message symmetric eavesdropping confidentiality (Nat.Coprime t q; \
    no public key, no evaluation keys, no CPA oracle, and no adversary message choice; not full \
    IND-CPA) under rank-1 DecisionModuleLWEWith for arbitrary caller-supplied secret and error \
    laws (including short integer secret laws matching correctness)."

register_result "ckks-approximate-leveled-eval-and-one-time-confidentiality" where
  title := "CKKS symmetric approximate leveled evaluation and one-time fixed-message \
    confidentiality"
  topic := "cryptography"
  sources := [
    { paper := CheonKimKimSong2017,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.RLWE.CKKS.approx_eval_error_le,
    Cslib.Crypto.RLWE.CKKS.oneTime_advantage_le,
    Cslib.Crypto.RLWE.CKKS.oneTime_indistinguishable_of_moduleLWEWith
  ]
  review := .recorded
  scope := "Formalizes symmetric (not public-key) CKKS over Negacyclic (ZMod q) (2^m) with \
    base-2^b gadget key-switching and deterministic coefficientwise rounding: deterministic \
    worst-case canonical-embedding leveled approximate evaluation error bounds under short integer \
    secrets |s| ≤ B_s (approx_eval_error_le; no homomorphic bootstrapping circuits or modulus \
    raising), plus concrete (oneTime_advantage_le) and asymptotic single-ciphertext, fixed-two-\
    message symmetric eavesdropping confidentiality (no public key, no evaluation keys, no CPA \
    oracle, and no adversary message choice; not full IND-CPA) under rank-1 DecisionModuleLWEWith \
    for arbitrary caller-supplied secret and error laws (including short integer secret laws \
    matching approx_eval_error_le)."

register_result "tfhe-blind-rotation-and-programmable-bootstrapping" where
  title := "TFHE CMux blind rotation and programmable bootstrapping correctness"
  topic := "cryptography"
  sources := [
    { paper := ChillottiGamaGeorgievaIzabachene2016,
      theorem := unverified,
      locator := unverified },
    { paper := GentrySahaiWaters2013,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.RLWE.TFHE.phase_pbs,
    Cslib.Crypto.RLWE.TFHE.pbs_correct,
    Cslib.Crypto.RLWE.TFHE.pbs_correct_of_scaled,
    Cslib.Crypto.RLWE.TFHE.pbs_decode_correct
  ]
  review := .recorded
  scope := "Deterministic algebraic correctness and worst-case base-2^b gadget ℓ_∞ noise bounds \
    only (no computational security proof, no bootstrapping-key or circular-security reduction, \
    and no Gaussian noise distribution analysis) for the TFHE programmable bootstrapping (PBS) \
    pipeline over Negacyclic (ZMod q) d: negacyclic LUT test polynomials, n-step RGSW CMux blind \
    rotation, sample extraction, LWE key-switching and modulus switching, and end-to-end PBS phase \
    and decoding correctness (pbs_decode_correct)."

register_result "threshold-fhe-one-round-smudging-simulation" where
  title := "Unconditional statistical simulation for 1-round threshold BFV and BGV decryption"
  topic := "cryptography"
  sources := [
    { paper := AsharovJainLopezAltTromerVaikuntanathanWichs2012,
      theorem := unverified,
      locator := unverified },
    { paper := BonehGennaroGoldfederJainKimRasmussenSahai2018,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.RLWE.ThresholdFHE.partialDecrypt_multi_closeTo,
    Cslib.Crypto.RLWE.ThresholdFHE.bfv_partialDecrypt_sim_dist_le,
    Cslib.Crypto.RLWE.ThresholdFHE.bgv_partialDecrypt_sim_dist_le,
    Cslib.Crypto.RLWE.ThresholdFHE.replicated_partialDecrypt_multi_closeTo
  ]
  review := .recorded
  scope := "Information-theoretic (zero computational assumptions) statistical simulation of \
    1-round static passive (honest-but-curious) threshold partial decryption with polynomial noise \
    smudging for additive n-of-n sharing and general monotone access structures \
    (replicatedAccessScheme), given fixed ciphertexts cts under a single secret sharing and fresh \
    smudging polynomials per decryption (CloseTo bound ∑_k (d * B_e k) / (2 * B_sm + 1)). \
    Simulators are noncomputable ideal PMFs with no PPT witnesses; adaptive corruption and \
    distributed key generation (DKG) are outside scope."

register_result "bdlop-commitment-relaxed-binding-msis" where
  title := "BDLOP lattice commitment relaxed-opening binding concrete reduction step to Hermite \
    Module-SIS"
  topic := "cryptography"
  sources := [
    { paper := BaumDLOP2018,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.isPPT_bdlopBindingToHermiteSIS,
    Cslib.Crypto.bdlop_binding_succProbability_le_hermiteExperiment
  ]
  review := .recorded
  scope := "Concrete-only binding reduction (no asymptotic HermiteModuleSIS theorem yet, as \
    bridging unstructured uniform ModuleSIS to Hermite ModuleSIS is not proved in this module): \
    reduces systematic-key relaxed-opening binding of BDLOP lattice commitments \
    (bdlopBindingExperiment) to ModuleSIS.hermiteExperiment via the certified uniform strict-PPT \
    solver bdlopBindingToHermiteSIS, bounding binding success by Hermite Module-SIS success plus \
    modular-sampling slack (l * k_s * d) / 2^prec."

register_result "bdlop-commitment-hiding-module-lwe" where
  title := "BDLOP lattice commitment computational hiding from Decision Module-LWE"
  topic := "cryptography"
  sources := [
    { paper := BaumDLOP2018,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.bdlop_hiding_advantage_le_moduleLWE,
    Cslib.Crypto.bdlop_hiding_indistinguishable_uniform,
    Cslib.Crypto.bdlop_hiding_indistinguishable,
    Cslib.Crypto.isPPT_bdlopAdaptiveHidingDistinguisher,
    Cslib.Crypto.bdlop_adaptive_hiding
  ]
  review := .recorded
  scope := "Under DecisionModuleLWEWith, proves asymptotic two-stage adaptive chosen-message \
    computational hiding (bdlop_adaptive_hiding) against uniform strict-PPT \
    Encryption.AdversaryOf (List (List ℕ)) adversaries via the certified uniform strict-PPT \
    distinguisher bdlopAdaptiveHidingDistinguisher (isPPT_bdlopAdaptiveHidingDistinguisher) and \
    uniform-translation invariance of t₂ from bdlop_hiding_indistinguishable_uniform at m = 0, \
    alongside non-adaptive asymptotic hiding for fixed deterministic poly-time message families \
    (bdlop_hiding_indistinguishable_uniform and bdlop_hiding_indistinguishable via \
    BDLOP.bdlopHidingWordProc) and a concrete <= hiding bound \
    (bdlop_hiding_advantage_le_moduleLWE, proved from exact game equalities using an uncertified \
    ProbComp.uniform reduction over ZMod q). All hiding games and ensembles draw systematic keys \
    from exact-uniform bdlopSystematicKeyLaw and arbitrary randomness laws (r₁Law, r₂Law, r₃Law) \
    without fair-coin PPT KeyGen or Commit samplers."

register_result "labrador-one-round-coordinate-star-extraction" where
  title := "Generic 1-round LaBRADOR coordinate-star relaxed extraction and JL soundness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.Labrador.extractCRound_sound,
    Cslib.Crypto.Protocols.Labrador.collideFoldBundles_sound,
    Cslib.Crypto.Protocols.Labrador.omega_bad_fraction_le,
    Cslib.Crypto.Protocols.Labrador.psi_bad_fraction_le,
    Cslib.Crypto.Protocols.Labrador.finalizeJL_sound,
    Cslib.Crypto.Protocols.Labrador.jlFailure_prob_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; audit record on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) of library-original \
    (original := true; no external source locators claimed) 1-round LaBRADOR coordinate-star \
    relaxed extraction and JL soundness theorems (extractCRound_sound, \
    collideFoldBundles_sound, omega_bad_fraction_le, psi_bad_fraction_le, finalizeJL_sound, \
    jlFailure_prob_le) and opened definitions in \
    CslibFrontier.Crypto.Protocols.Labrador.Protocol. Title and scope accurately restrict to \
    generic 1-round non-ZK coordinate-star extraction."
  scope := "Library-original explicit-constant 1-round relaxed extraction for the non-ZK LaBRADOR \
    folding step over any SplittingRingSpec (motivated by Beullens–Seiler, CRYPTO 2023; no \
    external theorem locators claimed): extracts r relaxed openings with r-independent norm \
    factors (D = 118, inner Module-SIS bound 472 * bZComp) from O(r²) CoordStar transcripts, \
    extracts explicit ℓ₂ Module-SIS collisions from colliding FoldBundles, and proves random-\
    linear-combination bad-set fraction and Johnson–Lindenstrauss norm-check failure bounds. \
    Covers a single folding round without multi-round forking or recursion."

register_result "lwe-block-matrix-growing-single-server-cpir" where
  title := "Nontrivial-communication, efficient growing LWE block-matrix single-server \
    computational PIR family (with o(N) sublinearity when s * B = ω(n * w))"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.PIR.Computational.lweBlockFamily_secure_nontrivial_efficient,
    Cslib.Crypto.Protocols.PIR.Computational.lweBlockFamilyComm_isLittleO_dbBits
  ]
  review := .recorded
  scope := "Library-original asymptotic growing-family formalization of stateless one-round 2D \
    s κ × s κ block-matrix single-server computational PIR over ZMod (2^(w κ)) (motivated by \
    SimplePIR, Regev 2009, and Kushilevitz–Ostrovsky 1997; no external theorem locators claimed): \
    for unary polynomial-time n, w, η, s, B satisfying the noise margin and eventual \
    nontrivial-communication condition 2 * (n κ + 1) * w κ < s κ * B κ, simultaneously proves \
    zero-error correctness, adaptive chosen-index computational privacy over Fin (s κ ^ 2) under \
    standard DecisionLWE with centered-binomial noise, worst-case wire bound \
    2 * s κ * (n κ + 1) * w κ, eventual nontrivial communication strictly below database bit size \
    s κ ^ 2 * B κ (lweBlockFamily_secure_nontrivial_efficient; C κ < s κ ^ 2 * B κ alone admits \
    Θ(N) schedules), asymptotic o(s κ ^ 2 * B κ) sublinearity whenever \
    2 * (n κ + 1) * w κ = o(s κ * B κ) (lweBlockFamilyComm_isLittleO_dbBits), and full \
    honest-party PPT/polynomial-time efficiency (IsEfficient)."

register_result "simplepir-offline-hint-multi-query-cpir" where
  title := "Fixed-database offline-hint SimplePIR correctness and deterministic-adaptive \
    multi-query LWE privacy (non-sublinear, uncertified runtime)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.PIR.Computational.isCorrect_simplePIROfflineOnline,
    Cslib.Crypto.Protocols.PIR.Computational.isStatCorrectFor_simplePIROfflineOnline,
    Cslib.Crypto.Protocols.PIR.Computational.simplePIROfflineOnline_multiQueryAdvantage_le,
    Cslib.Crypto.Protocols.PIR.Computational.isMultiQueryCompPrivate_simplePIROfflineOnline
  ]
  review := .recorded
  scope := "Library-original formalization of offline-hint SimplePIR over ZMod (2^(w κ)) in the \
    OfflineOnlineCPIR model (motivated by Henzinger–Hong–Corrigan-Gibbs–Meiklejohn–\
    Vaikuntanathan, USENIX Security 2023, and Regev 2009; no external theorem locators claimed): \
    0 client setup upload, deterministic r * n κ * w κ-bit offline hint D * A on a shared public \
    CRS matrix A, c * w κ online upload and r * w κ online download per query, unbounded-query \
    zero-error correctness under the worst-case noise margin (isCorrect_simplePIROfflineOnline), \
    Q-query statistical correctness with error Q * 2 exp(-(2^(w κ - B - 1))^2 / (η κ * c * \
    (2^B - 1)^2)) for the protocol's own centered-binomial noise assuming only B < w κ \
    (isStatCorrectFor_simplePIROfflineOnline, a library-original Hoeffding bound, not the \
    source's noise analysis), and concrete plus asymptotic \
    uniform strict-PPT Q-query adaptive honest-but-curious privacy under standard DecisionLWE. \
    Database dimensions (r, c, B), database D, and query count Q are fixed outside κ (so online \
    communication (c + r) * w κ is not asymptotically sublinear in |D|), adaptive strategies are \
    deterministic, and honest-party machine runtime certificates remain open (#12909)."
