/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.McEliece.WordEquivalence

/-!
# Li–Deng–Wang (1994) OW-CPA equivalence of McEliece and Niederreiter PKE
-/

register_result "mceliece-niederreiter-owcpa-equivalence" where
  title := "OW-CPA equivalence of McEliece and Niederreiter public-key encryption"
  topic := "cryptography"
  sources := [
    { paper := LiDengWang1994, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.McEliece.wordMcElieceOWCPA_iff_wordNiederreiterOWCPA
  ]
  corollaries := [
    Cslib.Crypto.Protocols.McEliece.wordNiederreiterOWCPA_of_wordMcElieceOWCPA,
    Cslib.Crypto.Protocols.McEliece.wordMcElieceOWCPA_of_wordNiederreiterOWCPA
  ]
  review := .recorded
  reviewNote := "Bibliographic metadata verified (IEEE Trans. Inf. Theory 40(1), pp. 271-273, \
    1994, doi:10.1109/18.272496), but primary PDF unavailable in the 2026-12-27 automated check \
    (#23185): LiDengWang1994 is paywalled on IEEE Xplore and the SMU institutional page \
    (https://ink.library.smu.edu.sg/sis_research/1959/) returned no accessible PDF. Internal \
    section/theorem locators remain unverified."
  scope := "Word-level asymptotic OW-CPA equivalence between McEliece and Niederreiter PKE over \
    randomized secret-code binary linear code families. (1) Adversary class: uniform strict-PPT \
    Turing machines (IsPPTOn (encKeyedInput encBits) encBits); both reductions \
    mcElieceToNiederreiterWord and niederreiterToMcElieceWord carry explicit uniform IsPPTOn \
    certificates (isPPTOn_mcElieceToNiederreiterWord, isPPTOn_niederreiterToMcElieceWord). \
    (2) Randomness: key generation draws a fresh secret binary linear code and decoding trapdoor \
    (G, H, td) per key from the uniform strict-PPT sampler params.codeGen (IsPPTOn encUnary \
    encWordCodeSample), alongside executable strict-PPT masking and error samplers: \
    Option-returning sampleGLBits and samplePermList (proven within 2^(-κ) total variation \
    distance of some-embedded exact uniform, returning none on retry exhaustion) and \
    sampleSubsetProgram (within 2^(-κ) total variation distance of exact uniform); the concrete \
    advantage inequalities (owAdvantage_niederreiter_le_mcElieceWord, \
    owAdvantage_mcEliece_le_niederreiterWord) carry an explicit 7 * 2^(-κ) additive overhead. \
    (3) Objects proved secure vs. correct: mcElieceWordPKE and niederreiterWordPKE sample fresh \
    (G, H, td) from params.codeGen κ, mask G or H with (S, P) or (M, P), pack td of length \
    params.trapdoorLen κ into sk, and use Option (List Bool) keys and ciphertexts, emitting \
    (none, none) with probability 1 at κ = 0 and at most (3/4)^(4κ) + (2⁻¹)^κ overall \
    (eval_mcElieceWordKeyGen_none_le, eval_niederreiterWordKeyGen_none_le), with \
    encrypt none _ = pure none, decrypt none _ = none, and decrypt _ none = none; \
    mcElieceWordEncrypt, mcElieceWordDecrypt, niederreiterWordEncrypt, and \
    niederreiterWordDecrypt validate exact key lengths (k * k + n * n + trapdoorLen κ and \
    r * r + n * n + trapdoorLen κ), vector lengths, and exact Niederreiter error Hamming weight \
    t = params.weight κ, failing closed to none on malformed inputs; mcElieceWordPKE_correct and \
    niederreiterWordPKE_correct prove completeness on emitted (some pk, some sk) pairs using the \
    secret trapdoor passed to params.decodeWord and params.synDecodeWord; \
    isPPTOn_mcElieceWordKeyGen, isPPTOn_mcElieceWordEncrypt, \
    computableInPolyTime_mcElieceWordDecrypt, isPPTOn_niederreiterWordKeyGen, \
    isPPTOn_niederreiterWordEncrypt, and computableInPolyTime_niederreiterWordDecrypt certify \
    the underlying mcElieceWord* and niederreiterWord* operations rather than the Option-wrapped \
    PKE fields directly; and the OW-CPA games (WordMcElieceOWCPA, WordNiederreiterOWCPA) and \
    both reductions abort to out-of-length rejection words on none or malformed inputs without \
    calling A. (4) Quantifiers and parameters: universally quantified over every WordCodeParams \
    family (polytime dim, codim, blockLen, weight, trapdoorLen, strict-PPT secret-code sampler \
    codeGen supported on FiniteCode (dim κ) (codim κ) (blockLen κ), and polytime trapdoor \
    decoders); growing-dimension randomized multi-code non-vacuity and constant-dimension k = 4 \
    falsification are checked in CslibFrontierTests.Crypto.McEliece. (5) Assumptions: \
    equivalence between WordMcElieceOWCPA params and WordNiederreiterOWCPA params with no \
    auxiliary hardness assumptions. (6) Deviations from textbook McEliece/Niederreiter OW-CPA: \
    (a) uniform strict PPT (IsPPTOn) rather than algorithms whose runtime bound may fail with \
    negligible probability; (b) Option-returning 2^(-κ)-close-to-uniform (S, P), (M, P), and \
    error-weight samplers (failing closed to none on retry exhaustion and aborting OW-CPA games \
    and reductions to out-of-length rejection words without calling A) rather than exact \
    infallible uniform samplers; (c) params.codeGen is a total strict-PPT sampler emitting \
    secret trapdoors of fixed bit-length params.trapdoorLen κ; (d) only OW-CPA is claimed \
    (IND-CPA/CCA2 and Goppa key-indistinguishability are out of scope)."
