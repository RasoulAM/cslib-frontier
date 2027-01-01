/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.BonehFranklinIBE.Security
import CslibFrontier.Crypto.Computational.ElGamal.MultiUser
import CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved
import CslibFrontier.Crypto.Computational.LinearEncryption.Security
import CslibFrontier.Crypto.Computational.RSAAttacks
import CslibFrontier.Crypto.Computational.RabinFactoring
import CslibFrontier.Crypto.Computational.SchnorrSignature.Security

/-!
# Collected results: Public-key cryptography atlas

Result registry entries covering public-key encryption, selective-ID Boneh–Franklin IBE,
Schnorr signatures, interleaved CCA equivalence, and Rabin/square-root factoring reductions.
-/

register_result "boneh-franklin-basicident-selective-rom-security" where
  title := "Selective-ID ROM security of target-group Boneh-Franklin BasicIdent from Decision BDH"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.BonehFranklinIBE.advantage_bfSelectiveROMGame_dbdhReal_le,
    Cslib.Crypto.BonehFranklinIBE.bfSelectiveROMSecure_of_decisionBDH
  ]
  review := .recorded
  scope := "Library-original selective-ID, target-group-message variant of word-level \
    Boneh-Franklin BasicIdent over any BiDecodablePairingGroupFamily P, polynomial-time canonical \
    target-group membership predicate cm : CanonicalElemMembership P.GT.toFamily, and \
    group-parameter generator setupGen : ℕ → ProbComp P.G₀.Desc. Proves \
    BFSelectiveROMSecure P cm setupGen (pre-setup target commitment, single exact lazy nonzero \
    oracle H₁ : ID → G₁ \\ {0}, canonical G₀/G₁/GT subgroup, non-identity, and pair-framing \
    validation without an equal-word-length restriction, and P.G₀.sampleNonzeroExp nonzero \
    master-secret and encryption-coin sampling) directly under PairingGroupFamily.DecisionBDH via \
    certified uniform strict-PPT reduction bfDBDHDistinguisher; concrete bound \
    advantage_bfSelectiveROMGame_dbdhReal_le gives (B + 2) / 2 ^ n + 3 * E[1 / q] whenever \
    Q₁ (n + L) + Q₂ (n + L) ≤ B * 2 ^ L. Distinct from Boneh-Franklin (2003) §4.1 Theorem 4.1 \
    (adaptive IND-ID-CPA under CBDH with two ROs) and Boneh-Shoup (v0.6) Theorem 15.6."

section
open Cslib.Crypto.PrimeOrderGroupFamily

register_result "schnorr-signature-rom-euf-cma" where
  title := "Schnorr signatures achieve adaptive EUF-CMA security under discrete log in the ROM"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Theorem 19.7 and Lemma 19.8 (eq. (19.10))",
      locator := "v0.6, Section 19.2.2, printed pp. 764, 768–769 (PDF pp. 778, 782–783)" }
  ]
  theorems := [
    succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le,
    DiscreteLog.eufCma_schnorrNativeROMScheme,
    DiscreteLog.schnorrSetupEufCma
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI 6-point primary-source check on PR #21273 \
    (Gemini, 2026-12-23, commit 7154da895a33, unchanged in meaning at 9a43cb7e50d7, \
    https://github.com/cslib-community/cslib-frontier/pull/21273#issuecomment-8008614040; not \
    human review) against BonehShoup2023 v0.6 \
    (https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf, Jan. 2023, SHA-256 \
    67bc4507f755, Section 8.10.2 pp. 327-332, Def. 10.9 p. 413, Attack Game 13.1 / Def. 13.2 \
    pp. 529-530, Section 19.2.2 Theorem 19.7 / Lemma 19.8 / eq. (19.10) printed pp. 764 and \
    768-769): verified succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le, \
    DiscreteLog.eufCma_schnorrNativeROMScheme, and DiscreteLog.schnorrSetupEufCma via certified \
    strict-PPT forking reductions schnorrForkingAdversary and schnorrSetupForkingAdversary, \
    with randomized setup, withheld-description equivalence, and sampling-slack scope disclosed \
    (alongside the #23185 check at commit f8f729208858, 2026-12-27, \
    results/source-check-audit.md, which verified schnorrNativeROMScheme for deterministic \
    setups)."
  scope := "Proves setup-aware adaptive EUF-CMA security (SchnorrSetupEUFCMA, combining \
    Boneh–Shoup Attack Game 13.1 / Definition 13.2, pp. 529–530, in the ROM of Section 8.10.2 \
    with Definition 10.9's efficient group-family parameterization, p. 413, whenever setup is \
    efficiently sampled) via DiscreteLog.schnorrSetupEufCma for the native word-level Schnorr \
    signature scheme (using actual schnorrSigKeyGen and sampleExp nonces) over any (possibly \
    randomized) group-parameter setup : ℕ → PMF F.Desc whose supported encoded descriptions have \
    length bounded by a polynomial in n and unary polytime challenge width satisfying \
    2 ^ width n ≤ F.order d on (setup n).support and negligible 1 / 2 ^ width n, giving every \
    uniform strict oracle-PPT forger (1^n, d, pk) via F.encDiscreteLogInput under \
    PrimeOrderGroupFamily.DiscreteLog setup via certified uniform strict-PPT reduction \
    schnorrSetupForkingAdversary. Also proves public-key-only ROMSignature.EUFCMA via \
    DiscreteLog.eufCma_schnorrNativeROMScheme for deterministic description : ℕ → F.Desc via \
    schnorrForkingAdversary; because ROMSignature.wordEufCmaGame passes only (1^n, pk) and \
    withholds description n from uniform forgers, it is proved equivalent to d-aware \
    SchnorrSetupEUFCMA whenever description is ComputableInPolyTime \
    (schnorrSetupEUFCMA_pure_iff_eufCma) and is not guaranteed to match it without that \
    assumption. Concrete bound succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le bounds \
    the ideal-sampling typed game eufCmaGame (F.schnorrWordROMScheme d m) A for any \
    (Qs, Qro)-call-bounded typed Forger (F.Carrier d) when 2 ^ m ≤ F.order d with \
    (Qs + Qro) / 2 ^ n simulator-sampling slack from schnorrSampledSimulate (not \
    schnorrNativeROMScheme, which adds (Qs + 1) / 2 ^ n key/nonce slack via \
    closeTo_eufCmaGame_schnorrNativeROMScheme) via Bellare–Neven (2006) Lemma 1 / \
    Pointcheval–Stern (2000) forking (Boneh–Shoup v0.6, Lemma 19.8 and eq. (19.10), printed \
    pp. 768–769)."

end

register_result "rabin-inversion-factoring-equivalence" where
  title := "Polynomial-time equivalence of Rabin squaring inversion and Blum-modulus factoring"
  topic := "cryptography"
  sources := [
    { paper := GoldwasserBellare2008,
      theorem := "Theorem 2.38 (with Lemma 2.43 and Proposition 2.44)",
      locator := "Section 2.3.4, pp. 29–32 (Blum moduli after Definition 2.45, p. 32)" },
    { paper := Rabin1979,
      theorem := "Theorems 1–2",
      locator := "MIT/LCS/TR-212, Section 4, printed pp. 11–14 (PDF pp. 15–18)" }
  ]
  theorems := [
    Cslib.Crypto.rabinOneWay_of_factoringHard,
    Cslib.Crypto.factoringHard_of_rabinOneWay,
    Cslib.Crypto.rabinOneWay_iff_factoringHard
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    GoldwasserBellare2008 (https://cseweb.ucsd.edu/~mihir/papers/gb.pdf, July 2008, SHA-256 \
    51f3fa54d874, Section 2.3.4 Theorem 2.38, Lemma 2.43, Prop. 2.44, Def. 2.45, pp. 29-32) and \
    Rabin1979 (https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TR-212.pdf, Jan. 1979, \
    SHA-256 e8b37a44d25a, Section 4 Theorems 1-2, printed pp. 11-14): verified all 3 theorems \
    with dyadic preimage sampling and BlumGen parameterization disclosed in scope."
  scope := "For any arbitrary Blum modulus generator gen : BlumGen (N = p * q with distinct \
    primes p ≡ q ≡ 3 mod 4; generator-parameterized Blum factoring follows \
    Hofheinz–Kiltz–Shoup 2013 Definition 3 and Section 6), constructs certified uniform \
    strict-PPT reductions rabinToFactor and factorToRabin proving RabinOneWay gen ↔ \
    FactoringHard gen. RabinOneWay formalizes all-root inversion of x ^ 2 % N (matching \
    Goldwasser–Bellare Section 2.3.4's SQUARE_n rather than Section 2.3.5's Blum–Williams Q_n \
    one-way trapdoor permutation property of Theorem 2.47, which is not included), using a \
    library-original dyadic all-residue 2 * N.bits.length-bit preimage sampling variant in \
    rabinInversionGame and rabinToFactor (avoiding modular rejection-sampling error) that yields \
    the concrete factor-3 reduction bound Pr[rabinInversionGame] ≤ 3 * Pr[factoringGame]."

register_result "elgamal-multi-user-adaptive-ind-cpa" where
  title := "Tight adaptive multi-user, multi-challenge ElGamal IND-CPA security under DDH"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Exercise 11.11",
      locator := "v0.6, Section 11.8, printed pp. 461–462 (PDF pp. 477–478)" }
  ]
  theorems := [
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_multiUserAdaptiveProbGame_le_ddh,
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.multiUserAdaptiveProb_indcpa,
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.multiUserAdaptiveUncappedProb_indcpa
  ]
  review := .recorded
  scope := "Over any DecodablePrimeOrderGroupFamily with deterministic group-description \
    schedule d : ℕ → F.Desc, proves tight adaptive left-or-right oracle multi-user, \
    multi-challenge IND-CPA security for executable ProbComp multiplicative group-element \
    ElGamal (messages validated by F.isElem; user keys generated via F.sampleNonzeroExp and \
    ciphertexts via F.elGamalEncryptProb F.isElem) under F.DDH (PMF.pure ∘ d) against uniform \
    IsOraclePPT adversaries (motivated by Bellare-Boldyreva-Micali 2000 via Boneh-Shoup \
    Exercises 10.8, 10.9, and 10.11). The oracle adaptiveElGamalProbReply looks up \
    pks[qry.userIdx]? and fails closed with pure [] whenever pks.length ≤ qry.userIdx or \
    pk = 0 (pk ≠ 0 guard, with non-empty ciphertext decryption verified by \
    elGamalDecryptDet_adaptiveElGamalProbReply). DDH.multiUserAdaptiveProb_indcpa assumes \
    unary polytime users and challenges; DDH.multiUserAdaptiveUncappedProb_indcpa assumes \
    unary polytime users and PolynomiallyBounded (fun n => (F.encDesc (d n)).length). \
    Concrete bound advantage_multiUserAdaptiveProbGame_le_ddh achieves factor-2 two-world \
    advantage without users * challenges hybrid loss plus additive \
    2 * (1 / q + 2 * users * (1 + 2 * challenges) / 2 ^ n) + \
    2 * ((users + challenges) / q + (users + challenges) / 2 ^ n) sampling slack \
    (q = F.order (d n))."

register_result "bbs-linear-encryption-dlin-ind-cpa" where
  title := "Boneh–Boyen–Shacham Linear Encryption achieves IND-CPA security under DLIN"
  topic := "cryptography"
  sources := [
    { paper := BonehBoyenShacham2004,
      theorem := "Linear Encryption semantic security under DLIN (unnumbered)",
      locator := "Authors' copy, Section 3.2.1, p. 4" }
  ]
  theorems := [
    Cslib.Crypto.LinearEncryption.advantage_cpa_dlin_le,
    Cslib.Crypto.LinearEncryption.DLIN.indcpaOn_linearEncryptGroupProb,
    Cslib.Crypto.LinearEncryption.DLIN.indcpa_linearBitEncryptProb,
    Cslib.Crypto.LinearEncryption.DLIN.wordINDCPA_linearWordEncryptProb,
    Cslib.Crypto.LinearEncryption.DLIN.wordINDCPAOracle_linearWordEncryptProb
  ]
  review := .recorded
  scope := "Proves concrete and asymptotic chosen-plaintext security (group-element INDCPAOn, \
    single-bit INDCPA, multi-bit WordINDCPA, and oracle WordINDCPAOracle) for hardened \
    Boneh–Boyen–Shacham Linear Encryption (non-degenerate key generation via \
    PrimeOrderGroupFamily.sampleNonzeroExp, non-cancelling encryption coins via \
    sampleLinearCoins, and canonical public-key/plaintext subgroup validation via \
    isWellFormedLinearPublicKey and isElem) over a deterministic PrimeOrderGroupFamily schedule \
    d : ℕ → F.Desc under DLIN F (fun n => PMF.pure (d n)) via certified 1-call uniform \
    strict-PPT reduction cpaToDLINDistinguisher. Concrete bound advantage_cpa_dlin_le incurs \
    additive slack 10 / 2 ^ n + 13 / F.order (d n) under subgroup-membership soundness hmem \
    (∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d)) and message-encoding soundness \
    hsound; indcpaOn_linearEncryptGroupProb additionally requires polytime valid and encodeMsg; \
    wordINDCPA_linearWordEncryptProb and wordINDCPAOracle_linearWordEncryptProb additionally \
    require ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool (hisElem) and \
    ComputableInPolyTime d encUnary F.encDesc."

register_result "interleaved-multi-challenge-cca-equivalence" where
  title := "Equivalence of single-challenge 1CCA and interleaved multi-challenge CCA security"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Theorem 12.1",
      locator := "v0.6, Section 12.1, printed pp. 468–469 (PDF pp. 484–485)" }
  ]
  theorems := [
    Cslib.Crypto.Encryption.INDCCA2On.indcca2InterleavedOn,
    Cslib.Crypto.Encryption.indcca2InterleavedOn_iff_indcca2On,
    Cslib.Crypto.Encryption.INDCCA2.indcca2Interleaved,
    Cslib.Crypto.Encryption.WordINDCCA2.wordINDCCA2Interleaved
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    BonehShoup2023 v0.6 (https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf, Jan. \
    2023, SHA-256 67bc4507f755, Section 12.1, Attack Game 12.1, Defs. 12.1-12.2, Theorem 12.1, \
    printed pp. 467-469): verified InterleavedCCA2AdversaryOf, interleavedCca2GameOn, \
    INDCCA2On.indcca2InterleavedOn, indcca2InterleavedOn_iff_indcca2On, and Bool/Word corollaries."
  scope := "Proves that single-challenge adaptive chosen-ciphertext security (INDCCA2On, \
    INDCCA2, WordINDCCA2; Boneh–Shoup Attack Game 12.1 and Definition 12.2, printed pp. \
    467–468) is equivalent to fully adaptive interleaved-query multi-challenge CCA security \
    (INDCCA2InterleavedOn, Definition 12.1) against uniform strict oracle-PPT adversaries, via \
    certified hybrid reduction interleavedToSingle with dyadic round-index sampling \
    (dyadicSize (Q n) hybrid scaling). Assumes [Inhabited Msg] (on INDCCA2On / iff) and \
    standard PPT/polytime scheme certificates (hvalid, hkeyGen, hencrypt, hdecrypt)."

register_result "nontrivial-sqrt-one-factors-modulus" where
  title := "A nontrivial square root of 1 modulo N yields a proper factor of N"
  topic := "cryptography"
  sources := [
    { paper := AroraBarak07,
      theorem := "Lemma 20.24",
      locator := "Web draft (2007-01-08), Chapter 20, printed p. 428 (PDF p. 444)" }
  ]
  theorems := [
    Cslib.Crypto.gcd_sub_one_proper_of_sq_modEq_one,
    Cslib.Crypto.gcd_add_one_proper_of_sq_modEq_one
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against AroraBarak07 \
    (https://theory.cs.princeton.edu/complexity/book.pdf, web draft 2007-01-08, SHA-256 \
    da0881782a35, Lemma 20.24, printed p. 428) and BonehShoup2023 v0.6 \
    (https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf, SHA-256 67bc4507f755, \
    Section 16.4.1, printed p. 697): verified gcd_sub_one_proper_of_sq_modEq_one and \
    gcd_add_one_proper_of_sq_modEq_one match the nontrivial square-root factoring congruences."
  scope := "For any natural numbers N and y satisfying y ^ 2 ≡ 1 [MOD N], y ≢ 1 [MOD N], and \
    y + 1 ≢ 0 [MOD N], proves 1 < Nat.gcd (y - 1) N < N and 1 < Nat.gcd (y + 1) N < N, derived \
    from the general square-congruence factoring lemmas gcd_sub_proper_of_sq_modEq and \
    gcd_add_proper_of_sq_modEq (Boneh–Shoup v0.6, Section 16.4.1, printed p. 697). Purely \
    number-theoretic; makes no cryptographic or runtime assumptions."
