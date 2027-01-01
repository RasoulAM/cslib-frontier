/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig

/-!
# Collected results: Salted random-oracle linkable ring signatures in AI-ROM and BF-ROM
-/

register_result "airom-salted-lrs-correctness" where
  title := "Verification correctness, linkability correctness, and deterministic key-image \
    uniqueness for bound salted random-oracle linkable ring signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.saltedLrsVerify_sign,
    Cslib.Crypto.AIROM.saltedLrsLink_sign_sign,
    Cslib.Crypto.AIROM.saltedLrsLink_of_binds
  ]
  corollaries := [
    Cslib.Crypto.AIROM.keyImage_saltedLrsSign,
    Cslib.Crypto.AIROM.saltedLrsBinds_sign,
    Cslib.Crypto.AIROM.keyImage_eq_of_binds,
    Cslib.Crypto.AIROM.run_saltedLrsVerifyComp,
    Cslib.Crypto.AIROM.run_saltedLrsSignComp
  ]
  review := .recorded
  scope := "Library-original formalization in \
    CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.{Defs,Comp} of a CryptoNote / \
    LSAG-style linkable ring signature over a salted random oracle H : Salt x (Tg + ChalIn) -> R \
    with deterministic key image I = sk * toPt (H (a, inl (tagImg pk))) and cyclic salted ring \
    challenges c (j + 1) = toSc (H (a, inr (ring, I, m, s j * g + c j * ring j, \
    s j * h (ring j) + c j * I))). saltedLrsVerify_sign proves exact verification correctness at \
    every signer position for every oracle, salt, message, nonce, and filler responses; \
    saltedLrsLink_sign_sign proves that two honest signatures by the same secret key link across \
    arbitrary rings (of arbitrary sizes), messages, and positions; saltedLrsLink_of_binds proves \
    deterministic key-image uniqueness for SaltedLRSBinds (a corollary of smul_left_injective: \
    for a nonzero generator in a torsion-free module over a domain, any two signatures bound to \
    the same public key share the same key image and link). saltedLrsLink_of_binds does not \
    inspect saltedLrsVerify; verification-to-binding linkability soundness (extracting a \
    SaltedLRSBinds witness from a verifying signature via forking) is not formalized and remains \
    open."

register_result "airom-salted-lrs-bounds" where
  title := "Salt-freshness BF-ROM and AI-ROM lifting steps for salted random-oracle linkable \
    ring signature experiments"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedLrsForge_le_of_saltFresh_le,
    Cslib.Crypto.AIROM.bfrom_saltedLrsAnon_le_of_saltFresh_le,
    Cslib.Crypto.AIROM.airom_saltedLrsForge_le_of_saltFresh_le,
    Cslib.Crypto.AIROM.airom_saltedLrsForge_le_two_of_saltFresh_le,
    Cslib.Crypto.AIROM.airom_saltedLrsAnon_le_of_saltFresh_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.bfrom_salted_search_le,
    Cslib.Crypto.AIROM.bfrom_salted_dist_le,
    Cslib.Crypto.AIROM.airom_saltedLrsForge_le_of_advice_eq_zero_of_rom_le,
    Cslib.Crypto.AIROM.airom_saltedLrsAnon_le_of_advice_eq_zero_of_rom_le,
    Cslib.Crypto.AIROM.isQueryBounded_saltedLrsForgeExperiment,
    Cslib.Crypto.AIROM.isQueryBounded_saltedLrsAnonExperiment
  ]
  review := .recorded
  scope := "Salt-freshness lifting steps (not standalone LRS unforgeability or anonymity bounds) \
    in CslibFrontier.Crypto.Models.AIROM.SaltFresh and \
    CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.{Games,Bounds}. A generic \
    salt-freshness reduction shows that for every experiment over an oracle Salt x E -> R that \
    samples a uniform salt a and runs a salt-indexed body, every P-bit-fixing oracle yields \
    success probability (resp. distinguishing advantage) at most P / |Salt| + eps whenever \
    every salt-fresh P-bit-fixing oracle (no fixed coordinate at the experiment salt) yields at \
    most eps, since at most P salts carry a fixed coordinate. It is instantiated for the \
    adaptive q-signing-query fixed-ring unforgeability experiment and the one-shot \
    signer-anonymity experiment, with experiment query counts (q + 1) * T + (4 * q + 2) * n and \
    2 * T + 4 * n, and lifted to the AI-ROM through bit-fixing presampling. S = 0 corollaries \
    reduce to the plain random-oracle premise with no salt or presampling terms. Every bound \
    assumes a salt-fresh BF-ROM premise on the exact same LRS game and adversary; no LRS \
    reduction to a distinct hardness or extraction experiment is proved, and LRS unforgeability \
    and anonymity reductions remain open. Because AIROMAdversary is computationally unbounded, an \
    explicit 1-query anonymity adversary can recover sk 0 by discrete logarithm and query \
    (a, .inl (spec.tagImg (ring 0))) once to test keyImage != sk 0 * toPt v, breaking \
    SaltFreshDistBound with advantage 1 - O(1 / |G|)."

register_result "airom-salted-lrs-asymptotic" where
  title := "Asymptotic salt-freshness AI-ROM lifting steps for salted random-oracle linkable \
    ring signature experiments"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.negligible_airom_saltedLrsForge_of_saltFresh_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedLrsAnon_of_saltFresh_le
  ]
  corollaries := []
  review := .recorded
  scope := "Asymptotic salt-freshness lifting steps (not standalone LRS unforgeability or \
    anonymity theorems) in \
    CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Asymptotic with every adversary \
    hypothesis required only eventually. The unforgeability experiment uses the factor-2 search \
    form with the single linear budget (S k + k + 1) * T_exp k and needs only \
    Negligible (S k / |Salt k|) and a negligible salt-fresh premise, with no polynomial-factor \
    family; the anonymity experiment uses the polynomial-factor family of PolyLift. No LRS \
    reduction to a distinct hardness or extraction experiment is proved, and LRS unforgeability \
    and anonymity reductions remain open (computational-dlog boundary: an unbounded 1-query \
    anonymity adversary breaks SaltFreshDistBound with advantage 1 - O(1 / |G|))."

register_result "airom-salted-lrs-separation" where
  title := "Salted vs. unsalted AI-ROM separation for random-oracle linkable ring signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.saltFreshSearchBound_saltedLrsForge_zero,
    Cslib.Crypto.AIROM.succProbability_unsaltedLrsTableAdversary_eq_one,
    Cslib.Crypto.AIROM.salted_vs_unsalted_lrs_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.isQueryBounded_unsaltedLrsTableAdversary
  ]
  review := .recorded
  scope := "Library-original unconditional separation in \
    CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Separation. For ring size 1 and an \
    injective challenge decoder, saltFreshSearchBound_saltedLrsForge_zero proves unconditionally \
    that every zero-query online adversary forges against every salt-fresh bit-fixing oracle \
    with probability at most 1 / |R|. Without salt, the zero-query whole-table adversary stores \
    the oracle in its advice via Cslib.BitString.fintypeEncodingOfCardLe, recovers the signer \
    key through a discrete-logarithm map, and signs honestly, forging with probability exactly 1 \
    for every key generator. Over K = G = R = Tg = ZMod 5 with generator 1, S = 1500, and no \
    signing queries, salted_vs_unsalted_lrs_separation shows (with the table-size bound folded \
    into an existential conjunct) unsalted forging probability 1 versus salted forging probability \
    below 1 / 2 with Salt = BitString 20 for every zero-query adversary. Closed private example \
    witnesses discharge the zero-query forging premise and exhibit a two-member-ring anonymity \
    adversary whose salt-fresh advantage is provably 0."
