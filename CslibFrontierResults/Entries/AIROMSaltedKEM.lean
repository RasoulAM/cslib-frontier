/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedKEM

/-!
# Collected results: Salted random-oracle KEM IND-CPA and IND-CCA in AI-ROM and BF-ROM
-/

register_result "airom-salted-kem-correctness" where
  title := "Exact decapsulation correctness for plain and key-confirmed salted random-oracle KEM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.saltedKEMCPADecaps_encaps,
    Cslib.Crypto.AIROM.saltedKEMCCADecaps_encaps
  ]
  corollaries := []
  review := .recorded
  scope := "Library-original exact decapsulation correctness in \
    CslibFrontier.Crypto.Models.AIROM.SaltedKEM.Defs for both the plain (IND-CPA) and \
    key-confirmed explicit-rejection (IND-CCA) salted random-oracle KEM constructions over a \
    domain-separated oracle H : Salt x ((PK x X) + (PK x X)) -> BitString kLen and abstract \
    trapdoor bijection family f : PK -> Equiv X X."

register_result "airom-salted-kem-cpa-bfrom" where
  title := "BF-ROM IND-CPA and IND$-CPA bounds for salted random-oracle KEM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedKEMCPAIdeal_eq_uniform,
    Cslib.Crypto.AIROM.saltedKEMCPAIdealGame_eq_uniformGame,
    Cslib.Crypto.AIROM.bfrom_saltedKEMCPAHit_eq_owf,
    Cslib.Crypto.AIROM.bfrom_saltedKEMCPARealIdeal_le,
    Cslib.Crypto.AIROM.bfrom_saltedKEMCPARealIdeal_le_owf,
    Cslib.Crypto.AIROM.bfrom_saltedKEMCPARealUniform_le_owf
  ]
  corollaries := [
    Cslib.Crypto.AIROM.succProbability_saltedKEMCPAOWF_eq_zero_of_zero_queries
  ]
  review := .recorded
  scope := "Library-original BF-ROM IND-CPA and IND$-CPA security bounds in \
    CslibFrontier.Crypto.Models.AIROM.SaltedKEM.CPA. Single-point reprogramming on unfixed \
    salt-seed coordinates yields P / (|Salt| * |X|) + Pr[OWF] against arbitrary P-bit-fixing \
    oracles, where saltedKEMCPAOWFExperiment takes only the forward map fFwd : PK -> X -> X."

register_result "airom-salted-kem-cca-bfrom" where
  title := "BF-ROM explicit-rejection IND-CCA and IND$-CCA bounds for salted random-oracle KEM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedKEMCCAHit_eq_owf,
    Cslib.Crypto.AIROM.bfrom_saltedKEMCCARealUniform_le,
    Cslib.Crypto.AIROM.bfrom_saltedKEMCCARealUniform_le_owf,
    Cslib.Crypto.AIROM.bfrom_saltedKEMCCARealIdeal_le,
    Cslib.Crypto.AIROM.bfrom_saltedKEMCCARealIdeal_le_owf
  ]
  corollaries := [
    Cslib.Crypto.AIROM.succProbability_saltedKEMCCAOWF_eq_zero_of_zero_queries
  ]
  review := .recorded
  scope := "Library-original BF-ROM explicit-rejection IND$-CCA and IND-CCA bounds in \
    CslibFrontier.Crypto.Models.AIROM.SaltedKEM.CCA for adaptive q-decapsulation-query \
    adversaries. A per-round uniform-slice cylinder bound replaces real trapdoor decapsulation \
    with a trapdoor-free query-log simulator at cost q / 2 ^ kLen, and double/single \
    reprogramming yields P / |Salt| + 2 * q / 2 ^ kLen + Pr[OWF] (IND$-CCA) and \
    P / |Salt| + 2 * q / 2 ^ kLen + 2 * Pr[OWF] (IND-CCA), where saltedKEMCCAOWFExperiment \
    takes only the forward map fFwd : PK -> X -> X."

register_result "airom-salted-kem-airom" where
  title := "Concrete, pure-ROM, and asymptotic AI-ROM IND-CPA and IND-CCA reduction steps for \
    salted KEM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.airom_saltedKEMCPARealIdeal_le_of_owf_le,
    Cslib.Crypto.AIROM.airom_saltedKEMCPARealUniform_le_of_owf_le,
    Cslib.Crypto.AIROM.airom_saltedKEMCCARealUniform_le_of_owf_le,
    Cslib.Crypto.AIROM.airom_saltedKEMCCARealIdeal_le_of_owf_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedKEMCPARealIdeal_of_owf_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedKEMCPARealUniform_of_owf_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedKEMCCARealUniform_of_owf_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedKEMCCARealIdeal_of_owf_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.airom_saltedKEMCPARealIdeal_zero_advice_le,
    Cslib.Crypto.AIROM.airom_saltedKEMCPARealUniform_zero_advice_le,
    Cslib.Crypto.AIROM.airom_saltedKEMCCARealUniform_zero_advice_le,
    Cslib.Crypto.AIROM.airom_saltedKEMCCARealIdeal_zero_advice_le
  ]
  review := .recorded
  scope := "Library-original AI-ROM reduction steps in \
    CslibFrontier.Crypto.Models.AIROM.SaltedKEM.AIROM combining the BF-ROM IND-CPA and \
    explicit-rejection IND-CCA bounds with airom_to_bfrom_distinguish_of_le for every 1 <= P \
    and 0 < slack (query counts T + 1 for CPA and (q + 1) * (T + 2) for CCA), together with \
    junk-free pure-ROM (S = 0) corollaries without P or slack and asymptotic Negligible \
    reduction steps via negligible_iff_eventually_le_inv_pow over the polynomial-factor \
    bit-fixing budget families P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * T_exp n. Note: \
    these are conditional reduction steps rather than standalone computational OWF security \
    theorems, because AIROMAdversary is computationally unbounded (query-bounded only, with no \
    adversary efficiency class or PPT inverter witness) and each theorem conditions on a uniform \
    (O, sigma) bound on the proof-built OWF extraction experiment; standalone computational OWF \
    security in AI-ROM remains open."

register_result "airom-salted-kem-separation" where
  title := "Salted vs. unsalted AI-ROM separation for random-oracle CPA and CCA KEM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.advantage_unsaltedKEMCPATableAdversary_realIdeal_eq,
    Cslib.Crypto.AIROM.advantage_unsaltedKEMCPATableAdversary_realUniform_eq,
    Cslib.Crypto.AIROM.advantage_unsaltedKEMCCATableAdversary_realIdeal_eq,
    Cslib.Crypto.AIROM.advantage_unsaltedKEMCCATableAdversary_realUniform_eq,
    Cslib.Crypto.AIROM.salted_vs_unsalted_kem_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.isQueryBounded_unsaltedKEMCPATableAdversary,
    Cslib.Crypto.AIROM.isQueryBounded_unsaltedKEMCCATableAdversary
  ]
  review := .recorded
  scope := "Library-original unsalted zero-query preprocessing breaks and concrete separation in \
    CslibFrontier.Crypto.Models.AIROM.SaltedKEM. For Salt = Unit, whenever |PK| * |X| <= S, \
    unsaltedKEMCPATableAdversary and unsaltedKEMCCATableAdversary make zero online RO queries and \
    achieve exact distinguishing advantage 1 / 2 in IND-CPA, IND$-CPA, IND-CCA, and IND$-CCA for \
    every q. Instantiated at PK = Bool, X = BitString 2, kLen = 8, S = 8, T = 0, q = 1, \
    salted_vs_unsalted_kem_separation separates these 1 / 2 unsalted breaks from \
    Salt = BitString 20 where every (8, 0)-AI-ROM adversary achieves advantage strictly below \
    1 / 4 in both IND-CPA and q = 1 explicit-rejection IND-CCA."
