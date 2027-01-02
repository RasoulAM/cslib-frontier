/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedVRF

/-!
# Collected results: Salted random-oracle public-key VRF in AI-ROM and BF-ROM
-/

register_result "airom-salted-vrf-bfrom" where
  title := "BF-ROM adaptive pseudorandomness bounds for salted random-oracle public-key VRFs"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedVrf_le_of_pkProb,
    Cslib.Crypto.AIROM.bfrom_saltedVrf_le,
    Cslib.Crypto.AIROM.bfrom_saltedVrf_le_of_injective,
    Cslib.Crypto.AIROM.bfrom_saltedVrfHit_eq_forge,
    Cslib.Crypto.AIROM.bfrom_saltedVrf_le_forge,
    Cslib.Crypto.AIROM.bfrom_saltedVrf_le_forge_of_injective
  ]
  corollaries := [
    Cslib.Crypto.AIROM.saltedVrfVerify_eval,
    Cslib.Crypto.AIROM.saltedVrfVerify_unique,
    Cslib.Crypto.AIROM.succProbability_saltedVrfHit_eq_zero_of_zero_queries
  ]
  review := .recorded
  scope := "Library-original formalization of adaptive q-evaluation-query (pre- and \
    post-challenge) pseudorandomness for a salted random-oracle public-key VRF \
    (H(a, pk, x, prove sk x), prove sk x) over an abstract public-key unique-proof structure \
    (pkOf, prove, verifyProof) in CslibFrontier.Crypto.Models.AIROM.SaltedVRF.{Defs,BFROM}. \
    Public verification saltedVrfVerify takes only pk (no secret key), and completeness \
    (saltedVrfVerify_eval) and strong uniqueness (saltedVrfVerify_unique) hold for arbitrary \
    public keys without identifying proofs across distinct secret keys. Using cylinder-acceptance \
    coupling on unfixed (a, pk)-slices via SaltedSlice.toPMF_bind_plantOracle, \
    bfrom_saltedVrf_le_of_pkProb proves the (P, T)-BF-ROM bound P * pMax / |Salt| + Pr[Hit] \
    (specializing to P / |Salt| + Pr[Hit] for arbitrary keyGen and P / (|Salt| * |SK|) + Pr[Hit] \
    for uniform sk with injective pkOf), valid at all boundaries P = 0, q = 0, T = 0, with \
    exact equivalence to publicly verifiable proof extraction (saltedVrfForgeExperiment)."

register_result "airom-salted-vrf-airom" where
  title := "Concrete and asymptotic AI-ROM adaptive pseudorandomness for salted public-key VRFs"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.airom_saltedVrf_le_of_pkProb,
    Cslib.Crypto.AIROM.airom_saltedVrf_le,
    Cslib.Crypto.AIROM.airom_saltedVrf_le_of_injective,
    Cslib.Crypto.AIROM.negligible_airom_saltedVrf,
    Cslib.Crypto.AIROM.negligible_airom_saltedVrf_of_injective
  ]
  corollaries := [
    Cslib.Crypto.AIROM.airom_saltedVrf_le_forge,
    Cslib.Crypto.AIROM.airom_saltedVrf_le_forge_of_injective,
    Cslib.Crypto.AIROM.negligible_airom_saltedVrf_of_forge,
    Cslib.Crypto.AIROM.negligible_airom_saltedVrf_of_forge_injective
  ]
  review := .recorded
  scope := "Library-original AI-ROM lift in CslibFrontier.Crypto.Models.AIROM.SaltedVRF.AIROM \
    combining the BF-ROM adaptive pseudorandomness bounds with airom_to_bfrom_distinguish_of_le \
    for every 1 <= P and 0 < slack (with total experiment query count (q + 2) * T + (q + 1)), \
    yielding concrete (S, T)-AI-ROM bounds and asymptotic Negligible theorems via \
    negligible_iff_eventually_le_inv_pow over the polynomial-factor bit-fixing budget family \
    P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1)) in both \
    proof-hitting and publicly verifiable proof-extraction forms. Every bound is conditional on \
    an adversary-indexed BF-ROM premise (hHit or hForge): the online stage of the same adversary \
    must have proof-hitting or proof-extraction probability at most epsilon against every \
    bit-fixing oracle with P fixed points and every advice string. This premise is assumed, not \
    derived from a proof-unpredictability assumption on the unique-proof structure."

register_result "airom-salted-vrf-separation" where
  title := "Salted vs. unsalted AI-ROM separation for random-oracle public-key VRFs"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.advantage_unsaltedVrfTableAdversary_eq,
    Cslib.Crypto.AIROM.salted_vs_unsalted_vrf_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.isQueryBounded_unsaltedVrfTableAdversary
  ]
  review := .recorded
  scope := "Library-original separation in CslibFrontier.Crypto.Models.AIROM.SaltedVRF.Separation. \
    The zero-RO-query preprocessing adversary unsaltedVrfTableAdversary (reusing \
    SaltedSlice.tableEmb) stores a lookup table mapping pk to H((), pk, x0, pi(pk, x0)) and \
    breaks the unsalted Salt = Unit public-key VRF whenever PK = Out and |Out -> Out| <= 2 ^ S \
    with exact advantage 1 - 1 / |Out| for every keyGen and q. Instantiating with the concrete \
    keyed unique-proof specification keyedBitStringVRFSpec 2 (PK = SK = Proof = Out = BitString 2, \
    X = Bool, distinct proofs per key), S = 8, q = 1 yields salted_vs_unsalted_vrf_separation \
    (exact 3 / 4 unsalted vs < 1 / 4 salted with Salt = BitString 20 at both T = 0 \
    unconditionally and T = 1 for adversaries with P = 16384 proof-hitting probability <= 1/16)."
