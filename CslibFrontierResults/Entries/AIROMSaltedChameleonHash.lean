/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedChameleonHash

/-!
# Collected results: Salted random-oracle chameleon hash in BF-ROM and AI-ROM
-/

register_result "airom-salted-chameleon-hash-defs" where
  title := "Salted RO chameleon hash correctness, trapdoor uniformity, and DL extraction"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedChameleonHash.chHash_chForge,
    Cslib.Crypto.AIROM.SaltedChameleonHash.chForge_self,
    Cslib.Crypto.AIROM.SaltedChameleonHash.chForge_comp,
    Cslib.Crypto.AIROM.SaltedChameleonHash.chForge_unique,
    Cslib.Crypto.AIROM.SaltedChameleonHash.uniform_map_chForge,
    Cslib.Crypto.AIROM.SaltedChameleonHash.eval_chForge_pair_eq,
    Cslib.Crypto.AIROM.SaltedChameleonHash.chExtract_eq_of_nontrivial_coll,
    Cslib.Crypto.AIROM.SaltedChameleonHash.chExtract_eq_of_coll
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedChameleonHash.isQueryBounded_chRoCollExp,
    Cslib.Crypto.AIROM.SaltedChameleonHash.isQueryBounded_chCollExp
  ]
  review := .recorded
  scope := "Library-original formalization of the discrete-log / Pedersen-style salted \
    random-oracle chameleon hash (trapdoor hash) over a ZMod q-module G with generator g, public \
    key pk = sk * g, salted hash-to-scalar e = H(a, (pk, m)), evaluation \
    chHash H g a pk m r = r * g + e * pk, and trapdoor collision finder \
    chForge H g a sk m r m' = r + (H(a, (pk, m)) - H(a, (pk, m'))) * sk. Proves exact collision \
    correctness, groupoid laws, uniqueness under injective k |-> k * g, exact trapdoor \
    randomness uniformity and opening indistinguishability (statistical distance 0 via \
    Equiv.addRight and PMF.uniformOfFintype_map_equiv), algebraic discrete-log extraction \
    chExtract e e' r r' = (r - r') * (e' - e)^(-1) = sk for prime q and e != e', query bounds \
    (T + 2), and the trapdoor-free discrete-log game wrapper chDLGame."

register_result "airom-salted-chameleon-hash-bfrom" where
  title := "BF-ROM collision-resistance split for salted random-oracle chameleon hash"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedChameleonHash.bfrom_chRoColl_le,
    Cslib.Crypto.AIROM.SaltedChameleonHash.bfrom_chColl_zero_le,
    Cslib.Crypto.AIROM.SaltedChameleonHash.bfrom_chDLGame_zero_le,
    Cslib.Crypto.AIROM.SaltedChameleonHash.succProbability_chDLGame_const_one_empty,
    Cslib.Crypto.AIROM.SaltedChameleonHash.bfrom_chColl_le_of_dlog_le
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM bounds cleanly splitting unconditional salted RO-collision \
    resistance P / |Salt| + (T + 1)^2 / q (reusing SaltedCollision.bfrom_saltedRoCollision_le) \
    plus a factor-1 conditional discrete-log extraction step against the trapdoor-free game \
    chDLGame (honest rule-2 _of_dlog_le naming). Also proves unconditional T = 0 bounds \
    P / |Salt| + 1 / q on both chCollExp and chDLGame (no DL assumption), plus an exact 1 / q \
    non-degeneracy witness on the empty oracle. For T >= 1, hDlog requires P < q - 1."

register_result "airom-salted-chameleon-hash-airom-bounds" where
  title := "AI-ROM and asymptotic collision bounds for salted random-oracle chameleon hash"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedChameleonHash.airom_chRoColl_le,
    Cslib.Crypto.AIROM.SaltedChameleonHash.airom_chRoColl_le_two,
    Cslib.Crypto.AIROM.SaltedChameleonHash.airom_chRoColl_balanced_le,
    Cslib.Crypto.AIROM.SaltedChameleonHash.airom_chRoColl_zero_le,
    Cslib.Crypto.AIROM.SaltedChameleonHash.negligible_airom_chRoColl,
    Cslib.Crypto.AIROM.SaltedChameleonHash.airom_chColl_zero_queries_le,
    Cslib.Crypto.AIROM.SaltedChameleonHash.airom_chColl_zero_queries_le_two,
    Cslib.Crypto.AIROM.SaltedChameleonHash.airom_chColl_zero_queries_balanced_le,
    Cslib.Crypto.AIROM.SaltedChameleonHash.airom_chColl_le_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedChameleonHash.airom_chColl_le_two_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedChameleonHash.airom_chColl_balanced_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedChameleonHash.airom_chColl_zero_le_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedChameleonHash.negligible_airom_chColl_of_dlog_le
  ]
  review := .recorded
  scope := "Unconditional salted RO-collision and T = 0 full collision AI-ROM bounds (including \
    balanced square-root regimes via SaltedSlice.airom_sqrt_of_two_mul_le and junk-free S = 0 \
    pure-ROM corollaries), plus intermediate conditional full collision-resistance reduction steps \
    (not standalone computational DL security theorems) lifted through \
    airom_to_bfrom_search_of_le for 1 <= P, factor-2, balanced square-root (requiring hDlog only \
    at the single balanced budget), junk-free S = 0 pure-ROM, and sharp Filter.Eventually \
    Negligible bounds. Exact positive sufficient asymptotic hypotheses: PolynomiallyBounded T, \
    Negligible (S n / |Salt n|), eventually 2^n <= |Salt n|, eventually 2^n <= q n, Negligible \
    eps_dlog, and eventually hDlogBound on chDLGame (no size bounds needed on G n or M n). \
    Standalone computational discrete-log collision resistance remains open; for T >= 1, \
    hDlogBound requires P n < q n - 1. Closed T = 1 concrete (ZMod 257 BF-ROM, AI-ROM factor-2, \
    AI-ROM balanced, pure-ROM S = 0) and asymptotic prime-order ZMod (p n) non-vacuity witnesses \
    appear in Bounds.lean."

register_result "airom-salted-chameleon-hash-unsalted-separation" where
  title := "Unsalted preprocessing break and salted separation for chameleon hash"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedChameleonHash.succProbability_unsaltedChCollAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedChameleonHash.salted_vs_unsalted_chameleon_hash_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedChameleonHash.isQueryBounded_unsaltedChCollAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing adversary unsaltedChCollAdversary breaks unsalted \
    (Salt = Unit) key-prefixed chameleon hash with exact probability 1 whenever m0 != m1 and \
    |G -> ZMod q| <= 2^S (encoding pk |-> H((), (pk, m1)) - H((), (pk, m0)) via \
    BitString.fintypeEncodingOfCardLe, with no injectivity assumption on g and no DL assumption). \
    Yields the unconditional concrete ZMod 17 separation witness \
    salted_vs_unsalted_chameleon_hash_separation (= 1 unsalted vs < 1/4 salted with \
    Salt = BitString 16, M = Bool, S = 70, T = 0)."
