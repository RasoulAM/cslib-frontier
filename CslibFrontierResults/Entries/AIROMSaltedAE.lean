/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedAE

/-!
# Collected results: Salted random-oracle Encrypt-then-MAC AE in AI-ROM and BF-ROM
-/

register_result "airom-salted-ae-int-ctxt" where
  title := "BF-ROM and AI-ROM INT-CTXT security of salted random-oracle Encrypt-then-MAC AE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedAE_intCtxt_le,
    Cslib.Crypto.AIROM.airom_saltedAE_intCtxt_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedAE_intCtxt
  ]
  corollaries := [
    Cslib.Crypto.AIROM.saltedAE_dec_enc
  ]
  review := .recorded
  scope := "Library-original formulation and ciphertext-integrity (INT-CTXT) proof for \
    domain-separated, nonce-randomized, salted random-oracle Encrypt-then-MAC in \
    CslibFrontier.Crypto.Models.AIROM.SaltedAE.{Defs,IntCtxt}. A single salted random oracle \
    H : Salt x K x (N + N x BitString n) -> BitString n supplies a one-time encryption pad \
    H(a, k, inl r) and a MAC tag H(a, k, inr (r, c)) (saltedAE_dec_enc). By planting an \
    independent uniform slice f on (a, k) whenever (a, k) avoids O.fixed and bounding key-hit \
    probability via flagKeyOracle from CslibFrontier.Crypto.Models.AIROM.SaltedSlice, \
    bfrom_saltedAE_intCtxt_le proves the concrete BF-ROM bound \
    P / (|Salt| * |K|) + q * T / |K| + q / 2 ^ n. Lifting via airom_to_bfrom_search_of_le \
    yields airom_saltedAE_intCtxt_le (valid unconditionally for all real slack) and the asymptotic \
    corollary negligible_airom_saltedAE_intCtxt."

register_result "airom-salted-ae-ind-cpa-cca" where
  title := "BF-ROM and AI-ROM IND$-CPA and IND-CCA security of salted Encrypt-then-MAC AE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedAE_indCpa_le,
    Cslib.Crypto.AIROM.airom_saltedAE_indCpa_le,
    Cslib.Crypto.AIROM.bfrom_saltedAE_indCca_le,
    Cslib.Crypto.AIROM.airom_saltedAE_indCca_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedAE_indCca
  ]
  review := .recorded
  scope := "Library-original proofs of IND$-CPA and IND-CCA security for salted random-oracle \
    Encrypt-then-MAC in CslibFrontier.Crypto.Models.AIROM.SaltedAE.IndCpa. Bridging blind \
    IND-CCA to blind IND$-CPA through saltedAE_blindIntCtxt_avg_le and bounding blind IND$-CPA by \
    the nonce-collision probability q.choose 2 / |N| yields concrete BF-ROM bounds \
    P / (|Salt| * |K|) + (q + 1) * T / |K| + q.choose 2 / |N| (bfrom_saltedAE_indCpa_le) and \
    P / (|Salt| * |K|) + (q + 1) * T / |K| + q / 2 ^ n + q.choose 2 / |N| \
    (bfrom_saltedAE_indCca_le), AI-ROM lifts via airom_to_bfrom_distinguish_of_le \
    (airom_saltedAE_indCpa_le, airom_saltedAE_indCca_le, for 0 < slack), and asymptotic IND-CCA \
    security (negligible_airom_saltedAE_indCca)."

register_result "airom-salted-ae-separation" where
  title := "Salted vs. unsalted AI-ROM separation for random-oracle Encrypt-then-MAC AE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.succProbability_unsaltedAE_intCtxt_ge,
    Cslib.Crypto.AIROM.advantage_unsaltedAE_indCca_ge,
    Cslib.Crypto.AIROM.salted_vs_unsalted_ae_separation
  ]
  review := .recorded
  scope := "Library-original separation in CslibFrontier.Crypto.Models.AIROM.SaltedAE. The \
    zero-RO-query, two-adaptive-query preprocessing adversary unsaltedAETableAdversary breaks the \
    unsalted Salt = Unit scheme in both INT-CTXT and IND-CCA whenever |N| * n * 2 ^ n <= S \
    (succProbability_unsaltedAE_intCtxt_ge, advantage_unsaltedAE_indCca_ge), yielding the concrete \
    separation salted_vs_unsalted_ae_separation at K = N = BitString 3, n = 5, S = 1280, q = 2, \
    T = 0 (>= 1/2 unsalted vs < 1/4 salted with Salt = BitString 30 for both INT-CTXT and \
    IND-CCA)."
