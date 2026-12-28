/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.VarshamovTenengolts

/-!
# Collected results: Varshamov-Tenengolts single-deletion codes and decoder
-/

register_result "varshamov-tenengolts-single-deletion" where
  title := "Computable single-deletion decoder, one-block channel disjointness, and pigeonhole \
    lower bound for binary Varshamov-Tenengolts codes"
  topic := "coding theory"
  sources := [
    { paper := Sloane2002,
      theorem := "Definition 2.1 (eq. (4)), Decoding algorithm, and existential pigeonhole \
        counterpart of eq. (10)",
      locator := "Section 2, pp. 3-4, and Optimality, p. 7 (arXiv:math/0207197v1)" }
  ]
  theorems := [
    Cslib.Language.vtChecksum_eraseIdx,
    Cslib.Language.insertIdx_eq_of_count_take_not_eq,
    Cslib.Language.vtDecodeDeletion_eraseIdx,
    Cslib.Language.vtDecode_eraseIdx,
    Cslib.Language.vtDecode_eq_of_mem_outputs_deletion,
    Cslib.Language.disjoint_outputs_deletion_vtCode,
    Cslib.Language.exists_mul_ncard_vtCode_ge
  ]
  corollaries := [
    Cslib.Language.vtChecksum_eq_sum_fin,
    Cslib.Language.vtDeficiency_eraseIdx_false,
    Cslib.Language.vtDeficiency_eraseIdx_true
  ]
  review := .recorded
  reviewNote := "Recorded from Sloane2002 (arXiv:math/0207197v1, Section 2, pp. 3-4, and \
    Optimality, p. 7); historical bibliographic references VarshamovTenengolts1965 and \
    Levenshtein1966 are omitted from sources pending firsthand primary-source inspection."
  scope := "Formalizes binary Varshamov-Tenengolts codes vtCode n a over List Bool for all \
    n, a : Nat (extending uniformly to n = 0 where vtCode 0 a = {[]}, and reducing a modulo \
    n + 1) together with the computable checksum-deficiency decoder vtDecodeDeletion / vtDecode \
    (originally introduced in VarshamovTenengolts1965 and Levenshtein1966, formalized here from \
    Sloane2002). Proves exact recovery after any single deletion and on unchanged length-n \
    inputs, one-block output recovery and pairwise disjointness under Channel.deletion 1 n via \
    Channel.outputs_deletion_one_of_length_le (keeping arbitrary concatenations / \
    Channel.IsCorrecting outside the claim), and the elementary division-free pigeonhole bound \
    exists a < n + 1, 2 ^ n <= (n + 1) * (vtCode n a).ncard (without proving that a = 0 maximizes \
    cardinality via Sloane2002 Corollary 2.3(iii), eq. (9), from Theorem 2.2)."
