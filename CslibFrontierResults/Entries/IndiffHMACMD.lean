/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.HMACMD

/-!
# Collected results: single-compression HMAC-MD indifferentiability
-/

register_result "hmac-md-indifferentiability" where
  title := "Query-bounded indifferentiability of single-compression HMAC-MD"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.indiffAdvantage_hmacMD_le,
    Cslib.Crypto.indiffAdvantage_hmacMD_budget_le
  ]
  corollaries := [
    Cslib.Crypto.simHMACMD_queryBounded
  ]
  review := .recorded
  scope := "Information-theoretic query-bounded indifferentiability of the single-compression \
    HMAC-style Merkle-Damgard construction hmacMDConstruction (background: \
    CoronDodisMalinaudPuniya2005 and Dodis, Ristenpart, Steinberger, and Tessaro; no \
    primary-source PDF audited and no section/theorem/page locators claimed) over arbitrary \
    block lists List B \
    (not required to be prefix-free), with a single base iv : H, distinct pad blocks \
    ipad != opad, and an embedding embed : H -> B admitting an exact partial inverse \
    embedInv : B -> Option H (embedInv b = some h <-> embed h = b). The real world uses an \
    eagerly sampled uniform compression function H x B -> H; the ideal world pairs a lazy \
    uniform random oracle List B -> H with the explicit noncomputable tree-tracking simulator \
    simHMACMD. Distinguishers carry compression-call cost bounds hmacMDCost (H(ms) |-> \
    ms.length + 3, P |-> 1) or (qH, L, qF) query budgets (Q = qH * (L + 3) + qF), giving \
    advantage at most 3 * Q^2 / (2 * |H|). Neither distinguishers nor simHMACMD carry \
    computational runtime bounds; simHMACMD_queryBounded certifies only QueryBounded 1 \
    (at most one ideal F-query per primitive P-call, ignoring private uniform draws)."
