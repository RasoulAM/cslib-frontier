/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.HAIFABasic
import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.HAIFA

/-!
# Collected results: HAIFA query-bounded indifferentiability
-/

register_result "haifa-query-bounded-indifferentiability" where
  title := "Query-bounded indifferentiability of salted counter-indexed HAIFA hashing"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.indiffAdvantage_haifa_le,
    Cslib.Crypto.indiffAdvantage_haifa_perSalt_le,
    Cslib.Crypto.indiffAdvantage_haifa_queryLen_le
  ]
  corollaries := [
    Cslib.Crypto.simHAIFA_queryBounded
  ]
  review := .recorded
  scope := "Information-theoretic query-bounded indifferentiability of the HAIFA \
    salted, block-counter-indexed Merkle-Damgard construction (background: Biham and Dunkelman \
    2007; no primary-source PDF audited and no section/theorem/page locators claimed). The \
    compression query carries an explicit chaining value, block, salt, and domain-separated \
    counter HAIFACtr K distinguishing non-final block steps (block i for i < K) from finalization \
    steps (final len for len <= K). Payloads range over HAIFAMsg B K (length <= K), including the \
    empty message [] and prefixes of other messages, without requiring prefix-free encoding. \
    The ideal primitive is an eagerly sampled uniform function over finite HAIFAQuery H B S K, \
    the ideal hash is a lazy random oracle over S x HAIFAMsg B K, and the explicit noncomputable \
    simulator simHAIFA makes at most 1 ideal F-query per primitive call (simHAIFA_queryBounded) \
    with no computational runtime bound on distinguisher or simulator. Because simHAIFA indexes \
    its tree by (salt, cv, count) and triggers the bad event only on collisions with prior \
    (salt, block i) outputs or prior (salt, i + 1) chaining values, the global advantage bound is \
    Q * (Q - 1) / (2 * |H|) (indiffAdvantage_haifa_le), the per-salt bound is \
    (sum s, qSalt s * (qSalt s - 1)) / (2 * |H|) (indiffAdvantage_haifa_perSalt_le), and the \
    query-count/payload-length corollary sets Q = qH * (L + 1) + qP \
    (indiffAdvantage_haifa_queryLen_le)."
