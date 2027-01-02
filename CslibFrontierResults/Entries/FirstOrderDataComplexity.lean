/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.FirstOrder.Encoded

/-!
# Collected results: first-order data complexity

The circuit for a given length is fixed before it sees the relation tables. It may
therefore use a constant for each numerical fact the sentence tests.
-/

register_result "first-order-data-complexity" where
  title := "FO(All) on encoded structures is in nonuniform AC⁰"
  topic := "descriptive complexity"
  sources := [
    { paper := Libkin2004,
      theorem := "Theorem 6.4 and Corollary 6.5",
      locator := "Author PDF fmt.pdf, printed p. 92 / PDF p. 104; (6.1)–(6.2) on p. 88" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.ModelChecking.encodedLanguage_mem_constDepthAt,
    Cslib.Circuits.Boolean.ModelChecking.encodedLanguage_mem_AC0
  ]
  scope := "Start with only relation symbols as on p. 88, not constant terms. Fix a finite \
    input vocabulary, a sentence and arbitrary numerical predicates on each Fin n. Fixed \
    predicates on natural numbers specialize by restriction. Each numbered structure has \
    header 0ⁿ1 and unframed lexicographic relation tables in \
    vocabulary order. Impossible lengths and wrong headers are rejected. For s syntax \
    nodes the depth is at most s + 1, counting even constant gates. Size is polynomial \
    in word length; counting the input bits as gates adds only the word length. \
    No uniformity is claimed. An invariant query has the same answer on every numbering, \
    but the circuit bound does not need invariance."
