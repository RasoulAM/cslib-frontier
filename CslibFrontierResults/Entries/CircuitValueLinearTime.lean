/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.WordRAM.CircuitValue

/-!
# Collected results: linear-time circuit value

Search follows the wires from gates to their suppliers. Reading the finishing array from
the beginning then visits every supplier before any gate that needs its value.
-/

register_result "circuit-value-linear-time" where
  title := "Linear-time evaluation of Boolean circuits on a word RAM"
  topic := "descriptive complexity"
  sources := [
    { paper := Immerman1999,
      theorem := "Exercise 2.28",
      locator := "Printed p. 47 / PDF p. 59 of ch0_1_2.pdf, following Definition 2.27" }
  ]
  theorems := [Cslib.Algorithms.WordRAM.CircuitValue.answers]
  corollaries := [
    Cslib.Algorithms.WordRAM.CircuitValue.isRandFree_program,
    Cslib.Algorithms.WordRAM.CircuitValue.not_readsWidth_program
  ]
  scope := "One deterministic program returns the bit at the given root of an acyclic \
    Boolean circuit on N vertices and M wires. The vertices may be numbered in any order. \
    Supply lists of distinct incoming neighbors with offsets, gate labels and the root, \
    not an evaluation order. Empty OR and AND lists encode the assigned bits 0 and 1; \
    other gates are unbounded AND and OR or unary NOT. Search and evaluation each scan \
    every list. Including setup and halt, the bound is 103N + 49M + 35 instructions \
    with 2d + 4 bits per word, where d is the binary length of N. No claim about \
    rejecting malformed inputs."
