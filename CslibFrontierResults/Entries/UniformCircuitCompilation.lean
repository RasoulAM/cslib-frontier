/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation

/-!
# Collected results: printing circuits before the input bits are known

Arora and Barak's January 2007 draft fixes an instance and leaves witness bits free
in the proof of Lemma 6.31. The construction here prints a list of output wires too.
-/

register_result "uniform-circuit-compilation" where
  title := "Logspace compilation of polynomial-time functions with varying input and output widths"
  topic := "structural complexity"
  original := true
  sources := []
  theorems := [Cslib.Complexity.CircuitValue.exists_logspaceUniformCircuitFamily]
  scope := "Fix an injective bit encoding of instances a. Suppose F(a,x) is computable in \
    polynomial time on the framed instance followed by x, and the widths n(a) and m(a) are \
    both printable in unary in deterministic logspace from a. One logspace machine given \
    only the encoded instance prints the gate and output lists of a De Morgan circuit with \
    binary wire numbers. For every n(a)-bit x the same circuit returns F(a,x) truncated or \
    zero-padded on the right to m(a) bits. Either width may be zero. This is full code \
    generation, not the implicit matrix and label access in Arora and Barak, Definition 6.5. \
    There is no depth bound or logspace evaluation claim."
