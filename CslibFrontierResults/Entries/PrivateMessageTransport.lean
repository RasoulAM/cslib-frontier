/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.PrivateMessage
import CslibFrontier.Computability.Communication.PrivateRoundTransport

/-!
# Collected result: Finite private seeds and prefix-free messages
-/

open Cslib.Communication in
register_result "finite-private-message-transport" where
  title := "Finite private seeds and prefix-free messages preserve transcript laws"
  topic := "communication complexity"
  original := true
  sources := []
  theorems := [FinitePrivateProtocol.exists_privateMessageTree]
  corollaries := [PrivateMessageTree.exists_finitePrivateProtocol]
  scope := "Direct argument on finite inputs, with the public choice of tree fixed. Each \
    conversion preserves the joint law of sent bits and output on every input pair and, \
    with the finite alphabet of native leaf words, internal information under any joint \
    input law. The forward conversion from a binary tree of depth k has k + 1 alternating \
    turns and at most k bits even on unreachable paths. See Braverman–Rao, arXiv:1106.3595v1, \
    §3.2 and Definitions 3.9–3.10, for the message-tree model. Public tags, pruning to a \
    finite tree under a reached-bit bound, and amortized communication are not formalized here."
