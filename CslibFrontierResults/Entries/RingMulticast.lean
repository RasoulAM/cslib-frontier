/-
Copyright (c) 2026 Sebastian Senge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Senge
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.NetworkFormation.RingMulticastPoS

/-!
# Result registry entry for the multicast game on a ring
-/

register_result "ring-multicast-myopic-sequential-pos" where
  title := "The myopic sequential price of stability of the multicast game on rings is 4/3"
  topic := "game theory"
  original := true
  sources := []
  theorems := [
    Cslib.GameTheory.RingMulticast.isLeast_four_thirds,
    Cslib.GameTheory.RingMulticast.exists_forall_isMyopicOutcome_socialCost_le
  ]
  scope := "Library-original upper bound that proves Conjecture 6.5 of \
    [MamageishviliMihalakMontemezzani2018]. The matching lower bound is the published two-player \
    example. Rings with one common target, one player at each other node, nonnegative real edge \
    costs and equal cost shares. Players arrive one by one in the best order, choose a cheapest \
    path on arrival and never change it, with ties broken in any way. The reduction from rings \
    with several or no players at a node is not formalized."
