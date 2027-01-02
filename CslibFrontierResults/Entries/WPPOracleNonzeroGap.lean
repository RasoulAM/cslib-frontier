/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.CeqP.Oracle
import CslibFrontier.Computability.Complexity.Classes.WPP.NonzeroGap

/-!
# Adaptive oracles and nonzero gaps
-/

register_result "up-wpp-oracle-subset-coceqp" where
  title := "UP with a WPP oracle is contained in coC₌P"
  topic := "counting complexity"
  sources := [
    { paper := SpakowskiThakurTripathi2005, theorem := "Theorem 5.6(b)",
      locator := "Rochester TR 801, October 2004 revision, p. 24; Definitions 5.2–5.3, p. 22" }
  ]
  theorems := [Cslib.Complexity.UPWithOracle_subset_coCeqP_of_mem_WPP]
  scope := "Fixed WPP language oracle on bit strings; the source takes the union over these \
    oracles. Lean uses encoded strict polynomial-time verifiers with at most one accepting \
    certificate relative to the given oracle. The output is an ordinary nonzero verifier gap. \
    No native nondeterministic oracle-machine equivalence or ambient relativization is claimed."

register_result "np-ceqp-inter-coceqp-oracle-subset-coceqp" where
  title := "NP with an oracle in C₌P ∩ coC₌P is contained in coC₌P"
  topic := "counting complexity"
  original := true
  sources := [
    { paper := SpakowskiThakurTripathi2005,
      theorem := "Reply factors in the proof of Theorem 5.6(a)",
      locator := "Rochester TR 801, October 2004 revision, pp. 24–25" }
  ]
  theorems := [Cslib.Complexity.NPWithOracle_subset_coCeqP_of_mem_CeqP_inter_coCeqP]
  scope := "A fixed language oracle on bit strings with ordinary GapP zero and nonzero \
    membership tests. Direct verifier argument, not attributed to Theorem 5.6(b). \
    Squaring the query-local factors prevents cancellation over multiple accepting \
    certificates, and no common target for accepting inputs is claimed."
