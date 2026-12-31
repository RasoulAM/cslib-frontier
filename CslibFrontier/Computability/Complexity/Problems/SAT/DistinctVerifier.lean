/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# SAT verification with one bit per distinct variable

`SAT.distinctVerifier` evaluates a formula using bits indexed by the first-occurrence
order of its distinct variables. Unlike `SAT.verifier`, repeated occurrences of a
variable do not take up additional positions in the word. Callers that need a canonical
word check its length separately.

## Main results

* `SAT.computableInPolyTime_distinctVerifier`: verification is polynomial-time on the
  framed input consisting of a CNF and a bit word.
-/

public section

namespace Cslib.Complexity.SAT

open Cslib.Logic.PL Turing.MultiTapeTM

/-- The distinct-variable verifier for `SAT` and `#SAT`: read each variable's Boolean value from
the bit of the certificate `w` at its index in `φ.distinctVars`. On `φ.numVars`-bit
certificates, each satisfying assignment corresponds to a unique certificate. -/
@[expose] def distinctVerifier (x : CNF ℕ × List Bool) : Bool :=
  x.1.eval fun v => x.2.getD (x.1.distinctVars.idxOf v) false

/-- `distinctVerifier` is computable in polynomial time on encoded formulas and certificates. -/
@[fun_prop]
theorem computableInPolyTime_distinctVerifier :
    ComputableInPolyTime distinctVerifier (encProd encCNF encBits) encBool := by
  fun_prop [distinctVerifier]

end Cslib.Complexity.SAT
