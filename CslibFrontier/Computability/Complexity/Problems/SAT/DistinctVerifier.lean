/-
Copyright (c) 2026 Samuel Schlesinger, Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Foundations.Data.List.IdxOf
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# SAT verification with one bit per distinct variable

`SAT.distinctVerifier` evaluates a formula using bits indexed by the first-occurrence
order of its distinct variables. Unlike `SAT.verifier`, repeated occurrences of a
variable do not take up additional positions in the word. Callers that need a canonical
word check its length separately.

`SAT.readAssignment` reads the bit at the first index of a variable in a supplied list.

## Main results

* `SAT.computableInPolyTime_readAssignment`: this lookup composes with polynomial-time
  computations of the variable list, word, and query.
* `SAT.computableInPolyTime_distinctVerifier`: verification is polynomial-time on the
  framed input consisting of a CNF and a bit word.
-/

public section

namespace Cslib.Complexity.SAT

open Cslib.Logic.PL Turing.MultiTapeTM

/-- Read the bit at a variable's first index in `vars`, defaulting to `false` past the word. -/
@[expose] def readAssignment {V : Type} [DecidableEq V]
    (vars : List V) (w : List Bool) (v : V) : Bool :=
  w.getD (vars.idxOf v) false

/-- Reading a listed variable from a word formed by mapping an assignment recovers its bit. -/
theorem readAssignment_map {V : Type} [DecidableEq V]
    {vars : List V} (σ : V → Bool) {v : V} (hv : v ∈ vars) :
    readAssignment vars (vars.map σ) v = σ v :=
  Cslib.ForMathlib.List.getD_map_idxOf σ hv false

/-- A word lookup is polynomial-time when the variable list, word, and query are. -/
theorem computableInPolyTime_readAssignment {A V : Type} [DecidableEq V]
    {input : A ↪ List Bool} {enc : V ↪ List Bool} {vars : A → List V} {word : A → List Bool}
    {value : A → V} (hv : ComputableInPolyTime vars input (encList enc))
    (hw : ComputableInPolyTime word input encBits) (ha : ComputableInPolyTime value input enc) :
    ComputableInPolyTime (fun a => readAssignment (vars a) (word a) (value a)) input encBool := by
  have hi := ComputableInPolyTime.idxOfWithInput hv ha
  exact (ComputableInPolyTime.listGetD false).comp (hw.prod hi)

/-- The distinct-variable verifier for `SAT` and `#SAT`: read each variable's Boolean value from
the bit of the certificate `w` at its index in `φ.distinctVars`. On `φ.numVars`-bit
certificates, each satisfying assignment corresponds to a unique certificate. -/
@[expose] def distinctVerifier (x : CNF ℕ × List Bool) : Bool :=
  x.1.eval (readAssignment x.1.distinctVars x.2)

attribute [local fun_prop] computableInPolyTime_readAssignment in
/-- `distinctVerifier` is computable in polynomial time on encoded formulas and certificates. -/
@[fun_prop]
theorem computableInPolyTime_distinctVerifier :
    ComputableInPolyTime distinctVerifier (encProd encCNF encBits) encBool := by
  fun_prop [distinctVerifier]

end Cslib.Complexity.SAT
