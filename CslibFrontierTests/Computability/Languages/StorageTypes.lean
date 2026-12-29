/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Init
import CslibFrontier.Computability.Languages.Code.StorageTypes
meta import CslibFrontier.Computability.Languages.Code.StorageTypes

/-!
# Executable checks for automata with an abstract storage type

Runs the decision procedure of Theorem 9.3 (Jürgensen–Konstantinidis, p. 579) for the storage type
finite state on a two-tape automaton whose relation is `{(aⁿ, aⁿ)}`: its intersection with
`(even length) × (odd length)` is empty, and its intersection with `(even) × (even)` is not.
Also runs membership through emptiness and back (remark after Definition 9.1, p. 578).
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.StorageTypes

open Cslib.Language StorageType

/-- A two-tape finite-state automaton reading `a` alternately from tape 0 and tape 1; it accepts
the pairs `(aⁿ, aⁿ)`. -/
def alternate : finiteState.Automaton (Fin 2 × Unit) Bool where
  start := false
  accept q := !q
  trans := {⟨false, some (0, ()), none, none, true⟩, ⟨true, some (1, ()), none, none, false⟩}

/-- The DFA over a one-letter alphabet accepting the words of length `≡ r` modulo 2 (`true` for
odd). -/
def parity (r : Bool) : DFA Unit Bool where
  step b _ := !b
  start := false
  accept := {b | b = r}

instance (r : Bool) : DecidablePred (· ∈ (parity r).accept) := fun b =>
  inferInstanceAs (Decidable (b = r))

#guard @decide _ (decidableTuplesInterPiEqEmpty emptinessDeciderFiniteState alternate
  fun i : Fin 2 => parity (i = 1))

#guard !@decide _ (decidableTuplesInterPiEqEmpty emptinessDeciderFiniteState alternate
  fun _ : Fin 2 => parity false)

/-! Membership from emptiness (remark after Definition 9.1, p. 578). -/

#guard @decide _ (membershipDeciderOfEmptinessDecider emptinessDeciderFiniteState alternate
  [(0, ()), (1, ())])

#guard !@decide _ (membershipDeciderOfEmptinessDecider emptinessDeciderFiniteState alternate
  [(0, ())])

/-! Emptiness from membership, round trip. -/

#guard !@decide _ (emptinessDeciderOfMembershipDecider
  (membershipDeciderOfEmptinessDecider emptinessDeciderFiniteState) alternate)

end CslibFrontierTests.StorageTypes
