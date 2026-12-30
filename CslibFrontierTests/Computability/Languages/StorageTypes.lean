/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Init
import CslibFrontier.Computability.Languages.Code.StorageTypesPushdown
meta import CslibFrontier.Computability.Languages.Code.StorageTypes
meta import CslibFrontier.Computability.Languages.Code.StorageTypesPushdown

/-!
# Executable checks for automata with an abstract storage type

Runs the decision procedure of Theorem 9.3 (Jürgensen–Konstantinidis, p. 579) for the storage type
finite state on a two-tape automaton whose relation is `{(aⁿ, aⁿ)}`: its intersection with
`(even length) × (odd length)` is empty, and its intersection with `(even) × (even)` is not.
The same checks run for the storage type pushdown on a two-tape automaton whose relation is also
`{(aⁿ, aⁿ)}` but which compares the lengths with its stack, and the pushdown emptiness procedure
runs on a one-tape automaton that accepts nothing because it pops the empty stack.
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

/-- A two-tape pushdown automaton that pushes one symbol per `a` read from tape 0, then pops one
per `a` read from tape 1, and accepts once the stack is empty; it accepts the pairs `(aⁿ, aⁿ)`. -/
def eqLen : (pushdown Unit).Automaton (Fin 2 × Unit) (Fin 3) where
  start := 0
  accept q := q == 2
  trans := {⟨0, some (0, ()), none, some (.push ()), 0⟩, ⟨0, none, none, none, 1⟩,
    ⟨1, some (1, ()), none, some .pop, 1⟩, ⟨1, none, some (none, true), none, 2⟩}

#guard @decide _ (decidableTuplesInterPiEqEmpty (emptinessDeciderPushdown Unit) eqLen
  fun i : Fin 2 => parity (i = 1))

#guard !@decide _ (decidableTuplesInterPiEqEmpty (emptinessDeciderPushdown Unit) eqLen
  fun _ : Fin 2 => parity false)

/-- A one-tape pushdown automaton whose only move into the accepting state pops the empty stack. -/
def popEmpty : (pushdown Unit).Automaton Unit Bool where
  start := false
  accept q := q
  trans := {⟨false, some (), some (none, true), some .pop, true⟩}

#guard @decide _ (emptinessDeciderPushdown Unit popEmpty)

/-! Membership from emptiness (remark after Definition 9.1, p. 578). -/

#guard @decide _ (membershipDeciderOfEmptinessDecider emptinessDeciderFiniteState alternate
  [(0, ()), (1, ())])

#guard !@decide _ (membershipDeciderOfEmptinessDecider emptinessDeciderFiniteState alternate
  [(0, ())])

/-! Emptiness from membership, round trip. -/

#guard !@decide _ (emptinessDeciderOfMembershipDecider
  (membershipDeciderOfEmptinessDecider emptinessDeciderFiniteState) alternate)

end CslibFrontierTests.StorageTypes
