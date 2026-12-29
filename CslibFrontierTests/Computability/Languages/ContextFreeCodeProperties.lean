/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Init
import CslibFrontier.Computability.Languages.Code.ContextFreeHypercode
meta import CslibFrontier.Computability.Languages.Code.ContextFreeHypercode

/-!
# Checks for finiteness, hypercodes and uniform codes of context-free languages

Runs the finiteness procedure of `CslibFrontier.Computability.Languages.ContextFreeFiniteness`
and the hypercode and uniform code procedures of
`CslibFrontier.Computability.Languages.Code.ContextFreeHypercode` on grammars over `Bool`, with
`0` and `1` for `false` and `true`. The linear grammar `S → 0 S | 1` generates the infinite
language `0*1`, and the non-linear grammar `S → S S | 0` the infinite language `0⁺`; both are
neither hypercodes nor uniform codes. The finite language `{01, 10}` is a hypercode and a uniform
code, `{0, 01}` is neither (`0` is a subword of `01`, and the lengths differ), and the empty
language (no rules) is both. The grammar `S → ε` generates `{ε}`, which `IsHypercode` admits
(it has no `L ⊆ X⁺` condition, unlike the source's `L_h`) and `IsUniformCode` rejects.

The grammars have one left-hand side and right-hand sides of length at most `2`, so the pumping
bound is `2 ^ 2 = 4` and the procedures test the words of length below `8`.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.ContextFreeCodeProperties

open Cslib.Language

/-- `S → 0 S | 1`, generating `0*1`. -/
def zeroStarOne : ListGrammar Bool :=
  ⟨0, [ListGrammar.linRule 0 [false] 0 [], ListGrammar.termRule 0 [true]]⟩

/-- `S → S S | 0`, generating `0⁺`. -/
def zeroPlus : ListGrammar Bool :=
  ⟨0, [⟨0, [.nonterminal 0, .nonterminal 0]⟩, ListGrammar.termRule 0 [false]]⟩

/-- `S → 01 | 10`. -/
def zeroOneTen : ListGrammar Bool :=
  ⟨0, [ListGrammar.termRule 0 [false, true], ListGrammar.termRule 0 [true, false]]⟩

/-- `S → 0 | 01`. -/
def zeroZeroOne : ListGrammar Bool :=
  ⟨0, [ListGrammar.termRule 0 [false], ListGrammar.termRule 0 [false, true]]⟩

/-- `S → ε`, generating `{ε}`. -/
def epsilon : ListGrammar Bool := ⟨0, [ListGrammar.termRule 0 []]⟩

/-- No rules: the empty language. -/
def noRules : ListGrammar Bool := ⟨0, []⟩

#guard !decide (zeroStarOne.toGrammar.language : Set (List Bool)).Finite
#guard !decide (zeroPlus.toGrammar.language : Set (List Bool)).Finite
#guard decide (zeroOneTen.toGrammar.language : Set (List Bool)).Finite
#guard decide (noRules.toGrammar.language : Set (List Bool)).Finite
#guard decide (epsilon.toGrammar.language : Set (List Bool)).Finite

#guard !decide (IsHypercode (zeroStarOne.toGrammar.language : Set (List Bool)))
#guard !decide (IsHypercode (zeroPlus.toGrammar.language : Set (List Bool)))
#guard decide (IsHypercode (zeroOneTen.toGrammar.language : Set (List Bool)))
#guard !decide (IsHypercode (zeroZeroOne.toGrammar.language : Set (List Bool)))
#guard decide (IsHypercode (noRules.toGrammar.language : Set (List Bool)))
#guard decide (IsHypercode (epsilon.toGrammar.language : Set (List Bool)))

#guard !decide (IsUniformCode (zeroStarOne.toGrammar.language : Set (List Bool)))
#guard !decide (IsUniformCode (zeroPlus.toGrammar.language : Set (List Bool)))
#guard decide (IsUniformCode (zeroOneTen.toGrammar.language : Set (List Bool)))
#guard !decide (IsUniformCode (zeroZeroOne.toGrammar.language : Set (List Bool)))
#guard decide (IsUniformCode (noRules.toGrammar.language : Set (List Bool)))
#guard !decide (IsUniformCode (epsilon.toGrammar.language : Set (List Bool)))

end CslibFrontierTests.ContextFreeCodeProperties
