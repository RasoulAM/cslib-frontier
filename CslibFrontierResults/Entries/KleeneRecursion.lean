/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Kleene

/-!
# Collected results: polynomial-time analogue of Kleene's second recursion theorem

## References

* [M. Sipser, *Introduction to the Theory of Computation* (3rd ed.), §6.1, Theorem 6.3, p. 248 and
  Theorem 6.8, p. 252][Sipser2013].
* [Y. N. Moschovakis, *Kleene's Amazing Second Recursion Theorem*, pp. 189-190][Moschovakis2010].
* [S. C. Kleene, *On Notation for Ordinal Numbers*, §2, p. 153][Kleene1938].
* Time-transfer formulation informed by Thomas Vidick,
  `https://github.com/vidick/MIPRE-formalization` (commit
  `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0; architectural/math reference only, no
  code copied).
* Direct `CslibFrontier` registry infrastructure authored by Christian Reitwiessner
  (`CslibFrontierResults/Registry.lean`) in `https://github.com/cslib-community/cslib-frontier`
  (Apache-2.0).
-/

register_result "kleene-second-recursion-polytime" where
  title := "Polynomial-time analogue of Kleene's second recursion theorem with step-count transfer"
  topic := "computability"
  original := true
  sources := []
  theorems := [
    Turing.MultiTapeTM.Universal.exists_kleene_fixedPoint_param,
    Turing.MultiTapeTM.Universal.exists_kleene_fixedPoint
  ]
  corollaries := [
    Turing.MultiTapeTM.Universal.exists_polyTime_selfRef
  ]
  scope := "Independent formulation (original := true) proving a polynomial-time analogue of \
    Kleene's second recursion theorem (cf. Sipser2013, 3rd ed., §6.1, Theorem 6.3, p. 248 and \
    Theorem 6.8, p. 252; Moschovakis2010, pp. 189-190; Kleene1938, §2, p. 153) on native \
    deterministic binary multi-tape Turing machines (Turing.MultiTapeTM.Universal). Because the \
    hypotheses restrict the transformer F to ComputableInPolyTime and equate runWord bit-word \
    runs rather than arbitrary IsComputable List ℕ behaviors, this is a polynomial-time variant \
    yielding quadratic description-length growth and explicit polynomial step-count transfer \
    (which the unrestricted computability theorems do not supply). For any polynomial-time \
    description transformer F : Desc × α → Desc encoded via encProd eDesc encP, \
    exists_kleene_fixedPoint_param produces a polynomial-time family e : α → Desc with quadratic \
    encoded length descLen (e p) ≤ C_len * ((encP p).length + 1) ^ 2, exact runWord input-output \
    equivalence with F (e p, p), and polynomial step transfer \
    C * (t + (encP p).length + x.length + 1) ^ K; exists_kleene_fixedPoint specializes to \
    α = Unit, and corollary exists_polyTime_selfRef constructs direct self-referential \
    polynomial-time machines via Universal.specialize without universal search overhead."
