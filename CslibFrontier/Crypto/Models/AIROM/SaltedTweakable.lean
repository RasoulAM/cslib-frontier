/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTweakable.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedTweakable.Security
public import CslibFrontier.Crypto.Models.AIROM.SaltedTweakable.Separation

/-!
# Salted Random-Oracle XEX Tweakable PRF in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the salted XEX-style tweakable PRF formalization:

* `CslibFrontier.Crypto.Models.AIROM.SaltedTweakable.Defs`: pure and oracle evaluation, real and
  ideal adaptive distinguishing experiments, query bounds, and the zero-query equality.
* `CslibFrontier.Crypto.Models.AIROM.SaltedTweakable.Security`: concrete `(P, T)`-`BF-ROM` bound,
  linear and balanced square-root `(S, T)`-`AI-ROM` bounds, and the asymptotic `Negligible`
  corollary.
* `CslibFrontier.Crypto.Models.AIROM.SaltedTweakable.Separation`: zero-RO-query unsalted lookup
  table distinguisher, concrete salted-vs-unsalted separation witness, and non-vacuity and
  birthday-sharpness examples.
-/
