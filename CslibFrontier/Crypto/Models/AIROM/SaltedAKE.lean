/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAKE.Asymptotic
public import CslibFrontier.Crypto.Models.AIROM.SaltedAKE.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedAKE.Security
public import CslibFrontier.Crypto.Models.AIROM.SaltedAKE.Separation

/-!
# Salted Random-Oracle NAXOS-Style Authenticated Key Exchange in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedAKE.Defs`: the salted three-Diffie-Hellman AKE with
  session key `H(salt, (idA, idB, pkA, pkB, X, Y), dh1, dh2, dh3)` over a `ZMod q`-module `(G, g)`,
  exact session-key agreement, the static-vs-ephemeral reveal patterns `AKEReveal`, passive single-
  test-session real-key and random-key experiments and `AI-ROM` games, the salted `CDH` experiment,
  the black-box `T`-query reduction `akeToCDH`, and query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedAKE.Security`: the concrete `(P, T)`-`BF-ROM` bound
  `P / (|Salt| * q ^ 4) + T * Pr[CDH on akeToCDH]`, intermediate `(S, T)`-`AI-ROM` reduction steps
  for `1 <= P` and `0 < slack`, and the zero-advice pure-ROM bound (without `hg`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedAKE.Asymptotic`: `Negligible` intermediate reduction
  steps with explicit sufficient hypotheses.
* `CslibFrontier.Crypto.Models.AIROM.SaltedAKE.Separation`: zero-RO-query unsalted
  (`Salt = Unit`) preprocessing attack with exact advantage `1 / 2`, the concrete separation witness
  against `Salt = BitString 10` (`< 1 / 4`), and closed `T = 1` non-vacuity witnesses (`< 1`).
-/
