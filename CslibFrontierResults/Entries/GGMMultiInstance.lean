/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.GGMMultiInstance

/-!
# Generic Group Model lower bounds for multi-instance DL and CDH
-/

open Cslib.Crypto.Models.GGMMultiInstance

register_result "ggm-multi-instance-dl-cdh" where
  title := "Generic-group lower bounds for multi-instance discrete logarithm and CDH"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    succProbability_ggmMultiDlogGame_le,
    succProbability_ggmMultiCDHGame_le,
    negligible_ggmMultiDlogGame,
    negligible_ggmMultiCDHGame
  ]
  scope := "Library-original formalization in this library's Shoup-style `GenericGroup` model \
    (Boneh-Shoup Section 16.3 framework; no external theorem locators claimed). For prime group \
    order `q`, finite handle space `S` admitting an injection `ZMod q -> S`, `k` uniform \
    challenges handed out up front, and any adaptive generic adversary making at most `T` \
    labeling and group-operation queries on every path: the multi-instance discrete-logarithm \
    game `ggmMultiDlogGame` (output an index `i` and `x_i`) is won with probability at most \
    `(C(3T + k + 1, 2) + 1) / q`, and the multi-instance CDH game `ggmMultiCDHGame` (given the \
    handles of `sk` and of `k` challenges `y_i`, output an index `i` and the handle of \
    `sk * y_i`) with probability at most `(C(3T + k + 3, 2) + 2) / q`, via \
    `GenericGroup.succProbability_linearGame_le` and degree-2 Schwartz-Zippel. The asymptotic \
    corollaries give negligible success for polynomially bounded `T n`, `k n` and negligible \
    `1 / q n`. The adversary has only the group oracle: no discrete-logarithm, DH-evaluation, \
    or decision oracle is modeled. Query-bounded information-theoretic model (no runtime \
    bound)."
  review := .recorded
  reviewNote := "Recorded by the author; no independent source check or review yet."
