/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Correct

/-! # Collected results: Hennie–Stearns two-tape simulation -/

register_result "hennie-stearns-two-tape-simulation" where
  title := "Hennie–Stearns two-tape simulation of multitape Turing machines in O(t log t) time"
  topic := "time complexity"
  sources := [
    { paper := HennieStearns1966,
      theorem := "Theorem 1",
      locator := "Section 3, printed p. 541 (also Sections 2–3, pp. 534–541)" }
  ]
  theorems := [Turing.MultiTapeTM.hennieStearns_recorded_prefix,
    Turing.MultiTapeTM.hennieStearns_prefix, Turing.MultiTapeTM.hennieStearns_spec]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): Lean \
    statements and definitions in HennieStearns/Correct.lean were inspected and show no internal \
    defects, but HennieStearns1966 (JACM 13(4):533-546, DOI 10.1145/321356.321362) could not be \
    retrieved directly because dl.acm.org is gated by an anti-bot challenge."
  scope := "Deterministic k-work-tape Turing machine tm : Turing.MultiTapeTM k Symbol State \
    (read-only input tape, k two-way work tapes, write-only output tape) simulated by the \
    two-work-tape machine Turing.MultiTapeTM.hennieStearns tm over alphabet \
    HSym k Symbol = Symbol ⊕ ACell k Symbol ⊕ BCell Symbol and state space HState k State \
    (both with Finite instances independent of t and x when Symbol and State are finite). \
    For each choice of source heads and finitely supported tapes, one preloaded configuration \
    serves all prefixes. Its zone boundaries enclose the initial data. The paper starts with \
    unmarked zones. For blank work tapes the native boot is included. For t source steps, \
    up to and including the first halt, the simulator takes \
    at most (80 * k + 2) * (t + 1) * (Nat.log 2 (t + 1) + 1) steps. This includes finite \
    prefixes on infinite runs. Each live observation represents the source work tapes at their \
    heads, input position and state. The paper bounds n steps by a * n * log₂ n for n > 1. \
    The Lean model shares one enlarged alphabet across all tapes, with inputs and outputs \
    mapped by Sum.inl, where Sections 2–3 of the paper set I/O aside and enlarge the storage \
    alphabet. The paper stops on an unchanged configuration. On a native transition to none, \
    which may write or emit, this implementation recovers the output and halt status while \
    visiting at most 320s + 10 physical work cells at the same observation, where s is the \
    total source visited work space. These bounds also hold at each live observation. The \
    halting-time theorem follows as a corollary."
