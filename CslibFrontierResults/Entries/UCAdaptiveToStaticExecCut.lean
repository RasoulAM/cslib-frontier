/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveToStaticExecCut
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveToStaticExecCut.Separations
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveToStaticExecCut.Sharpness

/-!
# Collected results: execution-capped computational static-from-adaptive UC emulation
-/

open Cslib.Crypto.Protocols.UC.Computational

register_result "uc-adaptive-to-static-execcut-reduction" where
  title := "Execution-capped computational static-from-adaptive UC emulation via clampStatic"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    sampled_advantage_static_clampStatic_le,
    adaptiveEmulatesOn_static_execCut_of_adaptive,
    adaptiveEmulatesOn_static_steadyExecCut_of_adaptive,
    adaptiveEmulatesOn_static_execCut_to_adversaryCap,
    AdaptiveBoundedEmulation.static_of_adaptive
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) in this library's \
    fixed-n-party, pull-only, untagged-output, uniform strict-PPT word-port adaptive UC model \
    with execution-capped profiles AdaptiveProfile.execCut and AdaptiveProfile.steadyExecCut \
    (distinct from oracle-call-budget AdaptiveEmulates). Static vs. adaptive security refers to \
    CorruptionMode.static vs. CorruptionMode.adaptive on adaptiveRouter (not ordinary static \
    UC.exec), with uniform strict-PPT auxiliary-input samplers and no interactive Turing machine \
    UC equivalence claimed. Covers factor-1 concrete sampled-advantage transfer \
    (sampled_advantage_static_clampStatic_le), asymptotic .static-from-.adaptive transfer \
    under execCut-to-execCut and steadyExecCut-to-execCut when the ideal protocol F satisfies \
    both F.memory = .erasing and F.IsReachableReplyBounded (which discharges ideal-side \
    AdaptiveProtocolCap .static), unconditional transfer to ideal-side withAdversaryCap \
    (with computable initial schedule, dropping ideal-side AdaptiveProtocolCap .static), and \
    full AdaptiveBoundedEmulation transfer for .erasing, IsReachableReplyBounded ideal F \
    preserving routing, real, ideal, and execCut certificates."

register_result "uc-adaptive-to-static-execcut-separations" where
  title := "Execution-capped computational adaptive-vs-static UC separations"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    adaptiveEmulatesOn_static_steadyExecCut_sep,
    not_adaptiveEmulatesOn_adaptive_sep,
    exists_unitErasing_adaptiveBoundedEmulation_static_not_adaptive
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) in this library's \
    fixed-n-party, pull-only, untagged-output, uniform strict-PPT word-port adaptive UC model \
    with execution-capped profiles AdaptiveProfile.execCut and AdaptiveProfile.steadyExecCut \
    (distinct from oracle-call-budget AdaptiveEmulates and ordinary static UC.exec), with \
    uniform strict-PPT auxiliary-input samplers and no ITM UC equivalence claimed. Exhibits two \
    strict separations between CorruptionMode.static and CorruptionMode.adaptive on \
    adaptiveRouter: (1) a 1-party Bool-view .erasing pair (staticVsAdaptReal, \
    staticVsAdaptIdeal) with .static steadyExecCut-to-execCut emulation across every control port \
    and exact adaptive advantage 1/2 refuting steadyExecCut to all and AdaptiveBoundedEmulation \
    .adaptive; and (2) a 2-party Unit-view .erasing pair with static AdaptiveBoundedEmulation \
    across every control port (proved via exact static execution equality) and exact adaptive \
    advantage 1, where corrupting party 0 runs a non-trivial onCorrupt hook updating joint \
    protocol state read by honest party 1 (so the separation concerns protocols with shared state \
    rather than isolated per-party local states)."

register_result "uc-adaptive-to-static-execcut-sharpness" where
  title := "Sharpness of ideal-side AdaptiveProtocolCap .static under clampStatic"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    exists_adaptive_execCut_clampStatic_protocolCap_failure
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) in this library's \
    fixed-n-party, pull-only, untagged-output, uniform strict-PPT word-port adaptive UC model \
    under AdaptiveProfile.execCut (CorruptionMode.static vs. CorruptionMode.adaptive on \
    adaptiveRouter; distinct from call-budget AdaptiveEmulates and ordinary static UC.exec), \
    with uniform strict-PPT auxiliary-input samplers and no ITM UC equivalence claimed. Proves \
    sharpness of the ideal-side AdaptiveProtocolCap .static obstruction under \
    AdaptiveAdversary.clampStatic: exhibits a 1-party .erasing strict-PPT protocol P (without \
    assuming P.IsReachableReplyBounded), a strict-PPT adaptive execCut simulator S against \
    D.clampStatic, and a 1-query static execCut environment Z1 on which S.clampStatic hits an \
    exponential echo-doubling threshold 2 ^ (k + 1) + 2 <= L and violates AdaptiveProtocolCap \
    .static (showing .erasing alone does not replace IsReachableReplyBounded in the reduction)."
