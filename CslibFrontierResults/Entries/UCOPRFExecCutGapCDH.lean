/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.ExecCutGapCDH

/-!
# Collected results: standard-GapCDH execution-capped pull and TypedPush UC OPRF realizations
-/

register_result "uc-oprf-execcut-gapcdh" where
  title := "Standard-GapCDH execution-capped (Profile.execCut) pull and UC.TypedPush realizations \
    for fair-coin 2HashDH UC OPRF with certified strict-PPT simulator oprfSimSampled"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.OPRF.close_oprfSampled_of_gapCDH_of_cost,
    Cslib.Crypto.Protocols.UC.OPRF.oprfSampled_execCut_witness_of_gapCDH,
    Cslib.Crypto.Protocols.UC.OPRF.oprfSampled_emulatesOn_execCut_of_gapCDH,
    Cslib.Crypto.Protocols.UC.OPRF.close_oprfSampled_typedPush_of_gapCDH_of_cost,
    Cslib.Crypto.Protocols.UC.OPRF.oprfSampled_typedPush_execCut_of_gapCDH,
    Cslib.Crypto.Protocols.UC.OPRF.oprfSampled_typedPush_dummy_execCut_of_gapCDH,
    Cslib.Crypto.Protocols.UC.OPRF.not_isBounded_oprfRealSampled,
    Cslib.Crypto.Protocols.UC.OPRF.oprfSampled_typedPush_ideal_fuel_sharpness,
    Cslib.Crypto.Protocols.UC.OPRF.not_oprfSampled_typedPush_indistinguishableWithin_lowFuel
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; no external theorem claimed) \
    providing standard-GapCDH execution-capped (Profile.execCut) realizations in both the pull \
    model and the statically typed three-role pull-to-push bridge (UC.TypedPush.ucTypedPushSystem) \
    for fair-coin dyadic 2HashDH UC OPRF (oprfRealSampled realizing foprf via the certified \
    strict-PPT simulator oprfSimSampled, certified by isPPT_oprfSimSampled in \
    CslibFrontier/Crypto/Protocols/UC/Constructions/UCOPRF/ExecCut/Simulator.lean). Covers: (1) \
    pull-model steadiness-free sampled closeness \
    (close_oprfSampled_of_gapCDH_of_cost), Profile.execCut witness \
    (oprfSampled_execCut_witness_of_gapCDH), and Profile.execCut emulation \
    (oprfSampled_emulatesOn_execCut_of_gapCDH) for every static corruption policy excluding {1} \
    (corrupted-server sets {0} and {0, 1} are unconditional with statistical dyadic-sampling loss \
    (5 * q + 1) / 2 ^ k; both-honest empty set uses only standard \
    DecodablePrimeOrderGroupFamily.GapCDH from KatzLindell2020 Section 12.4.4 p. 434; zero \
    OneMoreGapDH premise anywhere); (2) UC.TypedPush lifts for steadiness-free request-cost \
    closeness (close_oprfSampled_typedPush_of_gapCDH_of_cost), steady Profile.execCut realization \
    exposing tgt.Eligible and tgt.Tests independent of query/fuel bounds \
    (oprfSampled_typedPush_execCut_of_gapCDH), and dummy-adversary Profile.execCut realization \
    directly against bare oprfSimSampled deriving polynomial-time fuel bound B from \
    HasPolyRequestCost (oprfSampled_typedPush_dummy_execCut_of_gapCDH); and (3) sharp structural \
    boundaries: impossibility of state-uniform Machine.IsBounded for fair-coin oprfRealSampled \
    (not_isBounded_oprfRealSampled), exact ideal-side 2-query fuel sharpness 6 vs 7 = \
    ucPullBridgeFuel 1 2 at C = {0} (oprfSampled_typedPush_ideal_fuel_sharpness), and two-sided \
    low-fuel refutation of every one-call Game.IndistinguishableWithin bound < 1 \
    (not_oprfSampled_typedPush_indistinguishableWithin_lowFuel). Model boundaries: embedded pull \
    components only (not arbitrary native push machines, Canetti ITM UC, or adaptive corruptions), \
    fixed two-party Fin 2, single-session, static corruption C, local programmable RO fro, and \
    implicit trusted setup gen; C = {1} remains conditional on novel OneMoreGapDH outside this \
    entry (#24600); Protocol.IsPPT for oprfRealSampled/foprf and Computational.BoundedEmulation \
    are not proved."
