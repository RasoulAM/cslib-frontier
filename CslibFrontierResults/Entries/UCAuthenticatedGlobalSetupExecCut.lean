/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.PPT.AuthenticatedGlobalSetupExecCut

/-!
# Collected results: execution-capped computational UC with authenticated global setup
-/

register_result "uc-authenticated-global-setup-execcut" where
  title := "Execution-capped computational UC with authenticated global setup (static corruption, \
    fixed party count, single-session disjoint-reservation composition, uniform strict-PPT \
    samplers) and separations"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.Computational.isPPT_globalExec_of_authExecCut,
    Cslib.Crypto.Protocols.UC.Computational.isPPT_globalExec_authCompSim_of_reachable,
    Cslib.Crypto.Protocols.UC.Computational.isPPT_globalExec_authCompose_of_cuts,
    Cslib.Crypto.Protocols.UC.Computational.isPPT_globalExec_authCompose_sim_of_cuts,
    Cslib.Crypto.Protocols.UC.Computational.AuthGlobalBoundedEmulation.exists_efficient_exec,
    Cslib.Crypto.Protocols.UC.Computational.authEmulatesOn_steady_execCut_iff_dummy,
    Cslib.Crypto.Protocols.UC.Computational.GlobalWitness.authEmulatesOn_execCut_of_subsingleton,
    Cslib.Crypto.Protocols.UC.Computational.GlobalWitness.auth_application,
    Cslib.Crypto.Protocols.UC.Computational.authComposeDummyWitness_execCut_of_reachable,
    Cslib.Crypto.Protocols.UC.Computational.authCompose_steady_execCut_of_reachable,
    Cslib.Crypto.Protocols.UC.Computational.authCompose_children_steady_execCut_of_reachable,
    Cslib.Crypto.Protocols.UC.Computational.authCompose_execCut_of_subsingleton,
    Cslib.Crypto.Protocols.UC.Computational.GlobalWitness.of_authWithinCalls,
    Cslib.Crypto.Protocols.UC.Computational.authEchoDouble_execCut_separation,
    Cslib.Crypto.Protocols.UC.Computational.authSetupEchoDouble_execCut_separation,
    Cslib.Crypto.Protocols.UC.Computational.authBoundedEmulation_tagWrite_tagIdle,
    Cslib.Crypto.Protocols.UC.Computational.not_globalEmulatesOn_execCut_tagWrite_tagIdle,
    Cslib.Crypto.Protocols.UC.Computational.not_authCompose_execCut_overlap
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) in this library's \
    fixed-party-count (n : ℕ), static-corruption, static-reservation, pull-based, single-session, \
    uniform strict-PPT word-port global-setup UC model, reusing Computational.GlobalProfile, \
    GlobalWitness, and GlobalEmulatesOn via GlobalProfile.withAuth and GlobalProfile.authExecCut. \
    One live shared GlobalSetup (Stamped I B) is wired directly to the environment without \
    adversary or simulator interposition; positions in D, E : Set I carry a static ownership map \
    owner : I → Option (Fin n) (none is never delegated). Computational.Close quantifies over \
    uniform strict-PPT auxiliary-input samplers, not non-uniform advice, and per-corruption-set \
    assembly is uniform in (κ, replyBound, C) for fixed n, not uniform in n. References \
    Canetti2020 and CanettiDPW2007 (ePrint 2006/432, §2.2.2–§2.2.4, pp. 15–22) in the module \
    docstring as model context only; no equivalence to Canetti's ITM GUC/EUC model, EUC/GUC \
    equivalence, adaptive corruptions, or dynamic-SID multi-session composition is claimed. \
    Covers: (1) closed untruncated GlobalExec \
    IsPPT laws (isPPT_globalExec_of_authExecCut, isPPT_globalExec_authCompSim_of_reachable, \
    isPPT_globalExec_authCompose_of_cuts, isPPT_globalExec_authCompose_sim_of_cuts) and \
    AuthGlobalBoundedEmulation.exists_efficient_exec; (2) asymptotic dummy-adversary equivalence \
    (authEmulatesOn_steady_execCut_iff_dummy for GlobalSteadyAdversary with #5293 tracking \
    steadiness removal, authEmulatesOn_execCut_of_subsingleton for reachably reply-bounded \
    subsingleton-state simulators), application-boundary specialization (auth_application), and \
    single-session disjoint-reservation and sibling-SessionPath GlobalPort.compose theorems \
    (authComposeDummyWitness_execCut_of_reachable, authCompose_steady_execCut_of_reachable, \
    authCompose_children_steady_execCut_of_reachable, authCompose_execCut_of_subsingleton) over \
    arbitrary WordInterface (Stamped I B) and arbitrary D, E, owner; (3) the \
    statistical-to-computational bridge GlobalWitness.of_authWithinCalls lifting authWithinCalls \
    bounds with negligible error on every PolynomiallyBounded schedule (no monotonicity on ε, no \
    PolySet on D); and (4) sharp \
    #10521 control-port and direct stamped-setup echo-doubling separations \
    (authEchoDouble_execCut_separation, authSetupEchoDouble_execCut_separation) plus \
    reservation-isolation and Disjoint D E sharpness witnesses on tagFlagSetup \
    (authBoundedEmulation_tagWrite_tagIdle, not_globalEmulatesOn_execCut_tagWrite_tagIdle, \
    not_authCompose_execCut_overlap)."
