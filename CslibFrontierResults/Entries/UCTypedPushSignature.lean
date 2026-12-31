/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.TypedPush

/-!
# Collected results: typed-push lift for `UCSignature`
-/

register_result "uc-typedpush-signature" where
  title := "Embedded typed-push lift, EUF-CMA bounds, and fuel separation for UCSignature"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.sigSim_isExtQueryBounded_two,
    Cslib.Crypto.Protocols.UC.TypedPush.not_isExtQueryBounded_one_sigSim,
    Cslib.Crypto.Protocols.UC.TypedPush.isExtQueryBounded_compSim_sigSim,
    Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_sigProtocol_typedPush,
    Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_fsig_typedPush,
    Cslib.Crypto.Protocols.UC.TypedPush.sig_typedPush_corrupt_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.sig_typedPush_advantage_le_eufCma,
    Cslib.Crypto.Protocols.UC.TypedPush.sig_typedPush_close,
    Cslib.Crypto.Protocols.UC.TypedPush.sig_typedPush_execCut_close,
    Cslib.Crypto.Protocols.UC.TypedPush.sig_typedPush_dummy_execCut_close,
    Cslib.Crypto.Protocols.UC.TypedPush.isPPT_real_exec_sig_typedPush_execCut,
    Cslib.Crypto.Protocols.UC.TypedPush.isPPT_ideal_exec_sig_typedPush_execCut,
    Cslib.Crypto.Protocols.UC.TypedPush.sig_typedPush_advantage_sigForgerEnv_eq,
    Cslib.Crypto.Protocols.UC.TypedPush.eufCma_of_typedPush_dummy,
    Cslib.Crypto.Protocols.UC.TypedPush.sig_typedPush_asym_fuel_separation
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed) lifting UCSignature (sigProtocol, fsig, sigSim, compSim, Realize, Concrete, \
    ExecCut, Converse) onto the embedded three-role typed-push runtime ucTypedPushSystem over \
    UC.TypedPush.PullBridge, PullBridgeConcrete, and Concrete (no equivalence with interactive \
    Turing machine UC [Canetti2004]/[Canetti2020] and no quantification over arbitrary native \
    PushComponent adversaries or environments). Inherits UCSignature's two-party, single-session, \
    static-corruption, three-step pull-exchange model, sealed-key corrupt-signer caveat (0 in C), \
    and sigSource/sigExecCutSource profiles; the forward lifts add explicit external-query bounds \
    on Z and A plus ucPullBridgeFuel scheduler budgets, while the converse requires only a forger \
    query bound and real-run ucPullBridgeFuel (no simulator query bound or ideal-fuel bound). \
    Covers: (1) sharp external-query budget 2 for \
    sigSim S, 2 * qA for compSim (sigSim S) A, and total sampling-call budgets for fueled runs \
    of sigProtocol S and fsig.toProtocol; (2) exact 0-error corrupt-signer \
    Game.IndistinguishableWithin and a concrete EUF-CMA advantage bound for every static \
    corruption set; (3) asymptotic Computational.Close lifts of sig_close, \
    sig_execCut_witness, and sig_execCut_dummy_witness plus closed uniform strict-PPT IsPPT \
    encBool output laws on fueled typed-push runs; (4) exact advantage equality on sigForgerEnv \
    against every simulator and every ideal fuel budget (reusing sigForgerEnv_isQueryBounded from \
    UCSignature.Concrete and the unconditional \
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false in \
    UC.TypedPush.PullBridge, since timeouts map to false) and necessity of S.EUFCMA from embedded \
    typed-push dummy-adversary closeness against any simulator and any per-forger ideal fuel \
    schedule (truncating keys outside S.keyGen's polynomial length bound); and (5) real-vs.-ideal \
    fuel asymmetry (13 vs. \
    14/15 steps, advantage 1 -> 0) on sigKeyAndSignEnv for every WordSignatureScheme. \
    Protocol-generic fuel sharpness at ucPullBridgeFuel 1 1 = 5 is recorded separately in \
    uc-typedpush-pullbridge-fuel-sharpness."
