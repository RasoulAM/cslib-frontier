/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.TypedPush

/-!
# Collected results: statically typed push-semantics realization of UC symmetric AE
-/

register_result "uc-typedpush-symmetric-ae" where
  title := "Statically typed pull-bridge push-semantics (`UC.TypedPush`) realization of \
    fixed-party static-corruption UC symmetric authenticated encryption with explicit fuel and \
    query budgets"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_faeFixedLen_compSim_none_eq_zero,
    Cslib.Crypto.Protocols.UC.isQueryBounded_run_ucTypedPushSystem_aeProtocol,
    Cslib.Crypto.Protocols.UC.isQueryBounded_run_ucTypedPushSystem_faeFixedLen_compSim,
    Cslib.Crypto.Protocols.UC.eval_exec_ucTypedPushSystem_aeProtocol_of_nonempty,
    Cslib.Crypto.Protocols.UC.eval_exec_ucTypedPushSystem_aeProtocol_dummy_of_nonempty,
    Cslib.Crypto.Protocols.UC.advantage_ucTypedPushSystem_aeProtocol_eq_realIdealAE,
    Cslib.Crypto.Protocols.UC.closeTo_ucTypedPushSystem_aeProtocol_of_advantage_le,
    Cslib.Crypto.Protocols.UC.ucTypedPush_ae_indistinguishableWithin_of_queryWithin,
    Cslib.Crypto.Protocols.UC.ucTypedPushGame_aeProtocol_indistinguishableWithin_of_queryWithin,
    Cslib.Crypto.Protocols.UC.close_ucTypedPushSystem_aeProtocol_of_realIdealAE,
    Cslib.Crypto.Protocols.UC.close_ucTypedPushSystem_aeProtocol_dummy_of_realIdealAE,
    Cslib.Crypto.Protocols.UC.close_ucTypedPushSystem_prfEncryptThenMAC,
    Cslib.Crypto.Protocols.UC.ucTypedPushSystem_aeProtocol_fuel_sharpness
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) lifting \
    `aeProtocol E` realizing `faeFixedLen.toProtocol` via `compSim (aeSim E) A` and `aeSim E` \
    into the statically typed three-role pull-to-push bridge embedding \
    `UC.TypedPush.ucTypedPushSystem` (not Canetti's cumulative-import ITM UC model and not \
    arbitrary native `PushComponent` or \
    `EnvComponent` adversaries/environments). Retains the fixed-party (`Fin 2`), single-session, \
    static-corruption (`C : Finset (Fin 2)`), fixed-`κ`-bit plaintext, post-key-exchange \
    word-port model of `UCSymmetricAE` and `UCSymmetricAE.ExecCut` (no key exchange, forward \
    secrecy, or adaptive corruption). All completion, sampling-budget, corrupted-case equality, \
    concrete `Game.IndistinguishableWithin` (noting that `Game.WithinQueries` counts external \
    oracle queries only and leaves finite control and local runtime unbounded, so fixed-key \
    computational ciphers can be broken by unbounded-time key search; the non-trivial regime is \
    information-theoretic bounded-query AE ahead of `#5285`), and asymptotic \
    `UC.Computational.Close` theorems carry explicit scheduler fuel (`ucPullBridgeFuel`) and \
    external-query/sampling \
    budgets (`bZ`, `tA`, `tK`, `tE`, `tZ`); strict-PPT eligibility alone does not supply query \
    bounds. Covers: \
    (1) zero-timeout completion and reachable-run sampling budgets for real and simulated ideal \
    executions; (2) exact `PMF Bool` equality (advantage `0`, TV distance `0`) for every nonempty \
    static corruption set with no cryptographic or efficiency assumption; (3) loss-free `1:1` \
    honest-case (`C = ∅`) advantage equality with `ucToAEAdversary`, concrete TV-distance \
    (`Cslib.Probability.CloseTo`), and `1:1` query-bounded `Game.IndistinguishableWithin` \
    transfers (plus `ucTypedPushGame` adapter); (4) asymptotic `UC.Computational.Close` lifts via \
    `TypedPush.typedPush_of_close` from `SymmetricCipher.RealIdealAE` (general and dummy \
    adversaries) and `PseudorandomFunction` (`prfEncryptThenMAC`); and (5) exact fuel-timeout \
    sharpness on `aeGetKeyEnv` (`bZ = 1`, `tA = 1`, `ucPullBridgeFuel 1 1 = 5`), witnessing \
    timeout probability `1` and real-vs-ideal advantage `1` at `fuel = 4` even for `C.Nonempty`."
