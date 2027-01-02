/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedHashChain

/-!
# Collected results: salted random-oracle iterated hash chains in the `BF-ROM` and `AI-ROM`
-/

register_result "airom-salted-hashchain-inversion" where
  title := "BF-ROM and AI-ROM security of salted random-oracle iterated hash chains with unsalted \
    separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedHashChain.bfrom_saltedHashChainRollback_le,
    Cslib.Crypto.AIROM.SaltedHashChain.airom_saltedHashChainRollback_le,
    Cslib.Crypto.AIROM.SaltedHashChain.airom_saltedHashChainRollback_le_two,
    Cslib.Crypto.AIROM.SaltedHashChain.negligible_airom_saltedHashChainRollback,
    Cslib.Crypto.AIROM.SaltedHashChain.succProbability_unsaltedHashChainRollback_eq_one,
    Cslib.Crypto.AIROM.SaltedHashChain.salted_vs_unsalted_hashchain_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedHashChain.saltedHashChain_eq_iterate,
    Cslib.Crypto.AIROM.SaltedHashChain.saltedHashChain_add,
    Cslib.Crypto.AIROM.SaltedHashChain.isQueryBounded_saltedHashChainM,
    Cslib.Crypto.AIROM.SaltedHashChain.run_saltedHashChainM,
    Cslib.Crypto.AIROM.SaltedHashChain.isQueryBounded_saltedHashChainRollbackExp,
    Cslib.Crypto.AIROM.SaltedHashChain.isQueryBounded_unsaltedHashChainAdversary
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) of length-L salted \
    random-oracle iterated hash chains H^L(a, x) (S/KEY one-time passwords and Winternitz OTS \
    chain rollback / inversion) in the BF-ROM and AI-ROM, built on the presampling engine in \
    CslibFrontier.Crypto.Models.AIROM.Core. Defines saltedHashChain, its monadic oracle \
    evaluation saltedHashChainM (with isQueryBounded_saltedHashChainM and run_saltedHashChainM), \
    saltedRollbackProg, the k-step rollback game saltedHashChainRollbackGame (find x' with \
    H^k(a, x') = H^L(a, x0) given (a, H^L(a, x0))), and the end-to-end inversion abbreviations \
    saltedHashChainInvExp and saltedHashChainInvGame (k = L). Proves the concrete (P, T)-BF-ROM \
    rollback bound P / |K| + (L * (L - 1) / 2 + (L + 1) * (T + k)) / |X| for 1 <= k \
    (bfrom_saltedHashChainRollback_le) via salt-slice simulation, initial-chain collision \
    bounding, backward chain-tail decoupling via pointUpdate_sensitivity_le, and reduction to \
    bfrom_roPreimage_le; lifts to concrete (S, T)-AI-ROM bounds valid for all real slack \
    (general and factor-2 regime) and an asymptotic Negligible corollary for polynomially \
    bounded parameters; constructs the zero-query unsalted (K = Unit) adversary \
    unsaltedHashChainAdversary achieving exact win probability 1 when k <= L and \
    |X| ^ |X| <= 2 ^ S; and proves the concrete inversion separation witness \
    salted_vs_unsalted_hashchain_separation (k = L = 2, = 1 unsalted vs < 1/4 salted on \
    X = BitString 8, K = BitString 20, L = 2, S = 2048, T = 1)."
