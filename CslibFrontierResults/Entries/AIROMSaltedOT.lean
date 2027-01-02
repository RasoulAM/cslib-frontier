/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedOT

/-!
# Collected results: Salted OT trapdoor-bijection abstraction and idealized hidden-preimage game
-/

register_result "airom-salted-ot-defs" where
  title := "Trapdoor-bijection salted hashed-RO 1-out-of-2 OT abstraction: correctness and exact \
    receiver privacy"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.saltedOTDecrypt_encrypt,
    Cslib.Crypto.AIROM.saltedOTSenderRespond_receiverMsg,
    Cslib.Crypto.AIROM.saltedOT_correct,
    Cslib.Crypto.AIROM.saltedOT_receiver_privacy,
    Cslib.Crypto.AIROM.saltedOT_receiver_privacy_adv
  ]
  corollaries := [
    Cslib.Crypto.AIROM.saltedOTReceiverMsg_add,
    Cslib.Crypto.AIROM.isQueryBounded_saltedOTHiddenPreimageExp
  ]
  review := .recorded
  scope := "Trapdoor-bijection abstraction (not a concrete DL/CDH protocol) in \
    CslibFrontier.Crypto.Models.AIROM.SaltedOT.Defs over an abstract finite additive group G, \
    bijection pk : K equiv G, and salted random oracle H : Salt x K x Bool -> BitString mLen, \
    where saltedOTSenderRespond evaluates pk.symm. Proves decryption correctness \
    (saltedOTDecrypt_encrypt), sender-check acceptance (saltedOTSenderRespond_receiverMsg), \
    end-to-end correctness (saltedOT_correct), and exact information-theoretic receiver privacy \
    for every challenge u : G (saltedOT_receiver_privacy, saltedOT_receiver_privacy_adv). \
    Separately, with no reduction from saltedOTSenderRespond, defines the idealized \
    hidden-preimage RO-masking game saltedOTHiddenPreimageExp (query bound 2 * T + 2) and its \
    multi-instance hybrid saltedOTMultiHiddenPreimageHybridExp."

register_result "airom-salted-ot-sender-security" where
  title := "Idealized hidden-preimage RO-masking game (not saltedOTSenderRespond in AI-ROM): \
    BF-ROM and AI-ROM bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedOTHiddenPreimage_le,
    Cslib.Crypto.AIROM.bfrom_saltedOTHiddenPreimage_le_linear,
    Cslib.Crypto.AIROM.airom_saltedOTHiddenPreimage_le,
    Cslib.Crypto.AIROM.airom_saltedOTHiddenPreimage_le_linear,
    Cslib.Crypto.AIROM.airom_saltedOTHiddenPreimage_le_sqrt,
    Cslib.Crypto.AIROM.negligible_airom_saltedOTHiddenPreimage
  ]
  review := .recorded
  scope := "Idealized hidden-preimage RO-masking game (not saltedOTSenderRespond in AI-ROM): \
    library-original bounds in CslibFrontier.Crypto.Models.AIROM.SaltedOT.SenderSecurity for \
    saltedOTHiddenPreimageExp (where the challenger samples a fresh hidden preimage s <- $t K). \
    Reusing the slice-planting, two-sided k-indexed averaging, and balanced square-root helpers \
    from CslibFrontier.Crypto.Models.AIROM.SaltedSlice, bfrom_saltedOTHiddenPreimage_le proves \
    the concrete (P, T)-BF-ROM bound P / (|Salt| * |K|) + 2 * (2 * T + min 1 T) / |K| valid for \
    all P, T, mLen : Nat (evaluating to 0 at P = 0, T = 0), with linear corollary \
    bfrom_saltedOTHiddenPreimage_le_linear. Lifting via airom_to_bfrom_distinguish_exp_of_le and \
    airom_to_bfrom_distinguish_of_le gives airom_saltedOTHiddenPreimage_le, \
    airom_saltedOTHiddenPreimage_le_linear, the balanced square-root bound \
    airom_saltedOTHiddenPreimage_le_sqrt (via airom_balance_sqrt_le), and the asymptotic lift \
    negligible_airom_saltedOTHiddenPreimage (with eventually-bounded hA) via negligible eventually."

register_result "airom-salted-ot-multi" where
  title := "Idealized hidden-preimage RO-masking game (not saltedOTSenderRespond in AI-ROM): \
    multi-instance BF-ROM bound"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedOTMultiHiddenPreimage_le
  ]
  review := .recorded
  scope := "Idealized hidden-preimage RO-masking game (not saltedOTSenderRespond in AI-ROM): \
    library-original q-instance parallel hybrid bound in \
    CslibFrontier.Crypto.Models.AIROM.SaltedOT.Multi. Reduces each slot flip of \
    saltedOTMultiHiddenPreimageHybridExp to bfrom_saltedOTHiddenPreimage_le_linear and combines \
    the q hops via Game.advantage_hybrid_le."

register_result "airom-salted-ot-separation" where
  title := "Idealized hidden-preimage RO-masking game (not saltedOTSenderRespond in AI-ROM): \
    salted vs. unsalted AI-ROM separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.advantage_unsaltedOTHiddenPreimageMajAdversary_eq,
    Cslib.Crypto.AIROM.salted_vs_unsalted_ot_hiddenPreimage_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.isQueryBounded_unsaltedOTHiddenPreimageMajAdversary
  ]
  review := .recorded
  scope := "Idealized hidden-preimage RO-masking game (not saltedOTSenderRespond in AI-ROM): \
    library-original separation in CslibFrontier.Crypto.Models.AIROM.SaltedOT. With Salt = Unit, \
    K = Fin 3, and S >= 1 advice bit storing the majority first bit of H ((), s, true), the \
    zero-RO-query adversary unsaltedOTHiddenPreimageMajAdversary achieves exact advantage 1 / 2 \
    for every message length mLen + 1 (advantage_unsaltedOTHiddenPreimageMajAdversary_eq), \
    yielding salted_vs_unsalted_ot_hiddenPreimage_separation at K = Fin 3, mLen = 1, S = 1, T = 0 \
    (1 / 2 unsalted vs < 1 / 4 against Salt = BitString 10)."
