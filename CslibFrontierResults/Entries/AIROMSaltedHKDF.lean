/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedHKDF

/-!
# Collected results: Salted two-stage HKDF security in BF-ROM and AI-ROM
-/

register_result "airom-salted-hkdf-bfrom" where
  title := "Two-hop concrete BF-ROM security of salted two-stage Extract-then-Expand HKDF"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedHkdf_extract_le,
    Cslib.Crypto.AIROM.bfrom_saltedHkdf_expand_le,
    Cslib.Crypto.AIROM.bfrom_saltedHkdf_le,
    Cslib.Crypto.AIROM.bfrom_saltedHkdf_uniform_le
  ]
  review := .recorded
  scope := "Library-original two-hop concrete (P, T)-BF-ROM multi-block key-derivation \
    indistinguishability bounds for domain-separated salted two-stage Extract-then-Expand HKDF \
    over H : Salt x (IKM + (Key x Info x Fin L)) -> Key in \
    CslibFrontier.Crypto.Models.AIROM.SaltedHKDF.{Defs,BFROM}. Extract computes \
    prk := H (a, Sum.inl ikm) from an arbitrary source distribution ikmDist : PMF IKM with \
    pointwise probability at most pmax, and parallel/counter-mode Expand (distinct from \
    feedback-chained RFC 5869 in CslibFrontier.Crypto.Primitives.KDF.HKDF) derives \
    okm i := H (a, Sum.inr (prk, info, i)) for a single challenge with fixed public context info. \
    Hop 1 (bfrom_saltedHkdf_extract_le) bounds the real-to-hybrid \
    Extract advantage by P * pmax / |Salt| + T * pmax, Hop 2 (bfrom_saltedHkdf_expand_le) bounds \
    the hybrid-to-ideal Expand advantage by P / (|Salt| * |Key|) + T / |Key|, and \
    Game.advantage_triangle combines them (bfrom_saltedHkdf_le, valid at all boundaries P = 0, \
    T = 0, L = 0), with uniform-IKM specialization bfrom_saltedHkdf_uniform_le."

register_result "airom-salted-hkdf-security" where
  title := "AI-ROM and sharp asymptotic security of salted two-stage Extract-then-Expand HKDF"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.airom_saltedHkdf_zero_advice_le,
    Cslib.Crypto.AIROM.airom_saltedHkdf_exp_le,
    Cslib.Crypto.AIROM.airom_saltedHkdf_le,
    Cslib.Crypto.AIROM.airom_saltedHkdf_le_sqrt,
    Cslib.Crypto.AIROM.airom_saltedHkdf_uniform_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedHkdf,
    Cslib.Crypto.AIROM.negligible_airom_saltedHkdf_uniform
  ]
  review := .recorded
  scope := "Library-original (S, T)-AI-ROM bounds and sharp asymptotic Negligible corollaries for \
    salted two-stage Extract-then-Expand HKDF in \
    CslibFrontier.Crypto.Models.AIROM.SaltedHKDF.Security. Extending the bit-fixing presampling \
    decomposition from CslibFrontier.Crypto.Models.AIROM.Core to PMF-mixed experiments yields \
    direct S = 0, exponential, linear, balanced square-root, and uniform-IKM (S, T)-AI-ROM \
    bounds. Splitting S n = 0 from 1 <= S n yields negligible_airom_saltedHkdf and \
    negligible_airom_saltedHkdf_uniform requiring no salt-size lower bound."

register_result "airom-salted-hkdf-separation" where
  title := "Salted vs. unsalted AI-ROM separation for two-stage Extract-then-Expand HKDF"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.advantage_unsaltedHkdfImageAdversary_ge,
    Cslib.Crypto.AIROM.salted_vs_unsalted_hkdf_separation
  ]
  review := .recorded
  scope := "Library-original separation in \
    CslibFrontier.Crypto.Models.AIROM.SaltedHKDF.Separation. \
    The zero-RO-query range-indicator adversary unsaltedHkdfImageAdversary distinguishes unsalted \
    (Salt = Unit) HKDF whenever |Fin L -> Key| <= S with advantage at least \
    1 - |IKM| / |Key| ^ L (advantage_unsaltedHkdfImageAdversary_ge), and \
    salted_vs_unsalted_hkdf_separation instantiates a concrete separation at IKM = Key = \
    BitString 4, Info = Unit, L = 2, S = 256, T = 0 (>= 1/2 unsalted vs < 1/4 with Salt = \
    BitString 20)."
