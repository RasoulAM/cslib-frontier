/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedOAEP

/-!
# Collected results: Salted two-round Bellare-Rogaway OAEP PKE in BF-ROM and AI-ROM
-/

register_result "airom-salted-oaep-bfrom" where
  title := "BF-ROM and pure-ROM IND$-CPA and IND-CPA reductions for salted two-round OAEP"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedOAEPRealSel_le,
    Cslib.Crypto.AIROM.bfrom_saltedOAEPRealUniform_le,
    Cslib.Crypto.AIROM.bfrom_saltedOAEPLR_le,
    Cslib.Crypto.AIROM.rom_saltedOAEPRealUniform_le,
    Cslib.Crypto.AIROM.rom_saltedOAEPLR_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.saltedOAEPDec_enc,
    Cslib.Crypto.AIROM.isQueryBounded_saltedOAEPInverter,
    Cslib.Crypto.AIROM.succProbability_saltedOAEPOwfInvert_eq_zero_of_zero_queries
  ]
  review := .recorded
  scope := "Library-original formalization of salted two-round Bellare-Rogaway OAEP public-key \
    encryption over an abstract keyed trapdoor bijection family f : PK -> (BitString k0 x \
    BitString (mLen + k1)) Equiv (BitString k0 x BitString (mLen + k1)) with two domain-separated \
    random oracles G(a, Sum.inl (pk, r)) and H(a, Sum.inr (pk, s)) in \
    CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.{Defs,BFROM}. Encryption computes \
    s := (m || 0^k1) + G(a, pk, r), t := r + H(a, pk, s), ct := f pk (t, s); trapdoor decryption \
    verifies the k1 trailing zero bits and recovers some m unconditionally (saltedOAEPDec_enc). \
    In the (P, T)-BF-ROM, every theorem states its OWF inversion bound via saltedOAEPOwfInvertGame \
    (or saltedOAEPRomOwfInvertGame in pure ROM), running the trapdoor-free OWF inverter reduction \
    saltedOAEPInverter (making at most 2 * T oracle queries, proved by \
    isQueryBounded_saltedOAEPInverter) inside saltedOAEPOwfInvertExperiment: \
    P / (|Salt| * 2^k0) + P / (|Salt| * 2^(mLen + k1)) + (2 * T) / 2^k0 + Pr[OWFInvert] for \
    IND$-CPA (bfrom_saltedOAEPRealUniform_le), charging G-fixed triples once for left-vs-right \
    IND-CPA (bfrom_saltedOAEPLR_le), together with junk-free P = 0 pure-ROM corollaries."

register_result "airom-salted-oaep-airom" where
  title := "AI-ROM presampling reduction steps for salted two-round OAEP"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.airom_saltedOAEPRealUniform_zero_advice_le,
    Cslib.Crypto.AIROM.airom_saltedOAEPLR_zero_advice_le,
    Cslib.Crypto.AIROM.airom_saltedOAEPRealUniform_le_of_owf_le,
    Cslib.Crypto.AIROM.airom_saltedOAEPLR_le_of_owf_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedOAEPRealUniform_of_owf_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedOAEPLR_of_owf_le
  ]
  review := .recorded
  scope := "Intermediate reduction steps (not standalone computational security theorems) \
    in CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.AIROM lifting the BF-ROM OAEP bounds through \
    airom_to_bfrom_distinguish_of_le (experiment query budget 2 * T + 2) for every 1 <= P and \
    0 < slack, plus junk-free pure-ROM S = 0 corollaries without P or slack, and asymptotic \
    Negligible lifts via negligible_iff_eventually_le_inv_pow over the polynomial-factor \
    bit-fixing budget family P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2). \
    AIROMAdversary is computationally unbounded (query-bounded only), and every conditional \
    bound assumes hOWF directly on saltedOAEPOwfInvertGame (wrapping the proof-built inverter \
    saltedOAEPInverter without an efficiency certificate IsPPT / IsOraclePPT); computational \
    OWF IND-CPA and IND$-CPA security of salted two-round OAEP remain open."

register_result "airom-salted-oaep-separation" where
  title := "Unsalted preprocessing break and salted separation for two-round OAEP"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.advantage_unsaltedOAEPTableAdversary_realUniform_eq,
    Cslib.Crypto.AIROM.advantage_unsaltedOAEPTableAdversary_lr_eq,
    Cslib.Crypto.AIROM.salted_vs_unsalted_oaep_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.isQueryBounded_unsaltedOAEPTableAdversary
  ]
  review := .recorded
  scope := "Library-original unsalted preprocessing break and concrete separation in \
    CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.Separation. For Salt = Unit and message length \
    mLen := mLenPred + 1 >= 1, whenever |PK| * 2 ^ (k0 + (mLenPred + 1) + k1) <= S, \
    unsaltedOAEPTableAdversary makes zero online RO queries and achieves exact IND$-CPA advantage \
    1 - 1 / 2 ^ (k1 + 1) (>= 1 / 2 for all k1) and exact left-vs-right IND-CPA advantage 1. At \
    PK = Bool, k0 = 1, mLen = 1 (mLenPred = 0), k1 = 1, S = 16, T = 0, \
    salted_vs_unsalted_oaep_separation contrasts 3 / 4 IND$-CPA and 1 LR unsalted against \
    < 1 / 4 in both games for Salt = BitString 20, alongside closed non-vacuity checks at T = 0 \
    and T = 1 (strictly < 1, with positive OWF inversion probability)."
