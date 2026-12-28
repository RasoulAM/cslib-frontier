/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Quantum.QROM.O2H

/-!
# Collected results: One-Way to Hiding (O2H) and Semi-Classical O2H

Result registry entry accompanying `CslibFrontier.Crypto.Quantum.QROM.O2HCore` and
`CslibFrontier.Crypto.Quantum.QROM.O2H`.
-/

open Cslib.Crypto.QROM

register_result "ahu2019-o2h" where
  title := "Standard and semi-classical One-Way to Hiding (O2H) lemmas in the sequential \
    unitary QROM"
  topic := "cryptography"
  sources := [
    { paper := AHU2019,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    o2h_standard,
    o2h_standard_sqrt,
    o2h_semiclassical_standard,
    o2h_semiclassical_standard_sqrt
  ]
  corollaries := [
    o2h_multi_target_hiding,
    o2h_single_target_hiding,
    o2h_salted_embedded_hiding,
    o2h_salted_ro_output_hiding
  ]
  review := .recorded
  reviewNote := "Source unavailable: AHU2019 (CRYPTO 2019 LNCS 11693 / ePrint 2018/904) could not \
    be retrieved (tried paywalled Springer doi:10.1007/978-3-030-26951-7_10, Cloudflare-gated \
    ePrint 2018/904, HTTP 404 on shiftleft.org/docs/semiclassical/semiclassical.pdf, and author \
    homepage). Not yet verified."
  scope := "Proves standard O2H (2 * q * sqrt(P_guess)) and semi-classical O2H \
    (2 * sqrt(q * P_find)) bounds in both linear and outer-square-root forms over arbitrary \
    finite joint distributions mu : PMF Omega with (A (z omega)).queries <= q and G omega = H \
    omega outside S omega on mu.support, together with independent-target, single-target, \
    domain-separated salted multi-target, and uniform shared-RO output-hiding corollaries. \
    Model scope relative to AHU2019: formalizes purely unitary sequential single-query oracle \
    algorithms (no parallel query rounds) with a single final computational-basis projection \
    acc (z omega) after U_q (no intermediate measurements), classical advice z : Omega -> Z \
    over [Fintype Omega], and algebraic cumulative punctured projection mass \
    semiClassicalFindProb rather than an interactive (b, find) flag-register oracle; when \
    (A (z omega)).queries < q, extractProb normalizes by (A (z omega)).queries^-1 rather than \
    padding by q^-1. Internal theorem numbers and page locators in ePrint 2018/904 / LNCS 11693 \
    are unverified pending firsthand PDF inspection."
