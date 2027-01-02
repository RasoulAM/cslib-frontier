/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSchnorr.Adapter
public import CslibFrontier.Crypto.Models.AIROM.SaltedSchnorr.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedSchnorr.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSchnorr.Forking
public import CslibFrontier.Crypto.Models.AIROM.SaltedSchnorr.Reduction
public import CslibFrontier.Crypto.Models.AIROM.SaltedSchnorr.Separation

/-!
# Salted Random-Oracle Schnorr Signatures in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedSchnorr.Defs`: salted Schnorr signing and verification
  over an abstract `ZMod p`-module `(G, g)`, exact correctness (`schnorrVerify_sign`), perfect HVZK
  transcript simulation (`schnorrSimTranscript`), 2-special-soundness discrete-logarithm extraction,
  the adaptive `q`-signing-query `EUF-CMA` experiment and `AI-ROM` game, and its
  `(q + 1) * (T + 1)` query bound.
* `CslibFrontier.Crypto.Models.AIROM.SaltedSchnorr.Adapter`: `(a, pk)`-slice embedding and the
  `ROMSignature.Forger` adapter `sliceForger`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedSchnorr.Forking`: explicit, secret-key-free
  `2 * ((q + 1) * T)`-query forking extractor `schnorrForkExtractor`, its equivalence with
  `Forking.fork` on `FiatShamir.forkingProgram`, soundness, the forking discrete-logarithm
  experiment `saltedSchnorrForkDLogExperiment`, and the `T = 0` bound `<= 1 / p`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedSchnorr.Reduction`: concrete `(P, T)`-`BF-ROM` adaptive
  `q`-signing-query `EUF-CMA` reduction bound `bfrom_saltedSchnorr_le`, valid at all boundaries
  (`P = 0`, `q = 0`, `T = 0`, `|Salt| = 1`, empty `M`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedSchnorr.Bounds`: junk-free `S = 0` pure-ROM corollary,
  concrete `(S, T)`-`AI-ROM` conditional reduction steps (`airom_saltedSchnorr_le_of_forkDLog_le`,
  `airom_saltedSchnorr_le_two_of_forkDLog_le`), and the asymptotic `Filter.Eventually` `Negligible`
  reduction step `negligible_airom_saltedSchnorr_of_forkDLog_le`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedSchnorr.Separation`: zero-RO-query unsalted
  (`Salt = Unit`) preprocessing forgery attack (exact probability `1`), concrete separation witness
  against `Salt = BitString 12` (`< 1 / 4` at `p = 257`, `S = 2313`, `q = 1`, `T = 0`), exact
  forking probability `(p - 1) / p ^ 2` for the 1-query `echoSchnorrOnline` witness, and closed
  non-vacuity examples (including `T = 1` with `RHS < 1`).
-/
