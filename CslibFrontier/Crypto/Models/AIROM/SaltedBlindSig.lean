/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSig.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSig.Blindness
public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSig.Reduction
public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSig.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSig.Separation

/-!
# Salted Full-Domain-Hash Blind Signatures in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the salted full-domain-hash blind signature formalization over an
abstract keyed homomorphic trapdoor bijection family `f : PK -> MulEquiv G G` on a finite
commutative group `G` (blinded query `y = f pk r * H (a, m)`, signer response `(f pk).symm y`,
unblinding `sigma = s' * r^(-1)`):

* `CslibFrontier.Crypto.Models.AIROM.SaltedBlindSig.Defs`: scheme, exact correctness
  (`blindSigVerify_unblind_sign`), the one-more unforgeability experiment and `AI-ROM` game, the
  chosen-target one-more inversion experiment `ctiExp`, and the explicit trapdoor-free reduction
  inverter `blindSigInverter`, its query bound, and the induced game `blindSigCtiGame`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedBlindSig.Blindness`: perfect information-theoretic
  blindness against malicious stateful signers (`blindSigView_eq_uniform`,
  `advantage_blindnessExp_eq_zero`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedBlindSig.Reduction`: the concrete `(P, T)`-`BF-ROM`
  reduction `bfrom_blindSig_le`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedBlindSig.Bounds`: concrete `(S, T)`-`AI-ROM`, junk-free
  `S = 0` pure-ROM, and asymptotic `Negligible` reduction steps.
* `CslibFrontier.Crypto.Models.AIROM.SaltedBlindSig.Separation`: unsalted preprocessing attack,
  salted separation witness, and closed non-vacuity witnesses.
-/
