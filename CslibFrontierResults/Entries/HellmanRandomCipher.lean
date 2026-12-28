/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.RandomCipher

/-!
# Collected results: Hellman's random cipher
-/

register_result "hellman-random-cipher" where
  title := "Hellman's Theorem 1 and Corollary 1: over random ciphers the expected number of \
    spurious keys is (|K| − 1) |L| / |M|, and the number is binomial with n = |K| − 1 and \
    p = |L| / |M|"
  topic := "cryptography"
  sources := [
    { paper := Hellman1977, theorem := "Theorem 1 and Corollary 1",
      locator := "§II, random cipher definition p. 290; Theorem 1 (6) with proof (8)–(10) \
        and Corollary 1, p. 291" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.sum_expectedSpuriousKeyCount_perm,
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.map_spuriousKeyCount_perm_eq_poissonBinomial
  ]
  corollaries := [
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.spuriousKeyCount_eq_sum,
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.expectedSpuriousKeyCount_eq_sum,
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.exists_expectedSpuriousKeyCount_perm_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Claude, 2026-12-28, 0 \
    human reviews, https://github.com/cslib-community/cslib-frontier/pull/23789; not human \
    review) of Theorem 1 and Corollary 1 against Hellman, An Extension of the Shannon Theory \
    Approach to Cryptography, IEEE Trans. IT-23(3):289-294, 1977 (ee.stanford.edu PDF, \
    SHA-256 5ca3b1309574c6485105ff9724883a227bb216d1fae1bbc3c77bf6cc43d51182, 1063143 bytes): \
    confirmed the random-cipher Definition on printed p. 290 and Theorem 1 with (6)-(10) and \
    Corollary 1 on p. 291; confirmed uniformOfFintype (K -> Equiv.Perm M) reproduces the \
    ensemble of the Definition, that spuriousKeyCount is (5) n_k including its max(.,0), and \
    that |K|-1 and |L|/|M| are 2^H(K)-1 and 2^(-ND) under the source's uniform-key and \
    2^(RN)/2^(R_0 N) conventions; the law is exactly binomial, with no approximation. \
    Statement fidelity only; no build was run."
  scope := "Hellman's random cipher (§II, p. 290) is his bijective modification of Shannon's, not \
    Shannon's original ensemble of independent decipherments: cryptograms range over the \
    same 2^(R₀N) messages and each key deciphers by a uniformly random bijection, \
    independently across keys. Here it is the uniform choice of a family E : K → \
    Equiv.Perm M of encipherments; Hellman's Definition draws the decipherments, and \
    inverting each permutation is a bijection of the families that preserves the uniform \
    law, so the two ensembles agree (the proofs use the inverses (E k).symm directly), and \
    Theorem 1 is stated as the sum over all families equal to their number times (|K| − 1) \
    |L| / |M|. The meaningful messages are a finite set L with |L| = 2^(RN), the key is \
    uniform on K with |K| = 2^H(K), and the message is uniform on L, so (2^H(K) − 1) \
    2^(−ND) is (|K| − 1) |L| / |M|. Hellman's n̄ₖ is the ensemble average given the \
    intercepted cryptogram and the true key, which by the ensemble's symmetry does not \
    depend on them; here the average is also taken over the cryptogram's law under a \
    uniform key and message (EncScheme.expectedSpuriousKeyCount), which gives the same \
    value. Corollary 1 (map_spuriousKeyCount_perm_eq_poissonBinomial) fixes the true key \
    k₀ and a meaningful message m₀ and states that, over the ensemble, the number of \
    spurious keys of the cryptogram has law poissonBinomial of |K| − 1 copies of |L| / \
    |M|, which is Mathlib's binomial law (poissonBinomial_replicate_apply). Hellman \
    conditions on the cryptogram; here the true key's permutation fixes the cryptogram, \
    and the proof shows the law is the same for every cryptogram, but the conditional \
    statement is not separately stated. The corollary's remarks that the system is secure \
    or insecure with probability close to one when np is large or small, the approximation \
    2^(H(K) − ND) in (6) and the unicity estimate (11) are not stated. \
    exists_expectedSpuriousKeyCount_perm_le is the averaging step that some member of the \
    ensemble does as well as its mean. With Theorem 2 (le_expectedSpuriousKeyCount, \
    registered under hellman-spurious-keys-lower-bound), whose bound |K| |L| / |M| − 1 is \
    the ensemble average minus 1 − |L| / |M|, this gives the Theorem 2 half of Hellman's \
    claim (p. 292) that random ciphers are essentially the worst possible in the sense of \
    Theorems 2 and 3; the module docstring records this, and no separate theorem restates \
    it. Hellman notes on p. 293 that counting spurious keys rather than spurious messages \
    weakens the claim."
