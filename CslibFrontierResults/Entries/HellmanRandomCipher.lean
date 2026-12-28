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
  title := "Hellman's Theorem 1: over random ciphers the expected number of spurious \
    keys is (|K| − 1) |L| / |M|"
  topic := "cryptography"
  sources := [
    { paper := Hellman1977, theorem := "Theorem 1",
      locator := "§II, random cipher definition p. 290; Theorem 1 with proof (6)–(10), p. 291" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.sum_expectedSpuriousKeyCount_perm
  ]
  corollaries := [
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.spuriousKeyCount_eq_sum,
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.expectedSpuriousKeyCount_eq_sum,
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.exists_expectedSpuriousKeyCount_perm_le
  ]
  review := .recorded
  scope := "Hellman's random cipher (§II, p. 290) is his bijective modification of Shannon's, not \
    Shannon's original ensemble of independent decipherments: cryptograms range over the \
    same 2^(R₀N) messages and each key deciphers by a uniformly random bijection, \
    independently across keys. Here it is the uniform choice of a family E : K → \
    Equiv.Perm M, and Theorem 1 is stated as the sum over all families equal to their \
    number times (|K| − 1) |L| / |M|. The meaningful messages are a finite set L with |L| \
    = 2^(RN), the key is uniform on K with |K| = 2^H(K), and the message is uniform on L, \
    so (2^H(K) − 1) 2^(−ND) is (|K| − 1) |L| / |M|. Hellman's n̄ₖ is the ensemble average \
    given the intercepted cryptogram and the true key, which by the ensemble's symmetry \
    does not depend on them; here the average is also taken over the cryptogram's law \
    under a uniform key and message (EncScheme.expectedSpuriousKeyCount), which gives the \
    same value. The approximation 2^(H(K) − ND) in (6), Corollary 1 (the binomial law of \
    nₖ) and the unicity estimate (11) are not stated. \
    exists_expectedSpuriousKeyCount_perm_le is the averaging step that some member of the \
    ensemble does as well as its mean. With Theorem 2 (le_expectedSpuriousKeyCount, \
    registered under hellman-spurious-keys-lower-bound), whose bound |K| |L| / |M| − 1 is \
    the ensemble average minus 1 − |L| / |M|, this gives the Theorem 2 half of Hellman's \
    claim (p. 292) that random ciphers are essentially the worst possible in the sense of \
    Theorems 2 and 3; the module docstring records this, and no separate theorem restates \
    it. Hellman notes on p. 293 that counting spurious keys rather than spurious messages \
    weakens the claim."
