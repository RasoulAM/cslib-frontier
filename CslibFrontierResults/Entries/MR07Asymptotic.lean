/-
Copyright (c) 2026 Mayank Rathee, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee, Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.SIS.MR07Asymptotic

/-!
# Micciancio–Regev worst-case `SIVP` to average-case `ℓ₂`-SIS and Ajtai collision resistance
-/

register_result "micciancio-regev-sivp-sis-ajtai" where
  title := "Micciancio–Regev worst-case SIVP to average-case ℓ₂-SIS and Ajtai collision resistance"
  topic := "cryptography"
  sources := [
    { paper := MicciancioRegev2007, theorem := "Theorem 5.16 (SIVP branch)",
      locator := "December 27, 2005 copy (Gaussian.pdf), §5.3, printed p. 25 (with Definition 2.5, \
        §2, p. 7; Lemma 3.3, pp. 11–12; Definitions 5.1 and 5.3, p. 17; Theorem 5.9, pp. 22–24; \
        Lemma 5.10, p. 24; and Corollary 5.13, p. 25)" },
    { paper := GoldreichGoldwasserHalevi1996, theorem := "Theorem 2",
      locator := "ECCC TR96-042, Section 3, pp. 4–5" }
  ]
  theorems := [
    Cslib.Crypto.SIS.MR07.mr07GIVPReduction_solves_sivp_frequently,
    Cslib.Crypto.SIS.MR07.SISEll2_of_worstCaseSIVPHard,
    Cslib.Crypto.SIS.MR07.collisionResistantForOn_ajtaiWordHash_of_worstCaseSIVPHard,
    Cslib.Crypto.SIS.MR07.collisionResistantForOn_ajtaiWordHash_mr07AjtaiParams
  ]
  review := .recorded
  reviewNote := "Source partially unavailable: MicciancioRegev2007 \
    (https://cseweb.ucsd.edu/~daniele/papers/Gaussian.pdf, Dec. 27, 2005 copy, SHA-256 \
    b35028d3c45f, Theorem 5.16 SIVP branch p. 25) was checked, but second cited source \
    GoldreichGoldwasserHalevi1996 (ECCC TR96-042 Theorem 2) could not be retrieved (tried ECCC \
    anti-bot gate, ePrint 1996/009 HTTP 403, and paywalled Springer LNCS 6650). Not yet fully \
    verified."
  scope := "Asymptotic worst-case-to-average-case reduction from SIVP_γ to ℓ₂-SIS and collision \
    resistance of Ajtai's hash family. (1) Adversary class: uniform classical strict PPT Turing \
    machines (SISParams.Solver.IsPPT, CollisionFinderFor via IsPPTOn, and worst-case lattice \
    solvers via IsPPTOn GIVPInput.enc IntTable.enc). (2) Randomness: exact uniform matrix draw \
    ProbComp.uniform / ajtaiSetup in SIS and collision games, with finite-precision strict-PPT \
    samplers inside mr07GIVPReduction. (3) Object proved secure: average-case SISEll2 P for \
    general families and CollisionResistantForOn for ajtaiWordHash on m-bit words, instantiated \
    concretely on the polytime compressing family mr07AjtaiParams (q^n < 2^m, pigeonhole \
    collisions witnessed in CslibFrontierTests.Crypto.SISMR07Asymptotic). (4) Quantifiers and \
    parameters: for any MR07ParamPolyTime family eventually meeting 1 ≤ n and 64 n² m β² ≤ q² \
    (with 1 ≤ m, β derived from positive advantage), any γ κ = ω(√(log(κ + 2)) · β · √n) \
    suffices; for mr07AjtaiParams this specializes to γ(n) = ω(n log n) via \
    collisionResistantForOn_ajtaiWordHash_mr07AjtaiParams (a standalone SISEll2 mr07AjtaiParams \
    headline is not registered separately, following directly from SISEll2_of_worstCaseSIVPHard). \
    (5) Assumption: WorstCaseSIVPHard P.n γ (non-vacuity checked in dimension 1 via the identity \
    solver). (6) Accepted deviations from [MicciancioRegev2007] Theorem 5.16 and Corollary 5.13: \
    only the SIVP_γ branch of Theorem 5.16 is formalized (not GDD_γ or GapCRP_γ; open under \
    #6861); the intermediate GIVP step (mr07GIVPReduction_solves_givp_frequently) uses the \
    inverse-polynomial accuracy mr07Eps rather than an arbitrary negligible ε(n) (open under \
    #6861); P.β κ : ℕ is an integer bound; mr07AjtaiParams chooses a single concrete compressing \
    schedule with β = Nat.sqrt m + 1 < √m · q^{n/m} (below Lemma 5.2's threshold, while \
    q^n < 2^m still guarantees 0/1 pigeonhole solutions of norm ≤ √m ≤ β) rather than \
    quantifying universally ∀ m(n) = Θ(n log n), ∃ q; WorstCaseSIVPHard states infinitely-often \
    hardness on full-rank integer bases B ∈ ℤ^{n×n} (not arbitrary rational bases) with BPP \
    threshold 2/3 and unary security parameter κ in GIVPInput.enc (granting time poly(κ, |B|), \
    matching poly(|B|) when n(κ) grows polynomially in κ); and CollisionResistantForOn treats \
    ajtaiSetup as a distribution without certifying PPT key sampling or polytime evaluation of \
    ajtaiWordHash."
