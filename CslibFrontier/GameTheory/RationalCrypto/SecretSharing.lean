/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.RationalCrypto.SecretSharing.Basic
public import CslibFrontier.GameTheory.RationalCrypto.SecretSharing.Reconstruction
public import CslibFrontier.GameTheory.RationalCrypto.SecretSharing.GeometricProtocol

/-!
# Rational Secret Sharing

Umbrella module re-exporting the rational secret-sharing formalization ([HalpernTeague2004];
[AbrahamDolevGonenHalpern2006]; [DodisRabin2007], Section 8.5.2 and Theorem 8.9):

* `SecretSharing.Basic`: `SecretSharingPrefs` (`U⁺ > U > U⁻`), `outcomeUtility`,
  `criticalStoppingProb`, and `(t, n)` reconstruction model `ReconstructionGame`.
* `SecretSharing.Reconstruction`: Halpern-Teague `IDoWDS` impossibility on single-round
  simultaneous broadcast (`simultaneousGame`) and fixed `T`-round non-adaptive cutoff games
  (`gradualReleaseGame`, `uniformRampGame`, `knownHorizonGame`), plus the randomized geometric
  stage game (`geometricStageGame`).
* `SecretSharing.GeometricProtocol`: telescoping geometric-stopping utility (`reachProb`,
  `geometricExpectedUtility`) and the fail-stop (authenticated-share), pure, memoryless,
  grim-trigger infinite-horizon cryptographic `GeometricProtocol` (including
  `GeometricProtocol.ofShamir` with `genuine ≠ dummy`) with joint share-pooling coalition
  resilience and sharp thresholds.

## Model scope

* **Scope boundary vs Halpern-Teague / `[DodisRabin2007]`, Section 8.5.2(a):**
  `SecretSharing.Reconstruction` formalizes only single-round simultaneous share broadcast
  (`simultaneousGame`) and fixed non-adaptive `Fin (T + 1)` cutoff-strategy games
  (`gradualReleaseGame`, `uniformRampGame`, `knownHorizonGame`) that abort once fewer than `t`
  players broadcast; general bounded-round reconstruction mechanisms, adaptive or
  history-dependent strategies, randomized strategies, and non-simultaneous message schedules are
  out of scope. In `knownHorizonGame T` (`T ≥ 2`), cutoff `T - 1` (broadcasting through the
  `T - 1` dummy rounds and withholding in the final genuine round) weakly dominates both
  `Fin.last T` and every earlier cutoff `r < T - 1` in step 1, so `idowdsIter 1` collapses to
  `{⟨T - 1, _⟩}` rather than `{0}`, while every surviving profile still earns `uMinus`
  (`payoff_knownHorizonGame_eq_uMinus_of_mem_idowdsIter_one`).
* **Scope boundary vs `[DodisRabin2007]`, Theorem 8.9:** `GeometricProtocol` models an online
  per-round trusted dealer with simultaneous broadcast, exogenous stopping coin `stopProb`,
  distinct payloads `genuine ≠ dummy`, hardcoded grim-trigger abort on any withholding, and pure,
  memoryless, fail-stop (`Bool`-only, authenticated-share) strategies (`FailStopStrategy` and
  `FailStopCoalitionStrategy`). Share forgery (`Option (Share i)` / malicious deviations over
  unauthenticated schemes such as plain Shamir) is outside the strategy class, so malicious
  Theorem 8.9 remains open. Furthermore, `IDoWDS` survival is proved only on the one-shot
  `n`-out-of-`n` stage game `geometricStageGame` (`idowdsIter_geometricStageGame_one`), and only
  the `k < n` (`t - 1 < n`) utility-dependent geometric-termination regime is formalized;
  infinite-horizon `IDoWDS` survival, fixed-round `k < n/2`, and utility-independent `k < n/3`
  protocols are out of scope.

## References

* [J. Y. Halpern, V. Teague,
  *Rational Secret Sharing and Multiparty Computation*][HalpernTeague2004]
* [I. Abraham, D. Dolev, R. Gonen, J. Y. Halpern,
  *Distributed Computing Meets Game Theory*][AbrahamDolevGonenHalpern2006]
* [Y. Dodis, T. Rabin, *Cryptography and Game Theory*][DodisRabin2007], Section 8.5.2 and
  Theorem 8.9
-/
