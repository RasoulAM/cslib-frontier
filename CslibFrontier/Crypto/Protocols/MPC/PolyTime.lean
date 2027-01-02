/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.PolyTime.Certificates
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Tactic.RealizePPT

/-!
# Joint-Runner Polynomial-Time Step After $\text{OT}_1^4$ Completeness for Semi-Honest MPC

This module formalizes an intermediate step after Goldreich's semi-honest multi-party completeness
theorem for 1-out-of-4 bit oblivious transfer $\text{OT}_1^4$ ([Goldreich2004], Section 7.5.2.4,
Theorem 7.5.12, print p. 707; generalizing Section 7.3.4, Theorem 7.3.11, print p. 648; locator
not verified), falling short of the full cited theorem in two explicit respects that remain open:

* **Centralized joint runner vs. per-party local PPT:** efficiency of `gmwOT14RandomizedProtocol`
  is certified only for a single centralized oracle-PPT machine executing `Protocol.runEncoded` on
  all `m` parties' inputs jointly (`Protocol.Family.IsJointRunnerOraclePPT` under injective view
  and output embeddings), not as separate per-party local PPT next-message, oracle-query, and
  output strategies from each party's own view.
* **Proper coalitions (`I ≠ Finset.univ`) vs. all coalitions (`I ⊆ [m]`):** semi-honest privacy is
  proved only for proper static coalitions (`PerfectSemiHonestPrivateProper`), narrower than
  Goldreich's Definition 7.5.1 and Theorem 7.5.12 (locator not verified; see item 4 below).

Given any polynomial-time computable family of $m$-party randomized functionalities specified
by a word-level evaluator
`F : α × List Bool → List Bool` with polynomial-time unary input width `n : α → ℕ`, output width
`k : α → ℕ`, and shared-coin width `coins : α → ℕ`:

1. **Uniform Circuit Compilation:** `Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily`
   compiles `F` into a polynomial-time constructible family of Boolean circuits
   `C : (a : α) → Circuit Boolean.signature (m * n a + coins a) (m * k a)` whose evaluation agrees
   with `wordRandomizedFunctionality m coins n k F a`.
2. **Word-Level Protocol Execution & Bridge Lemma:** `Protocol.runEncoded` executes any
   `ot14Spec`-hybrid protocol in `Cslib.Probability.FunctionOracleComp Unit (List Bool)` by
   translating each typed `ot14Spec` query to a 6-bit word query and reading the 1-bit reply prefix.
   `Protocol.eval_runEncoded_eq_evalWith_map` proves that running `Π.runEncoded` against
   `ot14WordHandler` yields the exact distribution of `(Π.evalWith ot14World x).map
   (encodeViewsAndOutputs encView encOut)`.
3. **Uniform Efficiency Certificates:** Over the family input records `FamilyRunInput` and
   `FamilySimInput`, `familyIsJointRunnerOraclePPT_gmwOT14RandomizedProtocol` certifies that the
   centralized joint word-encoded execution `Protocol.runEncoded` of
   `gmwOT14RandomizedProtocol` across all `m` parties is uniformly oracle-PPT under injective view
   and output embeddings (`Protocol.Family.IsJointRunnerOraclePPT`, falling short of separate
   per-party local PPT strategies), and `familyIsPPT_gmwOT14RandomizedSim` certifies that for every
   static coalition `I : Finset (Fin m)`, the encoded view simulator `gmwOT14RandomizedSim` is
   uniformly PPT under the injective view embedding `encGMWPartyViewEmb`
   (`CoalitionSimulator.Family.IsPPT`). Because `gmwCircuitProtocol` (Construction
   7.5.10, p. 706, locator not verified) includes one `sharedMulSpec m` share-refresh call per
   output coordinate `(r, j) : Fin m × Fin k a` in Step 3 in addition to one call per `.and`/`.or`
   gate in Step 2, composing with `multiPartyMulProtocol m` (Construction 7.5.8, p. 704, locator
   not verified) and `twoPartyMulProtocol` (Construction 7.3.7, pp. 643-644, locator not verified)
   expands each `sharedMulSpec m` call into $m(m-1)/2$ pairwise `ot14Spec` calls (adding
   $m \cdot k(a) \cdot m(m-1)/2$ calls in Step 3, polynomial in
   $m, n(a), k(a), (C\,a).\text{size}$).
4. **Joint-Runner Proper-Coalition Step**
   (`exists_perfectSemiHonestPrivateProper_jointRunner_ot14_of_polyTime`):
   Intermediate step after Goldreich's Theorem 7.5.12 (locator not verified) combining uniform
   circuit compilation, proper-coalition perfect semi-honest privacy in `ot14World`
   (`PerfectSemiHonestPrivateProper`), the centralized joint-runner oracle-PPT certificate
   (`Protocol.Family.IsJointRunnerOraclePPT`), and uniform PPT coalition simulators
   (`CoalitionSimulator.Family.IsPPT`). Both per-party local PPT efficiency and full-coalition
   (`I = Finset.univ`) simulation remain open. The proper-coalition quantifier `I ≠ Finset.univ` is
   narrower than Goldreich's Definition 7.5.1 and Theorem 7.5.12 (which quantify over all
   `I ⊆ [m]`, p. 696; Goldreich's text on pp. 697 and 703 treats `I = [m]` as trivial without
   restricting that remark to deterministic functionalities or to the view-only Eq. 7.39; locator
   not verified). Under the joint view-and-output equation Eq. 7.40 (locator not verified) for
   randomized functionalities, `I = Finset.univ` is not vacuous: the canonical
   independent-coin-share simulator `randomizedWrapperSim` is refuted at `I = Finset.univ` by
   `not_perfectSemiHonestPrivate_coinEchoRandomizedWrapper_univ` in
   `CslibFrontierTests.Crypto.MPC`,
   and any full-coalition simulator receiving only `(x, y)` would have to sample coin shares whose
   XOR `r` satisfies `g(r, x) = y`.

The development is split by stage:

* `Cslib.Crypto.Protocols.MPC.PolyTime.RunEncoded`: the word-level runner and its bridge lemma.
* `Cslib.Crypto.Protocols.MPC.PolyTime.Encoding`: family inputs, injective view encoders and the
  named efficiency predicates.
* `Cslib.Crypto.Protocols.MPC.PolyTime.Runner`: word-level runners and their certificates.
* `Cslib.Crypto.Protocols.MPC.PolyTime.InputProgEquiv`,
  `Cslib.Crypto.Protocols.MPC.PolyTime.Certificates`: equivalence of the word-level runners with
  the typed protocol and simulator, and the public certificates.

## Main results

* `Cslib.Crypto.Protocols.MPC.exists_perfectSemiHonestPrivateProper_jointRunner_ot14_of_polyTime`:
  intermediate step after Theorem 7.5.12 ([Goldreich2004], Section 7.5.2.4, print p. 707;
  generalizing Theorem 7.3.11, Section 7.3.4, print p. 648; locator not verified), certifying
  uniform circuit compilation, proper-coalition (`I ≠ Finset.univ`) perfect semi-honest privacy in
  `ot14World`, centralized joint-runner oracle-PPT execution
  (`Protocol.Family.IsJointRunnerOraclePPT`), and uniform PPT proper-coalition simulators under
  injective view embeddings (leaving per-party local PPT and full-coalition simulation open).

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.2 (Eq. 7.20, p. 640), Section 7.3.3 (Construction 7.3.7, pp. 643-644),
  Section 7.3.4 (Theorem 7.3.11, p. 648), Section 7.5.1.2 (Definition 7.5.1, Eqs. 7.39-7.40,
  p. 696; p. 697), Section 7.5.2.1 (p. 703), Section 7.5.2.2 (Construction 7.5.8, p. 704),
  Section 7.5.2.3 (Construction 7.5.10, p. 706), and Section 7.5.2.4 (Theorem 7.5.12, p. 707)
  (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Probability Cslib.ProbComp Cslib.Circuits Turing.MultiTapeTM

open Turing.MultiTapeTM Cslib.Circuits

/-- Intermediate step after Goldreich's Theorem 7.5.12 ([Goldreich2004], Section 7.5.2.4, p. 707;
generalizing Theorem 7.3.11, Section 7.3.4, p. 648; locator not verified), not a full formalization
of Theorem 7.5.12: for every polynomial-time `m`-party randomized functionality family `F`, this
builds a uniform polynomial-time circuit family `C` such that `gmwOT14RandomizedProtocol` achieves
proper-coalition perfect semi-honest privacy in `ot14World` (`PerfectSemiHonestPrivateProper`),
uniform `IsOraclePPTOn` **centralized joint word-level runner** execution via
`Protocol.runEncoded` (`Protocol.Family.IsJointRunnerOraclePPT` under injective view and output
embeddings, linked to `Protocol.evalWith ot14World` by `Protocol.eval_runEncoded_eq_evalWith_map`),
and uniform `IsPPTOn` proper-coalition simulators under injective view embeddings
(`CoalitionSimulator.Family.IsPPT`).

Two gaps leave the full Theorem 7.5.12 objective open:
1. **Centralized joint runner vs. per-party local PPT:** `Protocol.Family.IsJointRunnerOraclePPT`
   certifies only a single centralized oracle-PPT machine receiving all `m` parties' inputs
   simultaneously (`FamilyRunInput`), not separate per-party local PPT next-message, oracle-query,
   and output machines from each party's own view.
2. **Proper coalitions (`I ≠ Finset.univ`) vs. all coalitions (`I ⊆ [m]`):**
   `PerfectSemiHonestPrivateProper` is narrower than Goldreich's Definition 7.5.1 and Theorem
   7.5.12 (which quantify over all `I ⊆ [m]`, p. 696; Goldreich's text on pp. 697 and 703 treats
   `I = [m]` as trivial without restricting that remark to deterministic functionalities or to the
   view-only Eq. 7.39; locator not verified). Under the joint view-and-output equation Eq. 7.40
   (locator not verified) for randomized functionalities, `I = Finset.univ` is not vacuous: the
   canonical independent-coin-share simulator `randomizedWrapperSim` is refuted at `I = Finset.univ`
   by `not_perfectSemiHonestPrivate_coinEchoRandomizedWrapper_univ` in
   [CslibFrontierTests/Crypto/MPC.lean](https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontierTests/Crypto/MPC.lean),
   and any full-coalition simulator receiving only `(x, y)` would have to sample coin shares whose
   XOR `r` satisfies `g(r, x) = y`. -/
theorem exists_perfectSemiHonestPrivateProper_jointRunner_ot14_of_polyTime {α : Type}
    {enc : α ↪ List Bool}
    (m : ℕ) [NeZero m] {coins n k : α → ℕ} {F : α × List Bool → List Bool}
    (hcoins : ComputableInPolyTime coins enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hF : ComputableInPolyTime F (encProd enc encBits) encBits) :
    ∃ C : (a : α) → Circuit Boolean.signature (m * n a + coins a) (m * k a),
      ComputableInPolyTime (fun a => (C a).code) enc Boolean.encCode ∧
      (∀ a (xr : Fin (m * n a + coins a) → Bool) (j : Fin (m * k a)),
        (C a).eval Boolean.interpretation xr j =
          (F (a, List.ofFn xr)).getD j.val false) ∧
      (∀ a, PerfectSemiHonestPrivateProper
        (gmwOT14RandomizedProtocol m (coins a) (n a) (k a) (C a)) ot14World
        (wordRandomizedFunctionality m coins n k F a)
        (gmwOT14RandomizedSim m (coins a) (n a) (k a) (C a))) ∧
      Protocol.Family.IsJointRunnerOraclePPT enc m n
        (fun a => gmwOT14RandomizedProtocol m (coins a) (n a) (k a) (C a))
        (fun a => encGMWPartyViewEmb m (coins a) (n a) (k a) (C a))
        (fun _ _ => ⟨List.ofFn, List.ofFn_injective⟩) ∧
      (∀ (I : Finset (Fin m)), I ≠ Finset.univ →
        CoalitionSimulator.Family.IsPPT enc m n k I
          (fun a => encGMWPartyViewEmb m (coins a) (n a) (k a) (C a))
          (fun a => gmwOT14RandomizedSim m (coins a) (n a) (k a) (C a) I)) := by
  obtain ⟨C, hC_code, hC_eval⟩ := Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily
    (by realize_ppt : ComputableInPolyTime (fun a => m * n a + coins a) enc encUnary)
    (by realize_ppt : ComputableInPolyTime (fun a => m * k a) enc encUnary) hF
  refine ⟨C, hC_code, hC_eval, fun a => ?_,
    familyIsJointRunnerOraclePPT_gmwOT14RandomizedProtocol m hcoins hn hk hC_code,
    fun I _ => familyIsPPT_gmwOT14RandomizedSim m hcoins hn hk hC_code I⟩
  convert perfectSemiHonestPrivateProper_gmwOT14Randomized m (coins a) (n a) (k a) (C a)
  unfold wordRandomizedFunctionality
  congr 1
  funext r x i j
  rw [Cslib.BitString.block, hC_eval a _ (finProdFinEquiv (i, j)), finProdFinEquiv_apply_val]
  dsimp only [encodeCoinsAndInputs]
  congr 1
  ring

end Cslib.Crypto.Protocols.MPC
