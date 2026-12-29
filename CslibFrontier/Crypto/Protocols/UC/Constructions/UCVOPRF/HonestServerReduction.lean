/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.GapCDHPPT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.OneMoreGapDHPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.HonestServerReduction
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.RealUnified
import CslibFrontier.Tactic.Negligible

/-!
# All-Corruption Distinguishing-Advantage Bounds for Verifiable `2HashDH` UC VOPRF

Intermediate step toward `#8377` and `#11047`: combines the exact both-corrupt simulation
(`C = {0, 1}`, `RealUnified.lean`), the information-theoretic corrupted-server Fiat–Shamir DLEQ
soundness bound (`C = {0}`, `Security.lean`), the `C = ∅` Gap-CDH reduction
(`GapCDHReduction.lean`, `GapCDHPPT.lean`), and the `C = {1}` One-More Gap-DH reduction
(`OneMoreGapDHReduction.lean`, `OneMoreGapDHPPT.lean`) via `OPRF.fin2_corruption_cases` across all
four static corruption sets `C : Finset (Fin 2)` (`∅`, `{0}`, `{1}`, `{0, 1}`).

## Security model, layers, and boundaries

1. **Concrete call-bounded local programmable-RO distinguishing layer**
   (`advantage_voprf_all_corruptions`, `advantage_voprf_dummy_all_corruptions`): for any
   `q`-query-bounded absorbed execution `absorbAdversary C A Z κ z` and uniform group-order lower
   bound `0 < M ≤ F.order d` on `(gen κ).eval.support`, bounds real-vs-ideal UC distinguishing
   advantage between `voprfReal` and `(fvoprf, compSim (voprfSim F outBits) A)` by:
   * `0` when `C = {0, 1}` (`0 ∈ C ∧ 1 ∈ C`);
   * `q / M` when `C = {0}` (`0 ∈ C ∧ 1 ∉ C`, zero DH hardness assumptions);
   * `GapCDH` success probability of `voprfGapCDHRed` + `(2 * q) / 2 ^ κ` +
     `(q * (q + 1) / 2) / M` when `C = ∅`;
   * `OneMoreGapDH` advantage of `voprfOMGapDHRed` + `(2 * q) / 2 ^ κ` +
     `(q * (q + 1) / 2) / M` when `C = {1}`.
2. **Asymptotic uniform strict oracle-PPT sampled distinguishing-advantage step**
   (`negligible_sampled_advantage_voprf_all_corruptions_of_oneMoreGapDH`): under the single uniform
   strict oracle-PPT assumption `DecodablePrimeOrderGroupFamily.OneMoreGapDH` (which implies both
   `GapCDH` via `OneMoreGapDH.gapCDH` and negligible expected inverse group order via
   `OneMoreGapDH.negligible_expected_inv_order`, covering the `C = {0}` soundness term and the
   honest-server DLEQ programming/nonzero-nonce terms without any separate `M` hypothesis), proves
   negligible sampled distinguishing advantage across all four static corruption sets
   `C : Finset (Fin 2)`.
3. **Explicit limitations (not proved here):** only the reply-windowed reductions
   `voprfGapCDHRedCut` and `voprfOMGapDHRedCut` are certified `IsOraclePPTOn`.
   `(absorbAdversary C A Z).IsPPT` is assumed directly (and does not imply that `A` is PPT or
   `(compSim (voprfSim F outBits) A).IsPPT`). Because `voprfSim` and `voprfReal` sample exact
   non-dyadic `ProbComp.uniform` over `ZMod (F.order d)` and `(ZMod (F.order d))ˣ`, strict-PPT
   certificates for `voprfSim` and `voprfReal` as well as `Computational.Witness`,
   `Computational.EmulatesOn`, and `Computational.BoundedEmulation` are not proved here; replacing
   exact uniform sampling with dyadic sampling remains a follow-up. Local programmable RO, implicit
   setup/channels, fixed `Fin 2` single-pending-slot scope, and deviations from RFC 9497 mode `0x01`
   are inherited from `CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Protocol`.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.advantage_voprf_all_corruptions`: explicit concrete UC
  distinguishing advantage bound across every `C : Finset (Fin 2)` for any adversary `A` and
  black-box simulator `compSim (voprfSim F outBits) A`.
* `Cslib.Crypto.Protocols.UC.VOPRF.advantage_voprf_dummy_all_corruptions`: dummy-adversary
  specialization with core simulator `voprfSim F outBits`.
* `Cslib.Crypto.Protocols.UC.VOPRF.advantage_voprf_sampled_corruptServer_le`: sampled
  corrupted-server (`0 ∈ C`) distinguishing advantage bound via the expected inverse group order for
  lowered query-bounded `VOPRFElemBoundedAt` environments (zero DH assumptions).
* `VOPRF.negligible_sampled_advantage_voprf_all_corruptions_of_oneMoreGapDH`:
  sampled distinguishing-advantage step across all `C : Finset (Fin 2)` under
  `DecodablePrimeOrderGroupFamily.OneMoreGapDH`.

Original formalization for this library's local pull-based programmable-RO UC model (`UCVOPRF`).
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF
open scoped ENNReal NNReal

/-! ### Concrete all-corruption UC advantage bounds -/

/-- Explicit concrete UC distinguishing advantage bound of `voprfReal` vs
`(fvoprf, compSim (voprfSim F outBits) A)` across every static corruption set `C : Finset (Fin 2)`
for any `q`-query-bounded absorbed execution and uniform group-order lower bound `0 < M ≤ F.order d`
on `(gen κ).eval.support`: exact `0` when `C = {0, 1}`, `q / M` when `C = {0}`, `GapCDH` success
probability of `voprfGapCDHRed` + `(2 * q) / 2 ^ κ` + `(q * (q + 1) / 2) / M` when `C = ∅`, and
`OneMoreGapDH` advantage of `voprfOMGapDHRed` + `(2 * q) / 2 ^ κ` + `(q * (q + 1) / 2) / M` when
`C = {1}`. -/
theorem advantage_voprf_all_corruptions (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {M q : ℕ} (hM : 0 < M)
    (hgen : ∀ d ∈ (gen κ).eval.support, M ≤ F.order d)
    (hQ : (absorbAdversary C A Z κ z).IsQueryBounded q) :
    advantage (voprfReal F gen outBits) (fvoprf gen outBits).toProtocol A
      (compSim (voprfSim F outBits) A) C Z κ z ≤
      if (0 : Fin 2) ∈ C then
        if (1 : Fin 2) ∈ C then 0 else (q : ℝ≥0) / (M : ℝ≥0)
      else if C = ∅ then
        Game.succProbability
          (F.gapCDHWordGame (fun n => (gen n).eval)
            (voprfGapCDHRed F outBits A Z (fun _ => pure z)) κ) +
          (2 * q : ℝ≥0) / 2 ^ κ + ((q * (q + 1) / 2 : ℕ) : ℝ≥0) / (M : ℝ≥0)
      else
        F.oneMoreGapDHAdvantage (fun n => (gen n).eval)
          (voprfOMGapDHRed F outBits A Z (fun _ => pure z)) κ +
          (2 * q : ℝ≥0) / 2 ^ κ + ((q * (q + 1) / 2 : ℕ) : ℝ≥0) / (M : ℝ≥0) := by
  rcases fin2_corruption_cases C with rfl | rfl | h0
  · simp only [Finset.notMem_empty, ↓reduceIte]
    exact advantage_voprf_empty_le_gapCDH F gen outBits A Z κ z hM hgen hQ
  · have h0' : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
    have hne : ({1} : Finset (Fin 2)) ≠ ∅ := by decide
    simp only [h0', hne, ↓reduceIte]
    exact advantage_voprf_corruptClient_le_oneMoreGapDH F gen outBits A Z κ z hM hgen hQ
  · simp only [h0, ↓reduceIte]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte, advantage,
        eval_exec_voprf_of_bothCorrupt F gen outBits A h0 h1 Z κ z, Game.advantage_self, le_refl]
    · simp only [h1, ↓reduceIte]
      exact advantage_voprf_corruptServer_le F gen outBits A h0 Z κ z hM hgen
        (isCostBounded_voprfChalCost_of_isQueryBounded hQ)

/-- Dummy-adversary concrete UC distinguishing advantage bound of `voprfReal` vs
`(fvoprf, voprfSim F outBits)` across every static corruption set `C : Finset (Fin 2)` for any
`q`-query-bounded environment `Z` and uniform group-order lower bound `0 < M ≤ F.order d` on
`(gen κ).eval.support`. -/
theorem advantage_voprf_dummy_all_corruptions (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
      (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)))
    (κ : ℕ) (z : List Bool) {M q : ℕ} (hM : 0 < M)
    (hgen : ∀ d ∈ (gen κ).eval.support, M ≤ F.order d)
    (hQ : (Z κ z).IsQueryBounded q) :
    advantage (voprfReal F gen outBits) (fvoprf gen outBits).toProtocol
      (dummyAdversary 2 _ _) (voprfSim F outBits) C Z κ z ≤
      if (0 : Fin 2) ∈ C then
        if (1 : Fin 2) ∈ C then 0 else (q : ℝ≥0) / (M : ℝ≥0)
      else if C = ∅ then
        Game.succProbability
          (F.gapCDHWordGame (fun n => (gen n).eval)
            (voprfGapCDHRed F outBits (dummyAdversary 2 _ _) Z (fun _ => pure z)) κ) +
          (2 * q : ℝ≥0) / 2 ^ κ + ((q * (q + 1) / 2 : ℕ) : ℝ≥0) / (M : ℝ≥0)
      else
        F.oneMoreGapDHAdvantage (fun n => (gen n).eval)
          (voprfOMGapDHRed F outBits (dummyAdversary 2 _ _) Z (fun _ => pure z)) κ +
          (2 * q : ℝ≥0) / 2 ^ κ + ((q * (q + 1) / 2 : ℕ) : ℝ≥0) / (M : ℝ≥0) := by
  rw [← advantage_compSim_dummy]
  exact advantage_voprf_all_corruptions F gen outBits (dummyAdversary 2 _ _) C Z κ z hM hgen
    (by simpa only [absorbAdversary_dummy] using hQ)

/-! ### Sampled distinguishing-advantage step (all static corruptions) -/

/-- Sampled corrupted-server (`0 ∈ C`) distinguishing advantage bound via the expected inverse group
order (zero DH hardness assumptions) for lowered `q`-query-bounded `VOPRFElemBoundedAt` absorbed
environments, obtained by applying `voprfBadGame_corruptServer_succWithin` to `voprfWindowProg` on
each supported group `d`. -/
-- game-spelling: exempt[ennreal-in-signature] (matches Order.lean expected-inv-order spelling)
theorem advantage_voprf_sampled_corruptServer_le (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (elemCap : ℕ → F.Desc → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler) (κ q : ℕ)
    (helem : ∀ d ∈ (gen κ).eval.support, ∀ z ∈ (draw κ).eval.support,
      VOPRFElemBoundedAt F d (elemCap κ d) (outBits κ) (absorbAdversary C A Z κ z))
    (hQ : ∀ d ∈ (gen κ).eval.support, ∀ z ∈ (draw κ).eval.support,
      ((absorbAdversary C A Z κ z).lowerWith (voprfExecWire F descDecoder)
        (voprfReplyCap F outBits elemCap κ d)).IsQueryBounded q) :
    Game.advantage
        (Computational.sampled (exec (voprfReal F gen outBits) A C Z) draw κ)
        (Computational.sampled
          (exec (fvoprf gen outBits).toProtocol (compSim (voprfSim F outBits) A) C Z) draw κ) ≤
      (q : ℝ≥0) * (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  have h := advantage_voprf_sampled_le_of_slice F descDecoder gen outBits elemCap A C Z draw κ q
    (fun _ _ => PMF.pure false) 0 (q : ℝ≥0) helem hQ fun d _ z _ hqcut => by
      have hcs := voprfBadGame_corruptServer_succWithin F (fun _ => pure d) outBits
        (dummyAdversary 2 _ _) (M := fun _ => F.order d) (fun _ => (F.prime_order d).pos)
        (fun _ d' hd' => by
          simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd'
          exact hd' ▸ le_rfl)
        κ q ⟨C, fun κ' z' => voprfWindowProg F descDecoder (voprfReplyCap F outBits elemCap κ' d)
          (absorbAdversary C A Z κ' z'), z⟩
        ⟨h0, isCostBounded_voprfChalCost_of_isQueryBounded hqcut⟩
      simpa [Game.succProbability, PMF.pure_apply] using hcs
  simpa [PMF.bind_const, Game.succProbability, PMF.pure_apply] using h

/-- Sampled distinguishing-advantage step (toward `#8377` / `#11047`) across all four static
corruption sets `C : Finset (Fin 2)` (`∅`, `{0}`, `{1}`, `{0, 1}`): under
`DecodablePrimeOrderGroupFamily.OneMoreGapDH`, strict-PPT `gen` and `draw`, polynomial-time
`outBits` and `elemCap`, a directly assumed `(absorbAdversary C A Z).IsPPT`, and
`VOPRFElemBoundedAt` on the supports of `gen κ` and `draw κ`, `voprfReal` and
`(fvoprf, compSim (voprfSim F outBits) A)` have negligible sampled distinguishing advantage.

Only the reply-windowed reductions `voprfGapCDHRedCut` and `voprfOMGapDHRedCut` are certified
`IsOraclePPTOn`. `voprfSim.IsPPT`, `voprfReal.IsPPT`, and `Computational.Witness` / `EmulatesOn` /
`BoundedEmulation` are not proved here (exact `ZMod (F.order d)` and `(ZMod (F.order d))ˣ` sampling
is non-dyadic). -/
theorem negligible_sampled_advantage_voprf_all_corruptions_of_oneMoreGapDH
    (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler)
    (hOM : F.OneMoreGapDH (fun n => (gen n).eval))
    (hgen : IsPPTOn encUnary F.encDesc gen)
    (hdraw : IsPPTOn encUnary encBits draw)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    (helemCap : ComputableInPolyTime (fun p : ℕ × F.Desc => elemCap p.1 p.2)
      (encProd encUnary F.encDesc) encUnary)
    (hZ' : (absorbAdversary C A Z).IsPPT (voprfPartyPort F descDecoder)
      (voprfRealNetPort F descDecoder))
    (helem : ∀ κ, ∀ d ∈ (gen κ).eval.support, ∀ z ∈ (draw κ).eval.support,
      VOPRFElemBoundedAt F d (elemCap κ d) (outBits κ) (absorbAdversary C A Z κ z)) :
    Negligible fun κ =>
      Game.advantage
        (Computational.sampled (exec (voprfReal F gen outBits) A C Z) draw κ)
        (Computational.sampled
          (exec (fvoprf gen outBits).toProtocol (compSim (voprfSim F outBits) A) C Z) draw κ) := by
  rcases fin2_corruption_cases C with rfl | rfl | h0
  · exact negligible_sampled_advantage_voprf_empty_of_gapCDH F descDecoder gen outBits elemCap
      A Z draw hOM.gapCDH hgen hdraw houtBits helemCap hZ' helem
  · exact negligible_sampled_advantage_voprf_corruptClient_of_oneMoreGapDH F descDecoder gen outBits
      elemCap A Z draw hOM hgen hdraw houtBits helemCap hZ' helem
  · obtain ⟨Q, hQpoly, hQ⟩ := exists_poly_queryBound_voprfLowerWith F descDecoder gen outBits
      elemCap A Z draw C hgen hdraw houtBits helemCap hZ'
    have hinv := hOM.negligible_expected_inv_order
    have hle := fun κ => advantage_voprf_sampled_corruptServer_le F descDecoder gen outBits elemCap
      A h0 Z draw κ (Q κ) (helem κ) (fun d hd z hz => hQ κ d z hd hz)
    negligible using hle

end Cslib.Crypto.Protocols.UC.VOPRF

end
