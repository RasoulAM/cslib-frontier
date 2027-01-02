/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.AffineSubspaceHelpers
public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.AffineSubspaceListDecoding
public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.AffineSubspaceMCA
public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Char2AdditiveFold
public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.ConstrainedMCA
public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CoreEngine
public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.EisensteinCollision
public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.FoldableIOPP
public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.IncidenceSharpness
public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.ReedSolomonBreakdown
public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.ReedSolomonDual
public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.TensorSoundness
public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.WeightedCurveMCA

/-!
# Sharp Proximity-Gap Phase Transitions and Foldable-Code IOPP Soundness for General Linear Codes

This library formalizes universal proximity-gap phase transitions, Mutual Correlated Agreement
(MCA), tightness witnesses, tensor-code proximity soundness, and multi-round foldable-code IOPP
soundness beyond the unique-decoding radius for arbitrary linear codes over finite fields:

* **Weighted and unweighted curve MCA (`WeightedCurveMCA`):** Theorem 1
  (`Cslib.Code.LinearCodeIOPP.weighted_mca_curve_linear`) proves full integer-weighted MCA for
  degree-`r` parameterized curves in any linear code up to the sharp power-law threshold
  `(A_thr / (B * n))^(r + 2) > 1 - d / n`. Corollary 2
  (`Cslib.Code.LinearCodeIOPP.unweighted_mca_line_beyond_unique`) specializes to unweighted affine
  lines up to `1 - (1 - δ)^(1/3)`, strictly exceeding `δ / 3` for every `δ ∈ (0, 1)` and strictly
  exceeding the unique-decoding radius `δ / 2` whenever `δ > 3 - √5`. Theorem 7
  (`Cslib.Code.LinearCodeIOPP.relaxed_correlatedAgreement_curve_universal`) establishes the
  universal relaxed correlated-agreement ceiling above the threshold with zero distance assumption.
* **Interleaved Johnson bound and constrained curve MCA (`ConstrainedMCA`):** Proposition 3
  (`Cslib.Code.LinearCodeIOPP.interleaved_johnson_list_bound`) bounds the number of correlated
  codeword tuples inside the Johnson radius, and Theorem 4
  (`Cslib.Code.LinearCodeIOPP.constrained_mca_curve_linear`) extends curve MCA to linearly
  constrained curves.
* **Dimension-independent affine-subspace MCA (`AffineSubspaceMCA`,
  `AffineSubspaceListDecoding`):** Theorems 5 and 6
  (`Cslib.Code.LinearCodeIOPP.affineSubspace_mca_dimIndependent`,
  `Cslib.Code.LinearCodeIOPP.affineSubspace_mca_listDecoding`) establish dimension-independent
  affine-subspace MCA in both the unique-decoding regime and the punctured list-decoding regime
  strictly beyond `δ / 2`.
* **Sharpness and Reed–Solomon half-distance breakdown (`IncidenceSharpness`,
  `ReedSolomonBreakdown`):** Theorem 8
  (`Cslib.Code.LinearCodeIOPP.sharpness_incidenceCode_phaseTransition`) constructs finite-field
  incidence codes proving optimality of the phase transition, and Theorem 9
  (`Cslib.Code.LinearCodeIOPP.rs_quadratic_badSet_at_halfDist`) constructs Reed–Solomon codes
  with quadratic-size (`Ω(N² / log² N)`) bad sets at exact half-distance `d / 2 = 3`.
* **Tensor-code proximity and multi-round foldable-code IOPP soundness (`TensorSoundness`,
  `FoldableIOPP`, `Char2AdditiveFold`):** Theorem 10
  (`Cslib.Code.LinearCodeIOPP.tensorCode_proximity_test_soundness`) proves 2-round tensor-code
  proximity soundness, Theorem 11
  (`Cslib.Code.LinearCodeIOPP.foldable_iopp_multiround_soundness`) proves unconditional
  multi-round soundness for abstract `s`-foldable code families strictly beyond unique decoding,
  and Theorem 12 (`Cslib.Code.LinearCodeIOPP.nonVacuity_beyondUnique_foldable_family`) exhibits a
  constructive characteristic-2 additive-subspace Reed–Solomon foldable family of arbitrary depth
  `k ≥ 1` with exact MDS minimum distances `28 * 2^(k - r) + 1`, strict relative distance
  `> 7 / 8`, honest-prover completeness, and an explicit far word beyond the unique-decoding
  radius.

## Main results

* `Cslib.Code.LinearCodeIOPP.weighted_mca_curve_linear`
* `Cslib.Code.LinearCodeIOPP.unweighted_mca_line_beyond_unique`
* `Cslib.Code.LinearCodeIOPP.interleaved_johnson_list_bound`
* `Cslib.Code.LinearCodeIOPP.constrained_mca_curve_linear`
* `Cslib.Code.LinearCodeIOPP.affineSubspace_mca_dimIndependent`
* `Cslib.Code.LinearCodeIOPP.affineSubspace_mca_listDecoding`
* `Cslib.Code.LinearCodeIOPP.relaxed_correlatedAgreement_curve_universal`
* `Cslib.Code.LinearCodeIOPP.sharpness_incidenceCode_phaseTransition`
* `Cslib.Code.LinearCodeIOPP.rs_quadratic_badSet_at_halfDist`
* `Cslib.Code.LinearCodeIOPP.tensorCode_proximity_test_soundness`
* `Cslib.Code.LinearCodeIOPP.foldable_iopp_multiround_soundness`
* `Cslib.Code.LinearCodeIOPP.nonVacuity_beyondUnique_foldable_family`

## References

* [S. Ames, C. Hazay, Y. Ishai, M. Venkitasubramaniam, *Ligero: Lightweight Sublinear Arguments
  Without a Trusted Setup*][AmesHazayIshaiVenkitasubramaniam2017]
* [E. Ben-Sasson, I. Bentov, Y. Horesh, M. Riabzev,
  *Fast Reed–Solomon Interactive Oracle Proofs of Proximity*][BenSassonBentovHoreshRiabzev2018]
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
* [S. M. Johnson, *A New Upper Bound for Error-Correcting Codes*][Johnson1962]
* [I. S. Reed, G. Solomon, *Polynomial codes over certain finite fields*][ReedSolomon1960]
-/
