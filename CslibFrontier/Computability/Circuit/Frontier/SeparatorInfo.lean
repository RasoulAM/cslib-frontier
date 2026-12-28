/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.CutMultiplicity
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SeparatorCut
public import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Computability.Circuit.Frontier.SeparatorBounds
import CslibFrontier.Probability.MutualInformation.SeparatorBottleneck
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Simplex

/-!
# Mutual information bounds across constraint-network and tensor-network cuts

Connects the nonnegative separator factorizations of
`CslibFrontier/Computability/Circuit/Frontier/SeparatorBounds.lean` and
`CslibFrontier/Computability/Circuit/Frontier/TensorNetwork/SeparatorCut.lean` to the
mutual-information bottleneck of
`CslibFrontier/Probability/MutualInformation/SeparatorBottleneck.lean`, keeping all circuit and
tensor-network algebraic modules free of `MutualInformation` imports:

* **Constraint-network cut-multiplicity law (`Network.cutMultiplicityPMF`).** For a constraint
  network `N` with `N.accepted.Nonempty`, weighting each glued input `(p, q)` across `N.readIn L`
  by its feasible-cut-state count `(N.feasibleCutStates L (e.symm (p, q))).ncard` defines a joint
  distribution on `(N.readIn L → U) × ((N.readIn L)ᶜ → U)` whose mutual information is at most
  `(N.edgeCut L).ncard * log₂ |U|` (`Network.mutualInfo_cutMultiplicityPMF_le`), vanishing when
  `N.edgeCut L = ∅` (`Network.mutualInfo_cutMultiplicityPMF_eq_zero_of_edgeCut_empty`). When the
  cut is unambiguous (`∀ x, (N.feasibleCutStates L x).Subsingleton`), this multiplicity-weighted
  law coincides with the uniform distribution on `N.accepted`
  (`Network.cutMultiplicityPMF_eq_uniformOfFinset_accepted_of_subsingleton`).
* **Open bit tensor-network contraction law (`OpenBitNetwork.contractionPMF`).** For an
  `OpenBitNetwork ℝ I V E` with entrywise nonnegative local vertex tensors and positive total
  contraction `Z = ∑ x : I → Bool, N.contraction x`, normalizing `N.contractionMatrix L` by `Z`
  defines a joint distribution on `(↥(N.site ⁻¹' L) → Bool) × (↥(N.site ⁻¹' L)ᶜ → Bool)` whose
  mutual information is at most `(N.edgeCut L).ncard` bits
  (`OpenBitNetwork.mutualInfo_contractionPMF_le`), via
  `OpenBitNetwork.hasNonnegFactorization_contraction`.

## Main definitions

* `Cslib.Circuits.Frontier.Network.cutMultiplicityPMF`: feasible-cut-state multiplicity
  distribution across a constraint-network cut `L`.
* `Cslib.Circuits.Frontier.OpenBitNetwork.contractionPMF`: normalized contraction joint
  distribution across a vertex cut `L` of an open bit tensor network.

## Main results

* `Cslib.Circuits.Frontier.Network.mutualInfo_cutMultiplicityPMF_le`:
  `I(X_L; X_{Lᶜ}) ≤ (N.edgeCut L).ncard * log₂ |U|`.
* `Cslib.Circuits.Frontier.Network.mutualInfo_cutMultiplicityPMF_eq_zero_of_edgeCut_empty`:
  `I(X_L; X_{Lᶜ}) = 0` when `N.edgeCut L = ∅`.
* `Cslib.Circuits.Frontier.Network.cutMultiplicityPMF_eq_uniformOfFinset_accepted_of_subsingleton`:
  exact coincidence with the uniform distribution on `N.accepted` in the unambiguous regime.
* `Cslib.Circuits.Frontier.OpenBitNetwork.mutualInfo_contractionPMF_le`:
  `I(X_L; X_{Lᶜ}) ≤ (N.edgeCut L).ncard` for nonnegative open bit tensor networks.

## References

* Built on `CslibFrontier/Computability/Circuit/Frontier/SeparatorBounds.lean` and
  `CslibFrontier/Probability/MutualInformation/SeparatorBottleneck.lean` by Phillipp Schoppmann,
  `CslibFrontier/Computability/Circuit/Frontier/Correlation/CutMultiplicity.lean` by Samuel
  Schlesinger and Phillipp Schoppmann, `CslibFrontier/Computability/Circuit/Frontier/Network.lean`
  and `CslibFrontier/Computability/Circuit/Frontier/TensorNetwork/SeparatorCut.lean` by Samuel
  Schlesinger, and `CslibFrontier/Computability/Circuit/Frontier/TensorNetwork/Open.lean` by Samuel
  Schlesinger and Christian Reitwiessner (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0).
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix
open Cslib.Probability.PMF

namespace Network

variable {U ι V E : Type*}

private lemma sum_cutMultiplicityMatrix_eq [Fintype U] [Fintype ι] [DecidableEq ι]
    (N : Network U ι V E) (L : Set V)
    [Fintype (N.readIn L → U)] [Fintype (↥(N.readIn L)ᶜ → U)] :
    (∑ pq : (N.readIn L → U) × (↥(N.readIn L)ᶜ → U), N.cutMultiplicityMatrix ℝ L pq.1 pq.2) =
      ∑ x : ι → U, ((N.feasibleCutStates L x).ncard : ℝ) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (· ∈ N.readIn L) fun _ => U
  refine Fintype.sum_equiv e.symm _ _ fun pq => ?_
  exact N.cutMultiplicityMatrix_apply ℝ L pq.1 pq.2

private lemma sum_feasibleCutStates_ncard_pos [Fintype U] [Fintype ι] [DecidableEq ι] [Finite E]
    (N : Network U ι V E) (L : Set V) (hacc : N.accepted.Nonempty) :
    0 < ∑ x : ι → U, ((N.feasibleCutStates L x).ncard : ℝ) := by
  obtain ⟨x, hx⟩ := hacc
  have hpos : (0 : ℝ) < ((N.feasibleCutStates L x).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).2 ((N.nonempty_feasibleCutStates_iff L x).2 hx)
  exact Finset.sum_pos' (fun y _ => Nat.cast_nonneg _) ⟨x, Finset.mem_univ x, hpos⟩

open Classical in
/-- Feasible-cut-state multiplicity distribution of `N` across the vertex cut `L`: assigns each
glued input `(p, q)` probability proportional to `(N.feasibleCutStates L (e.symm (p, q))).ncard`,
normalized by the positive total multiplicity guaranteed by `hacc : N.accepted.Nonempty`. -/
noncomputable def cutMultiplicityPMF [Finite U] [Finite ι] [Finite E]
    (N : Network U ι V E) (L : Set V) (hacc : N.accepted.Nonempty) :
    PMF ((N.readIn L → U) × (↥(N.readIn L)ᶜ → U)) :=
  let := Fintype.ofFinite U
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite (N.readIn L → U)
  let := Fintype.ofFinite (↥(N.readIn L)ᶜ → U)
  have hZ : 0 < ∑ x : ι → U, ((N.feasibleCutStates L x).ncard : ℝ) :=
    N.sum_feasibleCutStates_ncard_pos L hacc
  ofRealWeights
    (w := fun pq =>
      N.cutMultiplicityMatrix ℝ L pq.1 pq.2 / ∑ x : ι → U, ((N.feasibleCutStates L x).ncard : ℝ))
    ⟨fun pq => by
        rw [cutMultiplicityMatrix_apply]
        exact div_nonneg (Nat.cast_nonneg _) hZ.le,
      by rw [← Finset.sum_div, N.sum_cutMultiplicityMatrix_eq L, div_self hZ.ne']⟩

/-- Pointwise real probability mass of `Network.cutMultiplicityPMF`. -/
@[simp, scoped grind =]
theorem cutMultiplicityPMF_apply_toReal [Fintype U] [Fintype ι] [DecidableEq ι] [Finite E]
    (N : Network U ι V E) (L : Set V) (hacc : N.accepted.Nonempty)
    (p : N.readIn L → U) (q : ↥(N.readIn L)ᶜ → U) :
    (N.cutMultiplicityPMF L hacc (p, q)).toReal =
      N.cutMultiplicityMatrix ℝ L p q / ∑ x : ι → U, ((N.feasibleCutStates L x).ncard : ℝ) := by
  unfold cutMultiplicityPMF
  let := Fintype.ofFinite (N.readIn L → U)
  let := Fintype.ofFinite (↥(N.readIn L)ᶜ → U)
  refine (ofRealWeights_toReal _ (p, q)).trans (congrArg (N.cutMultiplicityMatrix ℝ L p q / ·) ?_)
  exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ => rfl

/-- **Mutual information bottleneck for constraint-network cut multiplicity.** Across any vertex
cut `L`, the mutual information between left inputs `N.readIn L` and right inputs `(N.readIn L)ᶜ`
under `N.cutMultiplicityPMF L hacc` is at most `(N.edgeCut L).ncard * log₂ |U|`. -/
theorem mutualInfo_cutMultiplicityPMF_le [Fintype U] [Finite ι] [Finite E]
    (N : Network U ι V E) (L : Set V) (hacc : N.accepted.Nonempty) :
    mutualInfo (N.cutMultiplicityPMF L hacc) ≤
      ((N.edgeCut L).ncard : ℝ) * Real.logb 2 (Fintype.card U) := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite ↥(N.edgeCut L)
  have hfac := hasNonnegFactorization_of_toReal_eq_div (N.cutMultiplicityPMF L hacc)
    (N.hasNonnegFactorization_cutMultiplicityMatrix ℝ L)
    (N.cutMultiplicityPMF_apply_toReal L hacc)
  have hmi := mutualInfo_le_log_card_of_hasNonnegFactorization _ hfac
  simpa only [Fintype.card_fun, Set.fintypeCard_eq_ncard, Nat.cast_pow, Real.logb_pow] using hmi

/-- **Empty-cut independence for constraint networks.** When no edge crosses `L`, the left and
right inputs are independent under `N.cutMultiplicityPMF L hacc`, giving `I(X_L; X_{Lᶜ}) = 0`. -/
theorem mutualInfo_cutMultiplicityPMF_eq_zero_of_edgeCut_empty [Finite U] [Finite ι] [Finite E]
    (N : Network U ι V E) {L : Set V} (hacc : N.accepted.Nonempty) (hempty : N.edgeCut L = ∅) :
    mutualInfo (N.cutMultiplicityPMF L hacc) = 0 := by
  let := Fintype.ofFinite U
  refine le_antisymm ?_ (mutualInfo_nonneg _)
  simpa only [hempty, Set.ncard_empty, Nat.cast_zero, zero_mul] using
    N.mutualInfo_cutMultiplicityPMF_le L hacc

open Classical in
/-- **Unambiguous cuts recover the uniform law on `N.accepted`.** When every input has at most one
feasible crossing-edge assignment across `L`, `N.cutMultiplicityPMF L hacc` equals the uniform
distribution on `N.accepted` pushed forward along the cut partition. -/
theorem cutMultiplicityPMF_eq_uniformOfFinset_accepted_of_subsingleton [Finite U] [Finite ι]
    [Finite E] (N : Network U ι V E) (L : Set V) (hacc : N.accepted.Nonempty)
    (hsub : ∀ x, (N.feasibleCutStates L x).Subsingleton) :
    N.cutMultiplicityPMF L hacc =
      (uniformOfFinset (Set.toFinite N.accepted).toFinset
          (by simpa using hacc)).map
        (Equiv.piEquivPiSubtypeProd (· ∈ N.readIn L) fun _ => U) := by
  let := Fintype.ofFinite U
  let := Fintype.ofFinite ι
  let e := Equiv.piEquivPiSubtypeProd (· ∈ N.readIn L) fun _ => U
  set s := (Set.toFinite N.accepted).toFinset
  have hcomm := (N.cutMultiplicityMatrix_eq_communicationMatrix_iff_subsingleton ℝ L).2 hsub
  have hncard (x : ι → U) :
      ((N.feasibleCutStates L x).ncard : ℝ) = if x ∈ s then 1 else 0 := by
    have hent := congrFun (congrFun hcomm (e x).1) (e x).2
    simp only [cutMultiplicityMatrix_apply, Communication.communicationMatrix, Matrix.of_apply,
      cutFun_eq_true_iff] at hent
    rw [show ((e x).1, (e x).2) = e x from rfl, Equiv.symm_apply_apply] at hent
    simpa only [s, Set.Finite.mem_toFinset] using hent
  have hsum : (∑ x : ι → U, ((N.feasibleCutStates L x).ncard : ℝ)) = (s.card : ℝ) := by
    simp only [hncard, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine _root_.PMF.ext fun ⟨p, q⟩ => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (_root_.PMF.apply_ne_top _ _) (_root_.PMF.apply_ne_top _ _),
    cutMultiplicityPMF_apply_toReal, hsum, cutMultiplicityMatrix_apply, hncard (e.symm (p, q))]
  conv_rhs => rw [show (p, q) = e (e.symm (p, q)) from (e.apply_symm_apply (p, q)).symm]
  rw [map_apply_of_injective _ e.injective, uniformOfFinset_apply]
  by_cases hmem : e.symm (p, q) ∈ N.accepted <;> simp [s, hmem, div_eq_mul_inv]

end Network

namespace OpenBitNetwork

variable {I V E : Type*}

private lemma contraction_nonneg [Finite I] [Fintype V] [Fintype E] [DecidableEq E]
    (N : OpenBitNetwork ℝ I V E) (hnonneg : ∀ v α x, 0 ≤ N.tensor v α x) (x : I → Bool) :
    0 ≤ N.contraction x := by
  simp only [TensorNetwork.contraction, Finset.sum_apply, Finset.prod_apply]
  exact Finset.sum_nonneg fun α _ => Finset.prod_nonneg fun v _ => hnonneg v α x

private lemma sum_contractionMatrix_eq [Fintype I] [DecidableEq I] [Fintype V] [Fintype E]
    [DecidableEq E] (N : OpenBitNetwork ℝ I V E) (L : Set V)
    [Fintype (↥(N.site ⁻¹' L) → Bool)] [Fintype (↥(N.site ⁻¹' L)ᶜ → Bool)] :
    (∑ pq : (↥(N.site ⁻¹' L) → Bool) × (↥(N.site ⁻¹' L)ᶜ → Bool),
        N.contractionMatrix L pq.1 pq.2) =
      ∑ x : I → Bool, N.contraction x := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (· ∈ N.site ⁻¹' L) fun _ => Bool
  refine Fintype.sum_equiv e.symm _ _ fun pq => ?_
  exact N.contractionMatrix_apply L pq.1 pq.2

/-- Normalized joint PMF on `(↥(N.site ⁻¹' L) → Bool) × (↥(N.site ⁻¹' L)ᶜ → Bool)` induced by
an `OpenBitNetwork` with entrywise nonnegative local vertex tensors and positive total contraction
`Z = ∑ x : I → Bool, N.contraction x`. -/
noncomputable def contractionPMF [Fintype I] [DecidableEq I] [Fintype V] [Fintype E] [DecidableEq E]
    (N : OpenBitNetwork ℝ I V E) (L : Set V)
    (hnonneg : ∀ v α x, 0 ≤ N.tensor v α x)
    (hZ : 0 < ∑ x : I → Bool, N.contraction x) :
    PMF ((↥(N.site ⁻¹' L) → Bool) × (↥(N.site ⁻¹' L)ᶜ → Bool)) :=
  let := Fintype.ofFinite (↥(N.site ⁻¹' L) → Bool)
  let := Fintype.ofFinite (↥(N.site ⁻¹' L)ᶜ → Bool)
  ofRealWeights
    (w := fun pq => N.contractionMatrix L pq.1 pq.2 / ∑ x : I → Bool, N.contraction x)
    ⟨fun pq => by
        rw [contractionMatrix_apply]
        exact div_nonneg (N.contraction_nonneg hnonneg _) hZ.le,
      by rw [← Finset.sum_div, N.sum_contractionMatrix_eq L, div_self hZ.ne']⟩

/-- Pointwise real probability mass of `OpenBitNetwork.contractionPMF`. -/
@[simp, scoped grind =]
theorem contractionPMF_apply_toReal [Fintype I] [DecidableEq I] [Fintype V] [Fintype E]
    [DecidableEq E] (N : OpenBitNetwork ℝ I V E) (L : Set V)
    (hnonneg : ∀ v α x, 0 ≤ N.tensor v α x)
    (hZ : 0 < ∑ x : I → Bool, N.contraction x)
    (p : ↥(N.site ⁻¹' L) → Bool) (q : ↥(N.site ⁻¹' L)ᶜ → Bool) :
    (N.contractionPMF L hnonneg hZ (p, q)).toReal =
      N.contractionMatrix L p q / ∑ x : I → Bool, N.contraction x := by
  unfold contractionPMF
  let := Fintype.ofFinite (↥(N.site ⁻¹' L) → Bool)
  let := Fintype.ofFinite (↥(N.site ⁻¹' L)ᶜ → Bool)
  exact ofRealWeights_toReal _ (p, q)

/-- **Mutual information bottleneck for an `OpenBitNetwork` across a vertex cut.** When every local
vertex tensor is entrywise nonnegative and the total contraction is positive, the mutual
information between exterior bits in `L` and outside `L` is at most `(N.edgeCut L).ncard` bits,
via `OpenBitNetwork.hasNonnegFactorization_contraction`. -/
theorem mutualInfo_contractionPMF_le [Fintype I] [DecidableEq I] [Fintype V] [Fintype E]
    [DecidableEq E] (N : OpenBitNetwork ℝ I V E) (L : Set V)
    (hnonneg : ∀ v α x, 0 ≤ N.tensor v α x)
    (hZ : 0 < ∑ x : I → Bool, N.contraction x) :
    mutualInfo (N.contractionPMF L hnonneg hZ) ≤ ((N.edgeCut L).ncard : ℝ) := by
  classical
  let := Fintype.ofFinite ↥(N.edgeCut L)
  have hfac := hasNonnegFactorization_of_toReal_eq_div (N.contractionPMF L hnonneg hZ)
    (N.hasNonnegFactorization_contraction L hnonneg)
    (N.contractionPMF_apply_toReal L hnonneg hZ)
  have hmi := mutualInfo_le_log_card_of_hasNonnegFactorization _ hfac
  simpa only [Fintype.card_fun, Fintype.card_bool, Set.fintypeCard_eq_ncard, Nat.cast_pow,
    Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] using hmi

end OpenBitNetwork

end Cslib.Circuits.Frontier
