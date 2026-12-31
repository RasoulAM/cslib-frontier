/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Finset.Submodular
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Entropy.Pi
import CslibFrontier.Probability.MutualInformation.DataProcessing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Shannon Entropy and Conditional Mutual Information Submodularity

This module formalizes strong subadditivity, interaction-information identities, and
coordinate-subset submodularity/supermodularity for discrete Shannon entropy and conditional
mutual information:

1. **Strong subadditivity and interaction-information identities:** exact gap formulas for entropy
   and conditional entropy submodularity, symmetry of three-way interaction information
   `I(A; B | C) - I(A; B | C, D) = I(A; D | C) - I(A; D | C, B)`, conditioning-change bounds
   (at most `1` bit when `D` is binary), and exact criteria under which conditional mutual
   information `S ↦ I(X_S; Y | Z)` is submodular or supermodular.
2. **Coordinate-subset submodularity:** `IsSubmodular` and `Monotone` instances for `S ↦ H(X_S)`
   and `S ↦ H(X_S | Z)`, conditional-independence submodularity and product supermodularity for
   `S ↦ I(X_S; Y | Z)`.

Companion modules provide Han's full inequality chain (`CslibFrontier.Probability.Shearer`),
independent-product restriction entropy (`CslibFrontier.Probability.Entropy.Pi`), finite-group
quotient and `𝔽₂` subspace submodularity (`CslibFrontier.Probability.Entropy.Quotient`), Madiman's
sumset submodularity (`CslibFrontier.Probability.Entropy.Sumset`), and Karchmer–Wigderson
protocol-leaf bounds (`CslibFrontier.Computability.Communication.KarchmerWigderson.Entropy`).

## Main results

* `Cslib.Probability.PMF.extendedEntropy_triple_add_le` gives strong subadditivity.
* `Cslib.Probability.PMF.isSubmodular_extendedEntropy_map_restrict` and
  `Cslib.Probability.PMF.monotone_extendedEntropy_map_restrict` cover infinite entropies.
* `Cslib.Probability.PMF.entropy_triple_add_eq`,
  `Cslib.Probability.PMF.entropy_triple_add_le`,
  `Cslib.Probability.PMF.conditionalEntropy_triple_add_eq`,
  `Cslib.Probability.PMF.conditionalEntropy_triple_add_le`: strong subadditivity with exact
  conditional mutual information gap.
* `Cslib.Probability.PMF.condMutualInfo_interaction_eq`,
  `Cslib.Probability.PMF.condMutualInfo_sub_condMutualInfo_cond_le`,
  `Cslib.Probability.PMF.abs_condMutualInfo_sub_cond_bool_le_one`: interaction-information symmetry
  and conditioning-bit stability.
* `Cslib.Probability.PMF.condMutualInfo_sub_condMutualInfo_eq`,
  `Cslib.Probability.PMF.condMutualInfo_add_le_of_condIndep_target`,
  `Cslib.Probability.PMF.condMutualInfo_le_add_of_condIndep_base`: exact CMI submodularity and
  supermodularity criteria.
* `Cslib.Probability.PMF.entropy_restrict_union_add_inter_eq`,
  `Cslib.Probability.PMF.isSubmodular_entropy_map_restrict`,
  `Cslib.Probability.PMF.monotone_entropy_map_restrict`,
  `Cslib.Probability.PMF.conditionalEntropy_restrict_union_add_inter_eq`,
  `Cslib.Probability.PMF.isSubmodular_conditionalEntropy_map_restrict`,
  `Cslib.Probability.PMF.monotone_conditionalEntropy_map_restrict`,
  `Cslib.Probability.PMF.condMutualInfo_restrict_union_add_inter_eq`,
  `Cslib.Probability.PMF.isSubmodular_condMutualInfo_restrict`,
  `Cslib.Probability.PMF.condMutualInfo_restrict_supermodular`,
  `Cslib.Probability.PMF.mutualInfo_pi_restrict_supermodular`: coordinate-subset Shannon
  submodularity and CMI submodularity/supermodularity.

## References

* [G. L. Nemhauser, L. A. Wolsey, M. L. Fisher, *An Analysis of Approximations for Maximizing
  Submodular Set Functions—I*][NemhauserWolseyFisher1978].
* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 16, Theorem 1.6.
-/

public section

open _root_.Finset Cslib.Algorithms.Lean.Submodular
open scoped BigOperators ENNReal

namespace Cslib.Probability.PMF

variable {Ω α β γ δ τ : Type*}

/-! ### 1. Strong subadditivity, interaction information, and CMI submodularity -/

/-- Exact strong subadditivity identity:
`H(C, A) + H(C, B) = H(C, A, B) + H(C) + I(A; B | C)`. -/
theorem entropy_triple_add_eq [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    entropy (ν.map fun ω => (C ω, A ω)) + entropy (ν.map fun ω => (C ω, B ω)) =
      entropy (ν.map fun ω => (C ω, A ω, B ω)) + entropy (ν.map C) +
        condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) := by
  rw [condMutualInfo_map]
  ring

/-- **Strong subadditivity of discrete Shannon entropy:**
`H(C, A, B) + H(C) ≤ H(C, A) + H(C, B)`. -/
theorem entropy_triple_add_le [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    entropy (ν.map fun ω => (C ω, A ω, B ω)) + entropy (ν.map C) ≤
      entropy (ν.map fun ω => (C ω, A ω)) + entropy (ν.map fun ω => (C ω, B ω)) := by
  have h := condMutualInfo_nonneg (ν.map fun ω => (C ω, A ω, B ω))
  linarith [entropy_triple_add_eq ν C A B]

/-- Exact conditional strong subadditivity identity given side information `Z`:
`H(C, A | Z) + H(C, B | Z) = H(C, A, B | Z) + H(C | Z) + I(A; B | Z, C)`. -/
theorem conditionalEntropy_triple_add_eq [Finite τ] [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (Z : Ω → τ) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    conditionalEntropy (ν.map fun ω => (Z ω, (C ω, A ω))) +
        conditionalEntropy (ν.map fun ω => (Z ω, (C ω, B ω))) =
      conditionalEntropy (ν.map fun ω => (Z ω, (C ω, A ω, B ω))) +
          conditionalEntropy (ν.map fun ω => (Z ω, C ω)) +
        condMutualInfo (ν.map fun ω => ((Z ω, C ω), A ω, B ω)) := by
  simp only [conditionalEntropy, condMutualInfo_map, PMF.map_comp, Function.comp_def]
  rw [entropy_map_pair_assoc ν Z C A, entropy_map_pair_assoc ν Z C B,
    entropy_map_pair_assoc ν Z C (fun ω => (A ω, B ω))]
  ring

/-- **Conditional strong subadditivity:**
`H(C, A, B | Z) + H(C | Z) ≤ H(C, A | Z) + H(C, B | Z)`. -/
theorem conditionalEntropy_triple_add_le [Finite τ] [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (Z : Ω → τ) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    conditionalEntropy (ν.map fun ω => (Z ω, (C ω, A ω, B ω))) +
        conditionalEntropy (ν.map fun ω => (Z ω, C ω)) ≤
      conditionalEntropy (ν.map fun ω => (Z ω, (C ω, A ω))) +
        conditionalEntropy (ν.map fun ω => (Z ω, (C ω, B ω))) := by
  have h := condMutualInfo_nonneg (ν.map fun ω => ((Z ω, C ω), A ω, B ω))
  linarith [conditionalEntropy_triple_add_eq ν Z C A B]

/-- **Symmetry of three-way interaction information:**
`I(A; B | C) - I(A; B | C, D) = I(A; D | C) - I(A; D | C, B)`. -/
theorem condMutualInfo_interaction_eq [Finite γ] [Finite α] [Finite β] [Finite δ]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) (D : Ω → δ) :
    condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) -
        condMutualInfo (ν.map fun ω => ((C ω, D ω), A ω, B ω)) =
      condMutualInfo (ν.map fun ω => (C ω, A ω, D ω)) -
        condMutualInfo (ν.map fun ω => ((C ω, B ω), A ω, D ω)) := by
  have h1 := condMutualInfo_map_prodMk_right_eq_add ν C A D B
  have h2 := condMutualInfo_map_prodMk_right_eq_add ν C A B D
  have hswap : condMutualInfo (ν.map fun ω => (C ω, A ω, (D ω, B ω))) =
      condMutualInfo (ν.map fun ω => (C ω, A ω, (B ω, D ω))) :=
    condMutualInfo_map_congr ν C A Prod.swap_injective (fun _ _ => rfl)
  linarith

/-- Adding a conditioning variable `D` decreases `I(A; B | C)` by at most `I(A; D | C)` and
increases it by at most `I(A; D | C, B)`. -/
theorem condMutualInfo_sub_condMutualInfo_cond_le [Finite γ] [Finite α] [Finite β] [Finite δ]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) (D : Ω → δ) :
    condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) -
        condMutualInfo (ν.map fun ω => ((C ω, D ω), A ω, B ω)) ≤
      condMutualInfo (ν.map fun ω => (C ω, A ω, D ω)) ∧
    condMutualInfo (ν.map fun ω => ((C ω, D ω), A ω, B ω)) -
        condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) ≤
      condMutualInfo (ν.map fun ω => ((C ω, B ω), A ω, D ω)) := by
  have hint := condMutualInfo_interaction_eq ν C A B D
  have h1 := condMutualInfo_nonneg (ν.map fun ω => ((C ω, B ω), A ω, D ω))
  have h2 := condMutualInfo_nonneg (ν.map fun ω => (C ω, A ω, D ω))
  exact ⟨by linarith, by linarith⟩

/-- Conditioning on a binary variable `D : Ω → Bool` shifts conditional mutual information by at
most `1` bit: `|I(A; B | C) - I(A; B | C, D)| ≤ 1`. -/
theorem abs_condMutualInfo_sub_cond_bool_le_one [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) (D : Ω → Bool) :
    |condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) -
        condMutualInfo (ν.map fun ω => ((C ω, D ω), A ω, B ω))| ≤ 1 := by
  obtain ⟨hup, hdn⟩ := condMutualInfo_sub_condMutualInfo_cond_le ν C A B D
  have hb1 : condMutualInfo (ν.map fun ω => (C ω, A ω, D ω)) ≤ 1 :=
    (condMutualInfo_le_conditionalEntropy_snd _).trans (conditionalEntropy_bool_le_one _)
  have hb2 : condMutualInfo (ν.map fun ω => ((C ω, B ω), A ω, D ω)) ≤ 1 :=
    (condMutualInfo_le_conditionalEntropy_snd _).trans (conditionalEntropy_bool_le_one _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Exact CMI submodularity/supermodularity identity:**
`I((C, A); Y | Z) + I((C, B); Y | Z) - I((C, A, B); Y | Z) - I(C; Y | Z) =`
`I(A; B | Z, C) - I(A; B | (Z, C), Y)`. -/
theorem condMutualInfo_sub_condMutualInfo_eq [Finite τ] [Finite γ] [Finite α] [Finite β]
    {η : Type*} [Finite η]
    (ν : PMF Ω) (Z : Ω → τ) (C : Ω → γ) (A : Ω → α) (B : Ω → β) (Y : Ω → η) :
    condMutualInfo (ν.map fun ω => (Z ω, (C ω, A ω), Y ω)) +
        condMutualInfo (ν.map fun ω => (Z ω, (C ω, B ω), Y ω)) -
        condMutualInfo (ν.map fun ω => (Z ω, (C ω, A ω, B ω), Y ω)) -
        condMutualInfo (ν.map fun ω => (Z ω, C ω, Y ω)) =
      condMutualInfo (ν.map fun ω => ((Z ω, C ω), A ω, B ω)) -
        condMutualInfo (ν.map fun ω => (((Z ω, C ω), Y ω), A ω, B ω)) := by
  have hcA := condMutualInfo_map_prodMk_left_eq_add ν Z C A Y
  have hcB := condMutualInfo_map_prodMk_left_eq_add ν Z C B Y
  have hcAB := condMutualInfo_map_prodMk_left_eq_add ν Z C (fun ω => (A ω, B ω)) Y
  have hchain : condMutualInfo (ν.map fun ω => ((Z ω, C ω), (A ω, B ω), Y ω)) =
      condMutualInfo (ν.map fun ω => ((Z ω, C ω), A ω, Y ω)) +
        condMutualInfo (ν.map fun ω => (((Z ω, C ω), A ω), B ω, Y ω)) :=
    condMutualInfo_map_prodMk_left_eq_add ν (fun ω => (Z ω, C ω)) A B Y
  have hint := condMutualInfo_interaction_eq ν (fun ω => (Z ω, C ω)) B A Y
  have hswap1 : condMutualInfo (ν.map fun ω => ((Z ω, C ω), B ω, A ω)) =
      condMutualInfo (ν.map fun ω => ((Z ω, C ω), A ω, B ω)) :=
    condMutualInfo_map_swap ν (fun ω => (Z ω, C ω)) B A
  have hswap2 : condMutualInfo (ν.map fun ω => (((Z ω, C ω), Y ω), B ω, A ω)) =
      condMutualInfo (ν.map fun ω => (((Z ω, C ω), Y ω), A ω, B ω)) :=
    condMutualInfo_map_swap ν (fun ω => ((Z ω, C ω), Y ω)) B A
  linarith

/-- **Submodularity of conditional mutual information** when `A` and `B` are conditionally
independent given `(Z, C, Y)`. -/
theorem condMutualInfo_add_le_of_condIndep_target [Finite τ] [Finite γ] [Finite α] [Finite β]
    {η : Type*} [Finite η]
    (ν : PMF Ω) (Z : Ω → τ) (C : Ω → γ) (A : Ω → α) (B : Ω → β) (Y : Ω → η)
    (hind : condMutualInfo (ν.map fun ω => (((Z ω, C ω), Y ω), A ω, B ω)) = 0) :
    condMutualInfo (ν.map fun ω => (Z ω, (C ω, A ω, B ω), Y ω)) +
        condMutualInfo (ν.map fun ω => (Z ω, C ω, Y ω)) ≤
      condMutualInfo (ν.map fun ω => (Z ω, (C ω, A ω), Y ω)) +
        condMutualInfo (ν.map fun ω => (Z ω, (C ω, B ω), Y ω)) := by
  have heq := condMutualInfo_sub_condMutualInfo_eq ν Z C A B Y
  have hnn := condMutualInfo_nonneg (ν.map fun ω => ((Z ω, C ω), A ω, B ω))
  rw [hind, sub_zero] at heq
  linarith

/-- **Supermodularity of conditional mutual information** when `A` and `B` are conditionally
independent given `(Z, C)`. -/
theorem condMutualInfo_le_add_of_condIndep_base [Finite τ] [Finite γ] [Finite α] [Finite β]
    {η : Type*} [Finite η]
    (ν : PMF Ω) (Z : Ω → τ) (C : Ω → γ) (A : Ω → α) (B : Ω → β) (Y : Ω → η)
    (hind : condMutualInfo (ν.map fun ω => ((Z ω, C ω), A ω, B ω)) = 0) :
    condMutualInfo (ν.map fun ω => (Z ω, (C ω, A ω), Y ω)) +
        condMutualInfo (ν.map fun ω => (Z ω, (C ω, B ω), Y ω)) ≤
      condMutualInfo (ν.map fun ω => (Z ω, (C ω, A ω, B ω), Y ω)) +
        condMutualInfo (ν.map fun ω => (Z ω, C ω, Y ω)) := by
  have heq := condMutualInfo_sub_condMutualInfo_eq ν Z C A B Y
  have hnn := condMutualInfo_nonneg (ν.map fun ω => (((Z ω, C ω), Y ω), A ω, B ω))
  rw [hind, zero_sub] at heq
  linarith

/-! ### 2. Coordinate-subset Shannon submodularity -/

section SubsetSubmodularity

variable {ι : Type*} {κ : ι → Type*}

private lemma restrict_union_eq_iff [DecidableEq ι] (S T : Finset ι) (x y : ∀ i, κ i) :
    (S ∪ T).restrict x = (S ∪ T).restrict y ↔
      (S ∩ T).restrict x = (S ∩ T).restrict y ∧
      (S \ T).restrict x = (S \ T).restrict y ∧
      (T \ S).restrict x = (T \ S).restrict y := by
  simp only [funext_iff, Finset.restrict, Subtype.forall, Finset.mem_union, Finset.mem_inter,
    Finset.mem_sdiff]
  constructor
  · intro h
    exact ⟨fun i hi => h i (Or.inl hi.1), fun i hi => h i (Or.inl hi.1),
      fun i hi => h i (Or.inr hi.1)⟩
  · rintro ⟨hI, hS, hT⟩ i (hiS | hiT)
    · by_cases hiT : i ∈ T
      · exact hI i ⟨hiS, hiT⟩
      · exact hS i ⟨hiS, hiT⟩
    · by_cases hiS : i ∈ S
      · exact hI i ⟨hiS, hiT⟩
      · exact hT i ⟨hiT, hiS⟩

private lemma restrict_left_eq_iff [DecidableEq ι] (S T : Finset ι) (x y : ∀ i, κ i) :
    S.restrict x = S.restrict y ↔
      (S ∩ T).restrict x = (S ∩ T).restrict y ∧ (S \ T).restrict x = (S \ T).restrict y := by
  simp only [funext_iff, Finset.restrict, Subtype.forall, Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · intro h
    exact ⟨fun i hi => h i hi.1, fun i hi => h i hi.1⟩
  · rintro ⟨hI, hS⟩ i hiS
    by_cases hiT : i ∈ T
    · exact hI i ⟨hiS, hiT⟩
    · exact hS i ⟨hiS, hiT⟩

private lemma restrict_right_eq_iff [DecidableEq ι] (S T : Finset ι) (x y : ∀ i, κ i) :
    T.restrict x = T.restrict y ↔
      (S ∩ T).restrict x = (S ∩ T).restrict y ∧ (T \ S).restrict x = (T \ S).restrict y := by
  rw [Finset.inter_comm]
  exact restrict_left_eq_iff T S x y

/-- Strong subadditivity for discrete laws, including infinite entropies. -/
theorem extendedEntropy_triple_add_le (p : PMF (α × β × γ)) :
    extendedEntropy p + extendedEntropy (p.map Prod.fst) ≤
      extendedEntropy (p.map fun (a, b, _) => (a, b)) +
        extendedEntropy (p.map fun (a, _, c) => (a, c)) := by
  let q := p.map Prod.fst
  let k := conditionalSnd p
  have h : (∑' a, q a * extendedEntropy (k a)) ≤
      (∑' a, q a * extendedEntropy ((k a).map Prod.fst)) +
        ∑' a, q a * extendedEntropy ((k a).map Prod.snd) := by
    rw [← tsum_add]
    exact tsum_le_tsum fun a => by
      rw [← mul_add]
      exact mul_le_mul_right (extendedEntropy_le_add_marginals (k a)) _
  rw [extendedEntropy_chain_rule p]
  have hp : q.bind (fun a => (k a).map (a, ·)) = p := bind_conditionalSnd p
  change extendedEntropy q + (∑' a, q a * extendedEntropy (k a)) + extendedEntropy q ≤ _
  refine (add_le_add_left (add_le_add_right h (extendedEntropy q)) (extendedEntropy q)).trans_eq ?_
  rw [add_assoc, add_comm (_ + _) (extendedEntropy q), ← add_assoc,
    add_add_add_comm, ← extendedEntropy_bind_pair q (fun a => (k a).map Prod.fst),
    ← extendedEntropy_bind_pair q (fun a => (k a).map Prod.snd), ← hp]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- Polyanskiy and Wu [PolyanskiyWu2025], Theorem 1.6 (p. 16). The entropy in bits of
coordinate restrictions is submodular for arbitrary discrete alphabets. -/
theorem isSubmodular_extendedEntropy_map_restrict [DecidableEq ι] (P : PMF (∀ i, κ i)) :
    IsSubmodular (fun S : Finset ι => extendedEntropy (P.map S.restrict)) := by
  intro S T
  have h := extendedEntropy_triple_add_le (P.map fun x =>
    ((S ∩ T).restrict x, (S \ T).restrict x, (T \ S).restrict x))
  simp only [PMF.map_comp, Function.comp_def] at h
  refine le_trans ?_ (h.trans ?_)
  · exact le_of_eq (congrArg (· + _) (extendedEntropy_map_eq_of_eq_iff P _ _ fun x y => by
      simp only [Prod.mk.injEq, restrict_union_eq_iff S T]))
  · exact le_of_eq (congrArg₂ (· + ·)
      (extendedEntropy_map_eq_of_eq_iff P _ _ fun x y => by
        simp only [Prod.mk.injEq, restrict_left_eq_iff S T])
      (extendedEntropy_map_eq_of_eq_iff P _ _ fun x y => by
        simp only [Prod.mk.injEq, restrict_right_eq_iff S T]))

/-- **Extended coordinate-subset entropy is monotone:** `S ⊆ T → H(X_S) ≤ H(X_T)`. -/
theorem monotone_extendedEntropy_map_restrict (P : PMF (∀ i, κ i)) :
    Monotone (fun S : Finset ι => extendedEntropy (P.map S.restrict)) := by
  intro S T hST
  dsimp only
  have hmap : P.map S.restrict = (P.map T.restrict).map (Finset.restrict₂ hST) := by
    rw [PMF.map_comp]
    rfl
  rw [hmap]
  exact extendedEntropy_map_le _ _

variable [∀ i, Finite (κ i)]

private lemma entropy_cond_restrict_reencode [DecidableEq ι] [Finite γ]
    (ν : PMF Ω) (X : Ω → ∀ i, κ i) (Z : Ω → γ) (S T : Finset ι) :
    entropy (ν.map fun ω => (Z ω, (S ∪ T).restrict (X ω))) =
      entropy (ν.map fun ω =>
        (Z ω, ((S ∩ T).restrict (X ω), (S \ T).restrict (X ω), (T \ S).restrict (X ω)))) ∧
    entropy (ν.map fun ω => (Z ω, S.restrict (X ω))) =
      entropy (ν.map fun ω => (Z ω, ((S ∩ T).restrict (X ω), (S \ T).restrict (X ω)))) ∧
    entropy (ν.map fun ω => (Z ω, T.restrict (X ω))) =
      entropy (ν.map fun ω => (Z ω, ((S ∩ T).restrict (X ω), (T \ S).restrict (X ω)))) := by
  refine ⟨?_, ?_, ?_⟩
  · refine entropy_map_eq_of_eq_iff ν _ _ fun ω₁ ω₂ => ?_
    simp only [Prod.mk.injEq, restrict_union_eq_iff S T]
  · refine entropy_map_eq_of_eq_iff ν _ _ fun ω₁ ω₂ => ?_
    simp only [Prod.mk.injEq, restrict_left_eq_iff S T]
  · refine entropy_map_eq_of_eq_iff ν _ _ fun ω₁ ω₂ => ?_
    simp only [Prod.mk.injEq, restrict_right_eq_iff S T]

/-- Exact gap for conditional coordinate-subset entropy submodularity given `Z`:
`H(X_S | Z) + H(X_T | Z) - H(X_{S ∪ T} | Z) - H(X_{S ∩ T} | Z) =`
`I(X_{S \ T}; X_{T \ S} | Z, X_{S ∩ T})`. -/
theorem conditionalEntropy_restrict_union_add_inter_eq [DecidableEq ι] [Finite γ]
    (ν : PMF Ω) (X : Ω → ∀ i, κ i) (Z : Ω → γ) (S T : Finset ι) :
    conditionalEntropy (ν.map fun ω => (Z ω, S.restrict (X ω))) +
        conditionalEntropy (ν.map fun ω => (Z ω, T.restrict (X ω))) -
        conditionalEntropy (ν.map fun ω => (Z ω, (S ∪ T).restrict (X ω))) -
        conditionalEntropy (ν.map fun ω => (Z ω, (S ∩ T).restrict (X ω))) =
      condMutualInfo (ν.map fun ω =>
        ((Z ω, (S ∩ T).restrict (X ω)), (S \ T).restrict (X ω), (T \ S).restrict (X ω))) := by
  obtain ⟨eU, eS, eT⟩ := entropy_cond_restrict_reencode ν X Z S T
  have htriple := conditionalEntropy_triple_add_eq ν Z
    (fun ω => (S ∩ T).restrict (X ω))
    (fun ω => (S \ T).restrict (X ω))
    (fun ω => (T \ S).restrict (X ω))
  simp only [conditionalEntropy, PMF.map_comp, Function.comp_def] at htriple ⊢
  rw [eU, eS, eT]
  linarith

/-- Exact coordinate-subset entropy submodularity gap:
`H(X_S) + H(X_T) - H(X_{S ∪ T}) - H(X_{S ∩ T}) = I(X_{S \ T}; X_{T \ S} | X_{S ∩ T})`. -/
theorem entropy_restrict_union_add_inter_eq [DecidableEq ι]
    (P : PMF (∀ i, κ i)) (S T : Finset ι) :
    entropy (P.map S.restrict) + entropy (P.map T.restrict) -
        entropy (P.map (S ∪ T).restrict) - entropy (P.map (S ∩ T).restrict) =
      condMutualInfo (P.map fun x =>
        ((S ∩ T).restrict x, (S \ T).restrict x, (T \ S).restrict x)) := by
  have h := conditionalEntropy_restrict_union_add_inter_eq P id (fun _ => ()) S T
  have hce (A : Finset ι) :
      conditionalEntropy (P.map fun x => ((), A.restrict x)) = entropy (P.map A.restrict) := by
    have hmap : (P.map fun x => ((), A.restrict x)) = (P.map A.restrict).map ((), ·) := by
      rw [PMF.map_comp]
      rfl
    rw [hmap, conditionalEntropy_map_const]
  have hcmi : condMutualInfo (P.map fun x =>
      (((), (S ∩ T).restrict x), (S \ T).restrict x, (T \ S).restrict x)) =
      condMutualInfo (P.map fun x =>
        ((S ∩ T).restrict x, (S \ T).restrict x, (T \ S).restrict x)) :=
    condMutualInfo_map_congr_cond P
      (C := fun x => (S ∩ T).restrict x) (C' := fun x => ((), (S ∩ T).restrict x))
      (fun x => (S \ T).restrict x) (fun x => (T \ S).restrict x)
      (e := fun r => ((), r)) (fun _ _ h => congrArg Prod.snd h) (fun _ _ => rfl)
  simpa only [id_eq, hce, hcmi] using h

/-- **Shannon entropy of coordinate restrictions is submodular:** `S ↦ H(X_S)` satisfies
`IsSubmodular`. -/
theorem isSubmodular_entropy_map_restrict [DecidableEq ι] (P : PMF (∀ i, κ i)) :
    IsSubmodular (fun S : Finset ι => entropy (P.map S.restrict)) := by
  intro S T
  have heq := entropy_restrict_union_add_inter_eq P S T
  have hnn := condMutualInfo_nonneg
    (P.map fun x => ((S ∩ T).restrict x, (S \ T).restrict x, (T \ S).restrict x))
  linarith

/-- **Coordinate-subset entropy is monotone:** `S ⊆ T → H(X_S) ≤ H(X_T)`. -/
theorem monotone_entropy_map_restrict (P : PMF (∀ i, κ i)) :
    Monotone (fun S : Finset ι => entropy (P.map S.restrict)) := by
  intro S T hST
  simpa only [extendedEntropy_eq_ofReal, ENNReal.ofReal_le_ofReal_iff (entropy_nonneg _)] using
    monotone_extendedEntropy_map_restrict P hST

/-- **Conditional Shannon entropy of coordinate restrictions is submodular:**
`IsSubmodular (fun S : Finset ι => H(X_S | Z))`. -/
theorem isSubmodular_conditionalEntropy_map_restrict [DecidableEq ι] [Finite γ]
    (ν : PMF Ω) (X : Ω → ∀ i, κ i) (Z : Ω → γ) :
    IsSubmodular (fun S : Finset ι =>
      conditionalEntropy (ν.map fun ω => (Z ω, S.restrict (X ω)))) := by
  intro S T
  have heq := conditionalEntropy_restrict_union_add_inter_eq ν X Z S T
  have hnn := condMutualInfo_nonneg (ν.map fun ω =>
    ((Z ω, (S ∩ T).restrict (X ω)), (S \ T).restrict (X ω), (T \ S).restrict (X ω)))
  linarith

/-- **Conditional coordinate-subset entropy is monotone:** `S ⊆ T → H(X_S | Z) ≤ H(X_T | Z)`. -/
theorem monotone_conditionalEntropy_map_restrict [Finite γ]
    (ν : PMF Ω) (X : Ω → ∀ i, κ i) (Z : Ω → γ) :
    Monotone (fun S : Finset ι =>
      conditionalEntropy (ν.map fun ω => (Z ω, S.restrict (X ω)))) := by
  intro S T hST
  dsimp only
  have hcomp : (ν.map fun ω => (Z ω, S.restrict (X ω))) =
      (ν.map fun ω => (Z ω, T.restrict (X ω))).map (Prod.map id (Finset.restrict₂ hST)) := by
    rw [PMF.map_comp]
    rfl
  have hle := entropy_map_le (ν.map fun ω => (Z ω, T.restrict (X ω)))
    (Prod.map id (Finset.restrict₂ hST))
  have hfst : ((ν.map fun ω => (Z ω, T.restrict (X ω))).map
      (Prod.map id (Finset.restrict₂ hST))).map Prod.fst =
      (ν.map fun ω => (Z ω, T.restrict (X ω))).map Prod.fst := by
    rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
    rfl
  rw [conditionalEntropy, conditionalEntropy, hcomp, hfst]
  linarith

/-- **Exact CMI coordinate-subset submodularity/supermodularity identity:**
`I(X_S; Y | Z) + I(X_T; Y | Z) - I(X_{S ∪ T}; Y | Z) - I(X_{S ∩ T}; Y | Z) =`
`I(X_{S \ T}; X_{T \ S} | Z, X_{S ∩ T}) - I(X_{S \ T}; X_{T \ S} | (Z, Y), X_{S ∩ T})`. -/
theorem condMutualInfo_restrict_union_add_inter_eq [DecidableEq ι] [Finite γ] [Finite τ]
    (ν : PMF Ω) (X : Ω → ∀ i, κ i) (Y : Ω → τ) (Z : Ω → γ) (S T : Finset ι) :
    condMutualInfo (ν.map fun ω => (Z ω, S.restrict (X ω), Y ω)) +
        condMutualInfo (ν.map fun ω => (Z ω, T.restrict (X ω), Y ω)) -
        condMutualInfo (ν.map fun ω => (Z ω, (S ∪ T).restrict (X ω), Y ω)) -
        condMutualInfo (ν.map fun ω => (Z ω, (S ∩ T).restrict (X ω), Y ω)) =
      condMutualInfo (ν.map fun ω =>
          ((Z ω, (S ∩ T).restrict (X ω)), (S \ T).restrict (X ω), (T \ S).restrict (X ω))) -
        condMutualInfo (ν.map fun ω =>
          (((Z ω, Y ω), (S ∩ T).restrict (X ω)),
            (S \ T).restrict (X ω), (T \ S).restrict (X ω))) := by
  have hc (A : Finset ι) :
      condMutualInfo (ν.map fun ω => (Z ω, A.restrict (X ω), Y ω)) =
        conditionalEntropy (ν.map fun ω => (Z ω, A.restrict (X ω))) -
          conditionalEntropy (ν.map fun ω => ((Z ω, Y ω), A.restrict (X ω))) := by
    simpa only [PMF.map_comp, Function.comp_def] using
      condMutualInfo_eq_sub (ν.map fun ω => (Z ω, A.restrict (X ω), Y ω))
  rw [hc S, hc T, hc (S ∪ T), hc (S ∩ T)]
  have h1 := conditionalEntropy_restrict_union_add_inter_eq ν X Z S T
  have h2 := conditionalEntropy_restrict_union_add_inter_eq ν X (fun ω => (Z ω, Y ω)) S T
  linarith

/-- **Submodularity of coordinate-subset conditional mutual information:** if coordinates are
conditionally independent across disjoint sets given `(Z, Y, X_{S ∩ T})`, then
`S ↦ I(X_S; Y | Z)` is submodular. -/
theorem isSubmodular_condMutualInfo_restrict [DecidableEq ι] [Finite γ] [Finite τ]
    (ν : PMF Ω) (X : Ω → ∀ i, κ i) (Y : Ω → τ) (Z : Ω → γ)
    (hind : ∀ S T : Finset ι, condMutualInfo (ν.map fun ω =>
      (((Z ω, Y ω), (S ∩ T).restrict (X ω)),
        (S \ T).restrict (X ω), (T \ S).restrict (X ω))) = 0) :
    IsSubmodular (fun S : Finset ι =>
      condMutualInfo (ν.map fun ω => (Z ω, S.restrict (X ω), Y ω))) := by
  intro S T
  have heq := condMutualInfo_restrict_union_add_inter_eq ν X Y Z S T
  rw [hind S T, sub_zero] at heq
  have hnn := condMutualInfo_nonneg (ν.map fun ω =>
    ((Z ω, (S ∩ T).restrict (X ω)), (S \ T).restrict (X ω), (T \ S).restrict (X ω)))
  linarith

/-- **Supermodularity of coordinate-subset conditional mutual information:** if `X_{S \ T}` and
`X_{T \ S}` are conditionally independent given `(Z, X_{S ∩ T})`, then
`I(X_S; Y | Z) + I(X_T; Y | Z) ≤ I(X_{S ∪ T}; Y | Z) + I(X_{S ∩ T}; Y | Z)`. -/
theorem condMutualInfo_restrict_supermodular [DecidableEq ι] [Finite γ] [Finite τ]
    (ν : PMF Ω) (X : Ω → ∀ i, κ i) (Y : Ω → τ) (Z : Ω → γ) (S T : Finset ι)
    (hind : condMutualInfo (ν.map fun ω =>
      ((Z ω, (S ∩ T).restrict (X ω)),
        (S \ T).restrict (X ω), (T \ S).restrict (X ω))) = 0) :
    condMutualInfo (ν.map fun ω => (Z ω, S.restrict (X ω), Y ω)) +
        condMutualInfo (ν.map fun ω => (Z ω, T.restrict (X ω), Y ω)) ≤
      condMutualInfo (ν.map fun ω => (Z ω, (S ∪ T).restrict (X ω), Y ω)) +
        condMutualInfo (ν.map fun ω => (Z ω, (S ∩ T).restrict (X ω), Y ω)) := by
  have heq := condMutualInfo_restrict_union_add_inter_eq ν X Y Z S T
  rw [hind, zero_sub] at heq
  have hnn := condMutualInfo_nonneg (ν.map fun ω =>
    (((Z ω, Y ω), (S ∩ T).restrict (X ω)),
      (S \ T).restrict (X ω), (T \ S).restrict (X ω)))
  linarith

private lemma condMutualInfo_map_unit [Finite α] [Finite β]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) :
    condMutualInfo (ν.map fun ω => ((), A ω, B ω)) =
      mutualInfo (ν.map fun ω => (A ω, B ω)) := by
  rw [condMutualInfo_map, mutualInfo_map,
    entropy_map_eq_of_comp ν (F := A) (G := fun ω => ((), A ω))
      (e := ((), ·)) (Prod.mk_right_injective ()) (fun _ _ => rfl),
    entropy_map_eq_of_comp ν (F := B) (G := fun ω => ((), B ω))
      (e := ((), ·)) (Prod.mk_right_injective ()) (fun _ _ => rfl),
    entropy_map_eq_of_comp ν (F := fun ω => (A ω, B ω)) (G := fun ω => ((), A ω, B ω))
      (e := ((), ·)) (Prod.mk_right_injective ()) (fun _ _ => rfl)]
  have hz : entropy (ν.map fun _ => ()) = 0 :=
    (entropy_eq_zero_iff _).2 fun _ _ _ _ => Subsingleton.elim _ _
  rw [hz, sub_zero]

/-- For independent product coordinates `PMF.pi p`, coordinate-subset mutual information
`S ↦ I(X_S; Y)` is supermodular. -/
theorem mutualInfo_pi_restrict_supermodular [Fintype ι] [DecidableEq ι] [Finite τ]
    (ν : PMF Ω) (X : Ω → ∀ i, κ i) (Y : Ω → τ) (p : ∀ i, PMF (κ i))
    (hX : ν.map X = PMF.pi p) (S T : Finset ι) :
    mutualInfo (ν.map fun ω => (S.restrict (X ω), Y ω)) +
        mutualInfo (ν.map fun ω => (T.restrict (X ω), Y ω)) ≤
      mutualInfo (ν.map fun ω => ((S ∪ T).restrict (X ω), Y ω)) +
        mutualInfo (ν.map fun ω => ((S ∩ T).restrict (X ω), Y ω)) := by
  have hind : condMutualInfo (ν.map fun ω =>
      (((), (S ∩ T).restrict (X ω)), (S \ T).restrict (X ω), (T \ S).restrict (X ω))) = 0 := by
    have hmap : ν.map (fun ω =>
        (((), (S ∩ T).restrict (X ω)), (S \ T).restrict (X ω), (T \ S).restrict (X ω))) =
        (PMF.pi p).map (fun x =>
          (((), (S ∩ T).restrict x), (S \ T).restrict x, (T \ S).restrict x)) := by
      rw [← hX, PMF.map_comp]
      rfl
    have heq : condMutualInfo ((PMF.pi p).map fun x =>
        (((), (S ∩ T).restrict x), (S \ T).restrict x, (T \ S).restrict x)) =
        condMutualInfo ((PMF.pi p).map fun x =>
          ((S ∩ T).restrict x, (S \ T).restrict x, (T \ S).restrict x)) :=
      condMutualInfo_map_congr_cond (PMF.pi p)
        (C := fun x => (S ∩ T).restrict x) (C' := fun x => ((), (S ∩ T).restrict x))
        (fun x => (S \ T).restrict x) (fun x => (T \ S).restrict x)
        (e := fun r => ((), r)) (fun _ _ h => congrArg Prod.snd h) (fun _ _ => rfl)
    rw [hmap, heq, ← entropy_restrict_union_add_inter_eq (PMF.pi p) S T,
      entropy_pi_restrict, entropy_pi_restrict, entropy_pi_restrict, entropy_pi_restrict]
    have hadd : ∑ i ∈ S ∪ T, entropy (p i) + ∑ i ∈ S ∩ T, entropy (p i) =
        ∑ i ∈ S, entropy (p i) + ∑ i ∈ T, entropy (p i) :=
      Finset.sum_union_inter
    linarith
  have hsup := condMutualInfo_restrict_supermodular ν X Y (fun _ => ()) S T hind
  simpa only [condMutualInfo_map_unit] using hsup

end SubsetSubmodularity

end Cslib.Probability.PMF
