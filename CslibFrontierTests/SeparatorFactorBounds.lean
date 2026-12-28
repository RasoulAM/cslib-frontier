/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Frontier.SeparatorBounds
import CslibFrontier.Computability.Circuit.Frontier.SeparatorInfo
import CslibFrontier.Foundations.LinearAlgebra.Matrix.SeparatorFactor
import CslibFrontier.Logics.Propositional.CSP.PartitionFunction.OpenSeparatorInfo
import CslibFrontier.Probability.MutualInformation.OpenConstraintTableInfo
import CslibFrontier.Probability.MutualInformation.SeparatorBottleneck
import CslibFrontier.Probability.PMF.Map
import Mathlib.Tactic.NormNum

/-!
# Checked tests for separator factorization, cover, rank, and information bounds

Concrete checked witnesses exercising all milestones of separator factorization:

1. **Singleton and empty CSP separators** (`OpenSeparator`): open-variable factorization
   `F(x, y) = ∑ s, L(x, s) * R(s, y)`, relational factorization, closing exterior variables back to
   `partitionFunctionOn_separator`, and tight rank / nonnegative-rank / cover bounds.
2. **Read-once NBP with two distinct accepting paths sharing one boundary state**
   (`SeparatorBounds`): two distinct accepting paths on the same input pass through a single
   layer-`1` state (`activeLayerStates 1 = {false}`), counting once in the cover
   (`coverNumber ≤ 1`).
3. **Network cut with two feasible crossing states vs. unambiguous `PairAtlas` cut**
   (`SeparatorBounds`): explicit separation between arithmetic feasible-state multiplicity (`2`)
   and Boolean cover support (`1`) on an ambiguous `1`-edge cut, contrasted with an unambiguous
   equality cut matching `Basis.HasUnambiguousRectangles` from `PairAtlas`.
4. **Uniform shared bit attaining `I(X; Y) = H(S) = 1`** (`SeparatorBottleneck`): direct `sepJoint`
   attainment of `I(X; Y) = H(S) = log₂ |S| = 1`, plus a `3`-state `Option Bool` nonnegative
   factorization with a zero-mass `none` state discarded before normalization.
5. **Empty-alphabet boundary and dependent-alphabet local-constraint tables** (`SeparatorFactor`,
   `OpenConstraintTableInfo`): empty separator alphabet `PEmpty` (no `Inhabited` instance) forcing
   budget `0`, `rank = 0`, and `nonnegRank = 0`, plus a heterogeneous-alphabet local-constraint
   mutual-information bound.
6. **Empty network cut** (`SeparatorBounds`, `SeparatorInfo`): `edgeCut L = ∅` giving `cover ≤ 1`
   and `I(X_L; X_{Lᶜ}) = 0`.
7. **`ScopedTensor.marginal` separator and CSP Gibbs mutual information** (`SeparatorFactor`,
   `OpenSeparator`, `OpenSeparatorInfo`): direct `marginal_mul_separator_factor` and
   `openPartitionFunctionOn_eq_marginal` witnesses, plus `openPartitionPMF` bounds (`I ≤ 1` for
   singleton separator, `I = 0` for empty separator).
8. **`mutualInfo_le_log_of_nonnegRank_le` and `OpenBitNetwork` contraction PMF**
   (`SeparatorBottleneck`, `TensorNetwork.SeparatorCut`, `SeparatorInfo`): direct nonnegative-rank
   MI witness and `OpenBitNetwork.contractionPMF` cut bound.
9. **Three-view separation (feasibility vs. multiplicity vs. probability)** (`SeparatorBounds`,
   `SeparatorInfo`): an asymmetric ambiguous network (`asymAmbigNet`) sharing the exact same
   accepted language (`x false = x true`) as `eqNet`, yet having cut multiplicities `2` vs. `1`
   and skewed probabilities `2/3` vs. `1/3` (not uniform `1/2` vs. `1/2`), contrasted with `eqNet`
   where unambiguity makes `cutMultiplicityPMF = uniformOfFinset accepted` attaining `I = 1`.
-/

set_option linter.privateModule false

open Matrix Set
open Cslib.Circuits.Frontier
open Cslib.Communication.Nondeterministic
open Cslib.Logic.PL
open Cslib.Logic.PL.CSP
open Cslib.Probability.PMF

namespace CslibFrontierTests.SeparatorFactorBounds

/-! ### 1. Singleton and empty CSP separators -/

section SingletonSeparator

private def eqWt : Unit → List Bool → ℝ
  | (), [a, b] => if a = b then 1 else 0
  | (), _ => 0

private def eqSem : Unit → List Bool → Prop
  | (), [a, b] => a = b
  | (), _ => False

private def singletonF₁ : CSP Unit (Fin 3) := [⟨(), [0, 1]⟩]
private def singletonF₂ : CSP Unit (Fin 3) := [⟨(), [1, 2]⟩]

private theorem singleton_openPartitionFunctionOn_rank_and_nonnegRank :
    let X : Finset (Fin 3) := {0}
    let Y : Finset (Fin 3) := {2}
    let hXY : Disjoint X Y := by decide
    (Matrix.of fun (x : X → Bool) (y : Y → Bool) =>
        openPartitionFunctionOn eqWt (singletonF₁ ++ singletonF₂) Finset.univ (X ∪ Y)
          (Equiv.piFinsetUnion (fun _ => Bool) hXY (x, y))).rank ≤ 2 ∧
      (Matrix.of fun (x : X → Bool) (y : Y → Bool) =>
        openPartitionFunctionOn eqWt (singletonF₁ ++ singletonF₂) Finset.univ (X ∪ Y)
          (Equiv.piFinsetUnion (fun _ => Bool) hXY (x, y))).nonnegRank ≤ 2 := by
  intro X Y hXY
  have hB : ({1} : Finset (Fin 3)) ⊆ (Finset.univ : Finset (Fin 3)) \ (X ∪ Y) := by decide
  have hpart : (∅ : Finset (Fin 3)) ∪ ∅ =
      ((Finset.univ : Finset (Fin 3)) \ (X ∪ Y)) \ {1} := by decide
  have hdisj : Disjoint (∅ : Finset (Fin 3)) ∅ := by decide
  have h₁ : singletonF₁.vars.toFinset ⊆ X ∪ {1} ∪ ∅ := by decide
  have h₂ : singletonF₂.vars.toFinset ⊆ Y ∪ {1} ∪ ∅ := by decide
  have hwt : ∀ r w, 0 ≤ eqWt r w := by
    intro r w
    cases r
    match w with
    | [a, b] =>
      dsimp only [eqWt]
      split_ifs <;> norm_num
    | [] => simp [eqWt]
    | [_] => simp [eqWt]
    | _ :: _ :: _ :: _ => simp [eqWt]
  refine ⟨by simpa using rank_openPartitionFunctionOn_le eqWt hXY hB hpart hdisj h₁ h₂, ?_⟩
  have hfac :=
    hasNonnegFactorization_openPartitionFunctionOn eqWt hwt hXY hB hpart hdisj h₁ h₂
  simpa using hfac.nonnegRank_le

private theorem singleton_openPartitionFunctionOn_sum_eq_two :
    (singletonF₁ ++ singletonF₂).partitionFunctionOn eqWt Finset.univ = 2 := by
  let X : Finset (Fin 3) := {0}
  let Y : Finset (Fin 3) := {2}
  let B : Finset (Fin 3) := {1}
  have hsum := sum_openPartitionFunctionOn_separator eqWt (X := X) (Y := Y) (B := B)
    (d₁ := ∅) (d₂ := ∅) (declared := Finset.univ) (F₁ := singletonF₁) (F₂ := singletonF₂)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum.1, hsum.2]
  have hBcard : (∑ s : B → Bool,
      let ext : Fin 3 → Bool := fun v => if h : v ∈ B then s ⟨v, h⟩ else default
      (singletonF₁.restrictOn B ext).partitionFunctionOn (pinnedWeight eqWt) (X ∪ ∅) *
        (singletonF₂.restrictOn B ext).partitionFunctionOn (pinnedWeight eqWt) (Y ∪ ∅)) =
      ∑ _s : B → Bool, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have hL : (singletonF₁.restrictOn B
        fun v => if h : v ∈ B then s ⟨v, h⟩ else default).partitionFunctionOn
        (pinnedWeight eqWt) (X ∪ ∅) = 1 := by
      rw [Finset.union_empty, partitionFunctionOn]
      simp_rw [weight_restrictOn]
      rw [Fintype.sum_eq_single (fun _ : X => s ⟨1, by decide⟩)]
      · simp [singletonF₁, weight, eqWt, X, B]
      · intro τ hτ
        have hne : τ ⟨0, by decide⟩ ≠ s ⟨1, by decide⟩ := fun heq => hτ <| funext fun ⟨i, hi⟩ => by
          have hi0 : i = 0 := by simpa [X] using hi
          subst hi0
          exact heq
        simp [singletonF₁, weight, eqWt, X, B, hne]
    have hR : (singletonF₂.restrictOn B
        fun v => if h : v ∈ B then s ⟨v, h⟩ else default).partitionFunctionOn
        (pinnedWeight eqWt) (Y ∪ ∅) = 1 := by
      rw [Finset.union_empty, partitionFunctionOn]
      simp_rw [weight_restrictOn]
      rw [Fintype.sum_eq_single (fun _ : Y => s ⟨1, by decide⟩)]
      · simp [singletonF₂, weight, eqWt, Y, B]
      · intro τ hτ
        have hne : s ⟨1, by decide⟩ ≠ τ ⟨2, by decide⟩ := fun heq => hτ <| funext fun ⟨i, hi⟩ => by
          have hi2 : i = 2 := by simpa [Y] using hi
          subst hi2
          exact heq.symm
        simp [singletonF₂, weight, eqWt, Y, B, hne]
    dsimp only
    rw [hL, hR, mul_one]
  rw [hBcard]
  simp [B]

open Classical in
private theorem singleton_openSatisfiable_cover_le :
    let X : Finset (Fin 3) := {0}
    let Y : Finset (Fin 3) := {2}
    let hXY : Disjoint X Y := by decide
    coverNumberFun true
        (fun (x : X → Bool) (y : Y → Bool) =>
          decide (OpenSatisfiable eqSem (singletonF₁ ++ singletonF₂) Finset.univ (X ∪ Y)
            (Equiv.piFinsetUnion (fun _ => Bool) hXY (x, y))))
        Set.univ Set.univ ≤ 2 := by
  intro X Y hXY
  have h := coverNumberFun_openSatisfiable_le eqSem (X := X) (Y := Y) (B := ({1} : Finset (Fin 3)))
    (d₁ := ∅) (d₂ := ∅) (declared := Finset.univ) (F₁ := singletonF₁) (F₂ := singletonF₂)
    hXY (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa using h

private def unaryTrueWt : Unit → List Bool → ℝ
  | (), [a] => if a then 1 else 0
  | (), _ => 0

private def emptySepF₁ : CSP Unit (Fin 2) := [⟨(), [0]⟩]
private def emptySepF₂ : CSP Unit (Fin 2) := [⟨(), [1]⟩]

/-- Empty-separator boundary case (`B = ∅`, budget `|D| ^ 0 = 1`): rank is at most `1`. -/
private theorem empty_separator_rank_le_one :
    let X : Finset (Fin 2) := {0}
    let Y : Finset (Fin 2) := {1}
    let hXY : Disjoint X Y := by decide
    (Matrix.of fun (x : X → Bool) (y : Y → Bool) =>
        openPartitionFunctionOn unaryTrueWt (emptySepF₁ ++ emptySepF₂) Finset.univ (X ∪ Y)
          (Equiv.piFinsetUnion (fun _ => Bool) hXY (x, y))).rank ≤ 1 := by
  intro X Y hXY
  have h := rank_openPartitionFunctionOn_le unaryTrueWt (X := X) (Y := Y)
    (B := (∅ : Finset (Fin 2))) (d₁ := ∅) (d₂ := ∅) (declared := Finset.univ)
    (F₁ := emptySepF₁) (F₂ := emptySepF₂)
    hXY (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa using h

end SingletonSeparator

/-! ### 2. Read-once NBP with two accepting paths through one boundary state -/

section SharedBoundaryNBP

private def sharedBoundaryNBP : ReadOnceNBP (Fin 2) Bool Bool where
  length := 3
  revealed t :=
    if t = 0 then ∅
    else if t ≤ 2 then {0}
    else univ
  revealed_zero := by simp
  revealed_length := by simp
  revealed_mono := by
    intro a b hab
    by_cases ha0 : a = 0
    · simp [ha0]
    · by_cases ha2 : a ≤ 2
      · by_cases hb2 : b ≤ 2
        · have hb0 : b ≠ 0 := by omega
          simp [ha0, ha2, hb0, hb2]
        · have hb0 : b ≠ 0 := by omega
          simp [ha0, ha2, hb0, hb2]
      · have hb0 : b ≠ 0 := by omega
        have hb2 : ¬b ≤ 2 := by omega
        simp [ha0, ha2, hb0, hb2]
  start := false
  accept := true
  Edge t m a m' :=
    match t with
    | 0 => m = false ∧ m' = false ∧ a ⟨0, by simp⟩ = true
    | 1 => m = false
    | 2 => m' = true ∧ a ⟨1, by simp⟩ = true
    | _ => False

private def pathLow : ℕ → Bool
  | 3 => true
  | _ => false

private def pathHigh : ℕ → Bool
  | 2 => true
  | 3 => true
  | _ => false

private theorem sharedBoundaryNBP_two_paths_one_state :
    pathLow ≠ pathHigh ∧
    sharedBoundaryNBP.IsAcceptingPath (fun _ => true) pathLow ∧
    sharedBoundaryNBP.IsAcceptingPath (fun _ => true) pathHigh ∧
    pathLow 1 = false ∧
    pathHigh 1 = false ∧
    sharedBoundaryNBP.activeLayerStates 1 = {false} ∧
    coverNumberFun true
        (cutFun sharedBoundaryNBP.accepted (sharedBoundaryNBP.revealed 1))
        Set.univ Set.univ ≤ 1 := by
  have hne : pathLow ≠ pathHigh := fun h => by
    have h2 := congrFun h 2
    simp [pathLow, pathHigh] at h2
  have hlow : sharedBoundaryNBP.IsAcceptingPath (fun _ => true) pathLow := by
    refine ⟨rfl, rfl, fun t ht => ?_⟩
    have ht3 : t < 3 := ht
    interval_cases t <;> simp [sharedBoundaryNBP, pathLow]
  have hhigh : sharedBoundaryNBP.IsAcceptingPath (fun _ => true) pathHigh := by
    refine ⟨rfl, rfl, fun t ht => ?_⟩
    have ht3 : t < 3 := ht
    interval_cases t <;> simp [sharedBoundaryNBP, pathHigh]
  have hactive : sharedBoundaryNBP.activeLayerStates 1 = {false} := by
    ext m
    constructor
    · rintro ⟨x, γ, hγ, rfl⟩
      have h0 := hγ.edge 0 (by decide)
      simp only [sharedBoundaryNBP] at h0
      exact h0.2.1
    · rintro rfl
      exact ⟨fun _ => true, pathLow, hlow, rfl⟩
  have hcov :
      coverNumberFun true
          (cutFun sharedBoundaryNBP.accepted (sharedBoundaryNBP.revealed 1))
          Set.univ Set.univ ≤ 1 := by
    have h := sharedBoundaryNBP.coverNumberFun_accepted_le_encard_activeLayerStates 1
    simpa [hactive] using h
  exact ⟨hne, hlow, hhigh, rfl, rfl, hactive, hcov⟩

end SharedBoundaryNBP

/-! ### 3. Two feasible cut states (feasibility vs. multiplicity) and `PairAtlas` unambiguity -/

section NetworkCutMultiplicity

private def ambigNet : Network Bool Bool Bool Unit where
  src _ := false
  tgt _ := true
  site i := some i
  Constraint v x _ := x v = true
  constraint_congr v x x' _ _ hx _ h := by
    rw [← hx v rfl]
    exact h

private theorem ambigNet_edgeCut : ambigNet.edgeCut {false} = univ := by
  ext e
  simp [Multigraph.edgeCut, ambigNet]

open Classical in
private theorem ambigNet_two_feasible_states :
    (ambigNet.feasibleCutStates {false} (fun _ => true)).ncard = 2 ∧
    ambigNet.cutMultiplicityMatrix ℝ {false} (fun _ => true) (fun _ => true) = 2 ∧
    Cslib.Communication.communicationMatrix ℝ
      (cutFun ambigNet.accepted (ambigNet.readIn {false}))
      (fun _ => true) (fun _ => true) = 1 ∧
    ambigNet.cutMultiplicityMatrix ℝ {false} ≠
      Cslib.Communication.communicationMatrix ℝ
        (cutFun ambigNet.accepted (ambigNet.readIn {false})) ∧
    (ambigNet.cutMultiplicityMatrix ℝ {false}).rank ≤ 2 ∧
    (ambigNet.cutMultiplicityMatrix ℝ {false}).nonnegRank ≤ 2 := by
  have hfeas : ambigNet.feasibleCutStates {false} (fun _ => true) = univ := by
    ext s
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    refine ⟨fun _ => s ⟨(), by simp [ambigNet_edgeCut]⟩, fun v => rfl, ?_⟩
    funext ⟨⟨⟩, _⟩
    rfl
  have hcard : (ambigNet.feasibleCutStates {false} (fun _ => true)).ncard = 2 := by
    rw [hfeas, Set.ncard_univ, Nat.card_eq_fintype_card]
    simp [Set.fintypeCard_eq_ncard, ambigNet_edgeCut]
  have hglue :
      (Equiv.piEquivPiSubtypeProd (· ∈ ambigNet.readIn {false}) fun _ => Bool).symm
        ((fun _ : ↥(ambigNet.readIn {false}) => true),
         (fun _ : ↥(ambigNet.readIn {false})ᶜ => true)) = (fun _ => true) := by
    funext i
    simp [Equiv.piEquivPiSubtypeProd]
  have hmult :
      ambigNet.cutMultiplicityMatrix ℝ {false} (fun _ => true) (fun _ => true) = 2 := by
    rw [Network.cutMultiplicityMatrix_apply, hglue, hcard]
    norm_num
  have hacc : (fun _ : Bool => true) ∈ ambigNet.accepted :=
    ⟨fun _ => false, fun _ => rfl⟩
  have hcomm :
      Cslib.Communication.communicationMatrix ℝ
        (cutFun ambigNet.accepted (ambigNet.readIn {false}))
        (fun _ => true) (fun _ => true) = 1 := by
    simp only [Cslib.Communication.communicationMatrix, Matrix.of_apply, cutFun_eq_true_iff]
    rw [hglue]
    exact ite_eq_left hacc
  have hneq :
      ambigNet.cutMultiplicityMatrix ℝ {false} ≠
        Cslib.Communication.communicationMatrix ℝ
          (cutFun ambigNet.accepted (ambigNet.readIn {false})) := by
    intro h
    have h21 := congrArg (fun M => M (fun _ => true) (fun _ => true)) h
    rw [hmult, hcomm] at h21
    norm_num at h21
  have hcut : (ambigNet.edgeCut {false}).ncard = 1 := by
    rw [ambigNet_edgeCut, Set.ncard_univ, Nat.card_eq_fintype_card]
    simp
  have hrank : (ambigNet.cutMultiplicityMatrix ℝ {false}).rank ≤ 2 := by
    simpa [hcut] using ambigNet.rank_cutMultiplicityMatrix_le ℝ {false}
  have hnn : (ambigNet.cutMultiplicityMatrix ℝ {false}).nonnegRank ≤ 2 := by
    simpa [hcut] using ambigNet.nonnegRank_cutMultiplicityMatrix_le ℝ {false}
  exact ⟨hcard, hmult, hcomm, hneq, hrank, hnn⟩

private def eqNet : Network Bool Bool Bool Unit where
  src _ := false
  tgt _ := true
  site i := some i
  Constraint v x α := α () = x v
  constraint_congr v x x' α α' hx hα h := by
    have he : α () = α' () := hα () (by cases v <;> simp)
    rw [← he, ← hx v rfl]
    exact h

private theorem eqNet_unambiguous_pairAtlas :
    (∀ x, (eqNet.feasibleCutStates {false} x).Subsingleton) ∧
    eqNet.cutMultiplicityMatrix ℝ {false} =
      Cslib.Communication.communicationMatrix ℝ
        (cutFun eqNet.accepted (eqNet.readIn {false})) ∧
    Basis.HasUnambiguousRectangles (cutFun eqNet.accepted (eqNet.readIn {false})) 2 ∧
    (Cslib.Communication.communicationMatrix ℝ
      (cutFun eqNet.accepted (eqNet.readIn {false}))).rank ≤ 2 ∧
    (Cslib.Communication.communicationMatrix ℝ
      (cutFun eqNet.accepted (eqNet.readIn {false}))).nonnegRank ≤ 2 := by
  have hsub : ∀ x, (eqNet.feasibleCutStates {false} x).Subsingleton := by
    rintro x s ⟨α, hα, rfl⟩ t ⟨β, hβ, rfl⟩
    funext ⟨⟨⟩, _⟩
    exact (hα false).trans (hβ false).symm
  have hcut : (eqNet.edgeCut {false}).ncard = 1 := by
    have he : eqNet.edgeCut {false} = univ := by
      ext e
      simp [Multigraph.edgeCut, eqNet]
    rw [he, Set.ncard_univ, Nat.card_eq_fintype_card]
    simp
  have heq := (eqNet.cutMultiplicityMatrix_eq_communicationMatrix_iff_subsingleton ℝ {false}).2 hsub
  have hrect :
      Basis.HasUnambiguousRectangles (cutFun eqNet.accepted (eqNet.readIn {false})) 2 := by
    simpa [hcut] using eqNet.hasUnambiguousRectangles_of_subsingleton {false} hsub
  exact ⟨hsub, heq, hrect, hrect.rank_le ℝ, hrect.nonnegRank_le ℝ⟩

/-- Infinite-column `[CommSemiring]` regression: `HasUnambiguousRectangles.rank_le` holds without
`[Finite n]` or `[CommRing R]`. -/
private theorem hasUnambiguousRectangles_rank_le_infinite (R : Type*) [CommSemiring R]
    [StrongRankCondition R] :
    (Cslib.Communication.communicationMatrix R
      (Matrix.of fun (b : Bool) (n : ℕ) => b && decide (n = 0))).rank ≤ 1 := by
  have hrect :
      Basis.HasUnambiguousRectangles
        (Matrix.of fun (b : Bool) (n : ℕ) => b && decide (n = 0)) 1 :=
    ⟨fun _ b => b, fun _ n => decide (n = 0), fun b n => by
      cases b <;> by_cases hn : n = 0 <;> simp [hn]⟩
  exact hrect.rank_le R

end NetworkCutMultiplicity

/-! ### 4. Uniform shared bit attaining `I(X; Y) = H(S) = 1` (and zero-mass state discarding) -/

section UniformSharedBit

private theorem uniform_shared_bit_attains_bottleneck :
    let pS : _root_.PMF Bool := uniformOfFintype Bool
    let joint : _root_.PMF (Bool × Bool) := sepJoint pS _root_.PMF.pure _root_.PMF.pure
    mutualInfo joint = 1 ∧ entropy pS = 1 ∧ Real.logb 2 (Fintype.card Bool) = 1 := by
  intro pS joint
  have hlog : Real.logb 2 (Fintype.card Bool) = 1 := by
    simp [Real.logb_self_eq_one]
  have hH : entropy pS = 1 := by
    simp [pS]
  have hjoint : joint = pS.map fun s => (s, s) := by
    simp only [joint, sepJoint, _root_.PMF.pure_bind, _root_.PMF.pure_map]
    exact (_root_.PMF.bind_pure_comp (fun s => (s, s)) pS).symm
  have hinj : Function.Injective (fun s : Bool => (s, s)) := fun _ _ h => (Prod.mk.inj h).1
  have hI : mutualInfo joint = 1 := by
    rw [hjoint, mutualInfo_map pS (fun s => s) (fun s => s),
      show pS.map (fun s => s) = pS from _root_.PMF.map_id pS,
      entropy_map_of_injective pS hinj, hH]
    ring
  exact ⟨hI, hH, hlog⟩

private def sharedBitL : Matrix Bool (Option Bool) ℝ :=
  Matrix.of fun x s =>
    match s with
    | some b => if x = b then 1 else 0
    | none => 0

private def sharedBitR : Matrix (Option Bool) Bool ℝ :=
  Matrix.of fun s y =>
    match s with
    | some b => if b = y then 1 else 0
    | none => 0

private theorem sharedBit_nonneg_factor_discards_zero_mass :
    ∃ (hL : ∀ x s, 0 ≤ sharedBitL x s) (hR : ∀ s y, 0 ≤ sharedBitR s y)
      (hZ : 0 < ∑ x : Bool, ∑ y : Bool, (sharedBitL * sharedBitR) x y),
      Nat.card {s : Option Bool //
        0 < (∑ x : Bool, sharedBitL x s) * (∑ y : Bool, sharedBitR s y)} = 2 ∧
      mutualInfo (factorJointPMF sharedBitL sharedBitR hL hR hZ) = 1 ∧
      entropy (factorStateLaw sharedBitL sharedBitR hL hR hZ) = 1 := by
  have hL : ∀ x s, 0 ≤ sharedBitL x s := fun x s => by
    cases x <;> cases s <;> simp [sharedBitL]
    all_goals split_ifs <;> norm_num
  have hR : ∀ s y, 0 ≤ sharedBitR s y := fun s y => by
    cases s <;> cases y <;> simp [sharedBitR]
    all_goals split_ifs <;> norm_num
  have hmul : ∀ x y : Bool, (sharedBitL * sharedBitR) x y = if x = y then 1 else 0 := fun x y => by
    cases x <;> cases y <;>
      simp [Matrix.mul_apply, Fintype.sum_option, sharedBitL, sharedBitR]
  have hsum : (∑ x : Bool, ∑ y : Bool, (sharedBitL * sharedBitR) x y) = 2 := by simp [hmul]
  have hZ : 0 < ∑ x : Bool, ∑ y : Bool, (sharedBitL * sharedBitR) x y := by linarith
  have hpos_iff : ∀ s : Option Bool,
      0 < (∑ x : Bool, sharedBitL x s) * (∑ y : Bool, sharedBitR s y) ↔ s.isSome := fun s => by
    cases s with
    | none => simp [sharedBitL, sharedBitR]
    | some b => cases b <;> simp [sharedBitL, sharedBitR]
  have hcard :
      Nat.card {s : Option Bool //
        0 < (∑ x : Bool, sharedBitL x s) * (∑ y : Bool, sharedBitR s y)} = 2 := by
    classical
    rw [Nat.card_eq_fintype_card]
    let e : Bool ≃ {s : Option Bool //
        0 < (∑ x : Bool, sharedBitL x s) * (∑ y : Bool, sharedBitR s y)} :=
      { toFun := fun b => ⟨some b, (hpos_iff (some b)).2 rfl⟩
        invFun := fun s => match h : s.val with
          | some b => b
          | none => False.elim (Bool.noConfusion ((hpos_iff none).mp (h ▸ s.property)))
        left_inv := fun _ => rfl
        right_inv := fun ⟨s, hs⟩ => by
          cases s with
          | none => exact False.elim (Bool.noConfusion ((hpos_iff none).mp hs))
          | some b => rfl }
    simpa using (Fintype.card_congr e).symm
  have hjoint :
      factorJointPMF sharedBitL sharedBitR hL hR hZ =
        sepJoint (uniformOfFintype Bool) _root_.PMF.pure _root_.PMF.pure := by
    refine _root_.PMF.ext fun ⟨x, y⟩ => ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (_root_.PMF.apply_ne_top _ _) (_root_.PMF.apply_ne_top _ _),
      factorJointPMF_apply_toReal, sepJoint_apply_toReal, hmul, hsum]
    cases x <;> cases y <;> simp [uniformOfFintype_apply, _root_.PMF.pure_apply]
  have hI : mutualInfo (factorJointPMF sharedBitL sharedBitR hL hR hZ) = 1 :=
    hjoint ▸ uniform_shared_bit_attains_bottleneck.1
  have hH : entropy (factorStateLaw sharedBitL sharedBitR hL hR hZ) = 1 := by
    have hle := mutualInfo_factorJointPMF_le_entropy sharedBitL sharedBitR hL hR hZ
    have hge : entropy (factorStateLaw sharedBitL sharedBitR hL hR hZ) ≤ 1 := by
      classical
      have h1 := entropy_le_log_card (factorStateLaw sharedBitL sharedBitR hL hR hZ)
      rw [← Nat.card_eq_fintype_card, hcard] at h1
      simpa [Real.logb_self_eq_one] using h1
    linarith
  exact ⟨hL, hR, hZ, hcard, hI, hH⟩

private theorem sharedBit_factorKernels_apply_toReal (b : Bool) :
    ∃ (hL : ∀ x s, 0 ≤ sharedBitL x s) (hR : ∀ s y, 0 ≤ sharedBitR s y)
      (hb : 0 < (∑ x : Bool, sharedBitL x (some b)) * (∑ y : Bool, sharedBitR (some b) y)),
      (∀ x : Bool,
        (factorLeftKernel sharedBitL sharedBitR hL ⟨some b, hb⟩ x).toReal =
          if x = b then 1 else 0) ∧
      (∀ y : Bool,
        (factorRightKernel sharedBitL sharedBitR hR ⟨some b, hb⟩ y).toReal =
          if b = y then 1 else 0) := by
  obtain ⟨hL, hR, _, _⟩ := sharedBit_nonneg_factor_discards_zero_mass
  refine ⟨hL, hR, by cases b <;> simp [sharedBitL, sharedBitR], fun x => ?_, fun y => ?_⟩
  · rw [factorLeftKernel_apply_toReal]
    cases b <;> cases x <;> simp [sharedBitL]
  · rw [factorRightKernel_apply_toReal]
    cases b <;> cases y <;> simp [sharedBitR]

end UniformSharedBit

/-! ### 5. Empty-alphabet boundary and dependent-alphabet local-constraint tables -/

section EmptyAlphabetAndDependentMI

private abbrev emptySepAlphabet : Fin 3 → Type
  | 0 => Bool
  | 1 => PEmpty
  | 2 => Bool

@[instance_reducible]
private def emptySepFintype : ∀ i : Fin 3, Fintype (emptySepAlphabet i)
  | 0 => inferInstance
  | 1 => inferInstance
  | 2 => inferInstance

/-- Empty-alphabet boundary (`IsEmpty (A 1)`, no `Inhabited` instance): the separator budget is
`0`, forcing both `rank = 0` and `nonnegRank = 0`. -/
private theorem emptyAlphabet_separator_rank_and_nonnegRank_eq_zero :
    let _ := emptySepFintype
    let X : Finset (Fin 3) := {0}
    let Y : Finset (Fin 3) := {2}
    let B : Finset (Fin 3) := {1}
    let hXY : Disjoint X Y := by decide
    let hExtInt : Disjoint (X ∪ Y) (B ∪ (∅ ∪ ∅)) := by decide
    let M : Matrix ((i : X) → emptySepAlphabet i) ((i : Y) → emptySepAlphabet i) ℝ :=
      Matrix.of fun x y =>
        ∑ h : (i : ↥(B ∪ (∅ ∪ ∅))) → emptySepAlphabet i,
          ∏ c ∈ (∅ : Finset Unit) ∪ ∅,
            if hc : (∅ : Finset (Fin 3)) ⊆ (X ∪ Y) ∪ (B ∪ (∅ ∪ ∅)) then
              (fun (_ : Unit) (_ : (i : (∅ : Finset (Fin 3))) → emptySepAlphabet i) => (1 : ℝ))
                c fun i =>
                  Equiv.piFinsetUnion emptySepAlphabet hExtInt
                    (Equiv.piFinsetUnion emptySepAlphabet hXY (x, y), h) ⟨i.val, hc i.property⟩
            else 0
    (∏ i ∈ B, Fintype.card (emptySepAlphabet i)) = 0 ∧
    M.rank = 0 ∧ M.nonnegRank = 0 := by
  intro _ X Y B hXY hExtInt M
  have hI : Disjoint (∅ : Finset (Fin 3)) ∅ := by decide
  have hBI : Disjoint B ((∅ : Finset (Fin 3)) ∪ ∅) := by decide
  have hC : Disjoint (∅ : Finset Unit) ∅ := by decide
  have hbudget : (∏ i ∈ B, Fintype.card (emptySepAlphabet i)) = 0 := by
    simp [B, emptySepAlphabet]
  have hrank : M.rank ≤ ∏ i ∈ B, Fintype.card (emptySepAlphabet i) :=
    Cslib.ForMathlib.Matrix.rank_openConstraintTable_le emptySepAlphabet hXY hI hBI hExtInt
      (fun _ => ∅) (fun _ _ => (1 : ℝ)) hC (by simp) (by simp)
  have hfac : M.HasNonnegFactorization ((i : B) → emptySepAlphabet i) :=
    Cslib.ForMathlib.Matrix.hasNonnegFactorization_openConstraintTable emptySepAlphabet hXY hI hBI
      hExtInt (fun _ => ∅) (fun _ _ => (1 : ℝ)) hC (by simp) (by simp) (by simp)
  have hcardB : Fintype.card ((i : B) → emptySepAlphabet i) = 0 := by
    rw [Fintype.card_pi, Finset.prod_coe_sort B fun i => Fintype.card (emptySepAlphabet i), hbudget]
  have hnn : M.nonnegRank ≤ 0 := by
    simpa [hcardB] using hfac.nonnegRank_le
  exact ⟨hbudget, Nat.eq_zero_of_le_zero (hbudget ▸ hrank), le_antisymm hnn bot_le⟩

private abbrev hetAlphabet : Fin 3 → Type
  | 0 => Bool
  | 1 => Bool
  | 2 => Fin 3

@[instance_reducible]
private def hetFintype : ∀ i : Fin 3, Fintype (hetAlphabet i)
  | 0 => inferInstance
  | 1 => inferInstance
  | 2 => inferInstance

private def hetScope : Bool → Finset (Fin 3)
  | false => {0, 1}
  | true => {1, 2}

private def hetWeight : ∀ c : Bool, ((i : hetScope c) → hetAlphabet i) → ℝ
  | false, τ =>
    if (τ ⟨0, by decide⟩ : Bool) = (τ ⟨1, by decide⟩ : Bool) then 1 else 0
  | true, τ =>
    if (τ ⟨1, by decide⟩ : Bool) = decide ((τ ⟨2, by decide⟩ : Fin 3) = 0) then 1 else 0

/-- Dependent-alphabet local-constraint table MI witness (`A 0 = Bool`, `A 1 = Bool`, `A 2 = Fin 3`,
no `Inhabited` needed): `I(X; Y) ≤ ∑ i ∈ {1}, log₂ |A i| = 1`. -/
private theorem dependentAlphabet_openConstraintTablePMF_mutualInfo_le :
    let _ := hetFintype
    let X : Finset (Fin 3) := {0}
    let Y : Finset (Fin 3) := {2}
    let B : Finset (Fin 3) := {1}
    let hXY : Disjoint X Y := by decide
    let hExtInt : Disjoint (X ∪ Y) (B ∪ (∅ ∪ ∅)) := by decide
    let C₁ : Finset Bool := {false}
    let C₂ : Finset Bool := {true}
    ∃ (hnonneg : ∀ c ∈ C₁ ∪ C₂, ∀ τ, 0 ≤ hetWeight c τ)
      (hZ : 0 < ∑ z : (i : ↥((X ∪ Y) ∪ (B ∪ (∅ ∪ ∅)))) → hetAlphabet i,
        ∏ c ∈ C₁ ∪ C₂,
          if hc : hetScope c ⊆ (X ∪ Y) ∪ (B ∪ (∅ ∪ ∅)) then
            hetWeight c fun i => z ⟨i.val, hc i.property⟩
          else 0),
      mutualInfo
        (openConstraintTablePMF hetAlphabet hXY hExtInt hetScope hetWeight (C₁ ∪ C₂) hnonneg hZ) ≤
        1 := by
  intro _ X Y B hXY hExtInt C₁ C₂
  have hnonneg : ∀ c ∈ C₁ ∪ C₂, ∀ τ, 0 ≤ hetWeight c τ := fun c _ τ => by
    cases c <;> dsimp only [hetWeight] <;> split_ifs <;> norm_num
  let z₀ : (i : ↥((X ∪ Y) ∪ (B ∪ (∅ ∪ ∅)))) → hetAlphabet i := fun ⟨i, _⟩ =>
    match i with
    | 0 => true
    | 1 => true
    | 2 => (0 : Fin 3)
  have hz₀_pos : (0 : ℝ) < ∏ c ∈ C₁ ∪ C₂,
      if hc : hetScope c ⊆ (X ∪ Y) ∪ (B ∪ (∅ ∪ ∅)) then
        hetWeight c fun i => z₀ ⟨i.val, hc i.property⟩
      else 0 := by
    have hC : C₁ ∪ C₂ = {false, true} := by decide
    rw [hC, Finset.prod_pair (by decide)]
    have hs₀ : hetScope false ⊆ (X ∪ Y) ∪ (B ∪ (∅ ∪ ∅)) := by decide
    have hs₁ : hetScope true ⊆ (X ∪ Y) ∪ (B ∪ (∅ ∪ ∅)) := by decide
    rw [dite_eq_left hs₀, dite_eq_left hs₁]
    simp [hetWeight, z₀]
  have hZ : 0 < ∑ z : (i : ↥((X ∪ Y) ∪ (B ∪ (∅ ∪ ∅)))) → hetAlphabet i,
      ∏ c ∈ C₁ ∪ C₂,
        if hc : hetScope c ⊆ (X ∪ Y) ∪ (B ∪ (∅ ∪ ∅)) then
          hetWeight c fun i => z ⟨i.val, hc i.property⟩
        else 0 :=
    Finset.sum_pos' (fun _ _ => Finset.prod_nonneg fun c hc => by
      split_ifs
      · exact hnonneg c hc _
      · exact le_rfl) ⟨z₀, Finset.mem_univ z₀, hz₀_pos⟩
  refine ⟨hnonneg, hZ, ?_⟩
  have hmi := mutualInfo_openConstraintTablePMF_le hetAlphabet hXY (by decide) hExtInt
    hetScope hetWeight (C₁ := C₁) (C₂ := C₂)
    (fun c hc => by
      have : c = false := by simpa [C₁] using hc
      subst this
      decide)
    (fun c hc => by
      have : c = true := by simpa [C₂] using hc
      subst this
      decide)
    hnonneg hZ
  simpa [B, hetAlphabet, Fintype.card_bool, Real.logb_self_eq_one] using hmi

end EmptyAlphabetAndDependentMI

/-! ### 6. Empty network cut (`edgeCut L = ∅` gives `cover ≤ 1` and `I = 0`) -/

section EmptyNetworkCut

private def emptyCutNet : Network Bool Bool Bool Unit where
  src _ := false
  tgt _ := false
  site i := some i
  Constraint v x α := if v = false then α () = x false else True
  constraint_congr v x x' α α' hx hα h := by
    cases v
    · simp only [↓reduceIte] at h ⊢
      rw [← hα () (Or.inl rfl), ← hx false rfl]
      exact h
    · trivial

private theorem emptyCutNet_cover_and_mutualInfo_zero :
    emptyCutNet.edgeCut {false} = ∅ ∧
    coverNumberFun true
        (cutFun emptyCutNet.accepted (emptyCutNet.readIn {false})) Set.univ Set.univ ≤ 1 ∧
    ∃ hacc : emptyCutNet.accepted.Nonempty,
      mutualInfo (emptyCutNet.cutMultiplicityPMF {false} hacc) = 0 := by
  have hempty : emptyCutNet.edgeCut {false} = ∅ := by
    ext e
    simp [Multigraph.edgeCut, emptyCutNet]
  have hcov := emptyCutNet.coverNumberFun_accepted_le_one_of_edgeCut_empty hempty
  have hacc : emptyCutNet.accepted.Nonempty :=
    ⟨fun _ => false, fun _ => false, fun v => by cases v <;> simp [emptyCutNet]⟩
  exact ⟨hempty, hcov, hacc,
    emptyCutNet.mutualInfo_cutMultiplicityPMF_eq_zero_of_edgeCut_empty hacc hempty⟩

end EmptyNetworkCut

/-! ### 7. `ScopedTensor.marginal` separator and CSP Gibbs mutual information -/

section ScopedTensorAndCSPInfo

private theorem scopedTensor_marginal_separator_witness :
    let A : Fin 3 → Type := fun _ => Bool
    let U : Finset (Fin 3) := Finset.univ
    let S₁ : Finset (Fin 3) := {0, 1}
    let S₂ : Finset (Fin 3) := {1, 2}
    let X : Finset (Fin 3) := {0}
    let Y : Finset (Fin 3) := {2}
    let B : Finset (Fin 3) := {1}
    let hXY : Disjoint X Y := by decide
    let hXB : Disjoint X B := by decide
    let hYB : Disjoint Y B := by decide
    let hXB₁ : X ∪ B ⊆ S₁ := by decide
    let hYB₂ : Y ∪ B ⊆ S₂ := by decide
    let hU : S₁ ∪ S₂ = U := by decide
    let f₁ : ((i : S₁) → A i) → ℝ := fun z =>
      if z ⟨0, by decide⟩ = z ⟨1, by decide⟩ then 1 else 0
    let f₂ : ((i : S₂) → A i) → ℝ := fun z =>
      if z ⟨1, by decide⟩ = z ⟨2, by decide⟩ then 1 else 0
    (∀ (x : (i : X) → A i) (y : (i : Y) → A i),
      Cslib.BitString.ScopedTensor.marginal A
          ((Finset.union_subset_union (Finset.subset_union_left.trans hXB₁)
            (Finset.subset_union_left.trans hYB₂)).trans hU.le)
          (fun z => f₁ (Finset.restrict₂ (Finset.subset_union_left.trans hU.le) z) *
            f₂ (Finset.restrict₂ (Finset.subset_union_right.trans hU.le) z))
          (Equiv.piFinsetUnion A hXY (x, y)) =
        ∑ s : (i : B) → A i,
          Cslib.BitString.ScopedTensor.marginal A hXB₁ f₁ (Equiv.piFinsetUnion A hXB (x, s)) *
          Cslib.BitString.ScopedTensor.marginal A hYB₂ f₂ (Equiv.piFinsetUnion A hYB (y, s))) ∧
    (∀ α : ↥(X ∪ Y) → Bool,
      (singletonF₁ ++ singletonF₂).openPartitionFunctionOn eqWt U (X ∪ Y) α =
        Cslib.BitString.ScopedTensor.marginal A (by decide : X ∪ Y ⊆ U)
          (fun z => (singletonF₁ ++ singletonF₂).weight eqWt fun v => z ⟨v, Finset.mem_univ v⟩)
          α) := by
  intro A U S₁ S₂ X Y B hXY hXB hYB hXB₁ hYB₂ hU f₁ f₂
  have hsep : S₁ ∩ S₂ ⊆ B := by decide
  refine ⟨fun x y =>
    Cslib.ForMathlib.Matrix.marginal_mul_separator_factor A hXY hXB hYB hXB₁ hYB₂ hsep hU f₁ f₂
      x y, fun α => ?_⟩
  simpa [U] using openPartitionFunctionOn_eq_marginal eqWt (singletonF₁ ++ singletonF₂)
    (declared := U) (openVars := X ∪ Y) (by decide) α

private theorem eqWt_nonneg : ∀ r w, 0 ≤ eqWt r w := fun r w => by
  cases r
  match w with
  | [a, b] =>
    dsimp only [eqWt]
    split_ifs <;> norm_num
  | [] => simp [eqWt]
  | [_] => simp [eqWt]
  | _ :: _ :: _ :: _ => simp [eqWt]

private theorem unaryTrueWt_nonneg : ∀ r w, 0 ≤ unaryTrueWt r w := fun r w => by
  cases r
  match w with
  | [a] =>
    dsimp only [unaryTrueWt]
    split_ifs <;> norm_num
  | [] => simp [unaryTrueWt]
  | _ :: _ :: _ => simp [unaryTrueWt]

private theorem csp_openPartitionPMF_mutualInfo_bounds :
    (∃ hZ : 0 < (singletonF₁ ++ singletonF₂).partitionFunctionOn eqWt Finset.univ,
      mutualInfo (openPartitionPMF eqWt eqWt_nonneg (singletonF₁ ++ singletonF₂)
        (X := ({0} : Finset (Fin 3))) (Y := ({2} : Finset (Fin 3))) (by decide) (by decide) hZ) ≤
        1) ∧
    (∃ hZ : 0 < (emptySepF₁ ++ emptySepF₂).partitionFunctionOn unaryTrueWt Finset.univ,
      mutualInfo (openPartitionPMF unaryTrueWt unaryTrueWt_nonneg (emptySepF₁ ++ emptySepF₂)
        (X := ({0} : Finset (Fin 2))) (Y := ({1} : Finset (Fin 2))) (by decide) (by decide) hZ) =
        0) := by
  have hZ₁ : 0 < (singletonF₁ ++ singletonF₂).partitionFunctionOn eqWt Finset.univ := by
    rw [singleton_openPartitionFunctionOn_sum_eq_two]
    norm_num
  have hmi₁ := mutualInfo_openPartitionPMF_le eqWt eqWt_nonneg
    (X := ({0} : Finset (Fin 3))) (Y := ({2} : Finset (Fin 3))) (B := ({1} : Finset (Fin 3)))
    (d₁ := ∅) (d₂ := ∅) (declared := Finset.univ) (F₁ := singletonF₁) (F₂ := singletonF₂)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hZ₁
  have hZ₂ : 0 < (emptySepF₁ ++ emptySepF₂).partitionFunctionOn unaryTrueWt Finset.univ := by
    refine Finset.sum_pos' (fun _ _ => ?_)
      ⟨fun _ => true, Finset.mem_univ _, by simp [emptySepF₁, emptySepF₂, weight, unaryTrueWt]⟩
    simp only [emptySepF₁, emptySepF₂, List.cons_append, List.nil_append, weight, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact mul_nonneg (unaryTrueWt_nonneg () _) (unaryTrueWt_nonneg () _)
  have hmi₂ := mutualInfo_openPartitionPMF_eq_zero_of_disjoint unaryTrueWt unaryTrueWt_nonneg
    (X := ({0} : Finset (Fin 2))) (Y := ({1} : Finset (Fin 2)))
    (d₁ := ∅) (d₂ := ∅) (declared := Finset.univ) (F₁ := emptySepF₁) (F₂ := emptySepF₂)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hZ₂
  exact ⟨⟨hZ₁, by simpa [Real.logb_self_eq_one] using hmi₁⟩, ⟨hZ₂, hmi₂⟩⟩

end ScopedTensorAndCSPInfo

/-! ### 8. `mutualInfo_le_log_of_nonnegRank_le` and `OpenBitNetwork` contraction PMF -/

section NonnegRankAndOpenBitNetworkInfo

private theorem sharedBit_mutualInfo_le_log_of_nonnegRank_le :
    let joint : _root_.PMF (Bool × Bool) :=
      sepJoint (uniformOfFintype Bool) _root_.PMF.pure _root_.PMF.pure
    (Matrix.of fun x y => (joint (x, y)).toReal).nonnegRank ≤ 2 ∧
    mutualInfo joint ≤ Real.logb 2 (2 : ℕ) ∧
    mutualInfo joint = 1 := by
  intro joint
  have hfac : (Matrix.of fun x y => (joint (x, y)).toReal).HasNonnegFactorization Bool := by
    refine ⟨Matrix.of fun x s => if x = s then (1 / 2 : ℝ) else 0,
      Matrix.of fun s y => if s = y then 1 else 0,
      fun x s => by simp only [Matrix.of_apply]; split_ifs <;> norm_num,
      fun s y => by simp only [Matrix.of_apply]; split_ifs <;> norm_num,
      Matrix.ext fun x y => ?_⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, joint, sepJoint_apply_toReal,
      uniformOfFintype_apply, _root_.PMF.pure_apply]
    cases x <;> cases y <;> simp
  have hnn : (Matrix.of fun x y => (joint (x, y)).toReal).nonnegRank ≤ 2 := by
    simpa using hfac.nonnegRank_le
  exact ⟨hnn, mutualInfo_le_log_of_nonnegRank_le joint hnn,
    uniform_shared_bit_attains_bottleneck.1⟩

private def eqBitNet : OpenBitNetwork ℝ Bool Bool Unit where
  src _ := false
  tgt _ := true
  site i := i
  tensor v α x := if α () = x v then 1 else 0
  tensor_congr v α β h := by
    funext x
    have he : α () = β () := h () (by cases v <;> simp)
    simp [he]
  exterior_congr v α x y h := by
    rw [h v rfl]

open Classical in
private theorem eqBitNet_contractionPMF_mutualInfo_le :
    ∃ (hnonneg : ∀ v α x, 0 ≤ eqBitNet.tensor v α x)
      (hZ : 0 < ∑ x : Bool → Bool, eqBitNet.contraction x),
      mutualInfo (eqBitNet.contractionPMF {false} hnonneg hZ) ≤ 1 ∧
      (eqBitNet.contractionPMF {false} hnonneg hZ
        (fun _ => true, fun _ => true)).toReal = 1 / 2 ∧
      (eqBitNet.contractionPMF {false} hnonneg hZ
        (fun _ => true, fun _ => false)).toReal = 0 := by
  have hnonneg : ∀ v α x, 0 ≤ eqBitNet.tensor v α x := fun v α x => by
    dsimp only [eqBitNet]
    split_ifs <;> norm_num
  have hcontr : ∀ x : Bool → Bool, eqBitNet.contraction x = if x false = x true then 1 else 0 := by
    intro x
    simp only [TensorNetwork.contraction, Finset.sum_apply, Fintype.prod_bool, Pi.mul_apply,
      eqBitNet]
    have hsum : (∑ α : Unit → Bool,
        (if α () = x true then (1 : ℝ) else 0) * (if α () = x false then 1 else 0)) =
        ∑ b : Bool, (if b = x true then (1 : ℝ) else 0) * (if b = x false then 1 else 0) :=
      Fintype.sum_equiv (Equiv.funUnique Unit Bool) _ _ fun _ => rfl
    rw [hsum, Fintype.sum_bool]
    cases hx0 : x false <;> cases hx1 : x true <;> norm_num
  have hsumZ : (∑ x : Bool → Bool, eqBitNet.contraction x) = 2 := by
    simp_rw [hcontr]
    have he : (∑ x : Bool → Bool, if x false = x true then (1 : ℝ) else 0) =
        ∑ p : Bool × Bool, if p.1 = p.2 then (1 : ℝ) else 0 :=
      Fintype.sum_equiv (Equiv.boolArrowEquivProd Bool) _ _ fun x => by
        cases hx0 : x false <;> cases hx1 : x true <;> simp [Equiv.boolArrowEquivProd, hx0, hx1]
    rw [he, Fintype.sum_prod_type]
    norm_num
  have hZ : 0 < ∑ x : Bool → Bool, eqBitNet.contraction x := by linarith
  have hcut : (eqBitNet.edgeCut {false}).ncard = 1 := by
    have he : eqBitNet.edgeCut {false} = univ := by
      ext e
      simp [Multigraph.edgeCut, eqBitNet]
    rw [he, Set.ncard_univ, Nat.card_eq_fintype_card]
    simp
  refine ⟨hnonneg, hZ,
    by simpa [hcut] using eqBitNet.mutualInfo_contractionPMF_le {false} hnonneg hZ, ?_, ?_⟩
  · rw [eqBitNet.contractionPMF_apply_toReal, eqBitNet.contractionMatrix_apply, hsumZ, hcontr]
    change (if (if false ∈ eqBitNet.site ⁻¹' {false} then true else true) =
        (if true ∈ eqBitNet.site ⁻¹' {false} then true else true) then (1 : ℝ) else 0) / 2 =
        1 / 2
    norm_num
  · rw [eqBitNet.contractionPMF_apply_toReal, eqBitNet.contractionMatrix_apply, hsumZ, hcontr]
    change (if (if false ∈ eqBitNet.site ⁻¹' {false} then true else false) =
        (if true ∈ eqBitNet.site ⁻¹' {false} then true else false) then (1 : ℝ) else 0) / 2 = 0
    simp [eqBitNet]

end NonnegRankAndOpenBitNetworkInfo

/-! ### 9. Single asymmetric ambiguous network separating feasibility, multiplicity, probability -/

section ThreeViewDistinction

private def asymAmbigNet : Network Bool Bool Bool (Fin 2) where
  src _ := false
  tgt _ := true
  site i := some i
  Constraint v x α :=
    if v = false then (if x false then α 0 = true else α 0 = false ∧ α 1 = false)
    else α 0 = x true
  constraint_congr v x x' α α' hx hα h := by
    cases v
    · simp only [↓reduceIte] at h ⊢
      rw [← hx false rfl, ← hα 0 (Or.inl rfl), ← hα 1 (Or.inl rfl)]
      exact h
    · simp only [Bool.true_eq_false, ↓reduceIte] at h ⊢
      rw [← hα 0 (Or.inr rfl), ← hx true rfl]
      exact h

private lemma asymAmbigNet_edgeCut : asymAmbigNet.edgeCut {false} = univ := by
  ext e
  simp [Multigraph.edgeCut, asymAmbigNet]

private lemma asymAmbigNet_accepted_iff (x : Bool → Bool) :
    x ∈ asymAmbigNet.accepted ↔ x false = x true := by
  constructor
  · rintro ⟨α, hα⟩
    have h0 := hα false
    have h1 := hα true
    simp only [asymAmbigNet, ↓reduceIte, Bool.true_eq_false] at h0 h1
    cases hx : x false
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h0
      exact h0.1.symm.trans h1
    · simp only [hx, ↓reduceIte] at h0
      exact h0.symm.trans h1
  · intro h
    refine ⟨fun _ => x false, fun v => ?_⟩
    cases v
    · cases hx : x false <;> simp [asymAmbigNet, hx]
    · simp [asymAmbigNet, h]

private lemma eqNet_accepted_iff (x : Bool → Bool) :
    x ∈ eqNet.accepted ↔ x false = x true := by
  constructor
  · rintro ⟨α, hα⟩
    exact (hα false).symm.trans (hα true)
  · intro h
    exact ⟨fun _ => x false, fun v => by cases v <;> simp [eqNet, h]⟩

private lemma asymAmbigNet_ncard_eq (x : Bool → Bool) :
    (asymAmbigNet.feasibleCutStates {false} x).ncard =
      if x false = x true then (if x false then 2 else 1) else 0 := by
  classical
  have heq : (asymAmbigNet.feasibleCutStates {false} x).ncard =
      (Finset.univ.filter fun α : Fin 2 → Bool => asymAmbigNet.Satisfies x α).card := by
    let e : ↥(asymAmbigNet.edgeCut {false}) ≃ Fin 2 :=
      { toFun := Subtype.val
        invFun := fun i => ⟨i, asymAmbigNet_edgeCut ▸ trivial⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Set.ncard_eq_toFinset_card']
    refine Finset.card_bij (fun s _ => fun i => s (e.symm i)) ?_
      (fun s₁ _ s₂ _ h => funext fun i => congrFun h i.val) ?_
    · intro s hs
      rw [Set.mem_toFinset] at hs
      rcases hs with ⟨α, hα, rfl⟩
      simpa [e] using hα
    · intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
      refine ⟨fun i => α i.val, ?_, rfl⟩
      rw [Set.mem_toFinset]
      exact ⟨α, hα, rfl⟩
  rw [heq]
  let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun α => (α 0, α 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun α => funext fun i => by fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  have hcard :
      (Finset.univ.filter fun α : Fin 2 → Bool => asymAmbigNet.Satisfies x α).card =
        (Finset.univ.filter fun p : Bool × Bool =>
          (if x false then p.1 = true else p.1 = false ∧ p.2 = false) ∧ p.1 = x true).card := by
    refine Finset.card_equiv e2 fun α => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Network.Satisfies, Bool.forall_bool,
      asymAmbigNet, ↓reduceIte, Bool.true_eq_false, e2, Equiv.coe_fn_mk]
  rw [hcard]
  cases hx0 : x false <;> cases hx1 : x true <;> decide

private lemma eqNet_ncard_eq (x : Bool → Bool) :
    (eqNet.feasibleCutStates {false} x).ncard = if x false = x true then 1 else 0 := by
  have hsub := eqNet_unambiguous_pairAtlas.1
  by_cases h : x false = x true
  · obtain ⟨s, hs⟩ :=
      (eqNet.nonempty_feasibleCutStates_iff {false} x).2 ((eqNet_accepted_iff x).2 h)
    have hsing : eqNet.feasibleCutStates {false} x = {s} :=
      Set.Subset.antisymm (fun t ht => hsub x ht hs) (Set.singleton_subset_iff.2 hs)
    simp [h, hsing]
  · have hemp : eqNet.feasibleCutStates {false} x = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun s hs =>
        h ((eqNet_accepted_iff x).1 ((eqNet.nonempty_feasibleCutStates_iff {false} x).1 ⟨s, hs⟩))
    simp [h, hemp]

open Classical in
private lemma glue_const_bool {V E : Type*} (N : Network Bool Bool V E) (L : Set V) (b : Bool) :
    (Equiv.piEquivPiSubtypeProd (· ∈ N.readIn L) fun _ => Bool).symm
      ((fun _ : ↥(N.readIn L) => b), (fun _ : ↥(N.readIn L)ᶜ => b)) = fun _ => b := by
  funext i
  simp [Equiv.piEquivPiSubtypeProd]

private lemma asymAmbigNet_total_multiplicity :
    (∑ x : Bool → Bool, ((asymAmbigNet.feasibleCutStates {false} x).ncard : ℝ)) = 3 := by
  simp_rw [asymAmbigNet_ncard_eq]
  have he : (∑ x : Bool → Bool,
        ((if x false = x true then if x false then 2 else 1 else 0 : ℕ) : ℝ)) =
      ∑ p : Bool × Bool, ((if p.1 = p.2 then if p.2 then 2 else 1 else 0 : ℕ) : ℝ) :=
    Fintype.sum_equiv (Equiv.boolArrowEquivProd Bool) _ _ fun x => by
      cases hx0 : x false <;> cases hx1 : x true <;> simp [Equiv.boolArrowEquivProd, hx0, hx1]
  rw [he, Fintype.sum_prod_type]
  norm_num

private lemma eqNet_total_multiplicity :
    (∑ x : Bool → Bool, ((eqNet.feasibleCutStates {false} x).ncard : ℝ)) = 2 := by
  simp_rw [eqNet_ncard_eq]
  have he : (∑ x : Bool → Bool, ((if x false = x true then 1 else 0 : ℕ) : ℝ)) =
      ∑ p : Bool × Bool, ((if p.1 = p.2 then 1 else 0 : ℕ) : ℝ) :=
    Fintype.sum_equiv (Equiv.boolArrowEquivProd Bool) _ _ fun x => by
      cases hx0 : x false <;> cases hx1 : x true <;> simp [Equiv.boolArrowEquivProd, hx0, hx1]
  rw [he, Fintype.sum_prod_type]
  norm_num

private lemma eqNet_mutualInfo_eq_one (hacc : eqNet.accepted.Nonempty) :
    mutualInfo (eqNet.cutMultiplicityPMF {false} hacc) = 1 := by
  classical
  have hread : eqNet.readIn {false} = {false} := by
    ext i
    cases i <;> simp [Network.readIn, eqNet]
  have h0 : false ∈ eqNet.readIn {false} := by simp [hread]
  have h1 : true ∈ (eqNet.readIn {false})ᶜ := by simp [hread]
  let fL : Bool → ↥(eqNet.readIn {false}) → Bool := fun b _ => b
  let fR : Bool → ↥(eqNet.readIn {false})ᶜ → Bool := fun b _ => b
  have hinjL : Function.Injective fL := fun _ _ h => congrFun h ⟨false, h0⟩
  have hinjR : Function.Injective fR := fun _ _ h => congrFun h ⟨true, h1⟩
  have hEq : eqNet.cutMultiplicityPMF {false} hacc =
      (sepJoint (uniformOfFintype Bool) _root_.PMF.pure _root_.PMF.pure).map (Prod.map fL fR) := by
    refine _root_.PMF.ext fun ⟨p, q⟩ => ?_
    have hp : p = fL (p ⟨false, h0⟩) := funext fun ⟨i, hi⟩ => by
      have hi0 : i = false := by simpa [hread] using hi
      subst hi0
      rfl
    have hq : q = fR (q ⟨true, h1⟩) := funext fun ⟨i, hi⟩ => by
      have hi1 : i = true := by
        cases i
        · exact False.elim (hi h0)
        · rfl
      subst hi1
      rfl
    rw [hp, hq, ← ENNReal.toReal_eq_toReal_iff' (_root_.PMF.apply_ne_top _ _)
      (_root_.PMF.apply_ne_top _ _), eqNet.cutMultiplicityPMF_apply_toReal,
      eqNet_total_multiplicity, Network.cutMultiplicityMatrix_apply, eqNet_ncard_eq]
    conv_rhs =>
      rw [show (fL (p ⟨false, h0⟩), fR (q ⟨true, h1⟩)) =
        Prod.map fL fR (p ⟨false, h0⟩, q ⟨true, h1⟩) from rfl]
    rw [map_apply_of_injective _ (hinjL.prodMap hinjR), sepJoint_apply_toReal]
    have heq : (Equiv.piEquivPiSubtypeProd (· ∈ eqNet.readIn {false}) fun _ => Bool).symm
        (fL (p ⟨false, h0⟩), fR (q ⟨true, h1⟩)) =
        fun b => if b = false then p ⟨false, h0⟩ else q ⟨true, h1⟩ := by
      funext i
      cases i <;> simp [Equiv.piEquivPiSubtypeProd, hread, fL, fR]
    rw [heq]
    cases p ⟨false, h0⟩ <;> cases q ⟨true, h1⟩ <;>
      simp [uniformOfFintype_apply, _root_.PMF.pure_apply]
  rw [hEq, mutualInfo_map_prodMap _ hinjL hinjR]
  exact uniform_shared_bit_attains_bottleneck.1

open Classical in
/-- **Three-view separation (feasibility vs. multiplicity vs. probability).**
`asymAmbigNet` and `eqNet` share the exact same accepted language (`x false = x true`), yet:
* **Feasibility:** both accept `(true, true)` and `(false, false)` identically;
* **Multiplicity:** `asymAmbigNet` assigns multiplicity `2` to `(true, true)` and `1` to
  `(false, false)` (total `3`), while `eqNet` assigns `1` to both (total `2`);
* **Probability:** `asymAmbigNet.cutMultiplicityPMF` puts mass `2/3` vs. `1/3` (strictly
  distinct from the uniform `1/2` vs. `1/2` distribution on `accepted`), while obeying the cut
  MI bound `I ≤ 2`; in contrast, `eqNet.cutMultiplicityPMF` coincides with the uniform law on
  `eqNet.accepted` and attains `I = 1`. -/
private theorem asymAmbigNet_vs_eqNet_three_views :
    asymAmbigNet.accepted = eqNet.accepted ∧
    asymAmbigNet.cutMultiplicityMatrix ℝ {false} (fun _ => true) (fun _ => true) = 2 ∧
    asymAmbigNet.cutMultiplicityMatrix ℝ {false} (fun _ => false) (fun _ => false) = 1 ∧
    ∃ (haccA : asymAmbigNet.accepted.Nonempty) (haccE : eqNet.accepted.Nonempty),
      (asymAmbigNet.cutMultiplicityPMF {false} haccA (fun _ => true, fun _ => true)).toReal =
        2 / 3 ∧
      (asymAmbigNet.cutMultiplicityPMF {false} haccA (fun _ => false, fun _ => false)).toReal =
        1 / 3 ∧
      asymAmbigNet.cutMultiplicityPMF {false} haccA ≠
        (uniformOfFinset (Set.toFinite asymAmbigNet.accepted).toFinset
          ((Set.Finite.toFinset_nonempty _).2 haccA)).map
          (Equiv.piEquivPiSubtypeProd (· ∈ asymAmbigNet.readIn {false}) fun _ => Bool) ∧
      mutualInfo (asymAmbigNet.cutMultiplicityPMF {false} haccA) ≤ 2 ∧
      eqNet.cutMultiplicityPMF {false} haccE =
        (uniformOfFinset (Set.toFinite eqNet.accepted).toFinset
          ((Set.Finite.toFinset_nonempty _).2 haccE)).map
          (Equiv.piEquivPiSubtypeProd (· ∈ eqNet.readIn {false}) fun _ => Bool) ∧
      mutualInfo (eqNet.cutMultiplicityPMF {false} haccE) = 1 := by
  have hacc_eq : asymAmbigNet.accepted = eqNet.accepted :=
    Set.ext fun x => (asymAmbigNet_accepted_iff x).trans (eqNet_accepted_iff x).symm
  have hmT : asymAmbigNet.cutMultiplicityMatrix ℝ {false} (fun _ => true) (fun _ => true) = 2 := by
    rw [Network.cutMultiplicityMatrix_apply, glue_const_bool, asymAmbigNet_ncard_eq]
    norm_num
  have hmF :
      asymAmbigNet.cutMultiplicityMatrix ℝ {false} (fun _ => false) (fun _ => false) = 1 := by
    rw [Network.cutMultiplicityMatrix_apply, glue_const_bool, asymAmbigNet_ncard_eq]
    norm_num
  have haccA : asymAmbigNet.accepted.Nonempty :=
    ⟨fun _ => true, (asymAmbigNet_accepted_iff _).2 rfl⟩
  have haccE : eqNet.accepted.Nonempty := ⟨fun _ => true, (eqNet_accepted_iff _).2 rfl⟩
  have hpT :
      (asymAmbigNet.cutMultiplicityPMF {false} haccA (fun _ => true, fun _ => true)).toReal =
        2 / 3 := by
    rw [asymAmbigNet.cutMultiplicityPMF_apply_toReal, hmT, asymAmbigNet_total_multiplicity]
  have hpF :
      (asymAmbigNet.cutMultiplicityPMF {false} haccA (fun _ => false, fun _ => false)).toReal =
        1 / 3 := by
    rw [asymAmbigNet.cutMultiplicityPMF_apply_toReal, hmF, asymAmbigNet_total_multiplicity]
  have hneq : asymAmbigNet.cutMultiplicityPMF {false} haccA ≠
      (uniformOfFinset (Set.toFinite asymAmbigNet.accepted).toFinset
        ((Set.Finite.toFinset_nonempty _).2 haccA)).map
        (Equiv.piEquivPiSubtypeProd (· ∈ asymAmbigNet.readIn {false}) fun _ => Bool) := by
    intro h
    have hval := congrArg (fun μ => (μ (fun _ => true, fun _ => true)).toReal) h
    rw [hpT] at hval
    set e := Equiv.piEquivPiSubtypeProd (· ∈ asymAmbigNet.readIn {false}) fun _ => Bool
    have hcard : (Set.toFinite asymAmbigNet.accepted).toFinset.card = 2 := by
      have hs : (Set.toFinite asymAmbigNet.accepted).toFinset =
          {fun _ => false, fun _ => true} := by
        ext x
        simp only [Set.Finite.mem_toFinset, asymAmbigNet_accepted_iff, Finset.mem_insert,
          Finset.mem_singleton, funext_iff, Bool.forall_bool]
        cases x false <;> cases x true <;> decide
      rw [hs, Finset.card_pair]
      intro heq
      have := congrFun heq false
      simp at this
    have hunif :
        (((uniformOfFinset (Set.toFinite asymAmbigNet.accepted).toFinset
          ((Set.Finite.toFinset_nonempty _).2 haccA)).map e)
          (fun _ => true, fun _ => true)).toReal = 1 / 2 := by
      change (((uniformOfFinset (Set.toFinite asymAmbigNet.accepted).toFinset
          ((Set.Finite.toFinset_nonempty _).2 haccA)).map e) (e (fun _ => true))).toReal = 1 / 2
      rw [map_apply_of_injective _ e.injective, uniformOfFinset_apply]
      have hmem : (fun _ : Bool => true) ∈ (Set.toFinite asymAmbigNet.accepted).toFinset := by
        simp [asymAmbigNet_accepted_iff]
      rw [ite_eq_left hmem, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard]
      norm_num
    have hcontra : (2 / 3 : ℝ) = 1 / 2 := hval.trans hunif
    norm_num at hcontra
  have hcutA : (asymAmbigNet.edgeCut {false}).ncard = 2 := by
    rw [asymAmbigNet_edgeCut, Set.ncard_univ, Nat.card_eq_fintype_card]
    simp
  have hmiA : mutualInfo (asymAmbigNet.cutMultiplicityPMF {false} haccA) ≤ 2 := by
    simpa [hcutA, Real.logb_self_eq_one] using
      asymAmbigNet.mutualInfo_cutMultiplicityPMF_le {false} haccA
  exact ⟨hacc_eq, hmT, hmF, haccA, haccE, hpT, hpF, hneq, hmiA,
    eqNet.cutMultiplicityPMF_eq_uniformOfFinset_accepted_of_subsingleton {false} haccE
      eqNet_unambiguous_pairAtlas.1,
    eqNet_mutualInfo_eq_one haccE⟩

end ThreeViewDistinction

end CslibFrontierTests.SeparatorFactorBounds
