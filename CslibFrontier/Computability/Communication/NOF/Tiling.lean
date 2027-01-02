/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.NOF.Discrepancy
public import Mathlib.Order.Partition.Finpartition
import CslibFrontier.Computability.Communication.ViewProtocol.RunCost
import CslibFrontier.Foundations.Data.ENat.IInf

/-!
# The number-on-forehead tiling lower bound

A tiling for a function partitions the entire input space into finitely many nonempty cylinder
intersections on each of which the function is constant. The input space itself need not be finite.
The protocol tree has finitely many leaves, and only those reached by some input contribute parts.

On Jukna's nonempty finite input product with $k \ge 2$ players, each coordinate can be sent by
another player, so the optimal bit cost is finite. A tiling exists by the leaf bound, and nonempty
inputs imply $\chi_k(f) \ge 1$. Applying the finite-budget bound at the optimum and rounding up
gives $c_k(f) \ge \lceil \log_2 \chi_k(f) \rceil$.

If the input product has no tuples, the empty partition gives zero tiles. This is different from a
product over zero players, which has one tuple. An unsolvable function has no feasible finite
budget; for example, with one player a nonconstant function has neither a protocol nor a tiling,
since the player's view is the same on every input. The power bound does not take a logarithm in
these cases.

## Main definitions

* `Cslib.Communication.NOF.IsTiling`: a partition into monochromatic cylinder intersections.
* `Cslib.Communication.NOF.tilingNumber`: the minimum number of parts in such a partition.

## Main results

* `Cslib.Communication.NOF.tilingNumber_le_two_pow_of_ecomplexityFun_le`: the tiling number is at
  most two to the power of any achievable communication budget.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, §5.4, Lemma 5.9,
  printed p. 140 (PDF p. 147 of the author draft)][Jukna2012]
-/

public section

namespace Cslib.Communication.NOF

variable {ι : Type*} {X : ι → Type*} {Z : Type*}

/-- A partition of the full input space is a tiling for `f` if each part is a cylinder intersection
on which `f` is constant. Cylinder intersections are represented by view cylinders, equivalent
to `IsCylinderIntersection` by `isCylinderIntersection_iff_isViewCylinder` classically. -/
@[expose] def IsTiling (f : (∀ i, X i) → Z)
    (P : Finpartition (Set.univ : Set (∀ i, X i))) : Prop :=
  ∀ C ∈ P.parts, ViewProtocol.IsViewCylinder view C ∧
    ∀ x ∈ C, ∀ y ∈ C, f x = f y

/-- The fewest parts in a tiling for `f`, or `⊤` if no finite tiling exists. -/
noncomputable def tilingNumber (f : (∀ i, X i) → Z) : ℕ∞ :=
  ⨅ P : {P : Finpartition (Set.univ : Set (∀ i, X i)) // IsTiling f P},
    (P.val.parts.card : ℕ∞)

/-- A finite upper bound on the tiling number is witnessed by a tiling of at most that size. -/
theorem tilingNumber_le_iff {f : (∀ i, X i) → Z} {n : ℕ} :
    tilingNumber f ≤ n ↔
      ∃ P : Finpartition (Set.univ : Set (∀ i, X i)), IsTiling f P ∧ P.parts.card ≤ n := by
  simp only [tilingNumber, ENat.iInf_natCast_le_natCast_iff, Subtype.exists, exists_prop]

private theorem tilingNumber_le_leafCount (p : Protocol X Z) :
    tilingNumber p.run ≤ p.leafCount := by
  classical
  let fiber (l : Fin p.leafCount) : Set (∀ i, X i) := {x | p.leaf x = l}
  let regions := Finset.univ.image fiber
  have hdisjoint : regions.SupIndep id := by
    refine Finset.supIndep_iff_pairwiseDisjoint.mpr ?_
    intro A hA B hB hne
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
    apply Set.disjoint_left.mpr
    intro x hx hy
    change p.leaf x = l at hx
    change p.leaf x = m at hy
    exact hne (congrArg fiber (hx.symm.trans hy))
  have hcover : regions.sup id = Set.univ := by
    rw [Finset.sup_set_eq_biUnion]
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion₂.mpr ⟨fiber (p.leaf x), ?_, rfl⟩
    exact Finset.mem_image_of_mem fiber (Finset.mem_univ _)
  let P := Finpartition.ofErase regions hdisjoint hcover
  refine tilingNumber_le_iff.mpr ⟨P, ?_, ?_⟩
  · intro C hC
    have hC' : C ∈ regions := Finset.mem_of_mem_erase hC
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hC'
    refine ⟨ViewProtocol.isViewCylinder_leaf view p l, ?_⟩
    intro x hx y hy
    change p.leaf x = l at hx
    change p.leaf y = l at hy
    exact ViewProtocol.run_eq_of_leaf_eq (view := view) p (hx.trans hy.symm)
  · calc
      P.parts.card ≤ regions.card := Finset.card_erase_le
      _ ≤ (Finset.univ : Finset (Fin p.leafCount)).card := Finset.card_image_le
      _ = p.leafCount := by rw [Finset.card_univ, Fintype.card_fin]

/-- **Jukna's NOF tiling lower bound** ([Jukna2012], §5.4, Lemma 5.9).
In the equivalent power form, any feasible budget `c` implies at most `2 ^ c` tiles. The budget
is on actual inputs by `ViewProtocol.ecomplexityFun_le_iff_exists_runBitCount_le`. -/
theorem tilingNumber_le_two_pow_of_ecomplexityFun_le {f : (∀ i, X i) → Z} {c : ℕ}
    (hc : Protocol.ecomplexityFun f ≤ c) : tilingNumber f ≤ (2 ^ c : ℕ) := by
  obtain ⟨p, rfl, hp⟩ := (ViewProtocol.ecomplexityFun_le_iff (view := view)).mp hc
  exact (tilingNumber_le_leafCount p).trans (Nat.cast_le.mpr
    (p.leafCount_le_two_pow_depth.trans (Nat.pow_le_pow_right (by decide) hp)))

private example :
    let X := fun _ : Fin 3 => Bool
    let q : Protocol X ℕ := .speak 0 (fun v => v ⟨1, by decide⟩) (.output 3) (.output 7)
    let p : Protocol X ℕ :=
      .speak 0 (fun _ => false) q (.speak 0 (fun _ => false) q (.output 4))
    (∀ x, p.runBitCount view x = 2) ∧ p.depth = 3 ∧
      Protocol.ecomplexityFun p.run ≤ 2 ∧ tilingNumber p.run ≤ 2 ∧
      ¬ tilingNumber p.run ≤ 1 := by
  intro X q p
  have hcount (x : ∀ i, X i) : p.runBitCount view x = 2 := by
    change cond (x 1) 0 0 + 1 + 1 = 2
    cases x 1 <;> rfl
  have hcost : Protocol.ecomplexityFun p.run ≤ 2 :=
    ViewProtocol.ecomplexityFun_le_iff_exists_runBitCount_le.mpr
      ⟨p, rfl, fun x => (hcount x).le⟩
  have hone : Protocol.ecomplexityFun p.run ≤ (1 : ℕ) :=
    (ViewProtocol.ecomplexityFun_le_iff (view := view)).mpr ⟨q, rfl, le_rfl⟩
  refine ⟨hcount, rfl, hcost, tilingNumber_le_two_pow_of_ecomplexityFun_le hone, ?_⟩
  intro h
  obtain ⟨P, hP, hcard⟩ := tilingNumber_le_iff.mp h
  have hpart (x : Fin 3 → Bool) : ∃ C ∈ P.parts, x ∈ C := by
    have hx : x ∈ P.parts.sup id := by
      rw [P.sup_parts]
      exact Set.mem_univ x
    rw [Finset.sup_set_eq_biUnion] at hx
    obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨C, Finset.mem_coe.mp hC, hxC⟩
  obtain ⟨C, hC, hx⟩ := hpart (fun _ => false)
  obtain ⟨D, hD, hy⟩ := hpart (fun _ => true)
  have hCD := Finset.card_le_one.mp hcard C hC D hD
  have heq := (hP C hC).2 _ hx _ (hCD.symm ▸ hy)
  change (3 : ℕ) = 7 at heq
  exact (by decide : (3 : ℕ) ≠ 7) heq

end Cslib.Communication.NOF
