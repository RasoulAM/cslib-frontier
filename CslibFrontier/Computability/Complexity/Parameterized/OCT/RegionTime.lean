/-
Copyright (c) 2027 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.MinorEncoding
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Regions
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.ShadowOrder
import CslibFrontier.Computability.Complexity.Parameterized.OCT.FrequencyTime
import CslibFrontier.Computability.Complexity.Parameterized.OCT.LayerIteration
import CslibFrontier.Computability.Complexity.Parameterized.OCT.MonomialTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Tactic.PolyTime

/-!
# Computing the ordered OCT regions from paired minors

A region is either a selected set from a lower layer or a frequency region
of the last layer. Generate both lists and put their union in column order
before lifting back to the original vertex numbering.

## Main results

* `Cslib.Complexity.OCT.Regions.computableInPolyTime_build` constructs the
  full ordered family on a deterministic multitape machine.
-/

public section

namespace Cslib.Complexity.OCT.Regions

open Layers Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool}

/-- Compute all regions from a paired minor table in increasing vertex order.
The two size allowances cover the final monomials and subsets of a final
column. Earlier layers are computed with the same table, including when the
top layer is empty. No condition on the truncation accuracy is needed. -/
theorem computableInPolyTime_build {U S : α → Type} [∀ x, LinearOrder (U x)]
    [∀ x, Fintype (U x)] [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    {m n d w k : α → ℕ} (u : ∀ x, Fin (m x) ≃o U x) (e : ∀ x, Fin (n x) ≃ S x)
    (a b : ∀ x, U x → S x → List ℤ)
    (ht : ComputableInPolyTime (fun x => List.ofFn fun i => List.ofFn fun j =>
      (a x (u x i) (e x j), b x (u x i) (e x j))) enc Weights.encMinorTable)
    (hd : ComputableInPolyTime d enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hc : PolyBounded (fun x => (enc x).length) (fun x => (n x + k x - 1).choose (k x)))
    (hp : PolyBounded (fun x => (enc x).length) (fun x => 2 ^ k x)) :
    let xs := fun x => List.ofFn (e x)
    let F := fun x => Layers.layer (xs x) (xs x) (d x) (a x) (b x)
    ComputableInPolyTime (fun x =>
      (columns (build (w x) (k x) (F x))).map (tag fun r => ((u x).symm r).val))
      enc encFamily := by
  intro xs F
  let v (x : α) (r : U x) := ((u x).symm r).val
  have hv (x : α) : StrictMono (v x) := fun _ _ h => (u x).symm.strictMono h
  let L (x : α) (j : ℕ) := columns (F x (min j (k x)))
  have src := fst enc encUnary
  have hl : ComputableInPolyTime (fun p : α × ℕ => (L p.1 p.2).map (tag (v p.1)))
      (encProd enc encUnary) encFamily :=
    computableInPolyTime_layer (fun p => u p.1) (fun p => e p.1)
      (fun p => a p.1) (fun p => b p.1) (ht.comp' src) (hd.comp' src)
      (unary_min' (snd enc encUnary) (hk.comp' src))
      (((hc.add (.const 1)).comp src.polyBounded_length).mono fun p => by
        simpa only [Coefficients.length_codes] using
          Coefficients.length_codes_le (n p.1) (min_le_right p.2 (k p.1)))
  let top (x : α) := F x (k x)
  let B (x : α) := Dimension.B (w x) (k x)
  let high (x : α) := ((top x).biUnion Finset.powerset).image (region (B x) (top x))
  have hf := computableInPolyTime_frequency v hv top (B := B) (by polytime [B, Dimension.B]) hp
    (fun x _ h => (layer_sized (xs x) (xs x) (d x) (a x) (b x) (k x) h).le)
    (by simpa only [L, min_self] using hl.comp' (id'.prod hk))
  let low (x : α) := (List.range (k x)).flatMap (L x)
  have cover (x : α) : (low x ++ columns (high x)).toFinset = build (w x) (k x) (F x) := by
    rw [List.toFinset_append, (columns_spec _).2]
    refine congrArg (· ∪ high x) (Finset.ext fun Y => ?_)
    simp only [low, L, List.mem_toFinset, List.mem_flatMap, List.mem_range, mem_columns,
      Finset.mem_biUnion, Finset.mem_range]
    exact exists_congr fun j => and_congr_right fun hj => by rw [min_eq_left hj.le]
  simp_rw [← cover]
  apply computableInPolyTime_columns v hv (fun x => low x ++ columns (high x))
  simp only [low, List.map_append, List.map_flatMap]
  exact (listAppend _).comp' ((flatMapWithInput (f := fun x j => (L x j).map (tag (v x)))
    (unary_range' hk) hl).prod hf)

end Cslib.Complexity.OCT.Regions
