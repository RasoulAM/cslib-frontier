/-
Copyright (c) 2027 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Regions
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.ShadowOrder
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.PolyTime.Code.WordEnumeration

/-!
# Computing frequency regions of the top shadow layer

Enumerate subsets by masks long enough for every column. Count extensions in
the original columns, where no set occurs twice. Every subset considered has
an extension, so a frequent label must occur in the layer. This lets the
machine scan just the listed positions even when the numbering has gaps.

## Main results

* `Cslib.Complexity.OCT.Regions.computableInPolyTime_frequency` computes the
  ordered family of frequency regions when the subset count per column is
  polynomially bounded.
-/

public section

namespace Cslib.Complexity.OCT.Regions

open Layers Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private def extensions (L : List (List ℕ)) (s : List ℕ) : ℕ :=
  L.countP fun Z => s.all fun i => Z.contains i

private theorem extensions_eq {U : Type*} [LinearOrder U] {v : U → ℕ}
    (hv : StrictMono v) (F : Family U) {J : Finset U} {s : List ℕ}
    (hs : s.toFinset = J.image v) :
    extensions ((columns F).map (tag v)) s = weight F J := by
  have hw : weight F J = (columns F).countP fun Y => decide (J ⊆ Y) := by
    simpa only [weight, (columns_spec F).2] using
      (columns_spec F).1.card_eq_countP (P := (J ⊆ ·))
  rw [hw, extensions, List.countP_map]
  apply List.countP_congr
  intro Y _
  rw [Function.comp_apply, List.all_eq_true, decide_eq_true_eq,
    ← Finset.image_subset_image_iff hv.injective, ← hs,
    show Y.image v = (tag v Y).toFinset by rw [tag, List.toFinset_map, Finset.sort_toFinset]]
  simp only [Finset.subset_iff, List.mem_toFinset, List.contains_iff_mem]

private def frequent (B : ℕ) (L : List (List ℕ)) (s : List ℕ) : List ℕ :=
  (L.flatten.toFinset.sort (· ≤ ·)).filter fun i =>
    decide (extensions L s ≤ B * extensions L (i :: s))

private theorem tag_region {U : Type*} [LinearOrder U] [Fintype U] {v : U → ℕ}
    (hv : StrictMono v) (B : ℕ) (F : Family U) {J : Finset U} {s : List ℕ}
    (hs : s.toFinset = J.image v) (hp : 0 < weight F J) :
    tag v (region B F J) = frequent B ((columns F).map (tag v)) s := by
  let L := (columns F).map (tag v)
  have count (u : U) : extensions L (v u :: s) = weight F (insert u J) :=
    extensions_eq hv F (by rw [List.toFinset_cons, hs, Finset.image_insert])
  refine (hv.sortedLT_listMap.mpr (region B F J).sortedLT_sort).eq_of_mem_iff
    ((L.flatten.toFinset.sortedLT_sort.pairwise.filter _).sortedLT) ?_
  intro i
  rw [List.mem_map, frequent, List.mem_filter, Finset.mem_sort, List.mem_toFinset,
    decide_eq_true_eq, extensions_eq hv F hs]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h := (Finset.mem_filter.mp ((Finset.mem_sort _).mp hu)).2
    refine ⟨?_, (count u).symm ▸ h⟩
    obtain ⟨Y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hp.trans_le h))
    obtain ⟨hY, sub⟩ := Finset.mem_filter.mp hy
    exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (mem_columns.mpr hY),
      List.mem_map_of_mem ((Finset.mem_sort _).mpr (sub (Finset.mem_insert_self u J)))⟩
  · rintro ⟨hi, h⟩
    obtain ⟨_, hy, hi⟩ := List.mem_flatten.mp hi
    obtain ⟨Y, _, rfl⟩ := List.mem_map.mp hy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hi
    exact ⟨u, (Finset.mem_sort _).mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (count u) ▸ h⟩), rfl⟩

variable {α : Type} {enc : α ↪ List Bool}

private theorem poly_extensions {L : α → List (List ℕ)} {s : α → List ℕ}
    (hL : ComputableInPolyTime L enc encFamily)
    (hs : ComputableInPolyTime s enc (encList encUnary)) :
    ComputableInPolyTime (fun x => extensions (L x) (s x)) enc encUnary :=
  countPWithInput (test := fun x (Z : List ℕ) => (s x).all fun i => Z.contains i) hL
    (allWith (test := fun p : List ℕ × ℕ => p.1.contains p.2)
      (contains (fst _ _) (snd _ _)) (snd _ _) (hs.comp' (fst _ _)))

private theorem poly_frequent {L : α → List (List ℕ)} {s : α → List ℕ} {B : α → ℕ}
    (hB : ComputableInPolyTime B enc encUnary)
    (hL : ComputableInPolyTime L enc encFamily)
    (hs : ComputableInPolyTime s enc (encList encUnary)) :
    ComputableInPolyTime (fun x => frequent (B x) (L x) (s x)) enc (encList encUnary) := by
  have px := fst enc encUnary
  have support := mergeSort_le (dedup ((flatten encUnary).comp' hL)) unary_le
  exact filterWithInput (test := fun x i =>
    decide (extensions (L x) (s x) ≤ B x * extensions (L x) (i :: s x))) support
    (unary_le' ((poly_extensions hL hs).comp' px) (unary_mul' (hB.comp' px)
      (poly_extensions (hL.comp' px) (cons' (snd _ _) (hs.comp' px)))))

/-- Compute all frequency regions from a top layer of sets of size at most
`b`. A polynomial bound on `2 ^ b` suffices even without a machine computing
`b` itself. If the layer is empty no masks are applied and the result is empty. -/
theorem computableInPolyTime_frequency {U : α → Type*} [∀ x, LinearOrder (U x)]
    [∀ x, Fintype (U x)] {b B : α → ℕ}
    (v : ∀ x, U x → ℕ) (hv : ∀ x, StrictMono (v x)) (F : ∀ x, Family (U x))
    (hB : ComputableInPolyTime B enc encUnary)
    (hc : PolyBounded (fun x => (enc x).length) (fun x => 2 ^ b x))
    (hs : ∀ x, ∀ Y ∈ F x, Y.card ≤ b x)
    (hf : ComputableInPolyTime (fun x => (columns (F x)).map (tag (v x))) enc encFamily) :
    ComputableInPolyTime (fun x =>
      (columns (((F x).biUnion Finset.powerset).image (region (B x) (F x)))).map (tag (v x)))
      enc encFamily := by
  -- Round a polynomial envelope down to a power of two to fix the mask width.
  obtain ⟨p, hp⟩ := hc.exists_polynomial
  let width (x : α) := Nat.log 2 (p.eval (enc x).length)
  let masks (x : α) := Code.wordTable Bool (width x)
  have hr := (unary_eval p).comp' (encoding_length enc)
  have hw := Code.wordTable_polyTime Bool (unary_log_two.comp' hr) (hr.polyBounded.mono
    fun x => Nat.pow_log_le_self 2 ((Nat.two_pow_pos (b x)).trans_le (hp x)).ne')
  have hm : ComputableInPolyTime masks enc (encList encBits) :=
    reencodeList hw (bits_encList_polyTime (encFinite Bool)).2
  -- Interpret the selected positions back in the original ground set.
  let pick (x : α) (Y : Finset (U x)) (w : List Bool) :=
    Y.filter fun u => v x u ∈ selectDistinct (tag (v x) Y) w
  have selected (x : α) (Y : Finset (U x)) (w : List Bool) :
      (selectDistinct (tag (v x) Y) w).toFinset = (pick x Y w).image (v x) := by
    unfold pick
    rw [← Finset.filter_image (p := fun i => i ∈ selectDistinct (tag (v x) Y) w)]
    ext i
    rw [List.mem_toFinset, Finset.mem_filter, iff_and_self]
    intro hi
    simpa only [tag, List.mem_map, Finset.mem_sort, Finset.mem_image] using
      (mem_selectDistinct.mp hi).1
  let subsets (x : α) := (columns (F x)).flatMap fun Y => (masks x).map (pick x Y)
  have cover (x : α) : (subsets x).toFinset = (F x).biUnion Finset.powerset := by
    ext J
    simp only [subsets, List.mem_toFinset, List.mem_flatMap, mem_columns, List.mem_map,
      Finset.mem_biUnion, Finset.mem_powerset]
    refine exists_congr fun Y => and_congr_right fun hy => ?_
    constructor
    · rintro ⟨w, _, rfl⟩
      exact Finset.filter_subset _ _
    · intro hJ
      let l := tag (v x) Y
      have hl : l.length ≤ width x := by
        simpa only [l, tag, List.length_map, Finset.length_sort] using
          (hs x Y hy).trans (Nat.le_log_of_pow_le (by decide) (hp x))
      have sub : ∀ i ∈ J.image (v x), i ∈ l := by
        simpa only [l, tag, ← List.mem_toFinset, List.toFinset_map, Finset.sort_toFinset,
          ← Finset.subset_iff] using Finset.image_subset_image (f := v x) hJ
      refine ⟨_, Code.mem_wordTable.mpr ?_, Finset.image_injective (hv x).injective
        ((selected x Y _).symm.trans (toFinset_selectDistinct_map_append sub
          (List.replicate (width x - l.length) false)))⟩
      simp [hl]
  -- Normalize after computing the region, since distinct masks can produce the same set.
  simp_rw [← cover, ← List.toFinset_map]
  apply computableInPolyTime_columns v hv (fun x => (subsets x).map (region (B x) (F x)))
  let L (x : α) := (columns (F x)).map (tag (v x))
  have hsels : ComputableInPolyTime (fun x => (L x).flatMap fun l =>
      (masks x).map (selectDistinct l)) enc encFamily :=
    flatMapWithInput hf (mapWith (computableInPolyTime_selectDistinct encUnary)
      (snd _ _) (hm.comp' (fst _ _)))
  have hrgn := mapWithInput (f := fun x s => frequent (B x) (L x) s) hsels
    (poly_frequent (hB.comp' (fst _ _)) (hf.comp' (fst _ _)) (snd _ _))
  refine hrgn.of_enc_eq fun x => congrArg encFamily ?_
  unfold subsets L
  rw [List.map_map, List.map_flatMap, List.map_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro Y hY
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro w _
  exact tag_region (hv x) (B x) (F x) (selected x Y w) (Finset.card_pos.mpr
    ⟨Y, Finset.mem_filter.mpr ⟨mem_columns.mp hY, Finset.filter_subset _ _⟩⟩)

end Cslib.Complexity.OCT.Regions
