/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Probability.PMF.Uniform

/-!
# Uniform ordered products in a finite group

Draw a uniform group element independently at each index. Read two nonempty lists of
indices, multiplying the draws in the listed order. If neither list repeats an index and
their supports differ, the two products are independent and uniform. In particular the lists
may overlap, even with opposite orders on the shared indices.

The hypotheses exclude empty products, repeated factors such as squares in a group of order
two, and products on the same support such as `xy` and `yx`, which are conjugate.

## Main results

* `Cslib.Probability.PMF.uniformOfFintype_map_list_prod_pair` gives the joint law without
  assuming commutativity.
-/

public section

namespace Cslib.Probability.PMF

open Function

variable {ι G : Type*} [Group G]

/-- Replacing one coordinate by a product in which it occurs once permutes the samples. -/
private theorem exists_perm_list_prod [Finite ι] [Finite G] {l : List ι} (hl : l.Nodup)
    {i : ι} (hi : i ∈ l) :
    ∃ e : Equiv.Perm (ι → G), (∀ x, e x i = (l.map x).prod) ∧
      ∀ x j, j ≠ i → e x j = x j := by
  classical
  let f := fun x : ι → G => update x i (l.map x).prod
  have other (x : ι → G) (j : ι) (hj : j ≠ i) : f x j = x j := update_of_ne hj _ _
  have inj : Injective f := by
    intro x y h
    have agree (j : ι) (hj : j ≠ i) : x j = y j := by rw [← other x j hj, h, other y j hj]
    funext j
    by_cases hj : j = i
    · subst j
      have he : (l.map x).prod = (l.map y).prod := by simpa [f] using congrFun h i
      obtain ⟨a, b, rfl⟩ := List.append_of_mem hi
      obtain ⟨_, htail, hsep⟩ := List.nodup_append.mp hl
      have ha : a.map x = a.map y :=
        List.map_congr_left fun k hk => agree k (hsep k hk i (by simp))
      have hb : b.map x = b.map y :=
        List.map_congr_left fun k hk => agree k fun hki => (List.nodup_cons.mp htail).1 (hki ▸ hk)
      simpa [ha, hb] using he
    · exact agree j hj
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), fun x => update_self ..,
    other⟩

/-- Ordered products on distinct nonempty supports are jointly uniform when neither list
repeats an index. No common order on shared indices is required. -/
theorem uniformOfFintype_map_list_prod_pair [Fintype ι] [DecidableEq ι] [Fintype G]
    {l m : List ι} (hl : l.Nodup) (hm : m.Nodup)
    (hl₀ : l ≠ []) (hm₀ : m ≠ []) (hne : l.toFinset ≠ m.toFinset) :
    (uniformOfFintype (ι → G)).map (fun x => ((l.map x).prod, (m.map x).prod)) =
      uniformOfFintype (G × G) := by
  wlog h : ¬ l.toFinset ⊆ m.toFinset generalizing l m
  · have h' : ¬ m.toFinset ⊆ l.toFinset :=
      fun hs => hne (Finset.Subset.antisymm (not_not.mp h) hs)
    have hs := congrArg (PMF.map (Equiv.prodComm G G)) (this hm hl hm₀ hl₀ hne.symm h')
    rw [PMF.map_comp, uniformOfFintype_map_equiv] at hs
    exact hs
  obtain ⟨i, hi, him⟩ := Finset.not_subset.mp h
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil m hm₀
  have away (k : ι) (hk : k ∈ m) : k ≠ i := fun hki => him (List.mem_toFinset.mpr (hki ▸ hk))
  obtain ⟨e, he, he'⟩ := exists_perm_list_prod (G := G) hl (List.mem_toFinset.mp hi)
  obtain ⟨f, hf, hf'⟩ := exists_perm_list_prod (G := G) hm hj
  have hji := away j hj
  let pick : Bool ↪ ι := ⟨fun b => bif b then j else i, Bool.injective_iff.mpr hji.symm⟩
  have eq : (fun x : ι → G => ((l.map x).prod, (m.map x).prod)) =
      Equiv.boolArrowEquivProd G ∘ (fun x b => x (pick b)) ∘ (e.trans f) := by
    funext x
    change _ = (f (e x) i, f (e x) j)
    rw [hf' _ _ hji.symm, he, hf, List.map_congr_left (f := e x) (g := x)
      (fun k hk => he' x k (away k hk))]
  rw [eq, ← PMF.map_comp, ← PMF.map_comp, uniformOfFintype_map_equiv,
    uniformOfFintype_pi_map_comp_embedding, uniformOfFintype_map_equiv]

end Cslib.Probability.PMF
