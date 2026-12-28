/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.SubcubeWidth
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Width of pigeonhole collision search with alphabet-sized fan-out

At the first injectively pinned node in a bottom-up enumeration, the
children all force collisions. Complete the free coordinates with unused
colors. Each child then specifies two of these coordinates, so the square
of the number of unused colors is at most the number of children.

`collision_narrow_width` is an elementary estimate for the subcube model of
[DeRezendeVinyals2025, Section 2]. The proof allows general covers of
a subcube by at most c subcubes, including covers that forget coordinates.
A private bottom-up DAG form and a small example check the unfolding.
-/

namespace Cslib.Communication.Lifting
open Finset

variable {k c d : ℕ}

private theorem two_pins {U : Type} [Fintype U] [Nonempty U]
    (i j : Fin c → Fin k) (v : Fin c → Fin c) (col : U → Fin c)
    (inj : Function.Injective col) (diff : ∀ a, i a ≠ j a)
    (hit : ∀ f : Fin k → U, ∃ a, col (f (i a)) = v a ∧ col (f (j a)) = v a) :
    Fintype.card U * Fintype.card U ≤ c := by
  choose t tag using hit
  let encode (p : (Fin k → U) × U × U) :=
    let a := t p.1
    (a, Function.update (Function.update p.1 (i a) p.2.1) (j a) p.2.2)
  have unique : Function.Injective encode := by
    rintro ⟨f, u, w⟩ ⟨g, u', w'⟩ h
    obtain ⟨eq, same⟩ := Prod.mk.inj h
    change t f = t g at eq
    change Function.update (Function.update f (i (t f)) u) (j (t f)) w =
      Function.update (Function.update g (i (t g)) u') (j (t g)) w' at same
    rw [eq] at same
    have hu := congrFun same (i (t g))
    have hw := congrFun same (j (t g))
    simp only [Function.update_of_ne (diff _), Function.update_self] at hu hw
    have pair := tag f
    rw [eq] at pair
    have fg : f = g := by
      funext a
      by_cases hi : a = i (t g)
      · rw [hi]
        exact inj (pair.1.trans (tag g).1.symm)
      by_cases hj : a = j (t g)
      · rw [hj]
        exact inj (pair.2.trans (tag g).2.symm)
      simpa only [Function.update_of_ne hi, Function.update_of_ne hj] using congrFun same a
    exact Prod.ext fg (Prod.ext hu hw)
  have count := Fintype.card_le_of_injective encode unique
  simp only [Fintype.card_prod, Fintype.card_fin] at count
  rw [Nat.mul_comm c] at count
  exact Nat.le_of_mul_le_mul_left count Fintype.card_pos

private theorem few_unused (S : Finset (Fin k)) (p : Fin k → Fin c)
    (ok : Set.InjOn p S) (i j : Fin c → Fin k) (v : Fin c → Fin c)
    (diff : ∀ a, i a ≠ j a)
    (cover : ∀ z : Fin k → Fin c, (∀ l ∈ S, z l = p l) →
      ∃ a, z (i a) = v a ∧ z (j a) = v a) :
    c - Nat.sqrt c ≤ #S := by
  let U := (S.image p)ᶜ
  have card : Fintype.card ↥U = c - #S := by
    rw [Fintype.card_coe, show U = (S.image p)ᶜ from rfl, card_compl,
      Fintype.card_fin, card_image_of_injOn ok]
  by_contra! h
  have : Nonempty ↥U := Fintype.card_pos_iff.mp (by omega)
  have big := Nat.sqrt_lt.mp (by omega : Nat.sqrt c < Fintype.card ↥U)
  apply big.not_ge
  refine two_pins i j v (fun a : U => a.val) Subtype.val_injective diff ?_
  intro f
  let z := fun a => if a ∈ S then p a else (f a).val
  obtain ⟨a, hi, hj⟩ := cover z (fun _ hl => ite_eq_left hl)
  have free (u w) (ne : u ≠ w) (eq : z u = z w) : u ∉ S := by
    intro hu
    by_cases hw : w ∈ S
    · exact ne (ok hu hw (by simpa [z, hu, hw] using eq))
    · have he : p u = (f w).val := by simpa [z, hu, hw] using eq
      exact mem_compl.mp (f w).property (mem_image.mpr ⟨u, hu, he⟩)
  have eq := hi.trans hj.symm
  exact ⟨a, by simpa [z, free _ _ (diff a) eq] using hi,
    by simpa [z, free _ _ (diff a).symm eq.symm] using hj⟩

/-- Report a pair of different coordinates receiving the same symbol. -/
@[expose] public def collisionSearch (z : Fin k → Fin c) (ij : Fin k × Fin k) :=
  ij.1 ≠ ij.2 ∧ z ij.1 = z ij.2

/-- An injectively pinned subcube cannot support a narrow collision protocol. -/
public theorem collision_narrow_width {S : Finset (Fin k)} {p : Fin k → Fin c}
    (h : Narrow collisionSearch d S p) (ok : Set.InjOn p S) : c - Nat.sqrt c ≤ d := by
  induction h with
  | @answer I q size ij sound =>
    have diff := (sound q (fun _ _ => rfl)).1
    exact (few_unused _ _ ok (fun _ => ij.1) (fun _ => ij.2) id (fun _ => diff)
      (fun z hz => ⟨z ij.2, (sound z hz).2, rfl⟩)).trans size
  | branch size T q cover _ ih =>
    by_contra! less
    have dup (a) : ∃ i j, i ≠ j ∧ i ∈ T a ∧ j ∈ T a ∧ q a i = q a j := by
      by_contra! miss
      exact less.not_ge (ih a (fun i hi j hj eq =>
        by_contra fun diff => miss i j diff hi hj eq))
    choose i j bad using dup
    refine less.not_ge ((few_unused _ _ ok i j (fun a => q a (j a)) (fun a => (bad a).1) ?_).trans
      size)
    intro z hz
    obtain ⟨a, ha⟩ := cover z hz
    obtain ⟨_, hi, hj, eq⟩ := bad a
    exact ⟨a, (ha _ hi).trans eq, ha _ hj⟩

/-- A bottom-up subcube DAG for collision search needs a node fixing at
least c minus floor(sqrt c) coordinates. S lists the fixed coordinates,
p their values. The empty root is universal. A leaf must guarantee one
fixed pair of equal outputs. Repeated children allow smaller fan-out. -/
private theorem collision_width (S : Fin d → Finset (Fin k)) (p : Fin d → Fin k → Fin c)
    (root : ∃ u, S u = ∅)
    (step : ∀ u, (∃ i j, i ≠ j ∧ ∀ z : Fin k → Fin c,
        (∀ l ∈ S u, z l = p u l) → z i = z j) ∨
      ∃ child : Fin c → Fin u.val, ∀ z : Fin k → Fin c,
        (∀ l ∈ S u, z l = p u l) →
        ∃ a, let w := Fin.castLE u.isLt.le (child a)
             ∀ l ∈ S w, z l = p w l) :
    ∃ u, c - Nat.sqrt c ≤ #(S u) := by
  obtain ⟨r, hr⟩ := root
  obtain ⟨v, _, max⟩ := exists_max_image univ (fun u => #(S u)) ⟨r, mem_univ _⟩
  have build (u : Fin d) : Narrow collisionSearch #(S v) (S u) (p u) := by
    induction u using WellFoundedLT.induction with
    | ind u ih =>
      rcases step u with ⟨i, j, diff, leaf⟩ | ⟨child, cover⟩
      · exact .answer (max u (mem_univ _)) (i, j) (fun z hz => ⟨diff, leaf z hz⟩)
      let w := fun a => Fin.castLE u.isLt.le (child a)
      exact .branch (max u (mem_univ _)) (S ∘ w) (p ∘ w) cover
        (fun a => ih (w a) (child a).isLt)
  exact ⟨v, collision_narrow_width (build r) (by simp [hr])⟩

-- Three rows, two colors. The first six nodes pin equal pairs. Nodes 6
-- and 7 pin unequal first and second rows, then query the third row.
private example :
    let S : Fin 11 → Finset (Fin 3) :=
      ![{0,1}, {0,1}, {0,2}, {0,2}, {1,2}, {1,2}, {0,1}, {0,1}, {0}, {0}, ∅]
    ∃ u, 2 - Nat.sqrt 2 ≤ #(S u) := by
  intro S
  let p : Fin 11 → Fin 3 → Fin 2 :=
    ![0, 1, 0, 1, 0, 1, ![0,1,0], ![1,0,0], 0, 1, 0]
  apply collision_width S p ⟨10, rfl⟩
  intro u
  fin_cases u <;> unfold S p
  · exact .inl ⟨0, 1, by decide, by decide⟩
  · exact .inl ⟨0, 1, by decide, by decide⟩
  · exact .inl ⟨0, 2, by decide, by decide⟩
  · exact .inl ⟨0, 2, by decide, by decide⟩
  · exact .inl ⟨1, 2, by decide, by decide⟩
  · exact .inl ⟨1, 2, by decide, by decide⟩
  · exact .inr ⟨![2,5], by decide⟩
  · exact .inr ⟨![4,3], by decide⟩
  · exact .inr ⟨![0,6], by decide⟩
  · exact .inr ⟨![7,1], by decide⟩
  · exact .inr ⟨![8,9], by decide⟩

end Cslib.Communication.Lifting
