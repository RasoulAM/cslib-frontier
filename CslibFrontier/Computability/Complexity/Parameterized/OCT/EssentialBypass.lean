/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Preprocess
public import Mathlib.Order.Minimal
import Batteries.Data.Vector.Lemmas

/-!
# From essential vertices to simultaneous cut covers

A nonterminal is essential if some pair of active terminal subsets needs it in
every minimum separator. Given a procedure listing at least these vertices,
bypass one unlisted nonterminal at a time. Recompute the list on the torso
after each removal because two individually dispensable vertices can together
meet every minimum separator.

The procedure below keeps the original numbering, isolating bypassed vertices.
It gives a reduction conditional on the supplied list. Constructing a small list
and realizing the computation on a machine are separate tasks.

## Main results

* `Cslib.Complexity.OCT.Preprocess.bypassCover_spec` proves that the surviving vertices
  contain a minimum separator for every active pair.
* `Cslib.Complexity.OCT.Preprocess.bypassCover_card_le` turns a cubic bound on the
  list into a cubic bound on the cover independently of correctness.

## References

Adapted from SiliconRaven's [OCT/Essential.lean][essential] and
[OCT/EssentialBypass.lean][bypass].

[essential]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Essential.lean
[bypass]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/EssentialBypass.lean
-/

public section

namespace Cslib.Complexity.OCT.Preprocess

open Finset Cslib.ForMathlib.Digraph

variable {n : ℕ} {E : Vector (Vector Bool n) n} {L S T : Finset (Fin n)} {f : Procedure}

/-- Rebuild the torso on the live vertices and isolate all other indices. -/
private def liveTable (E : Vector (Vector Bool n) n) (L : Finset (Fin n)) :=
  let t := Closure.table (fun i j => (E.get i).get j) (fun i => decide (i ∉ L))
  Vector.ofFn fun i => Vector.ofFn fun j => decide (i ∈ L) && decide (j ∈ L) && (t.get i).get j

private abbrev graph (E : Vector (Vector Bool n) n) :=
  Digraph.mk' fun i j => (E.get i).get j

private theorem adj_live {i j : Fin n} (h : (graph (liveTable E L)).Adj i j) :
    i ∈ L ∧ j ∈ L := by
  change ((liveTable E L).get i).get j = true at h
  simp only [liveTable, Vector.get_ofFn, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem loopless_live (i : Fin n) : ((liveTable E L).get i).get i = false := by
  simp [liveTable, Closure.table]

-- Taking the torso on the surviving indices of the new table just relabels it.
private theorem torso_live (E : Vector (Vector Bool n) n) (L : Finset (Fin n)) :
    let e := Function.Embedding.subtype (· ∈ L)
    torso (graph (liveTable E L)) e = torso (graph E) e := by
  intro e
  apply Digraph.ext
  funext i j
  apply propext
  have adj : (graph (liveTable E L)).Adj (e i) (e j) ↔ (torso (graph E) e).Adj i j := by
    have h := Closure.table_correct (G := graph E) e (Equiv.refl _)
      (fun i j => (E.get i).get j) (fun i => decide (i ∉ L)) (fun _ _ => Iff.rfl)
      (by simp [e]) i j
    change ((liveTable E L).get i.val).get j.val = true ↔ _
    simpa [liveTable, i.property, j.property, e] using h
  constructor
  · rintro ⟨_, s⟩
    apply adj.mp
    cases s with
    | direct edge => exact edge
    | step _ h edge => exact (h ⟨⟨_, (adj_live edge).1⟩, rfl⟩).elim
  · exact fun h => ⟨h.1, .direct (adj.mpr h)⟩

private theorem separator_live {A B : Set (Fin n)} (ha : A ⊆ L) (hb : B ⊆ L)
    (X : Finset (Fin n)) :
    (graph (liveTable E L)).IsSeparator A B X ↔ (graph E).IsSeparator A B ↑(X ∩ L) := by
  let e := Function.Embedding.subtype (· ∈ L)
  have rng : Set.range e = (L : Set (Fin n)) := by ext; simp [e]
  have ra : A ⊆ Set.range e := rng.symm ▸ ha
  have rb : B ⊆ Set.range e := rng.symm ▸ hb
  have eq : e '' (e ⁻¹' (X : Set (Fin n))) = ↑(X ∩ L) := by
    rw [Set.image_preimage_eq_inter_range, rng, coe_inter]
  rw [← eq, ← isSeparator_torso_iff ra rb, ← torso_live, isSeparator_torso_iff ra rb, eq]
  refine ⟨fun cut => ?_, fun cut => cut.mono (coe_subset.mpr inter_subset_left)⟩
  rw [isSeparator_iff_not_reachAvoiding] at cut ⊢
  intro i path
  apply cut i
  induction path with
  | start h hx => exact .start h fun m => hx (mem_inter.mpr ⟨m, ha h⟩)
  | step _ edge hx ih => exact .step ih edge fun m => hx (mem_inter.mpr ⟨m, (adj_live edge).2⟩)

private def advance (f : Procedure) (E : Vector (Vector Bool n) n) (S T L : Finset (Fin n)) :=
  let keep := S ∪ T ∪ f n (liveTable E L) S T
  match (List.finRange n).find? (fun i => decide (i ∈ L ∧ i ∉ keep)) with
  | none => L
  | some v => L.erase v

/-- Start with all vertices. In each of the `n` rounds, bypass the least remaining
nonterminal omitted by the list for the current torso, if one exists. -/
def bypassCover (f : Procedure) : Procedure :=
  fun n E S T => (advance f E S T)^[n] univ

private theorem advance_cases (f : Procedure) (E : Vector (Vector Bool n) n)
    (S T L : Finset (Fin n)) :
    let keep := S ∪ T ∪ f n (liveTable E L) S T
    (advance f E S T L = L ∧ L ⊆ keep) ∨
      ∃ v ∈ L, v ∉ keep ∧ advance f E S T L = L.erase v := by
  dsimp only [advance]
  generalize S ∪ T ∪ f n (liveTable E L) S T = keep
  cases h : (List.finRange n).find? (fun i => decide (i ∈ L ∧ i ∉ keep)) with
  | none =>
    refine .inl ⟨rfl, fun i hi => ?_⟩
    simpa [hi] using List.find?_eq_none.mp h i (List.mem_finRange i)
  | some v =>
    obtain ⟨hl, hv⟩ : v ∈ L ∧ v ∉ keep := by simpa using List.find?_some h
    exact .inr ⟨v, hl, hv, rfl⟩

private theorem terminals (f : Procedure) (E : Vector (Vector Bool n) n)
    (S T : Finset (Fin n)) (k : ℕ) : S ∪ T ⊆ (advance f E S T)^[k] univ := by
  induction k with
  | zero => exact subset_univ _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases advance_cases f E S T ((advance f E S T)^[k] univ) with ⟨eq, _⟩ | ⟨v, _, hv, eq⟩
    · rwa [eq]
    rw [eq]
    exact fun i hi => mem_erase.mpr ⟨fun he => hv (mem_union_left _ (he ▸ hi)), ih hi⟩

/-- If the list includes every nonterminal forced by some pair of active subsets,
the final vertex set supports simultaneous minimum separators. The list is queried
only on loopless tables with the same disjoint terminal sets. -/
theorem bypassCover_spec
    (hf : ∀ n (E : Vector (Vector Bool n) n) (S T : Finset (Fin n)),
      (∀ i, (E.get i).get i = false) → Disjoint S T →
      let G := Digraph.mk' fun i j => (E.get i).get j
      ∀ A ⊆ (S : Set _), ∀ B ⊆ (T : Set _), ∀ v ∉ S ∪ T,
        (∀ X, MinimalFor (fun X : Finset (Fin n) => G.IsSeparator A B X) card X → v ∈ X) →
          v ∈ f n E S T) :
    Spec (bypassCover f) := by
  intro n E S T _ disj G A ha B hb
  let P := fun X : Finset (Fin n) => G.IsSeparator A B X
  suffices ∀ k, ∃ X ⊆ (advance f E S T)^[k] univ, MinimalFor P card X by
    obtain ⟨X, sub, h⟩ := this n
    exact ⟨X, sub, h.1, fun _ hy => h.le hy⟩
  intro k
  induction k with
  | zero =>
    obtain ⟨X, h⟩ := exists_minimalFor_of_wellFoundedLT P card
      ⟨S, Digraph.isSeparator_of_subset_left ha⟩
    exact ⟨X, subset_univ _, h⟩
  | succ k ih =>
    let L := (advance f E S T)^[k] univ
    rw [Function.iterate_succ_apply']
    rcases advance_cases f E S T L with ⟨eq, _⟩ | ⟨v, _, hv, eq⟩
    · rwa [eq]
    rw [eq]
    obtain ⟨X, sub, h⟩ := ih
    have hL : S ∪ T ⊆ L := terminals f E S T k
    have a : A ⊆ L := ha.trans (coe_subset.mpr (subset_union_left.trans hL))
    have b : B ⊆ L := hb.trans (coe_subset.mpr (subset_union_right.trans hL))
    have missing := mt (hf n (liveTable E L) S T loopless_live disj A ha B hb v
      (fun h => hv (mem_union_left _ h))) (fun h => hv (mem_union_right _ h))
    simp only [not_forall] at missing
    obtain ⟨Y, minY, avoid⟩ := missing
    have cut : P (Y ∩ L) := (separator_live a b Y).mp minY.1
    have old : (graph (liveTable E L)).IsSeparator A B X :=
      (separator_live a b X).mpr (by rw [inter_eq_left.mpr sub]; exact h.1)
    have le : (Y ∩ L).card ≤ X.card := (card_le_card inter_subset_left).trans (minY.le old)
    exact ⟨Y ∩ L, fun i hi => mem_erase.mpr
      ⟨fun eq => avoid (eq ▸ (mem_inter.mp hi).1), (mem_inter.mp hi).2⟩,
      cut, fun _ hy _ => le.trans (h.le hy)⟩

/-- A cubic list with coefficient `c` gives a cubic cover with coefficient `c + 1`.
The additional term accounts for retaining the terminals. Only the list size matters. -/
theorem bypassCover_card_le {c : ℕ}
    (hf : ∀ F : Vector (Vector Bool n) n, (∀ i, (F.get i).get i = false) →
      (f n F S T).card ≤ c * (S.card + T.card) ^ 3) (E : Vector (Vector Bool n) n) :
    (bypassCover f n E S T).card ≤ (c + 1) * (S.card + T.card) ^ 3 := by
  suffices ∀ k (L : Finset (Fin n)), L.card ≤ k →
      ((advance f E S T)^[k] L).card ≤ (c + 1) * (S.card + T.card) ^ 3 from
    this n univ (by simp)
  intro k
  induction k with
  | zero => intro L size; exact size.trans (Nat.zero_le _)
  | succ k ih =>
    intro L size
    rcases advance_cases f E S T L with ⟨eq, sub⟩ | ⟨v, hl, _, eq⟩
    · rw [Function.iterate_fixed eq, Nat.add_mul, one_mul, Nat.add_comm]
      exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le S T).trans (Nat.le_self_pow (by decide) _)) (hf _ loopless_live)))
    · rw [Function.iterate_succ_apply, eq]
      have := card_erase_add_one hl
      exact ih _ (by omega)

-- A single source can itself be deleted. If the empty separator fails, the
-- source set is already minimum, so no nonterminal can be forced.
private example : Spec (bypassCover (fun _ _ S _ => if S.card ≤ 1 then ∅ else univ)) := by
  apply bypassCover_spec
  intro n E S T _ _ G A ha B _ v hv forced
  split
  · rename_i hs
    by_cases h : G.IsSeparator A B ↑(∅ : Finset (Fin n))
    · exact forced ∅ ⟨h, fun _ _ _ => Nat.zero_le _⟩
    · exfalso
      apply hv
      refine mem_union_left T (forced S ⟨Digraph.isSeparator_of_subset_left ha, ?_⟩)
      intro Y hy _
      exact hs.trans (card_pos.mpr (ne_empty_iff_nonempty.mp fun e => h (e ▸ hy)))
  · exact mem_univ _

end Cslib.Complexity.OCT.Preprocess
