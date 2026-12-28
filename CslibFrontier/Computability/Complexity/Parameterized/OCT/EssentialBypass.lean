/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Preprocess
public import CslibFrontier.Computability.Complexity.Problems.STCON
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Order.Minimal
import CslibFrontier.Computability.Complexity.Parameterized.OCT.ClosureTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Foundations.Data.BitString.Support
import CslibFrontier.Tactic.PolyTime
import Batteries.Data.Vector.Lemmas

/-!
# From essential vertices to simultaneous cut covers

A nonterminal is essential if some pair of active terminal subsets needs it in
every minimum separator. Given a procedure listing at least these vertices,
bypass one unlisted nonterminal at a time. Recompute the list on the torso
after each removal because two individually dispensable vertices can together
meet every minimum separator.

The procedure below keeps the original numbering, isolating bypassed vertices.
The correctness, cardinality and polynomial-time conclusions use separate
hypotheses on the supplied list. Constructing a small list is a separate task.

## Main definitions

* `Cslib.Complexity.OCT.Preprocess.PolyTime` requires a uniform multitape implementation
  on a row-major table and two terminal masks.

## Main results

* `Cslib.Complexity.OCT.Preprocess.bypassCover_spec` proves that the surviving vertices
  contain a minimum separator for every active pair.
* `Cslib.Complexity.OCT.Preprocess.bypassCover_card_le` turns a cubic bound on the
  list into a cubic bound on the cover independently of correctness.
* `Cslib.Complexity.OCT.Preprocess.PolyTime.bypassCover` implements the full reduction
  given a polynomial-time list procedure.

## References

Adapted from SiliconRaven's [OCT/Essential.lean][essential] and
[OCT/EssentialBypass.lean][bypass]. The implementation uses the row-major layout of
[OCT/EssentialCode.lean][encoding] and recomputes each torso from the original graph.

[essential]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Essential.lean
[encoding]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/EssentialCode.lean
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

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Words supplied to a cut-cover or essential-vertex procedure. -/
structure CutInput where
  /-- The directed adjacency matrix in row-major order. -/
  matrix : List Bool
  /-- The characteristic vector of the source set. Its length gives the order. -/
  sources : List Bool
  /-- The characteristic vector of the sink set. -/
  sinks : List Bool

/-- A row-major matrix and two masks. In the first two words each bit is tagged with
`true` and the word ends with `false`. The last mask extends to the end of the input. -/
enc_structure encCutInput : CutInput where
  matrix : encBits,
  sources : encBits,
  sinks : encBits

-- The original code packs the flattened rows followed by the packed masks.
private example (e : Fin n → Fin n → Bool) (s t : List Bool) :
    let pack := fun a b : List Bool => a.flatMap (fun x => [true, x]) ++ false :: b
    encCutInput ⟨adjacencyMatrix e, s, t⟩ =
      pack (List.ofFn (fun i => List.ofFn (e i))).flatten (pack s t) := by
  simp [encCutInput_apply, encCutInputFields, encProd_apply, Encoding.delimit, adjacencyMatrix,
    List.ofFn_eq_map, List.flatMap_def]

/-- One polynomial-time multitape computation on triples of bit strings. It must
return the exact membership mask on every square matrix with matching terminal
masks, including the empty instance. Its answers on malformed triples are arbitrary. -/
@[expose] def PolyTime (f : Procedure) : Prop :=
  ∃ p : CutInput → List Bool, ComputableInPolyTime p encCutInput encBits ∧
    ∀ n (E : Vector (Vector Bool n) n) (S T : Finset (Fin n)),
      p ⟨adjacencyMatrix (fun i j => (E.get i).get j),
        List.ofFn (fun i => decide (i ∈ S)), List.ofFn (fun i => decide (i ∈ T))⟩ =
        List.ofFn (fun i => decide (i ∈ f n E S T))

open Cslib.BitString

private def liveBits (matrix live : List Bool) :=
  let t := Closure.tableBits matrix (live.map (!·))
  let n := live.length
  (List.range n).flatMap fun i => (List.range n).map fun j =>
    live.getD i false && live.getD j false && t.getD (i * n + j) false

private theorem liveBits_eq (E : Vector (Vector Bool n) n) (L : Finset (Fin n)) :
    liveBits (adjacencyMatrix (fun i j => (E.get i).get j)) (indicatorList L) =
      adjacencyMatrix (fun i j => ((liveTable E L).get i).get j) := by
  have h : (indicatorList L).map (!·) = List.ofFn (fun i => decide (i ∉ L)) := by
    simp [indicatorList, List.map_ofFn, Function.comp_def]
  simp only [liveBits, h, Closure.tableBits_eq]
  simp only [length_indicatorList]
  symm
  apply adjacencyMatrix_eq_flatMap
  intro i j
  simp only [liveTable, Vector.get_ofFn, getD_indicatorList, getD_adjacencyMatrix]

@[local fun_prop] private theorem liveBits_poly :
    ComputableInPolyTime (fun q : List Bool × List Bool => liveBits q.1 q.2)
      (encProd encBits encBits) encBits := by
  apply (bits_encList_polyTime encBool).2.comp'
  unfold liveBits
  polytime

-- Use the order as an out-of-range sentinel when no vertex can be removed.
private def chosen (q : CutInput) (live listed : List Bool) :=
  ((List.range live.length).find? fun i =>
    live.getD i false && !(q.sources.getD i false || q.sinks.getD i false ||
      listed.getD i false)).getD live.length

private def nextBits (p : CutInput → List Bool) (q : CutInput) (live : List Bool) :=
  let v := chosen q live (p ⟨liveBits q.matrix live, q.sources, q.sinks⟩)
  live.set v false

private theorem nextBits_poly {p : CutInput → List Bool}
    (hp : ComputableInPolyTime p encCutInput encBits) :
    ComputableInPolyTime (fun q : CutInput × List Bool => nextBits p q.1 q.2)
      (encProd encCutInput encBits) encBits := by
  apply (bits_encList_polyTime encBool).2.comp'
  unfold nextBits chosen
  apply listSetWithInput encBool
  · exact (bits_encList_polyTime encBool).1.comp' (snd _ _)
  · polytime
  · polytime

private theorem nextBits_eq {p : CutInput → List Bool}
    (hp : ∀ n (E : Vector (Vector Bool n) n) (S T : Finset (Fin n)),
      p ⟨adjacencyMatrix (fun i j => (E.get i).get j), indicatorList S, indicatorList T⟩ =
        indicatorList (f n E S T))
    (E : Vector (Vector Bool n) n) (S T L : Finset (Fin n)) :
    nextBits p ⟨adjacencyMatrix (fun i j => (E.get i).get j), indicatorList S, indicatorList T⟩
        (indicatorList L) = indicatorList (advance f E S T L) := by
  let K := f n (liveTable E L) S T
  have ht : (fun i : Fin n => (indicatorList L).getD i.val false &&
      !((indicatorList S).getD i.val false || (indicatorList T).getD i.val false ||
        (indicatorList K).getD i.val false)) =
      fun i => decide (i ∈ L ∧ i ∉ S ∪ T ∪ K) := by
    funext i
    simp only [getD_indicatorList]
    simp [Bool.and_assoc]
  simp only [nextBits, liveBits_eq, hp, chosen, length_indicatorList,
    ← List.map_coe_finRange_eq_range, List.find?_map, Function.comp_def, advance]
  rw [ht]
  cases (List.finRange n).find? (fun i => decide (i ∈ L ∧ i ∉ S ∪ T ∪ K)) with
  | none => exact List.set_eq_of_length_le (length_indicatorList L).le
  | some v => exact (indicatorList_erase L v).symm

/-- Polynomial time is preserved by rebuilding the torso, selecting the least
eligible index and erasing it once per vertex. This uses no promise on which
vertices the list returns or on the number of terminals. -/
theorem PolyTime.bypassCover (hf : PolyTime f) : PolyTime (bypassCover f) := by
  obtain ⟨p, hp, spec⟩ := hf
  have count : ComputableInPolyTime (fun q : CutInput => q.sources.length)
      encCutInput encUnary := by polytime
  have init : ComputableInPolyTime (fun q : CutInput => List.replicate q.sources.length true)
      encCutInput encBits := count.of_enc_eq fun _ => rfl
  refine ⟨_, iterateWith (step := nextBits p) id' count init (nextBits_poly hp)
    count.polyBounded ?_, ?_⟩
  · intro q k _
    induction k with
    | zero => exact List.length_replicate.le
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simpa only [encBits_apply, nextBits, List.length_set] using
        ih (by omega)
  · intro n E S T
    have hi : List.replicate n true = indicatorList (univ : Finset (Fin n)) := by
      simp [indicatorList]
    simp only [List.length_ofFn, hi]
    let q : CutInput := ⟨adjacencyMatrix (fun i j => (E.get i).get j),
      indicatorList S, indicatorList T⟩
    suffices ∀ k, (nextBits p q)^[k] (indicatorList (univ : Finset (Fin n))) =
        indicatorList ((advance f E S T)^[k] univ) from this n
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact nextBits_eq spec E S T _

-- Reading the source mask gives a uniform input-dependent procedure at every order.
-- This witnesses the time constraint alone.
private example : PolyTime (fun _ _ S _ => S) :=
  ⟨CutInput.sources, by polytime, fun _ _ _ _ => rfl⟩

end Cslib.Complexity.OCT.Preprocess
