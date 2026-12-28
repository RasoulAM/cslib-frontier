/-
Copyright (c) 2026 Cyrus White. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cyrus White (whiteshade15)
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.CellProbe.Scheme
public import CslibFrontier.DataStructure.Dictionary.Dynamic.Spec

/-!
# Fixed-Value Translation from Key-Value Dictionaries to Membership

A cell-probe dictionary storing values below `V` also solves dynamic membership: store one fixed
value `v₀ < V` with every inserted key, and answer a query by whether the stored answer
`Option.isSome`. Membership is modelled here as the same dictionary specification with value bound
`1`, so its only value is `0` and a query returns `some 0` exactly when the key is present.

This is original scaffolding (not taken from a cited source) for transferring membership cell-probe
lower bounds to key-value dictionaries. The translated scheme `fixValue v₀ D` has the same cells,
word size and initial memory as `D`, and on every operation sequence `ops` it reaches the same
memory and makes the same number of probes as `D` on `ops.map (Dynamic.Op.fixValue v₀)`. As
`List.map` commutes with `List.take`, this holds after every prefix of `ops`.

No lower bound is proved here.

## Main definitions

* `Cslib.DataStructure.Dictionary.Dynamic.Op.fixValue`: replace the value of every insertion by
  `v₀`.
* `Cslib.DataStructure.Dictionary.CellProbe.fixValue`: the membership scheme obtained from a
  key-value scheme.

## Main results

* `Cslib.DataStructure.Dictionary.CellProbe.runSeq_fixValue_snd`,
  `Cslib.DataStructure.Dictionary.CellProbe.seqProbes_fixValue`: memory and probe count are
  preserved.
* `Cslib.DataStructure.Dictionary.CellProbe.runSeq_take_fixValue_snd`,
  `Cslib.DataStructure.Dictionary.CellProbe.seqProbes_take_fixValue`: the same after every prefix.
* `Cslib.DataStructure.Dictionary.CellProbe.validHistory_map_fixValue`: admissible membership
  histories translate to admissible key-value histories.
* `Cslib.DataStructure.Dictionary.CellProbe.runSeq_fixValue_fst_eq`,
  `Cslib.DataStructure.Dictionary.CellProbe.runSeq_fixValue_fst_eq_of_forall`: if `D` is exact on
  the translated history (respectively on all admissible histories of length at most `M`) then
  `fixValue v₀ D` is exact on the membership history.
* `Cslib.DataStructure.Dictionary.CellProbe.validHistory_empty_of_forall_insert_mem`: a history
  inserting at most `n` distinct keys, with values below `V`, is admissible. Admissibility also
  allows overwrites and reuse of deleted capacity, so it is the weaker condition.
-/

public section

namespace Cslib.DataStructure.Dictionary

open Cslib.CellProbe Cslib.DataStructure

namespace Dynamic

/-- Replace the value of every insertion by the fixed value `v₀`. -/
@[expose] def Op.fixValue {U : ℕ} (v₀ : ℕ) : Op U → Op U
  | .query u => .query u
  | .insert u _ => .insert u v₀
  | .delete u => .delete u

/-- Turn the result of `o.fixValue v₀` into a membership result of `o`: a query answers `some 0`
exactly when the key-value answer `Option.isSome`. -/
@[expose] def Op.fixValueResult {U : ℕ} (v₀ : ℕ) : (o : Op U) → (o.fixValue v₀).Result → o.Result
  | .query _ => fun r => r.map fun _ => 0
  | .insert _ _ => fun r => r
  | .delete _ => fun r => r

end Dynamic

namespace CellProbe

/-- The key-value state corresponding to a membership state: every present key stores `v₀`. -/
@[expose] def fixValueState {U : ℕ} (v₀ : ℕ) (s : State U) : State U :=
  fun u => (s u).map fun _ => v₀

@[simp]
theorem fixValueState_empty {U : ℕ} (v₀ : ℕ) : fixValueState v₀ (empty U) = empty U :=
  rfl

@[simp]
theorem dom_fixValueState {U : ℕ} (v₀ : ℕ) (s : State U) : dom (fixValueState v₀ s) = dom s := by
  ext u
  simp [fixValueState]

/-- The membership scheme obtained from a key-value scheme `D`: insertions store `v₀`, and queries
report whether `D` returns some value. -/
@[expose] def fixValue {U cells w : ℕ} (v₀ : ℕ)
    (D : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w) :
    IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w :=
  D.comap (Dynamic.Op.fixValue v₀) (Dynamic.Op.fixValueResult v₀)

variable {U V n cells w : ℕ}

/-- `fixValue v₀ D` on `ops` reaches the same memory as `D` on the translated sequence. -/
theorem runSeq_fixValue_snd (v₀ : ℕ)
    (D : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w) (ops : List (Dynamic.Op U)) :
    ((fixValue v₀ D).runSeq ops).2 = (D.runSeq (ops.map (Dynamic.Op.fixValue v₀))).2 :=
  D.runSeq_comap_snd _ _ ops

/-- `fixValue v₀ D` on `ops` makes as many probes as `D` on the translated sequence. -/
theorem seqProbes_fixValue (v₀ : ℕ)
    (D : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w) (ops : List (Dynamic.Op U)) :
    (fixValue v₀ D).seqProbes ops = D.seqProbes (ops.map (Dynamic.Op.fixValue v₀)) :=
  D.seqProbes_comap _ _ ops

/-- After every prefix, `fixValue v₀ D` and `D` have the same memory. -/
theorem runSeq_take_fixValue_snd (v₀ : ℕ)
    (D : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w) (ops : List (Dynamic.Op U))
    (k : ℕ) :
    ((fixValue v₀ D).runSeq (ops.take k)).2 =
      (D.runSeq ((ops.map (Dynamic.Op.fixValue v₀)).take k)).2 := by
  rw [runSeq_fixValue_snd, List.map_take]

/-- After every prefix, `fixValue v₀ D` and `D` have made the same number of probes. -/
theorem seqProbes_take_fixValue (v₀ : ℕ)
    (D : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w) (ops : List (Dynamic.Op U))
    (k : ℕ) :
    (fixValue v₀ D).seqProbes (ops.take k) =
      D.seqProbes ((ops.map (Dynamic.Op.fixValue v₀)).take k) := by
  rw [seqProbes_fixValue, List.map_take]

/-- One abstract step commutes with the translation. -/
private theorem fixValueState_step (v₀ : ℕ) (s : State U) (o : Dynamic.Op U) :
    fixValueState v₀ ((Dynamic.spec U 1 n).stepFn s o).1 =
      ((Dynamic.spec U V n).stepFn (fixValueState v₀ s) (o.fixValue v₀)).1 := by
  cases o with
  | query u => rfl
  | insert u v =>
    funext x
    by_cases hx : x = u
    · subst hx
      simp [fixValueState, Dynamic.Op.fixValue, Dynamic.spec, Dynamic.step,
        StateTransitionSpec.stepFn, StateTransitionSpec.ofFn]
    · simp [fixValueState, Dynamic.Op.fixValue, Dynamic.spec, Dynamic.step,
        StateTransitionSpec.stepFn, StateTransitionSpec.ofFn, Function.update_of_ne hx]
  | delete u =>
    funext x
    by_cases hx : x = u
    · subst hx
      simp [fixValueState, Dynamic.Op.fixValue, Dynamic.spec, Dynamic.step,
        StateTransitionSpec.stepFn, StateTransitionSpec.ofFn]
    · simp [fixValueState, Dynamic.Op.fixValue, Dynamic.spec, Dynamic.step,
        StateTransitionSpec.stepFn, StateTransitionSpec.ofFn, Function.update_of_ne hx]

/-- An admissible membership history (value bound `1`) translates to an admissible key-value
history (value bound `V`) whenever `v₀ < V`. -/
theorem validHistory_map_fixValue {v₀ : ℕ} (hv₀ : v₀ < V) {s : State U}
    {ops : List (Dynamic.Op U)} (hvh : (Dynamic.spec U 1 n).ValidHistory s ops) :
    (Dynamic.spec U V n).ValidHistory (fixValueState v₀ s)
      (ops.map (Dynamic.Op.fixValue v₀)) := by
  induction ops generalizing s with
  | nil => trivial
  | cons o ops ih =>
    rw [List.map_cons]
    refine ⟨?_, ?_⟩
    · cases o with
      | query u => trivial
      | insert u v =>
        have h : ((dom s).card < n ∨ (s u).isSome) ∧ v < 1 := hvh.1
        change ((dom (fixValueState v₀ s)).card < n ∨ (fixValueState v₀ s u).isSome) ∧ v₀ < V
        rw [dom_fixValueState]
        exact ⟨h.1.imp id (by simp [fixValueState]), hv₀⟩
      | delete u => trivial
    · rw [← fixValueState_step]
      exact ih hvh.2

/-- If the key-value scheme `D` is exact on the translated history, started at step `t₀` from
memory `m` and abstract state `fixValueState v₀ s`, then `fixValue v₀ D` is exact on the membership
history from the same memory and abstract state `s`. -/
private theorem runInterval_fixValue_fst_eq (v₀ : ℕ)
    (D : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w) (t₀ : ℕ) (m : Mem cells w)
    {s : State U} (hs : ValuesBounded 1 s) {ops : List (Dynamic.Op U)}
    (hvh : (Dynamic.spec U 1 n).ValidHistory s ops)
    (hD : (D.runInterval t₀ m (ops.map (Dynamic.Op.fixValue v₀))).1 =
      ((Dynamic.spec U V n).run (fixValueState v₀ s) (ops.map (Dynamic.Op.fixValue v₀))).2) :
    ((fixValue v₀ D).runInterval t₀ m ops).1 = ((Dynamic.spec U 1 n).run s ops).2 := by
  induction ops generalizing t₀ m s with
  | nil => rfl
  | cons o ops ih =>
    rw [List.map_cons, IndexedScheme.runInterval_cons] at hD
    change _ = (⟨o.fixValue v₀, ((Dynamic.spec U V n).stepFn (fixValueState v₀ s)
        (o.fixValue v₀)).2⟩ :: ((Dynamic.spec U V n).run
        ((Dynamic.spec U V n).stepFn (fixValueState v₀ s) (o.fixValue v₀)).1
        (ops.map (Dynamic.Op.fixValue v₀))).2 : List (Sigma Dynamic.Op.Result)) at hD
    obtain ⟨hhead, htail⟩ := List.cons.inj hD
    have hres : ((D.step t₀ (o.fixValue v₀)).run m).1 =
        ((Dynamic.spec U V n).stepFn (fixValueState v₀ s) (o.fixValue v₀)).2 :=
      eq_of_heq (Sigma.mk.inj hhead).2
    rw [← fixValueState_step] at htail
    have ih' := ih (t₀ + 1) ((D.step t₀ (o.fixValue v₀)).run m).2
      (Dynamic.valuesBounded_step_of_valid hs hvh.1) hvh.2 htail
    rw [IndexedScheme.runInterval_cons]
    change (⟨o, (((fixValue v₀ D).step t₀ o).run m).1⟩ ::
        ((fixValue v₀ D).runInterval (t₀ + 1) (((fixValue v₀ D).step t₀ o).run m).2 ops).1 :
        List (Sigma Dynamic.Op.Result)) =
      ⟨o, ((Dynamic.spec U 1 n).stepFn s o).2⟩ ::
        ((Dynamic.spec U 1 n).run ((Dynamic.spec U 1 n).stepFn s o).1 ops).2
    have hstep : ((fixValue v₀ D).step t₀ o).run m =
        (o.fixValueResult v₀ ((D.step t₀ (o.fixValue v₀)).run m).1,
          ((D.step t₀ (o.fixValue v₀)).run m).2) := by
      rw [fixValue, IndexedScheme.comap_step, ProbeTree.run_map]
    rw [hstep, ih', hres]
    congr 2
    cases o with
    | query u =>
      change ((s u).map fun _ => v₀).map (fun _ => 0) = s u
      cases hsu : s u with
      | none => rfl
      | some v =>
        have hv : v < 1 := hs u v hsu
        have hv0 : v = 0 := by omega
        simp [hv0]
    | insert u v => rfl
    | delete u => rfl

/-- If the key-value scheme `D` answers the translated history exactly, then `fixValue v₀ D`
answers the membership history exactly. -/
theorem runSeq_fixValue_fst_eq (v₀ : ℕ)
    (D : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w) {ops : List (Dynamic.Op U)}
    (hvh : (Dynamic.spec U 1 n).ValidHistory (empty U) ops)
    (hD : (D.runSeq (ops.map (Dynamic.Op.fixValue v₀))).1 =
      ((Dynamic.spec U V n).run (empty U) (ops.map (Dynamic.Op.fixValue v₀))).2) :
    ((fixValue v₀ D).runSeq ops).1 = ((Dynamic.spec U 1 n).run (empty U) ops).2 :=
  runInterval_fixValue_fst_eq v₀ D 0 D.init (valuesBounded_empty U 1) hvh
    (by rw [fixValueState_empty]; exact hD)

/-- If the key-value scheme `D` is exact on every admissible history of length at most `M` with
value bound `V` (the hypothesis shape of `validHistoriesUpTo U V n M` in
`CslibFrontier.DataStructure.Dictionary.CellProbe.HardDist`), and `v₀ < V`, then `fixValue v₀ D` is
exact on every admissible membership history of length at most `M`. -/
theorem runSeq_fixValue_fst_eq_of_forall {v₀ : ℕ} (hv₀ : v₀ < V) {M : ℕ}
    (D : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w)
    (hcorr : ∀ ops : List (Dynamic.Op U), (Dynamic.spec U V n).ValidHistory (empty U) ops →
      ops.length ≤ M → (D.runSeq ops).1 = ((Dynamic.spec U V n).run (empty U) ops).2)
    {ops : List (Dynamic.Op U)} (hvh : (Dynamic.spec U 1 n).ValidHistory (empty U) ops)
    (hlen : ops.length ≤ M) :
    ((fixValue v₀ D).runSeq ops).1 = ((Dynamic.spec U 1 n).run (empty U) ops).2 := by
  refine runSeq_fixValue_fst_eq (V := V) v₀ D hvh (hcorr _ ?_ ?_)
  · have h := validHistory_map_fixValue (V := V) hv₀ hvh
    rwa [fixValueState_empty] at h
  · rwa [List.length_map]

/-- A history all of whose inserted keys lie in a set `K` of at most `n` keys, with all inserted
values below `V`, is admissible from any state whose keys lie in `K`. Queries and deletions are
unrestricted. -/
theorem validHistory_of_forall_insert_mem {s : State U} {K : Finset (Fin U)}
    (hK : K.card ≤ n) (hs : dom s ⊆ K) {ops : List (Dynamic.Op U)}
    (hops : ∀ u v, Dynamic.Op.insert u v ∈ ops → u ∈ K ∧ v < V) :
    (Dynamic.spec U V n).ValidHistory s ops := by
  induction ops generalizing s with
  | nil => trivial
  | cons o ops ih =>
    have hops' : ∀ u v, Dynamic.Op.insert u v ∈ ops → u ∈ K ∧ v < V :=
      fun u v h => hops u v (List.mem_cons_of_mem _ h)
    cases o with
    | query u => exact ⟨trivial, ih hs hops'⟩
    | insert u v =>
      obtain ⟨huK, hv⟩ := hops u v List.mem_cons_self
      refine ⟨⟨?_, hv⟩, ?_⟩
      · by_cases hu : (s u).isSome
        · exact Or.inr hu
        · refine Or.inl (lt_of_lt_of_le (Finset.card_lt_card ?_) hK)
          refine ⟨hs, fun h => hu ?_⟩
          exact mem_dom_iff_isSome.mp (h huK)
      · refine ih ?_ hops'
        change dom (Function.update s u (some v)) ⊆ K
        rw [dom_insert]
        exact Finset.insert_subset huK hs
    | delete u =>
      refine ⟨trivial, ih ?_ hops'⟩
      change dom (Function.update s u none) ⊆ K
      rw [Dynamic.dom_delete]
      exact (Finset.erase_subset _ _).trans hs

/-- A history from the empty dictionary that inserts at most `n` distinct keys (all inserted keys
lie in a set `K` with `K.card ≤ n`), with all inserted values below `V`, is admissible. The
converse fails: admissibility also allows reusing capacity freed by deletions. -/
theorem validHistory_empty_of_forall_insert_mem {K : Finset (Fin U)} (hK : K.card ≤ n)
    {ops : List (Dynamic.Op U)}
    (hops : ∀ u v, Dynamic.Op.insert u v ∈ ops → u ∈ K ∧ v < V) :
    (Dynamic.spec U V n).ValidHistory (empty U) ops :=
  validHistory_of_forall_insert_mem hK (by simp) hops

/-! ### Concrete witnesses -/

/-- A one-cell scheme in which every operation probes cell `0`. It is not a correct dictionary; it
only exercises the memory and probe accounting. -/
private def oneCell : IndexedScheme (Dynamic.Op 2) Dynamic.Op.Result 1 8 where
  init := zeroMem 1 8
  step _ o :=
    match o with
    | .query _ => do
        let b ← ProbeTree.read 0
        pure (if b = 0 then none else some (b.toNat - 1))
    | .insert _ v => do
        let _ ← ProbeTree.read 0
        ProbeTree.write 0 (BitVec.ofNat 8 (v + 1))
    | .delete _ => ProbeTree.write 0 0

/-- On a six-operation membership history, `fixValue 5 oneCell` makes `8` probes and ends with
cell `0` holding `v₀ + 1 = 6`, whereas `oneCell` on the untranslated history ends with `1`. -/
private example :
    (fixValue 5 oneCell).seqProbes
        [.insert 0 0, .query 0, .delete 0, .query 0, .insert 1 0, .query 1] = 8 ∧
      ((fixValue 5 oneCell).runSeq
        [.insert 0 0, .query 0, .delete 0, .query 0, .insert 1 0, .query 1]).2 0 = 6#8 ∧
      (oneCell.runSeq
        [.insert 0 0, .query 0, .delete 0, .query 0, .insert 1 0, .query 1]).2 0 = 1#8 := by
  decide

/-- Boundary for `validHistory_map_fixValue`: `v₀ < V` is needed, as `v₀ = V` is not admissible. -/
private example :
    ¬ (Dynamic.spec 2 3 2).ValidHistory (empty 2)
      (([.insert 0 0] : List (Dynamic.Op 2)).map (Dynamic.Op.fixValue 3)) := by
  rintro ⟨⟨-, h⟩, -⟩
  exact absurd h (by decide)

/-- Boundary for `validHistory_empty_of_forall_insert_mem`: with capacity `1`, inserting two
distinct keys is not admissible. -/
private example :
    ¬ (Dynamic.spec 2 8 1).ValidHistory (empty 2) [.insert 0 3, .insert 1 5] := by
  rintro ⟨-, ⟨h | h, -⟩, -⟩
  · revert h; decide
  · revert h; decide

/-- The converse of `validHistory_empty_of_forall_insert_mem` fails: capacity freed by a deletion
can be reused by another key, so two distinct keys are inserted under capacity `1`. -/
private example :
    (Dynamic.spec 2 8 1).ValidHistory (empty 2) [.insert 0 3, .delete 0, .insert 1 3] := by
  refine ⟨⟨Or.inl (by decide), by decide⟩, trivial, ⟨Or.inl ?_, by decide⟩, trivial⟩
  decide

end CellProbe

end Cslib.DataStructure.Dictionary
