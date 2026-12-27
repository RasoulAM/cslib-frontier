/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeBundle
import CslibFrontier.Foundations.Data.Fin.SigmaFinEquiv

/-!
# Shapes and leaves of local data, and matching bundles

Local data (`Recipe.LocalData`) is a tree whose leaves are stage data and identity stages. This
file compares the local data of two bundles of one construction, for instance at two selections
of one history.

* The skeleton `Recipe.LocalData.skel` forgets the stage data of the leaves and the received
  widths of identity leaves.
* The leaf at a path (`Recipe.LocalData.leafAt`): the inner stage of a rekeyed stage and the
  upper stage of an append are child `0`, and lower stage `i` of an append is child `i + 1`.
* Two bundles with the same address and owner types match (`Recipe.Bundle.Match`) when their
  skeletons agree and their orders agree as numbers.

Matching is preserved by `Bundle.identity`, `Bundle.rekey`, `Bundle.append` and `Bundle.ofHEq`.
The transport lemmas `Recipe.Bundle.Match.ofHEq_left` and `Recipe.Bundle.Match.ofHEq_right` give
the matches of a transported bundle from those of the bundle at every scalar bank.

## Main definitions

* `Recipe.LocalData.skel`, `Recipe.LocalData.leafAt`: the skeleton and the leaves.
* `Recipe.LocalData.IsLeaf`: stage-data and identity leaves.
* `Recipe.Bundle.Match`: matching bundles.

## Main results

* `Recipe.LocalData.IsLeaf.leafAt_eq_some_iff`: the only leaf of a leaf is itself, at the empty
  path.
* `Recipe.Bundle.Match.append`: appended bundles of matching bundles match.
* `Recipe.Bundle.owner_of_leafAt_append`, `Recipe.Bundle.leafAt_rekey_leaf`: a leaf at lower
  stage `i` of an appended bundle is a leaf of the lower bundle of the owner with number `i`, and
  the only leaf of a rekeyed leaf is the leaf itself.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open PreparedContraction LocalRecipe

/-! ### Skeletons -/

mutual

/-- The skeleton of local data: blank stage data, identity leaves without received width, and
the same routes. -/
def LocalData.skel : LocalData → LocalData
  | .shrink _ => .shrink ⟨0, [], [], []⟩
  | .refresh _ => .refresh ⟨0, [], [], []⟩
  | .identity fields _ => .identity fields 0
  | .rekey data route => .rekey data.skel route
  | .append upper lower route => .append upper.skel (LocalData.skelList lower) route

/-- The skeletons of a list of local data. -/
def LocalData.skelList : List LocalData → List LocalData
  | [] => []
  | data :: rest => data.skel :: LocalData.skelList rest

end

/-- The skeletons of a list are its pointwise skeletons. -/
private theorem LocalData.skelList_eq_map (l : List LocalData) :
    LocalData.skelList l = l.map skel := by
  induction l with
  | nil => rfl
  | cons d l ih => simp [LocalData.skelList, ih]

/-- The skeletons of `List.ofFn f` are the skeletons of the values of `f`. -/
private theorem LocalData.skelList_ofFn {n : ℕ} (f : Fin n → LocalData) :
    LocalData.skelList (List.ofFn f) = List.ofFn fun i => (f i).skel := by
  rw [skelList_eq_map, List.map_ofFn]
  rfl

/-- Taking skeletons keeps the length of a list. -/
theorem LocalData.length_skelList (l : List LocalData) :
    (LocalData.skelList l).length = l.length := by
  simp [skelList_eq_map]

/-! ### Leaves -/

mutual

/-- The leaf at a path: child `0` of a rekeyed stage is its inner stage, child `0` of an append
is its upper stage, and child `i + 1` of an append is its lower stage `i`. -/
def LocalData.leafAt : LocalData → List ℕ → Option LocalData
  | .shrink data, [] => some (.shrink data)
  | .refresh data, [] => some (.refresh data)
  | .identity fields width, [] => some (.identity fields width)
  | .shrink _, _ :: _ => none
  | .refresh _, _ :: _ => none
  | .identity _ _, _ :: _ => none
  | .rekey _ _, [] => none
  | .rekey data _, 0 :: p => data.leafAt p
  | .rekey _ _, (_ + 1) :: _ => none
  | .append _ _ _, [] => none
  | .append upper _ _, 0 :: p => upper.leafAt p
  | .append _ lower _, (i + 1) :: p => LocalData.leafAtList lower i p

/-- The leaf at a path of lower stage `i` of a list. -/
def LocalData.leafAtList : List LocalData → ℕ → List ℕ → Option LocalData
  | [], _, _ => none
  | data :: _, 0, p => data.leafAt p
  | _ :: rest, i + 1, p => LocalData.leafAtList rest i p

end

/-- The leaf at a path of lower stage `i` is the leaf of entry `i`. -/
private theorem LocalData.leafAtList_eq (l : List LocalData) (i : ℕ) (p : List ℕ) :
    LocalData.leafAtList l i p = (l[i]?).bind (·.leafAt p) := by
  induction l generalizing i with
  | nil => rfl
  | cons d l ih =>
    rcases i with _ | i
    · rfl
    · simp [LocalData.leafAtList, ih]

/-- The leaf at a path of lower stage `i` of `List.ofFn f` is the leaf of `f i`. -/
theorem LocalData.leafAtList_ofFn {n : ℕ} (f : Fin n → LocalData) (i : ℕ) (p : List ℕ) :
    LocalData.leafAtList (List.ofFn f) i p =
      if h : i < n then (f ⟨i, h⟩).leafAt p else none := by
  rw [leafAtList_eq]; split_ifs with h <;> simp [h]

/-- A leaf is a stage-data or identity leaf. -/
def LocalData.IsLeaf : LocalData → Prop
  | .shrink _ => True
  | .refresh _ => True
  | .identity _ _ => True
  | _ => False

/-- The only leaf of a leaf is itself, at the empty path. -/
theorem LocalData.IsLeaf.leafAt_eq_some_iff {d : LocalData} (hd : d.IsLeaf) {p : List ℕ}
    {ℓ : LocalData} : d.leafAt p = some ℓ ↔ p = [] ∧ ℓ = d := by
  cases d <;> simp only [IsLeaf] at hd <;> cases p <;> simp [leafAt, eq_comm]

/-! ### Matching bundles -/

section Match

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W}
  {N N' : WidthNetwork src dst K} {M M' : WidthNetwork src' dst' K} {place : V → W}
  {A : W → Type} {k : ℕ} {scalar : Fin k → K}

/-- **Two bundles match** when their skeletons agree and their address and owner orders agree
as numbers. -/
structure Bundle.Match {eval : PreparedContraction N M place A}
    {eval' : PreparedContraction N' M' place A} {v : W} {bank : eval.ScalarBank v scalar}
    {bank' : eval'.ScalarBank v scalar}
    {recOf : ((e : F) → BitString (M.width e)) → List Bool}
    {recOf' : ((e : F) → BitString (M'.width e)) → List Bool}
    {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    {lowerRec' : {u : V // place u = v} → ((e : E) → BitString (N'.width e)) → List Bool}
    (b : Bundle eval v bank recOf lowerRec) (b' : Bundle eval' v bank' recOf' lowerRec') : Prop
    where
  /-- The skeletons agree. -/
  skel : b.data.skel = b'.data.skel
  /-- The address orders agree as numbers. -/
  order : ∀ a, (b.order a : ℕ) = b'.order a
  /-- The owner orders agree as numbers. -/
  owners : ∀ u, (b.owners u : ℕ) = b'.owners u

variable {eval : PreparedContraction N M place A} {eval' : PreparedContraction N' M' place A}
  {v : W} {bank : eval.ScalarBank v scalar} {bank' : eval'.ScalarBank v scalar}
  {recOf : ((e : F) → BitString (M.width e)) → List Bool}
  {recOf' : ((e : F) → BitString (M'.width e)) → List Bool}
  {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
  {lowerRec' : {u : V // place u = v} → ((e : E) → BitString (N'.width e)) → List Bool}

/-- Bundles at one position have as many owners: both count the owners of the position. -/
theorem Bundle.oldOut_length_eq (b : Bundle eval v bank recOf lowerRec)
    (b' : Bundle eval' v bank' recOf' lowerRec') :
    b.data.recipe.oldOut.length = b'.data.recipe.oldOut.length :=
  Fin.equiv_iff_eq.mp ⟨b.owners.symm.trans b'.owners⟩

/-- Bundles at one position have as many fields: both count the addresses of the position. -/
theorem Bundle.fields_length_eq (b : Bundle eval v bank recOf lowerRec)
    (b' : Bundle eval' v bank' recOf' lowerRec') :
    b.data.recipe.fields.length = b'.data.recipe.fields.length :=
  Fin.equiv_iff_eq.mp ⟨b.order.symm.trans b'.order⟩

namespace Bundle.Match

variable {b : Bundle eval v bank recOf lowerRec} {b' : Bundle eval' v bank' recOf' lowerRec'}

/-- Matching is symmetric. -/
theorem symm (h : Match b b') : Match b' b :=
  ⟨h.skel.symm, fun a => (h.order a).symm, fun u => (h.owners u).symm⟩

/-- Matching bundles number their owners alike. -/
theorem owners_symm (h : Match b b') (i : ℕ) (hi : i < b.data.recipe.oldOut.length)
    (hi' : i < b'.data.recipe.oldOut.length) : b.owners.symm ⟨i, hi⟩ = b'.owners.symm ⟨i, hi'⟩ :=
  b'.owners.injective (Fin.ext (by rw [← h.owners, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]))

/-- Matching bundles number their addresses alike. -/
theorem order_symm (h : Match b b') (i : ℕ) (hi : i < b.data.recipe.fields.length)
    (hi' : i < b'.data.recipe.fields.length) : b.order.symm ⟨i, hi⟩ = b'.order.symm ⟨i, hi'⟩ :=
  b'.order.injective (Fin.ext (by rw [← h.order, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]))

/-- Matching bundles choose alike by owner number: a value computed from the owner with number
`i`, or `d` when there is none, is the same for both. -/
theorem dite_owners_eq (h : Match b b') {Q : Sort*} (f : {u : V // place u = v} → Q) (d : Q)
    (i : ℕ) :
    (if hi : i < b.data.recipe.oldOut.length then f (b.owners.symm ⟨i, hi⟩) else d) =
      if hi : i < b'.data.recipe.oldOut.length then f (b'.owners.symm ⟨i, hi⟩) else d := by
  have hlen := Bundle.oldOut_length_eq b b'
  by_cases hi : i < b.data.recipe.oldOut.length
  · rw [dite_eq_left hi, dite_eq_left (hi.trans_eq hlen), h.owners_symm i hi (hi.trans_eq hlen)]
  · rw [dite_eq_right hi, dite_eq_right fun h' => hi (h'.trans_eq hlen.symm)]

end Bundle.Match

/-- Identity bundles with the same address order match. -/
theorem Bundle.Match.identity (A : V → Type) (v : V)
    {bank : (PreparedContraction.identity N A).ScalarBank v scalar}
    {bank' : (PreparedContraction.identity N' A).ScalarBank v scalar}
    {recOf : ((e : E) → BitString (N.width e)) → List Bool}
    {recOf' : ((e : E) → BitString (N'.width e)) → List Bool}
    {lowerRec : {u : V // id u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    {lowerRec' : {u : V // id u = v} → ((e : E) → BitString (N'.width e)) → List Bool}
    {fields width width' : ℕ} (order : A v ≃ Fin fields)
    (hlen : ∀ bits, (recOf bits).length = width) (hlen' : ∀ bits, (recOf' bits).length = width')
    (hrec : ∀ u bits, lowerRec u bits = recOf bits)
    (hrec' : ∀ u bits, lowerRec' u bits = recOf' bits) :
    Bundle.Match (Bundle.identity A v bank order hlen hrec)
      (Bundle.identity A v bank' order hlen' hrec') :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- Rekeyed bundles of matching bundles, with the same new address order, match. -/
theorem Bundle.Match.rekey {A' : W → Type} (key : ∀ v, A v → A' v)
    (decode : ∀ v, A' v → Option (A v)) {bank : (eval.rekey key decode).ScalarBank v scalar}
    {bank' : (eval'.rekey key decode).ScalarBank v scalar} {c : ℕ} (order' : A' v ≃ Fin c)
    {inner : Bundle eval v bank.unrekey recOf lowerRec}
    {inner' : Bundle eval' v bank'.unrekey recOf' lowerRec'} (h : Bundle.Match inner inner') :
    Bundle.Match (Bundle.rekey key decode order' inner) (Bundle.rekey key decode order' inner') :=
  ⟨by simp only [Bundle.rekey, LocalData.skel, h.skel, h.order], fun _ => rfl, h.owners⟩

/-- The only leaf of a rekeyed leaf bundle is the leaf itself. -/
theorem Bundle.leafAt_rekey_leaf {A' : W → Type} {key : ∀ v, A v → A' v}
    {decode : ∀ v, A' v → Option (A v)} {bank : (eval.rekey key decode).ScalarBank v scalar}
    {c : ℕ} {order' : A' v ≃ Fin c} {inner : Bundle eval v bank.unrekey recOf lowerRec}
    {p : List ℕ} {ℓ : LocalData}
    (h : (Bundle.rekey key decode order' inner).data.leafAt p = some ℓ)
    (hd : inner.data.IsLeaf) : ℓ = inner.data := by
  rcases p with _ | ⟨_ | _, p⟩
  · cases h
  · exact (hd.leafAt_eq_some_iff.mp h).2
  · cases h

/-- **Transported bundles.** A bundle transported across an equality of output networks has the
data and the orders of the bundle at some scalar bank. -/
theorem Bundle.ofHEq_spec {M'' : WidthNetwork src' dst' K} (hM : M = M'')
    {eval₀ : PreparedContraction N M place A} {eval'' : PreparedContraction N M'' place A}
    (he : HEq eval₀ eval'') {v : W} {bank'' : eval''.ScalarBank v scalar}
    (recOf : ∀ w : F → ℕ, ((e : F) → BitString (w e)) → List Bool)
    {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    (b : ∀ bank : eval₀.ScalarBank v scalar, Bundle eval₀ v bank (recOf M.width) lowerRec) :
    ∃ bank, (Bundle.ofHEq hM he recOf b (bank' := bank'')).data = (b bank).data ∧
      (∀ a, ((Bundle.ofHEq hM he recOf b (bank' := bank'')).order a : ℕ) = (b bank).order a) ∧
      ∀ u, ((Bundle.ofHEq hM he recOf b (bank' := bank'')).owners u : ℕ) = (b bank).owners u := by
  subst hM
  cases he
  exact ⟨bank'', rfl, fun _ => rfl, fun _ => rfl⟩

section OfHEq

variable {M'' : WidthNetwork src' dst' K} (hM : M = M'')
  {eval₀ : PreparedContraction N M place A} {eval'' : PreparedContraction N M'' place A}
  (he : HEq eval₀ eval'') {bank'' : eval''.ScalarBank v scalar}
  (recOf₀ : ∀ w : F → ℕ, ((e : F) → BitString (w e)) → List Bool)
  {lowerRec₀ : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
  (b₀ : ∀ bank : eval₀.ScalarBank v scalar, Bundle eval₀ v bank (recOf₀ M.width) lowerRec₀)

/-- A transported bundle matches a bundle matched by the bundle at every scalar bank. -/
theorem Bundle.Match.ofHEq_left {X : Bundle eval' v bank' recOf' lowerRec'}
    (h : ∀ bank, Bundle.Match (b₀ bank) X) :
    Bundle.Match (Bundle.ofHEq hM he recOf₀ b₀ (bank' := bank'')) X := by
  obtain ⟨bank, hd, ho, hw⟩ := Bundle.ofHEq_spec hM he recOf₀ b₀ (bank'' := bank'')
  exact ⟨hd ▸ (h bank).skel, fun a => (ho a).trans ((h bank).order a),
    fun u => (hw u).trans ((h bank).owners u)⟩

/-- A bundle matching the bundle at every scalar bank matches the transported bundle. -/
theorem Bundle.Match.ofHEq_right {X : Bundle eval' v bank' recOf' lowerRec'}
    (h : ∀ bank, Bundle.Match X (b₀ bank)) :
    Bundle.Match X (Bundle.ofHEq hM he recOf₀ b₀ (bank' := bank'')) :=
  (Bundle.Match.ofHEq_left hM he recOf₀ b₀ fun bank => (h bank).symm).symm

end OfHEq

end Match

/-! ### Matching appended bundles -/

section Append

variable {V E W F U H K : Type} [Finite V] [Finite W] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W} {src'' dst'' : H → U}
  {N N' : WidthNetwork src dst K} {M M' : WidthNetwork src' dst' K}
  {T T' : WidthNetwork src'' dst'' K} {first : V → W} {last : W → U}
  {A : W → Type} {B : U → Type} {k : ℕ} {scalar : Fin k → K}
  {a : PreparedContraction N M first A} {b : PreparedContraction M T last B}
  {a' : PreparedContraction N' M' first A} {b' : PreparedContraction M' T' last B}
  {earlierKey : ∀ v (mid : {z // last z = v}), A mid.val → B v}
  {decode : ∀ v, B v → Option ((mid : {z // last z = v}) × A mid.val)} {v : U}
  {recOf : ((e : H) → BitString (T.width e)) → List Bool}
  {recOf' : ((e : H) → BitString (T'.width e)) → List Bool}
  {lowerB : {z // last z = v} → ((e : F) → BitString (M.width e)) → List Bool}
  {lowerB' : {z // last z = v} → ((e : F) → BitString (M'.width e)) → List Bool}
  {lowerA : ∀ mid : {z // last z = v}, {u : V // first u = mid.val} →
    ((e : E) → BitString (N.width e)) → List Bool}
  {lowerA' : ∀ mid : {z // last z = v}, {u : V // first u = mid.val} →
    ((e : E) → BitString (N'.width e)) → List Bool}
  (bank : (a.append b earlierKey decode).ScalarBank v scalar)
  (bank' : (a'.append b' earlierKey decode).ScalarBank v scalar)
  {ub : Bundle b v bank.upper recOf lowerB} {ub' : Bundle b' v bank'.upper recOf' lowerB'}
  {lb : ∀ mid, Bundle a mid.val (bank.lower mid) (lowerB mid) (lowerA mid)}
  {lb' : ∀ mid, Bundle a' mid.val (bank'.lower mid) (lowerB' mid) (lowerA' mid)}

/-- **Appended bundles of matching bundles match.** -/
theorem Bundle.Match.append (hu : Bundle.Match ub ub')
    (hl : ∀ mid, Bundle.Match (lb mid) (lb' mid)) :
    Bundle.Match (Bundle.append bank ub lb) (Bundle.append bank' ub' lb') := by
  have hlen := Bundle.oldOut_length_eq ub ub'
  have hmid (i : ℕ) (hi : i < ub.data.recipe.oldOut.length)
      (hi' : i < ub'.data.recipe.oldOut.length) :
      ub.owners.symm ⟨i, hi⟩ = ub'.owners.symm ⟨i, hi'⟩ := hu.owners_symm i hi hi'
  have hcount (i : ℕ) (hi : i < ub.data.recipe.oldOut.length) :
      Bundle.lowerCounts bank ub lb ⟨i, hi⟩ = Bundle.lowerCounts bank' ub' lb' ⟨i, hlen ▸ hi⟩ := by
    rw [Bundle.lowerCounts_eq, Bundle.lowerCounts_eq, hmid i hi (hlen ▸ hi)]
    exact Bundle.oldOut_length_eq _ _
  refine ⟨?_, fun _ => ?_, fun u => ?_⟩
  · change LocalData.append ub.data.skel (LocalData.skelList (Bundle.lowers bank ub lb))
      (Bundle.appendRoute bank ub lb) = LocalData.append ub'.data.skel
      (LocalData.skelList (Bundle.lowers bank' ub' lb')) (Bundle.appendRoute bank' ub' lb')
    rw [hu.skel]
    congr 1
    · unfold Bundle.lowers
      rw [LocalData.skelList_ofFn, LocalData.skelList_ofFn, List.ofFn_congr hlen]
      exact congrArg List.ofFn (funext fun i =>
        (congrArg (fun x => (lb x).data.skel) (hmid i (Fin.cast hlen.symm i).isLt i.isLt)).trans
          (hl _).skel)
    · have hfields := Bundle.fields_length_eq ub' ub
      refine (Route.ofOrders_eq _ _ _ _ _ hfields hlen.symm
        (fun i => (hcount i (Fin.cast hlen.symm i).isLt).symm) fun i => ?_).symm
      rw [show ub.order.symm (Fin.cast hfields i) = ub'.order.symm i from
        hu.order_symm i (Fin.cast hfields i).isLt i.isLt]
      cases decode v (ub'.order.symm i) with
      | none => rfl
      | some p => simp [hu.owners, (hl p.1).order]
  · exact hu.order _
  · simp only [Bundle.append, Bundle.appendOwners]
    exact ForMathlib.finSigmaFinEquiv_congr hlen hcount _ _ _ _ (hu.owners _) ((hl _).owners _)

variable {bank} in
/-- A leaf at child `i + 1` of an appended bundle is a leaf of the lower bundle of the owner with
number `i`. -/
theorem Bundle.owner_of_leafAt_append {i : ℕ} {p : List ℕ} {ℓ : LocalData}
    (h : (Bundle.append bank ub lb).data.leafAt ((i + 1) :: p) = some ℓ) :
    ∃ mid, i = (ub.owners mid).val ∧ (lb mid).data.leafAt p = some ℓ := by
  change LocalData.leafAtList (List.ofFn fun idx => (lb (ub.owners.symm idx)).data) i p = _ at h
  rw [LocalData.leafAtList_ofFn] at h
  split_ifs at h with hi
  exact ⟨ub.owners.symm ⟨i, hi⟩, by rw [Equiv.apply_symm_apply], h⟩

end Append

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
