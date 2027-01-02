/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelsDeletion
import CslibFrontier.Computability.Languages.Code.ChannelsDeletionPChannel
import CslibFrontier.Computability.Languages.Code.WordSchemaFlatten
import CslibFrontier.Foundations.Data.OmegaSequence.Flatten
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# SID channels

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §4, p. 534] describe, informally,
the *SID channels*: for `m ∈ ℕ₀` and `l ∈ ℕ` with `m < l`, the channel makes at most `m` errors
of a given kind in any `l` consecutive message symbols, the errors being substitutions,
insertions between message symbols, or deletions; the bound may be on the total number of
errors of several kinds or on each kind separately, and several such bounds may be combined.
The formal syntax and semantics are in their reference [59], which we have not consulted. The
formalization below is our own reading of p. 534, in the style of the deletion channel
`Channel.deletion` (which it contains, `Channel.deletion_eq_sid`):

* An error pattern `e : SIDPattern α` assigns to every input position `k` an `SIDEdit`: the
  word inserted before the symbol at position `k` (at `k = |w|`: after the end of a finite word
  `w`), whether that symbol is deleted, and the symbol substituted for it, if any.
  `SIDPattern.edit` applies a pattern to a finite or right-infinite word schema.
* An `SIDBound` `(K, m, l)` bounds by `m` the number of errors with kinds in `K` in any `l`
  consecutive positions (`IsWindowedSum`); an inserted word counts with its length. Windows
  range over all positions, also beyond the ends of the word, as for `δ(m, l)`.
* `Channel.sid bs` applies any pattern that respects every bound in the list `bs` and makes no
  error of a kind that no bound mentions (`SIDPattern.IsAdmissible`); as on p. 524, the output
  may be received at any time. `Channel.insertion`, `Channel.substitution` are the one-kind
  channels; `Channel.deletion_eq_sid` identifies `δ(m, l)` with `sid [({del}, m, l)]`.

## Main results

* `Channel.isPChannel_sid`: **[JurgensenKonstantinidis1997, Theorem 4.1]** on finite and
  right-infinite word schemata (so for messages with `η ∈ {*, ω}`): every SID channel whose
  bounds satisfy `m < l`, as the chapter requires on p. 534, is a P-channel. Our own proof; the
  chapter cites [59].
* `Channel.isPChannel_sid_iff`: original refinement: `sid bs` is a P-channel exactly when
  deletions are forbidden or bounded by some `(K, m, l)` with `del ∈ K` and `m < l`; only `𝒫₀`
  can fail, and only through deletions.
* `Channel.mem_outputs_sid_fig31`: the transmission of Fig. 3.1 (p. 525) is possible on the
  channel that inserts or deletes at most one symbol in any three consecutive symbols.
* `Channel.not_mem_outputs_substitution_zeroZero`, `Channel.not_mem_outputs_insertion_zero`:
  negative checks: `11` is not an output of `substitution 1 2` on `00`, and `000` is not an
  output of `insertion 1 2` on `0`.

`ChannelsSIDCorrecting` proves Theorem 4.2 (p. 535) for SID channels that only substitute, and
`ChannelsSIDDecide` for all SID channels.
-/

@[expose] public section

namespace Cslib.Language

open Cslib.ωSequence

variable {α : Type*}

/-- The kinds of errors of an SID channel: substitutions, insertions, deletions. -/
inductive SIDKind where
  | sub
  | ins
  | del
  deriving DecidableEq

/-- An error bound `(K, m, l)` of an SID channel: in any `l` consecutive message symbols there
are at most `m` errors whose kinds are in `K`. -/
structure SIDBound where
  /-- The kinds of errors counted. -/
  kinds : Finset SIDKind
  /-- The maximal number of errors in a window. -/
  m : ℕ
  /-- The length of a window. -/
  l : ℕ

/-- The errors an SID channel makes at one input position: the word inserted before the symbol
at that position, whether the symbol is deleted, and the symbol substituted for it, if any. -/
structure SIDEdit (α : Type*) where
  /-- The word inserted before the symbol. -/
  ins : List α := []
  /-- Whether the symbol is deleted. -/
  del : Bool := false
  /-- The symbol substituted for the symbol, if any. -/
  sub : Option α := none

namespace SIDEdit

instance : Inhabited (SIDEdit α) := ⟨{}⟩

@[simp]
theorem ins_default : (default : SIDEdit α).ins = [] := rfl

@[simp]
theorem del_default : (default : SIDEdit α).del = false := rfl

@[simp]
theorem sub_default : (default : SIDEdit α).sub = none := rfl

/-- The output for the input symbol `a`. -/
def apply (x : SIDEdit α) (a : α) : List α :=
  x.ins ++ if x.del then [] else [x.sub.getD a]

@[simp]
theorem apply_default (a : α) : (default : SIDEdit α).apply a = [a] := rfl

/-- The number of errors with kinds in `K`; an inserted word counts with its length. -/
def count (x : SIDEdit α) (K : Finset SIDKind) : ℕ :=
  (if SIDKind.ins ∈ K then x.ins.length else 0) + (if SIDKind.del ∈ K ∧ x.del then 1 else 0) +
    if SIDKind.sub ∈ K ∧ x.sub.isSome then 1 else 0

/-- `x` makes at most the errors of `y`. -/
def Le (x y : SIDEdit α) : Prop :=
  x.ins.length ≤ y.ins.length ∧ (x.del → y.del) ∧ (x.sub.isSome → y.sub.isSome)

theorem count_le_count {x y : SIDEdit α} (h : x.Le y) (K : Finset SIDKind) :
    x.count K ≤ y.count K := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  unfold count
  have : (if SIDKind.ins ∈ K then x.ins.length else 0) ≤
      if SIDKind.ins ∈ K then y.ins.length else 0 := by split_ifs <;> omega
  have : (if SIDKind.del ∈ K ∧ x.del then 1 else 0) ≤
      if SIDKind.del ∈ K ∧ y.del then 1 else 0 := by
    split_ifs with ha hb <;> simp_all
  have : (if SIDKind.sub ∈ K ∧ x.sub.isSome then 1 else 0) ≤
      if SIDKind.sub ∈ K ∧ y.sub.isSome then 1 else 0 := by
    split_ifs with ha hb <;> simp_all
  omega

theorem le_refl (x : SIDEdit α) : x.Le x := ⟨le_rfl, id, id⟩

theorem default_le (x : SIDEdit α) : (default : SIDEdit α).Le x :=
  ⟨Nat.zero_le _, by simp [default], by simp [default]⟩

@[simp]
theorem count_default (K : Finset SIDKind) : (default : SIDEdit α).count K = 0 := by
  simp [count, default]

end SIDEdit

/-- Every `l` consecutive positions carry weight at most `m`. -/
def IsWindowedSum (m l : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ a : ℕ, ∑ k ∈ Finset.Ico a (a + l), c k ≤ m

theorem IsWindowedSum.mono {m l : ℕ} {c c' : ℕ → ℕ} (h : IsWindowedSum m l c)
    (hc : ∀ k, c' k ≤ c k) : IsWindowedSum m l c' :=
  fun a => (Finset.sum_le_sum fun k _ => hc k).trans (h a)

theorem IsWindowedSum.comp_add {m l : ℕ} {c : ℕ → ℕ} (h : IsWindowedSum m l c) (o : ℕ) :
    IsWindowedSum m l fun k => c (k + o) := fun a => by
  rw [Finset.sum_Ico_add' c a (a + l) o, show a + l + o = a + o + l by omega]
  exact h (a + o)

/-- Shifting the weights to the right by `o`, with weight `0` on the first `o` positions. -/
theorem IsWindowedSum.shiftRight {m l : ℕ} {c : ℕ → ℕ} (h : IsWindowedSum m l c) (o : ℕ) :
    IsWindowedSum m l fun k => if k < o then 0 else c (k - o) := fun a => by
  have hzero : ∑ k ∈ Finset.Ico a (a + l), (if k < o then 0 else c (k - o)) =
      ∑ k ∈ Finset.Ico (max a o) (max a o + (a + l - max a o)),
        (if k < o then 0 else c (k - o)) := by
    rcases le_total (a + l) (max a o) with h' | h'
    · rw [show a + l - max a o = 0 by omega, Nat.add_zero, Finset.Ico_self, Finset.sum_empty]
      exact Finset.sum_eq_zero fun k hk => by simp at hk; simp; omega
    · rw [show max a o + (a + l - max a o) = a + l by omega]
      refine (Finset.sum_subset (Finset.Ico_subset_Ico (le_max_left _ _) le_rfl)
        fun k hk hk' => ?_).symm
      simp only [Finset.mem_Ico, not_and, not_lt] at hk hk'
      simp only [ite_eq_left_iff, not_lt]
      intro hko
      exact absurd (hk' (by omega)) (by omega)
  obtain ⟨b, hb⟩ : ∃ b, max a o = b + o := ⟨max a o - o, by omega⟩
  rw [hzero, hb, show b + o + (a + l - (b + o)) = b + (a + l - (b + o)) + o by omega,
    ← Finset.sum_Ico_add']
  simp only [show ∀ x, ¬x + o < o from fun x => by omega, ite_false, Nat.add_sub_cancel]
  exact (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl (by omega))).trans (h b)

/-- An error pattern of an SID channel: the errors at each input position. -/
abbrev SIDPattern (α : Type*) := ℕ → SIDEdit α

namespace SIDPattern

/-- Applies the pattern `e` to a finite word whose first symbol is at position `0`, without the
word inserted after its end. -/
def editList : SIDPattern α → List α → List α
  | _, [] => []
  | e, a :: w => (e 0).apply a ++ editList (fun k => e (k + 1)) w

/-- Applies the pattern `e` to a word schema. A finite word also receives the word inserted
after its end; on a right-infinite word the result is finite when all symbols from some
position on are deleted and no symbols are inserted there. -/
noncomputable def edit [Inhabited α] (e : SIDPattern α) : WordSchema α → WordSchema α
  | .fin w => .fin (e.editList w ++ (e w.length).ins)
  | .inf s => WordSchema.flatten (.inf ⟨fun k => (e k).apply (s k)⟩)

/-- `e` respects the bound `b`. -/
def Admits (e : SIDPattern α) (b : SIDBound) : Prop :=
  IsWindowedSum b.m b.l fun k => (e k).count b.kinds

/-- `e` respects every bound in `bs` and makes no error of a kind that no bound of `bs`
mentions (the bound `({κ}, 0, 1)` forbids errors of kind `κ`). -/
def IsAdmissible (bs : List SIDBound) (e : SIDPattern α) : Prop :=
  (∀ b ∈ bs, e.Admits b) ∧ ∀ κ : SIDKind, (∀ b ∈ bs, κ ∉ b.kinds) → e.Admits ⟨{κ}, 0, 1⟩

theorem editList_append (e : SIDPattern α) (u w : List α) :
    e.editList (u ++ w) = e.editList u ++ editList (fun k => e (k + u.length)) w := by
  induction u generalizing e with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append, editList, ih, List.append_assoc, List.length_cons]
    congr 3

theorem editList_congr {e e' : SIDPattern α} :
    ∀ {w : List α}, (∀ k < w.length, e k = e' k) → e.editList w = e'.editList w
  | [], _ => rfl
  | a :: w, h => by
    simp only [editList]
    rw [h 0 (by simp), editList_congr fun k hk => h (k + 1) (by simp; omega)]

theorem editList_default : ∀ w : List α, editList (fun _ => default) w = w
  | [] => rfl
  | a :: w => by simp [editList, editList_default w]

/-- The prefixes of the outputs for the symbols of a right-infinite word. -/
theorem flatten_take_apply (e : SIDPattern α) (s : ωSequence α) (N : ℕ) :
    ((⟨fun k => (e k).apply (s k)⟩ : ωSequence (List α)).take N).flatten =
      e.editList (s.take N) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [take_succ', take_succ', List.flatten_append, ih, editList_append, length_take]
    simp [editList]

theorem edit_default [Inhabited α] (y : WordSchema α) : edit (fun _ => default) y = y := by
  cases y with
  | fin w => simp [edit, editList_default]
  | inf s =>
    change WordSchema.flatten (.inf (s.map fun a => [a])) = _
    rw [WordSchema.flatten_inf_of_forall_ne_nil (by simp [get_map]), flatten_map_singleton]

/-! ### Admissible patterns -/

theorem Admits.of_le {e e' : SIDPattern α} {b : SIDBound} (h : e.Admits b)
    (hle : ∀ k, (e' k).Le (e k)) : e'.Admits b :=
  IsWindowedSum.mono h fun k => SIDEdit.count_le_count (hle k) _

theorem IsAdmissible.of_le {bs : List SIDBound} {e e' : SIDPattern α} (h : e.IsAdmissible bs)
    (hle : ∀ k, (e' k).Le (e k)) : e'.IsAdmissible bs :=
  ⟨fun b hb => (h.1 b hb).of_le hle, fun κ hκ => (h.2 κ hκ).of_le hle⟩

theorem IsAdmissible.comp_add {bs : List SIDBound} {e : SIDPattern α} (h : e.IsAdmissible bs)
    (o : ℕ) : IsAdmissible bs fun k => e (k + o) :=
  ⟨fun b hb => (h.1 b hb).comp_add o, fun κ hκ => (h.2 κ hκ).comp_add o⟩

/-- The pattern `e` shifted to the right by `o`, with no errors on the first `o` positions. -/
def shiftRight (o : ℕ) (e : SIDPattern α) : SIDPattern α :=
  fun k => if k < o then default else e (k - o)

theorem IsAdmissible.shiftRight {bs : List SIDBound} {e : SIDPattern α}
    (h : e.IsAdmissible bs) (o : ℕ) : (e.shiftRight o).IsAdmissible bs := by
  have key : ∀ b : SIDBound, e.Admits b → (e.shiftRight o).Admits b := fun b hb =>
    (IsWindowedSum.shiftRight hb o).mono fun k => by
      unfold SIDPattern.shiftRight
      split_ifs <;> simp
  exact ⟨fun b hb => key b (h.1 b hb), fun κ hκ => key _ (h.2 κ hκ)⟩

theorem isAdmissible_default (bs : List SIDBound) :
    IsAdmissible bs (fun _ => (default : SIDEdit α)) :=
  ⟨fun _ _ a => by simp, fun _ _ a => by simp⟩

/-- `e` up to position `n`, keeping at position `n` only the inserted word. -/
def truncate (n : ℕ) (e : SIDPattern α) : SIDPattern α :=
  fun k => if k < n then e k else if k = n then { ins := (e n).ins } else default

/-- `e` before position `n`, with no errors from position `n` on. -/
def cut (n : ℕ) (e : SIDPattern α) : SIDPattern α :=
  fun k => if k < n then e k else default

theorem truncate_le (n : ℕ) (e : SIDPattern α) (k : ℕ) : (e.truncate n k).Le (e k) := by
  unfold truncate
  split_ifs with h₁ h₂
  · exact SIDEdit.le_refl _
  · subst h₂
    exact ⟨le_rfl, by simp, by simp⟩
  · exact SIDEdit.default_le _

theorem cut_le (n : ℕ) (e : SIDPattern α) (k : ℕ) : (e.cut n k).Le (e k) := by
  unfold cut
  split_ifs
  · exact SIDEdit.le_refl _
  · exact SIDEdit.default_le _

/-! ### Edits in context -/

/-- Errors shifted past a finite left context leave the context unchanged. -/
theorem edit_shiftRight [Inhabited α] (e : SIDPattern α) (u : List α) :
    ∀ z : WordSchema α, edit (e.shiftRight u.length) (.fin u ++ z) = .fin u ++ e.edit z
  | .fin x => by
    have h₁ : editList (e.shiftRight u.length) u = u := by
      rw [editList_congr (e' := fun _ => default) fun k hk => by simp [shiftRight, hk],
        editList_default]
    have h₂ : (fun k => e.shiftRight u.length (k + u.length)) = e := by
      funext k
      simp [shiftRight]
    simp only [WordSchema.fin_append_fin, edit, editList_append, h₁, h₂, List.length_append]
    rw [show e.shiftRight u.length (u.length + x.length) = e x.length by
      simp [shiftRight]]
    simp
  | .inf s => by
    have hB : (⟨fun k => (e.shiftRight u.length k).apply ((u ++ω s) k)⟩ : ωSequence (List α)) =
        (u.map fun a => [a]) ++ω ⟨fun k => (e k).apply (s k)⟩ := by
      refine ωSequence.ext fun k => ?_
      change (e.shiftRight u.length k).apply ((u ++ω s) k) = _
      rcases lt_or_ge k u.length with hk | hk
      · rw [get_append_left _ _ _ hk, get_append_left _ _ _ (by simpa using hk)]
        simp [shiftRight, hk]
      · rw [get_append_right' hk, get_append_right' (by simpa using hk)]
        simp [shiftRight, show ¬k < u.length by omega]
    simp only [WordSchema.fin_append_inf, edit, hB, WordSchema.flatten_inf_append]
    rw [show (u.map fun a => [a]).flatten = u by clear hB; induction u <;> simp_all]

theorem editList_truncate_append_cons (e : SIDPattern α) (x : List α) (a : α) (z : List α) :
    editList (e.truncate x.length) (x ++ a :: z) = e.editList x ++ (e x.length).ins ++ a :: z := by
  have h : editList (fun k => e.truncate x.length (k + x.length)) (a :: z) =
      (e x.length).ins ++ a :: z := by
    simp only [editList]
    rw [editList_congr (e' := fun _ => default) (fun k _ => by simp [truncate]),
      editList_default]
    simp [truncate, SIDEdit.apply]
  rw [editList_append, editList_congr (e' := e) fun k hk => by simp [truncate, hk], h,
    List.append_assoc]

/-- Errors truncated after a finite word leave a right context unchanged. -/
theorem edit_truncate [Inhabited α] (e : SIDPattern α) (x : List α) :
    ∀ w : WordSchema α, edit (e.truncate x.length) (.fin x ++ w) = e.edit (.fin x) ++ w
  | .fin [] => by
    simp only [edit, WordSchema.append_nil]
    rw [editList_congr (e' := e) fun k hk => by simp [truncate, hk]]
    simp [truncate]
  | .fin (a :: z) => by
    simp only [WordSchema.fin_append_fin, edit, editList_truncate_append_cons]
    simp [truncate]
  | .inf s => by
    simp only [WordSchema.fin_append_inf, edit]
    refine WordSchema.flatten_inf_eq_inf fun n => ⟨x.length + (n + 1), ?_⟩
    have hs : s.take (n + 1) = s.head :: s.tail.take n := take_succ n s
    rw [flatten_take_apply, ← append_take, hs, editList_truncate_append_cons, ← hs]
    refine ⟨by simp; omega, ?_⟩
    rw [List.length_append, length_take, ← append_take]

/-- Errors cut off after a finite word. -/
theorem edit_cut [Inhabited α] (e : SIDPattern α) (x : List α) :
    edit (e.cut x.length) (.fin x) = .fin (e.editList x) := by
  simp only [edit]
  rw [editList_congr (e' := e) fun k hk => by simp [cut, hk]]
  simp [cut]

/-- The outputs for the factors of a factorization `f`, under the errors of `e` at the
positions of the factors. -/
def editFactors (e : SIDPattern α) (f : ωSequence (List α)) : ωSequence (List α) :=
  ⟨fun j => editList (fun k => e (k + f.cumLen j)) (f j)⟩

theorem flatten_take_editFactors (e : SIDPattern α) (f : ωSequence (List α)) :
    ∀ j, ((e.editFactors f).take j).flatten = e.editList (f.take j).flatten
  | 0 => rfl
  | j + 1 => by
    rw [take_succ', take_succ', List.flatten_append, flatten_take_editFactors e f j,
      List.flatten_append, editList_append, List.length_flatten, map_length_take_sum]
    simp [editFactors]

theorem drop_editFactors (e : SIDPattern α) (f : ωSequence (List α)) (s : ℕ) :
    (e.editFactors f).drop s = editFactors (fun k => e (k + f.cumLen s)) (f.drop s) := by
  refine ωSequence.ext fun j => ?_
  rw [get_drop]
  change editList (fun k => e (k + f.cumLen (s + j))) (f (s + j)) =
    editList (fun k => e (k + (f.drop s).cumLen j + f.cumLen s)) ((f.drop s) j)
  rw [get_drop, cumLen_add]
  simp only [Nat.add_assoc]

/-- The outputs for the factors of a factorization of a right-infinite word concatenate to the
output for the word. -/
theorem flatten_editFactors [Inhabited α] (e : SIDPattern α) {f : ωSequence (List α)}
    (hf : ∀ k, f k ≠ []) :
    WordSchema.flatten (.inf (e.editFactors f)) = e.edit (.inf f.flatten) := by
  have hpos : ∀ k, 0 < (f k).length := fun k => List.length_pos_iff.mpr (hf k)
  refine WordSchema.flatten_inf_congr (cumLen_strictMono hpos).id_le fun j => ?_
  rw [flatten_take_editFactors, flatten_take_apply, flatten_take hpos]

/-- The outputs for the factors of a finite factorization `L`, under the errors of `e` at the
positions of the factors; the word inserted after the end goes to the last factor. -/
def editFactorsList : SIDPattern α → List (List α) → List (List α)
  | _, [] => []
  | e, x :: L => (e.editList x ++ if L.isEmpty then (e x.length).ins else []) ::
      editFactorsList (fun k => e (k + x.length)) L

theorem length_editFactorsList :
    ∀ (e : SIDPattern α) (L : List (List α)), (editFactorsList e L).length = L.length
  | _, [] => rfl
  | e, x :: L => by simp [editFactorsList, length_editFactorsList _ L]

theorem drop_editFactorsList : ∀ (e : SIDPattern α) (L : List (List α)) (s : ℕ),
    (editFactorsList e L).drop s =
      editFactorsList (fun k => e (k + (L.take s).flatten.length)) (L.drop s)
  | _, _, 0 => by simp
  | _, [], _ + 1 => rfl
  | e, x :: L, s + 1 => by
    simp only [editFactorsList, List.drop_succ_cons, drop_editFactorsList _ L s,
      List.take_succ_cons, List.flatten_cons, List.length_append, Nat.add_assoc,
      Nat.add_comm x.length]

theorem flatten_take_editFactorsList : ∀ (e : SIDPattern α) (L : List (List α)) (p : ℕ),
    p ≤ L.length → ((editFactorsList e L).take p).flatten = e.editList (L.take p).flatten ++
      if 0 < p ∧ p = L.length then (e (L.take p).flatten.length).ins else []
  | _, _, 0, _ => by simp [editList]
  | _, [], _ + 1, h => by simp at h
  | e, x :: L, p + 1, h => by
    have ih := flatten_take_editFactorsList (fun k => e (k + x.length)) L p
      (by simpa using h)
    simp only [editFactorsList, List.take_succ_cons, List.flatten_cons, ih, editList_append,
      List.length_cons, List.length_append, List.append_assoc]
    rcases L with _ | ⟨z, L⟩
    · obtain rfl : p = 0 := by simpa using h
      simp [editList]
    · rcases p with _ | p
      · simp [editList]
      · simp [Nat.add_comm x.length]

/-- A segment of the outputs for a finite factorization is the output for the segment of the
factorization under some pattern, for any property of patterns that is preserved by dropping a
prefix and by `cut`. -/
theorem exists_flatten_segment_editFactorsList_of [Inhabited α] {P : SIDPattern α → Prop}
    (hadd : ∀ e : SIDPattern α, ∀ o, P e → P fun k => e (k + o))
    (hcut : ∀ e : SIDPattern α, ∀ n, P e → P (e.cut n)) {e : SIDPattern α} (he : P e)
    (L : List (List α)) {s p : ℕ} (hp : 0 < p) (hsp : s + p ≤ L.length) :
    ∃ e' : SIDPattern α, P e' ∧
      WordSchema.fin (((editFactorsList e L).drop s).take p).flatten =
        e'.edit (.fin ((L.drop s).take p).flatten) := by
  set e₁ : SIDPattern α := fun k => e (k + (L.take s).flatten.length)
  have he₁ : P e₁ := hadd _ _ he
  rw [drop_editFactorsList, flatten_take_editFactorsList _ _ _ (by simp; omega)]
  by_cases hl : s + p = L.length
  · refine ⟨e₁, he₁, ?_⟩
    have hc : 0 < p ∧ p = (L.drop s).length := ⟨hp, by simp; omega⟩
    split_ifs
    · rfl
  · refine ⟨e₁.cut ((L.drop s).take p).flatten.length, hcut _ _ he₁, ?_⟩
    have hc : ¬(0 < p ∧ p = (L.drop s).length) := fun h => hl (by simp at h; omega)
    rw [edit_cut]
    split_ifs
    rw [List.append_nil]

/-- A segment of the outputs for a finite factorization is the output for the segment of the
factorization under some admissible pattern. -/
theorem exists_flatten_segment_editFactorsList [Inhabited α] {bs : List SIDBound}
    {e : SIDPattern α} (he : e.IsAdmissible bs) (L : List (List α)) {s p : ℕ} (hp : 0 < p)
    (hsp : s + p ≤ L.length) : ∃ e' : SIDPattern α, e'.IsAdmissible bs ∧
      WordSchema.fin (((editFactorsList e L).drop s).take p).flatten =
        e'.edit (.fin ((L.drop s).take p).flatten) :=
  exists_flatten_segment_editFactorsList_of (fun _ o h => h.comp_add o)
    (fun _ n h => h.of_le (cut_le n _)) he L hp hsp

/-- Splitting a pattern along a factorization with nonempty factors: the output factorization
takes from the output the part produced by each input factor (the words inserted at a factor
boundary go to the later factor, those after the end of a finite word to the last factor), and
every block of it is the output of the corresponding block of input factors under some pattern,
for any property of patterns that is preserved by dropping a prefix and by `cut`. -/
theorem exists_split [Inhabited α] {P : SIDPattern α → Prop}
    (hadd : ∀ e : SIDPattern α, ∀ o, P e → P fun k => e (k + o))
    (hcut : ∀ e : SIDPattern α, ∀ n, P e → P (e.cut n)) {e : SIDPattern α} (he : P e)
    {φ : WordSchema (List α)} (hφ : φ.Forall (· ≠ [])) (hφne : φ ≠ .fin []) :
    ∃ φ' : WordSchema (List α), φ'.flatten = e.edit φ.flatten ∧ φ.SameIndex φ' ∧
      ∀ s p, φ.IsBlock s p → ∃ e' : SIDPattern α, P e' ∧
        (φ'.segment s p).flatten = e'.edit (φ.segment s p).flatten := by
  cases φ with
  | fin L =>
    have hL : 0 < L.length := List.length_pos_iff.mpr fun h => hφne (h ▸ rfl)
    refine ⟨.fin (editFactorsList e L), ?_,
      by simp [WordSchema.SameIndex, length_editFactorsList], fun s p hb => ?_⟩
    · have := flatten_take_editFactorsList e L L.length le_rfl
      rw [List.take_of_length_le (by simp [length_editFactorsList]), List.take_length] at this
      simp [this, hL, edit, WordSchema.flatten]
    · cases p with
      | none => exact hb.elim
      | some p =>
        obtain ⟨e', he', h⟩ := exists_flatten_segment_editFactorsList_of hadd hcut he L hb.1 hb.2
        exact ⟨e', he', by simpa [WordSchema.segment, WordSchema.flatten] using h⟩
  | inf f =>
    have hne : ∀ k, f k ≠ [] := hφ
    refine ⟨.inf (e.editFactors f), flatten_editFactors e hne ▸
      congrArg _ (WordSchema.flatten_inf_of_forall_ne_nil hne).symm, trivial, fun s p _ => ?_⟩
    cases p with
    | some p =>
      have h : WordSchema.fin (((e.editFactors f).drop s).take p).flatten =
          (cut ((f.drop s).take p).flatten.length fun k => e (k + f.cumLen s)).edit
            (.fin ((f.drop s).take p).flatten) := by
        rw [edit_cut, drop_editFactors, flatten_take_editFactors]
      exact ⟨_, hcut _ _ (hadd _ _ he), by simpa [WordSchema.segment, WordSchema.flatten] using h⟩
    | none =>
      have hd : ∀ k, (f.drop s) k ≠ [] := fun k => by rw [get_drop]; exact hne _
      refine ⟨fun k => e (k + f.cumLen s), hadd _ _ he, ?_⟩
      simp only [WordSchema.segment]
      rw [drop_editFactors, flatten_editFactors _ hd, WordSchema.flatten_inf_of_forall_ne_nil hd]

end SIDPattern

/-- Deletions are forbidden (no bound mentions them) or bounded by some `(K, m, l)` with
`del ∈ K` and `m < l`. -/
def SIDBound.LimitsDeletions (bs : List SIDBound) : Prop :=
  (∀ b ∈ bs, SIDKind.del ∉ b.kinds) ∨ ∃ b ∈ bs, SIDKind.del ∈ b.kinds ∧ b.m < b.l

theorem SIDBound.limitsDeletions_of_forall_lt {bs : List SIDBound} (h : ∀ b ∈ bs, b.m < b.l) :
    SIDBound.LimitsDeletions bs := by
  by_cases hd : ∀ b ∈ bs, SIDKind.del ∉ b.kinds
  · exact .inl hd
  · push Not at hd
    obtain ⟨b, hb, hdel⟩ := hd
    exact .inr ⟨b, hb, hdel, h b hb⟩

namespace Channel

/-- The SID channel with the bounds `bs` [JurgensenKonstantinidis1997, §4, p. 534]: it applies
any error pattern that respects every bound of `bs` and makes no error of a kind no bound
mentions, and it may deliver the output at any time (p. 524). The chapter describes SID channels
only informally (their formal semantics is in [59], not consulted); this formalization is our
own reading.

The chapter speaks of "inserting symbols between message symbols" (p. 534); `sid` also allows
insertions before the first and after the last symbol of a finite word (`SIDEdit.ins` at
positions `0` and `|w|`). This is harmless for the P-channel properties: by `𝒫₂` a P-channel
must allow every error of `v` inside any context `u · v · w`, and there the positions at the ends
of `v` lie between message symbols, so a P-channel that allows insertions between message
symbols already produces these outputs for `v` in context. It does enlarge the output sets of
single words; the results proved for `sid` (Theorems 4.1 and 4.2) hold for this larger
channel. -/
def sid [Inhabited α] (bs : List SIDBound) : Channel α :=
  fun y' y => ∃ e : SIDPattern α, e.IsAdmissible bs ∧ y'.schema = e.edit y.schema

/-- The insertion channel: at most `m` inserted symbols in any `l` consecutive message
symbols. -/
abbrev insertion [Inhabited α] (m l : ℕ) : Channel α := sid [⟨{.ins}, m, l⟩]

/-- The substitution channel: at most `m` substitutions in any `l` consecutive message
symbols. -/
abbrev substitution [Inhabited α] (m l : ℕ) : Channel α := sid [⟨{.sub}, m, l⟩]

variable [Inhabited α] {bs : List SIDBound}

theorem mem_outputs_sid {y y' : WordSchema α} :
    y' ∈ (sid bs).outputs y ↔ ∃ e : SIDPattern α, e.IsAdmissible bs ∧ y' = e.edit y := by
  simp [outputs, sid]

theorem isStationary_sid (bs : List SIDBound) : (sid bs : Channel α).IsStationary :=
  fun _ _ _ _ => by simp [sid]

theorem emptyToEmpty_sid (bs : List SIDBound) : (sid bs : Channel α).EmptyToEmpty :=
  fun _ _ => ⟨_, SIDPattern.isAdmissible_default bs, by simp [SIDPattern.edit_default]⟩

/-- An SID channel can transmit every input without errors. -/
theorem mem_outputs_sid_self (bs : List SIDBound) (y : WordSchema α) :
    y ∈ (sid bs).outputs y :=
  mem_outputs_sid.mpr ⟨_, SIDPattern.isAdmissible_default bs, (SIDPattern.edit_default y).symm⟩

omit [Inhabited α] in
private theorem one_le_count {x : SIDEdit α} {K : Finset SIDKind} (hx : x.del)
    (hK : SIDKind.del ∈ K) : 1 ≤ x.count K := by
  simp [SIDEdit.count, hx, hK]
  omega

private theorem le_sum_Ico_of_one_le {c : ℕ → ℕ} (a l : ℕ) (hc : ∀ k, a ≤ k → 1 ≤ c k) :
    l ≤ ∑ k ∈ Finset.Ico a (a + l), c k := by
  have := Finset.card_nsmul_le_sum (Finset.Ico a (a + l)) c 1 fun k hk =>
    hc k (Finset.mem_Ico.mp hk).1
  simpa using this

/-- `𝒫₀` holds when deletions are limited: an infinite input keeps infinitely many symbols. -/
theorem preservesFiniteness_sid (h : SIDBound.LimitsDeletions bs) :
    (sid bs : Channel α).PreservesFiniteness := by
  intro y y' hy
  obtain ⟨e, he, rfl⟩ := mem_outputs_sid.mp hy
  cases y with
  | fin w => simp [SIDPattern.edit, WordSchema.IsFin]
  | inf s =>
    simp only [SIDPattern.edit]
    change (WordSchema.flatten (α := α) _).IsFin ↔ False
    rw [WordSchema.isFin_flatten_inf_iff, iff_false]
    rintro ⟨N, hN⟩
    have hdel : ∀ k, N ≤ k → (e k).del := fun k hk => by
      have := hN k hk
      change (e k).ins ++ (if (e k).del then [] else [_]) = [] at this
      by_contra hd
      simp [hd] at this
    rcases h with h | ⟨b, hb, hbd, hml⟩
    · have h₁ : ∑ k ∈ Finset.Ico N (N + 1), (e k).count {SIDKind.del} ≤ 0 := (he.2 .del h) N
      have h₂ := le_sum_Ico_of_one_le N 1 fun k hk =>
        one_le_count (hdel k hk) (Finset.mem_singleton_self _)
      omega
    · have h₁ : ∑ k ∈ Finset.Ico N (N + b.l), (e k).count b.kinds ≤ b.m := (he.1 b hb) N
      have h₂ := le_sum_Ico_of_one_le N b.l fun k hk => one_le_count (hdel k hk) hbd
      omega

/-- If deletions are not limited, `𝒫₀` fails: the channel can delete every symbol of an infinite
word. -/
theorem not_preservesFiniteness_sid (h : ¬SIDBound.LimitsDeletions bs) :
    ¬(sid bs : Channel α).PreservesFiniteness := by
  simp only [SIDBound.LimitsDeletions, not_or, not_exists, not_and, not_lt] at h
  obtain ⟨h₁, h₂⟩ := h
  push Not at h₁
  obtain ⟨b₀, hb₀, hd₀⟩ := h₁
  set e : SIDPattern α := fun _ => { del := true }
  have hcount : ∀ k K, (e k).count K = if SIDKind.del ∈ K then 1 else 0 := fun k K => by
    simp [e, SIDEdit.count]
  have he : e.IsAdmissible bs := by
    refine ⟨fun b hb a => ?_, fun κ hκ a => ?_⟩
    · simp only [hcount]
      split_ifs with hd
      · simpa using h₂ b hb hd
      · simp
    · have : SIDKind.del ≠ κ := fun h => hκ b₀ hb₀ (h ▸ hd₀)
      simp [hcount, this]
  intro hP
  have := hP (.inf (ωSequence.const (default : α))) _ (mem_outputs_sid.mpr ⟨e, he, rfl⟩)
  rw [SIDPattern.edit, WordSchema.flatten_inf_of_forall_nil (N := 0)
    (fun k _ => by simp [e, SIDEdit.apply])] at this
  simp [WordSchema.IsFin] at this

/-- `𝒫₂`: errors inside a context are errors of the whole word, shifted past the left context
and truncated after the changed part. -/
theorem isContextIndependent_sid (bs : List SIDBound) :
    (sid bs : Channel α).IsContextIndependent := by
  rintro u v v' w n n' hv ⟨e, he, hy⟩
  simp only [sid, WordSchema.schema_atTime] at hy ⊢
  subst hy
  cases v with
  | fin x =>
    refine ⟨(e.truncate x.length).shiftRight u.length,
      (he.of_le (SIDPattern.truncate_le _ _)).shiftRight _, ?_⟩
    rw [WordSchema.fin_append_assoc, WordSchema.fin_append_assoc, SIDPattern.edit_shiftRight,
      SIDPattern.edit_truncate]
  | inf s =>
    obtain rfl : w = .fin [] := hv.resolve_left id
    refine ⟨e.shiftRight u.length, he.shiftRight _, ?_⟩
    simp only [WordSchema.append_nil, SIDPattern.edit_shiftRight]

/-- `𝒫₁`: an output factorization takes from the output the part produced by each input factor;
the words inserted at a factor boundary go to the later factor, those after the end of a
finite word to the last factor. -/
theorem hasAdmissibleFactorizations_sid (bs : List SIDBound) :
    (sid bs : Channel α).HasAdmissibleFactorizations := by
  intro y y' hy Y hY φ hφY hφne hφy
  obtain ⟨e, he, rfl⟩ := mem_outputs_sid.mp hy
  have hφ : φ.Forall (· ≠ []) := by
    rcases φ with (L | f)
    · exact fun x hx h => hY (h ▸ hφY x hx)
    · exact fun k h => hY (h ▸ hφY k)
  subst hφy
  obtain ⟨φ', hflat, hidx, hseg⟩ := SIDPattern.exists_split (fun _ o h => h.comp_add o)
    (fun _ n h => h.of_le (SIDPattern.cut_le n _)) he hφ hφne
  refine ⟨φ', ?_, hflat, hidx, fun _ _ _ s p hb => ?_⟩
  swap
  · simpa only [sid, WordSchema.schema_atTime] using hseg s p hb
  have := WordSchema.forall_of_segment_one
    (R := fun a b => ∃ e' : SIDPattern α, e'.IsAdmissible bs ∧ b = e'.edit a) hidx hφY
    fun j hb => hseg j (some 1) hb
  rcases φ' with (L' | f')
  · exact fun x' hx' => by
      obtain ⟨x, hx, e', he', h⟩ := this x' hx'
      exact Set.mem_biUnion hx (mem_outputs_sid.mpr ⟨e', he', h⟩)
  · exact fun k => by
      obtain ⟨x, hx, e', he', h⟩ := this k
      exact Set.mem_biUnion hx (mem_outputs_sid.mpr ⟨e', he', h⟩)

/-- **[JurgensenKonstantinidis1997, Theorem 4.1]** on finite and right-infinite word schemata:
every SID channel is a P-channel, under the chapter's assumption `m < l` for its bounds
(p. 534). Our own proof, for our own formalization of SID channels; the chapter cites [59]. -/
theorem isPChannel_sid (h : ∀ b ∈ bs, b.m < b.l) : (sid bs : Channel α).IsPChannel where
  isStationary := isStationary_sid bs
  forall_exists_output y :=
    ⟨y, _, SIDPattern.isAdmissible_default bs, (SIDPattern.edit_default _).symm⟩
  preservesFiniteness := preservesFiniteness_sid (SIDBound.limitsDeletions_of_forall_lt h)
  hasAdmissibleFactorizations := hasAdmissibleFactorizations_sid bs
  isContextIndependent := isContextIndependent_sid bs
  emptyToEmpty := emptyToEmpty_sid bs

/-- An SID channel is a P-channel exactly when its deletions are limited; only `𝒫₀` can fail.
Original. -/
theorem isPChannel_sid_iff :
    (sid bs : Channel α).IsPChannel ↔ SIDBound.LimitsDeletions bs :=
  ⟨fun h => by_contra fun h' => not_preservesFiniteness_sid h' h.preservesFiniteness,
    fun h => { isStationary := isStationary_sid bs
               forall_exists_output := fun y =>
                 ⟨y, _, SIDPattern.isAdmissible_default bs, (SIDPattern.edit_default _).symm⟩
               preservesFiniteness := preservesFiniteness_sid h
               hasAdmissibleFactorizations := hasAdmissibleFactorizations_sid bs
               isContextIndependent := isContextIndependent_sid bs
               emptyToEmpty := emptyToEmpty_sid bs }⟩

/-! ### Deletion channels and Fig. 3.1 -/

open Classical in
/-- The pattern deleting the symbols at the positions of `D`. -/
private noncomputable def deletionPattern (D : Set ℕ) : SIDPattern α :=
  fun k => { del := decide (k ∈ D) }

omit [Inhabited α] in
private theorem eraseFrom_eq_editList (D : Set ℕ) :
    ∀ (k : ℕ) (w : List α),
      eraseFrom D k w = SIDPattern.editList (fun i => deletionPattern D (i + k)) w
  | _, [] => rfl
  | k, a :: w => by
    rw [SIDPattern.editList, ← show (fun i => deletionPattern D (i + (k + 1))) =
      fun i => deletionPattern D (i + 1 + k) from funext fun i => by rw [Nat.add_right_comm,
        Nat.add_assoc], ← eraseFrom_eq_editList D (k + 1) w]
    by_cases hk : k ∈ D
    · simp [eraseFrom_cons_of_mem a w hk, deletionPattern, SIDEdit.apply, hk]
    · simp [eraseFrom_cons_of_notMem a w hk, deletionPattern, SIDEdit.apply, hk]

/-- Deleting with the pattern of `D` is the deletion of the positions of `D`. -/
private theorem isDeletion_edit_deletionPattern (D : Set ℕ) :
    ∀ y : WordSchema α, IsDeletion D y ((deletionPattern D).edit y)
  | .fin w => by
    change _ = eraseFrom D 0 w
    rw [eraseFrom_eq_editList D 0 w]
    exact List.append_nil _
  | .inf s => by
    have hB : ∀ k, (deletionPattern D k).apply (s k) = [] ↔ k ∈ D := fun k => by
      by_cases hk : k ∈ D <;> simp [deletionPattern, SIDEdit.apply, hk]
    have hpre : ∀ N, eraseFrom D 0 (s.take N) =
        ((⟨fun k => (deletionPattern D k).apply (s k)⟩ : ωSequence (List α)).take N).flatten :=
      fun N => by rw [SIDPattern.flatten_take_apply, eraseFrom_eq_editList]; rfl
    by_cases hf : ∃ N, ∀ k, N ≤ k →
        (⟨fun k => (deletionPattern D k).apply (s k)⟩ : ωSequence (List α)) k = []
    · obtain ⟨N, hN⟩ := hf
      simp only [SIDPattern.edit]
      rw [WordSchema.flatten_inf_of_forall_nil hN]
      exact ⟨N, fun k hk => (hB k).mp (hN k hk), (hpre N).symm⟩
    · obtain ⟨t, ht, htake⟩ := WordSchema.exists_flatten_inf_eq_inf hf
      simp only [SIDPattern.edit]
      rw [ht]
      refine isDeletion_inf_inf_iff.mpr ⟨Set.infinite_of_forall_exists_gt fun a => ?_,
        fun n => ⟨n, le_rfl, _, (hpre n).trans (htake n).symm⟩⟩
      by_contra h
      push Not at h
      exact hf ⟨a + 1, fun k hk => (hB k).mpr (by_contra fun hk' => absurd (h k hk') (by omega))⟩

omit [Inhabited α] in
private theorem isWindowed_iff_admits {m l : ℕ} {D : Set ℕ} :
    IsWindowed m l D ↔ (deletionPattern D : SIDPattern α).Admits ⟨{.del}, m, l⟩ := by
  classical
  have h : ∀ a, ∑ k ∈ Finset.Ico a (a + l), (deletionPattern D k : SIDEdit α).count {.del} =
      (D ∩ Set.Ico a (a + l)).ncard := fun a => by
    rw [show D ∩ Set.Ico a (a + l) = ↑((Finset.Ico a (a + l)).filter (· ∈ D)) by
      ext; simp [and_comm], Set.ncard_coe_finset, Finset.card_filter]
    exact Finset.sum_congr rfl fun k _ => by simp [deletionPattern, SIDEdit.count]
  unfold SIDPattern.Admits IsWindowedSum
  exact forall_congr' fun a => by rw [h a]

/-- The deletion channel `δ(m, l)` is the SID channel that makes at most `m` deletions in any
`l` consecutive symbols and no other errors. -/
theorem deletion_eq_sid (m l : ℕ) : (deletion m l : Channel α) = sid [⟨{.del}, m, l⟩] := by
  funext y' y
  refine propext ⟨fun ⟨D, hD, hDel⟩ => ⟨deletionPattern D, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simpa using isWindowed_iff_admits.mp hD
  · intro κ hκ a
    have : κ ≠ .del := fun h => hκ _ (List.mem_singleton_self _) (by simp [h])
    cases κ <;> simp_all [deletionPattern, SIDEdit.count]
  · exact hDel.unique (isDeletion_edit_deletionPattern D _)
  · rintro ⟨e, ⟨hb, hκ⟩, hy⟩
    have hzero : ∀ κ, κ ≠ .del → ∀ k, (e k).count {κ} = 0 := fun κ h k => by
      have := hκ κ (by simpa using h) k
      simpa using this
    obtain ⟨D, hD⟩ : ∃ D : Set ℕ, D = {k | (e k).del} := ⟨_, rfl⟩
    have he : e = deletionPattern D := funext fun k => by
      have h₁ : (e k).ins = [] := by simpa [SIDEdit.count] using hzero .ins (by decide) k
      have h₂ : (e k).sub = none := by simpa [SIDEdit.count] using hzero .sub (by decide) k
      classical
      have hk : decide (k ∈ D) = (e k).del := by subst hD; simp
      simp only [deletionPattern]
      rw [show (decide (k ∈ D)) = (e k).del from by convert hk]
      rcases hek : e k with ⟨i, d, s⟩
      rw [hek] at h₁ h₂
      simp_all
    refine ⟨D, isWindowed_iff_admits.mpr (he ▸ hb _ (List.mem_singleton_self _)), ?_⟩
    rw [hy, he]
    exact isDeletion_edit_deletionPattern _ _

/-- **[JurgensenKonstantinidis1997, Fig. 3.1, p. 525]** On the channel that inserts or deletes
at most one symbol in any three consecutive symbols (p. 524), the input `0010110101101` can
result in the output `0101011011001`: delete the symbols at positions `1` and `5`, insert `1`
before position `8` and `0` before position `12`. The alignment drawn in Fig. 3.1 leaves the
input times `0` and `4` without output instead; positions `0, 1` and `4, 5` carry equal symbols,
so both choices give the same output. The output times `1, …, 13` of the figure are not modelled:
`sid` ignores times. -/
theorem mem_outputs_sid_fig31 :
    WordSchema.fin [false, true, false, true, false, true, true, false, true, true, false, false,
        true] ∈ (sid [⟨{.ins, .del}, 1, 3⟩] : Channel Bool).outputs
      (.fin [false, false, true, false, true, true, false, true, false, true, true, false,
        true]) := by
  let e : SIDPattern Bool := fun k =>
    if k = 1 ∨ k = 5 then { del := true } else if k = 8 then { ins := [true] }
    else if k = 12 then { ins := [false] } else default
  have hc : ∀ k, (e k).count {.ins, .del} = if k = 1 ∨ k = 5 ∨ k = 8 ∨ k = 12 then 1 else 0 :=
    fun k => by
      simp only [e]
      split_ifs <;> simp_all [SIDEdit.count]
  have hs : ∀ k, (e k).count {.sub} = 0 := fun k => by
    simp only [e]
    split_ifs <;> simp [SIDEdit.count, default]
  refine mem_outputs_sid.mpr ⟨e, ⟨fun b hb a => ?_, fun κ hκ a => ?_⟩, rfl⟩
  · obtain rfl := List.mem_singleton.mp hb
    change ∑ k ∈ Finset.Ico a (a + 3), (e k).count {.ins, .del} ≤ 1
    simp only [hc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.sum_range_succ,
      Finset.sum_range_zero]
    split_ifs <;> omega
  · cases κ
    · simp [hs]
    · exact absurd (Finset.mem_insert_self _ _) (hκ _ (List.mem_singleton_self _))
    · exact absurd (by simp) (hκ _ (List.mem_singleton_self _))

/-- The substitution channel `substitution 1 2` (at most one substitution in any two consecutive
symbols) cannot turn `00` into `11`: that needs substitutions at the adjacent positions `0`
and `1`. -/
theorem not_mem_outputs_substitution_zeroZero :
    WordSchema.fin [true, true] ∉
      (substitution 1 2 : Channel Bool).outputs (.fin [false, false]) := by
  rw [mem_outputs_sid]
  rintro ⟨e, ⟨hb, hκ⟩, hy⟩
  have hi : ∀ k, (e k).ins = [] := fun k => by
    have := hκ .ins (by simp) k
    simpa [Finset.sum_Ico_eq_sum_range, SIDEdit.count] using this
  have hd : ∀ k, (e k).del = false := fun k => by
    have := hκ .del (by simp) k
    simpa [Finset.sum_Ico_eq_sum_range, SIDEdit.count] using this
  have hs := hb _ (List.mem_singleton_self _) 0
  simp only [SIDPattern.edit, SIDPattern.editList, SIDEdit.apply, hi, hd] at hy
  simp only [zero_add, Nat.Ico_zero_eq_range, SIDEdit.count, Finset.mem_singleton, ↓reduceIte,
    reduceCtorEq, false_and, add_zero, true_and, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton] at hs
  rcases h0 : (e 0).sub with _ | a <;> rcases h1 : (e 1).sub with _ | b <;>
    simp_all

/-- The insertion channel `insertion 1 2` (at most one inserted symbol in any two consecutive
positions) cannot turn `0` into `000`: the insertions before and after the only symbol lie in one
window. -/
theorem not_mem_outputs_insertion_zero :
    WordSchema.fin [false, false, false] ∉
      (insertion 1 2 : Channel Bool).outputs (.fin [false]) := by
  rw [mem_outputs_sid]
  rintro ⟨e, ⟨hb, -⟩, hy⟩
  have hs := hb _ (List.mem_singleton_self _) 0
  simp only [zero_add, Nat.Ico_zero_eq_range, SIDEdit.count, Finset.mem_singleton, ↓reduceIte,
    reduceCtorEq, false_and, add_zero, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton] at hs
  simp only [SIDPattern.edit, SIDPattern.editList, SIDEdit.apply] at hy
  have := congrArg List.length (WordSchema.fin.inj hy)
  split_ifs at this <;>
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, List.append_nil,
      List.append_assoc, List.cons_append, List.nil_append, List.length_append] at this <;> omega

end Channel

end Cslib.Language
