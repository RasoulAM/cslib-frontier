/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelsSID
public import Mathlib.Computability.DFA
public import Mathlib.Data.Vector.Basic
public import CslibFrontier.Computability.Languages.SardinasPatterson
public import CslibFrontier.Foundations.Computability.MyhillNerodeMinimalDFAAndSyntacticMonoid
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Deciding correcting codes for substitution SID channels

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Theorem 4.2, p. 535] state that for
any finite `K ⊆ X⁺` and any SID channel `γ` it is decidable whether `K` is a `(γ, *)`-correcting
code; they cite [70], which we have not consulted. We prove the case of the SID channels
`Channel.sid bs` whose bounds count only substitutions (`∀ b ∈ bs, b.kinds ⊆ {sub}`), for
instance `Channel.substitution m l` for all `m` and `l`; the proof is ours.

Such a channel makes no insertions or deletions, so two words have a common output exactly when
they have the same length and the positions where they differ can be split into two
substitution sets that respect every bound. The automaton `SIDCorrecting.jointDFA` reads two
factorizations over `K` of words of equal length in parallel (as sequences of codeword
positions), together with the two substitution sets, and checks the bounds with a window of the
last few bits. A finite `K` is `(sid bs, *)`-correcting exactly when it is uniquely decodable
(decided by Sardinas–Patterson) and this automaton accepts no word
(`Channel.isCorrecting_sid_iff`); `Channel.decidableIsCorrectingSid` decides it.

Not covered: SID channels that allow insertions or deletions. Their outputs can have other
lengths than the input, and the joint automaton would also have to track the lag between the
two inputs; we do not formalize that case.

## Main results

* `Channel.isCorrecting_sid_iff`: Theorem 4.2 for `η = *` and substitution SID channels, as a
  reduction to Sardinas–Patterson and DFA emptiness.
* `Channel.decidableIsCorrectingSid`: the resulting decision procedure.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory

variable {α : Type*}

namespace Channel

namespace SIDCorrecting

/-! ### Window checks on bit lists -/

/-- The bounds of `bs` together with the bound `({sub}, 0, 1)` that forbids substitutions when
no bound of `bs` counts them. -/
def effBounds (bs : List SIDBound) : List SIDBound :=
  if ∀ b ∈ bs, SIDKind.sub ∉ b.kinds then ⟨{.sub}, 0, 1⟩ :: bs else bs

/-- The bits `z` (the newest first) pass the window check of every bound of `bs` that counts
substitutions. -/
def WindowsOk (bs : List SIDBound) (z : List Bool) : Prop :=
  ∀ b ∈ bs, SIDKind.sub ∈ b.kinds → (z.take b.l).count true ≤ b.m

instance (bs : List SIDBound) : DecidablePred (WindowsOk bs) := fun z => by
  unfold WindowsOk; infer_instance

/-- The window checks along the bits `s`, after the bits `r` (the newest first). -/
def WinOk (bs : List SIDBound) : List Bool → List Bool → Prop
  | _, [] => True
  | r, b :: s => WindowsOk bs (b :: r) ∧ WinOk bs (b :: r) s

/-- The indicator of the bit list `s`, `0` beyond its end. -/
def ind (s : List Bool) (k : ℕ) : ℕ := if s.getD k false then 1 else 0

theorem count_drop_take (s : List Bool) (j : ℕ) :
    ∀ i ≤ s.length, ((s.take i).drop j).count true = ∑ k ∈ Finset.Ico j i, ind s k
  | 0, _ => by simp
  | i + 1, hi => by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
    rcases le_or_gt j i with hj | hj
    · rw [List.drop_append_of_le_length (by simp; omega), Finset.sum_Ico_succ_top hj,
        List.count_append, count_drop_take s j i (by omega)]
      rcases hb : s[i] <;>
        simp [ind, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show i < s.length by omega),
          hb]
    · rw [Finset.Ico_eq_empty_of_le (by omega), List.drop_eq_nil_of_le (by simp; omega)]
      simp

theorem count_take_reverse_take (s : List Bool) {i : ℕ} (hi : i ≤ s.length) (l : ℕ) :
    ((s.take i).reverse.take l).count true = ∑ k ∈ Finset.Ico (i - l) i, ind s k := by
  rw [List.take_reverse, List.count_reverse, List.length_take, min_eq_left hi,
    count_drop_take s _ i hi]

theorem isWindowedSum_ind_iff (s : List Bool) (m l : ℕ) :
    IsWindowedSum m l (ind s) ↔ ∀ i ≤ s.length, ((s.take i).reverse.take l).count true ≤ m := by
  constructor
  · intro h i hi
    rw [count_take_reverse_take s hi]
    exact (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl (by omega))).trans
      (h (i - l))
  · intro h a
    have hz : ∀ k, s.length ≤ k → ind s k = 0 := fun k hk => by
      simp [ind, List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]
    rcases le_or_gt (a + l) s.length with ha | ha
    · have := h (a + l) ha
      rwa [count_take_reverse_take s ha, Nat.add_sub_cancel] at this
    rcases le_or_gt s.length a with ha' | ha'
    · rw [Finset.sum_eq_zero fun k hk => hz k (by simp at hk; omega)]
      exact Nat.zero_le _
    rw [← Finset.sum_Ico_consecutive _ ha'.le ha.le,
      Finset.sum_eq_zero (s := Finset.Ico s.length (a + l)) fun k hk => hz k (by simp at hk; omega),
      add_zero]
    have := h s.length le_rfl
    rw [count_take_reverse_take s le_rfl] at this
    exact (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (by omega) le_rfl)).trans this

theorem winOk_iff (bs : List SIDBound) : ∀ (r s : List Bool),
    WinOk bs r s ↔ ∀ i, 0 < i → i ≤ s.length → WindowsOk bs ((s.take i).reverse ++ r)
  | r, [] => by simp only [WinOk, List.length_nil, true_iff]; intro i _ _; omega
  | r, b :: s => by
    rw [WinOk, winOk_iff bs (b :: r) s]
    constructor
    · rintro ⟨h0, h1⟩ (_ | i) hi hi'
      · omega
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simpa using h0
      · simpa using h1 i hi0 (by simpa using hi')
    · intro h
      exact ⟨by simpa using h 1 one_pos (by simp), fun i hi hi' => by
        simpa using h (i + 1) (by omega) (by simpa using hi')⟩

theorem winOk_nil_iff (bs : List SIDBound) (s : List Bool) :
    WinOk bs [] s ↔ ∀ b ∈ bs, SIDKind.sub ∈ b.kinds → IsWindowedSum b.m b.l (ind s) := by
  rw [winOk_iff]
  simp only [List.append_nil, WindowsOk, isWindowedSum_ind_iff]
  constructor
  · intro h b hb hs i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp
    · exact h i hi0 hi b hb hs
  · intro h i _ hi b hb hs
    exact h b hb hs i hi

/-- The last `L` bits of `r` (the newest first), padded with `false`. -/
def pad (L : ℕ) (r : List Bool) : List.Vector Bool L :=
  ⟨(r ++ List.replicate L false).take L, by simp⟩

/-- Adds the newest bit `b` to the history `h` and forgets the oldest one. -/
def push {L : ℕ} (b : Bool) (h : List.Vector Bool L) : List.Vector Bool L :=
  ⟨(b :: h.toList).take L, by simp⟩

theorem push_pad (L : ℕ) (b : Bool) (r : List Bool) : push b (pad L r) = pad L (b :: r) := by
  apply Subtype.ext
  cases L <;> simp [push, pad, List.Vector.toList, List.take_take]

theorem windowsOk_pad {bs : List SIDBound} {L : ℕ} (hL : ∀ b ∈ bs, b.l ≤ L + 1) (b : Bool)
    (r : List Bool) : WindowsOk bs (b :: (pad L r).toList) ↔ WindowsOk bs (b :: r) := by
  have key : ∀ l ≤ L + 1, ((b :: (pad L r).toList).take l).count true =
      ((b :: r).take l).count true := by
    intro l hl
    rcases l with _ | l
    · simp
    simp only [pad, List.Vector.toList, List.take_succ_cons, List.take_take,
      min_eq_left (show l ≤ L by omega), List.count_cons, List.take_append, List.count_append,
      List.take_replicate]
    simp [List.count_replicate]
  simp only [WindowsOk]
  exact forall₂_congr fun bd hbd => by rw [key bd.l (hL bd hbd)]

/-! ### Factorizations as sequences of codeword positions -/

variable {K : Finset (List α)}

/-- A position in a codeword of `K`. -/
abbrev CodePos (K : Finset (List α)) := Σ c : K, Fin c.val.length

/-- The symbol at a codeword position. -/
def CodePos.sym (p : CodePos K) : α := p.1.val[p.2]

/-- After the position `q` (`none`: at the start), a codeword ends. -/
def Boundary : Option (CodePos K) → Prop
  | none => True
  | some q => q.2.val + 1 = q.1.val.length

instance : DecidablePred (Boundary (K := K))
  | none => inferInstanceAs (Decidable True)
  | some _ => inferInstanceAs (Decidable (_ = _))

/-- The position `p` may follow the position `q` (`none`: the start) in a factorization. -/
def Follows : Option (CodePos K) → CodePos K → Prop
  | none, p => p.2.val = 0
  | some q, p => (q.1 = p.1 ∧ p.2.val = q.2.val + 1) ∨ (q.2.val + 1 = q.1.val.length ∧ p.2.val = 0)

instance [DecidableEq α] : ∀ q p, Decidable (Follows (K := K) q p)
  | none, _ => inferInstanceAs (Decidable (_ = _))
  | some _, _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The positions `ps` continue a factorization after the position `q` and end at the end of a
codeword. -/
def Trace : Option (CodePos K) → List (CodePos K) → Prop
  | q, [] => Boundary q
  | q, p :: ps => Follows q p ∧ Trace (some p) ps

/-- The positions of the codeword `c`. -/
def trace (c : K) : List (CodePos K) := List.ofFn fun j => ⟨c, j⟩

/-- The positions of the current codeword after the position `q`. -/
def rest : Option (CodePos K) → List (CodePos K)
  | none => []
  | some q => (trace q.1).drop (q.2.val + 1)

theorem length_trace (c : K) : (trace c).length = c.val.length := by simp [trace]

theorem drop_trace (c : K) (j : Fin c.val.length) :
    (trace c).drop j = ⟨c, j⟩ :: (trace c).drop (j + 1) := by
  rw [List.drop_eq_getElem_cons (by simp [trace])]
  simp [trace]

theorem drop_trace_eq_nil (c : K) {j : ℕ} (h : c.val.length ≤ j) : (trace c).drop j = [] :=
  List.drop_eq_nil_of_le (by simpa [trace] using h)

theorem trace_eq_cons (p : CodePos K) (h : p.2.val = 0) :
    trace p.1 = p :: (trace p.1).drop (p.2 + 1) := by
  calc trace p.1 = (trace p.1).drop p.2 := by rw [h, List.drop_zero]
    _ = _ := drop_trace p.1 p.2

theorem exists_eq_of_trace : ∀ (ps : List (CodePos K)) (q : Option (CodePos K)), Trace q ps →
    ∃ L : List K, ps = rest q ++ L.flatMap trace
  | [], none, _ => ⟨[], rfl⟩
  | [], some q, h => ⟨[], by simp [rest, drop_trace_eq_nil _ (show _ ≤ q.2.val + 1 from
      (Eq.le h.symm))]⟩
  | p :: ps, q, ⟨hf, ht⟩ => by
    obtain ⟨L, hL⟩ := exists_eq_of_trace ps _ ht
    have hnew : p.2.val = 0 → rest q = [] → ∃ L : List K, p :: ps = rest q ++ L.flatMap trace :=
      fun h0 hq => ⟨p.1 :: L, by rw [hq, hL, List.flatMap_cons, trace_eq_cons p h0]; rfl⟩
    rcases q with _ | ⟨c, j⟩
    · exact hnew hf rfl
    rcases hf with ⟨hc, hj⟩ | ⟨hb, h0⟩
    · obtain ⟨c', j'⟩ := p
      obtain rfl : c = c' := hc
      refine ⟨L, ?_⟩
      simp only [rest] at hL ⊢
      rw [show j.val + 1 = j'.val from hj.symm, drop_trace, hL]
      rfl
    · exact hnew h0 (drop_trace_eq_nil _ hb.symm.le)

theorem trace_drop_append {M : List (CodePos K)} (hM : ∀ q, Boundary q → Trace q M) (c : K) :
    ∀ n (j : Fin c.val.length), c.val.length - (j + 1) = n →
      Trace (some ⟨c, j⟩) ((trace c).drop (j + 1) ++ M)
  | 0, j, hn => by
    rw [drop_trace_eq_nil _ (by omega), List.nil_append]
    exact hM _ (show j.val + 1 = c.val.length by omega)
  | n + 1, j, hn => by
    have hj : j.val + 1 < c.val.length := by omega
    rw [drop_trace c ⟨j + 1, hj⟩, List.cons_append]
    exact ⟨Or.inl ⟨rfl, rfl⟩, trace_drop_append hM c n ⟨j + 1, hj⟩ (by simp; omega)⟩

theorem trace_flatMap : ∀ (L : List K) (q : Option (CodePos K)), Boundary q →
    Trace q (L.flatMap trace)
  | [], _, hq => hq
  | c :: L, q, hq => by
    rw [List.flatMap_cons]
    rcases Nat.eq_zero_or_pos c.val.length with h | h
    · rw [List.eq_nil_of_length_eq_zero ((length_trace c).trans h), List.nil_append]
      exact trace_flatMap L q hq
    have := trace_eq_cons (K := K) ⟨c, ⟨0, h⟩⟩ rfl
    rw [this, List.cons_append]
    refine ⟨?_, trace_drop_append (trace_flatMap L) c _ ⟨0, h⟩ rfl⟩
    rcases q with _ | q
    · rfl
    · exact Or.inr ⟨hq, rfl⟩

theorem trace_none_iff (ps : List (CodePos K)) :
    Trace none ps ↔ ∃ L : List K, ps = L.flatMap trace := by
  constructor
  · intro h
    simpa [rest] using exists_eq_of_trace ps none h
  · rintro ⟨L, rfl⟩
    exact trace_flatMap L none trivial

theorem map_sym_flatMap_trace (L : List K) :
    (L.flatMap trace).map CodePos.sym = (L.map Subtype.val).flatten := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    rw [List.flatMap_cons, List.map_append, ih, List.map_cons, List.flatten_cons]
    congr 1
    apply List.ext_getElem (by simp [trace])
    intro i _ _
    simp [trace, CodePos.sym]

/-! ### Outputs of substitution SID channels -/

/-- `e` makes neither insertions nor deletions. -/
def NoInsDel (e : SIDPattern α) : Prop := ∀ k, (e k).ins = [] ∧ (e k).del = false

theorem count_of_noInsDel {e : SIDPattern α} (he : NoInsDel e) (k : ℕ) (C : Finset SIDKind) :
    (e k).count C = if SIDKind.sub ∈ C ∧ (e k).sub.isSome then 1 else 0 := by
  simp [SIDEdit.count, (he k).1, (he k).2]

theorem noInsDel_of_isAdmissible {bs : List SIDBound} (hsub : ∀ b ∈ bs, b.kinds ⊆ {.sub})
    {e : SIDPattern α} (he : e.IsAdmissible bs) : NoInsDel e := fun k => by
  have hno : ∀ κ, κ ≠ SIDKind.sub → ∀ b ∈ bs, κ ∉ b.kinds := fun κ hκ b hb h => by
    simpa [hκ] using hsub b hb h
  constructor
  · have := he.2 .ins (hno _ (by decide)) k
    simpa [Finset.sum_Ico_eq_sum_range, SIDEdit.count] using this
  · have := he.2 .del (hno _ (by decide)) k
    simpa [Finset.sum_Ico_eq_sum_range, SIDEdit.count] using this

theorem isAdmissible_iff_of_noInsDel (bs : List SIDBound) {e : SIDPattern α} (he : NoInsDel e) :
    e.IsAdmissible bs ↔ ∀ b ∈ effBounds bs, e.Admits b := by
  constructor
  · rintro ⟨hb, hκ⟩ b hb'
    unfold effBounds at hb'
    split_ifs at hb' with h
    · rcases List.mem_cons.1 hb' with rfl | hb'
      · exact hκ .sub h
      · exact hb b hb'
    · exact hb b hb'
  · intro h
    refine ⟨fun b hb => h b (by unfold effBounds; split_ifs <;> simp [hb]), fun κ hκ => ?_⟩
    rcases κ with _ | _ | _
    · exact h _ (by unfold effBounds; split_ifs; simp)
    all_goals
      intro a
      rw [Finset.sum_eq_zero fun k _ => by simp [count_of_noInsDel he]]

theorem editList_of_noInsDel : ∀ (u : List α) (e : SIDPattern α), NoInsDel e →
    e.editList u = List.ofFn fun i : Fin u.length => (e i).sub.getD u[i]
  | [], _, _ => rfl
  | a :: u, e, he => by
    rw [SIDPattern.editList, editList_of_noInsDel u _ fun k => he (k + 1), List.ofFn_succ]
    simp [SIDEdit.apply, (he 0).1, (he 0).2]

theorem edit_fin_of_noInsDel [Inhabited α] {e : SIDPattern α} (he : NoInsDel e) (u : List α) :
    e.edit (.fin u) = .fin (List.ofFn fun i : Fin u.length => (e i).sub.getD u[i]) := by
  simp [SIDPattern.edit, editList_of_noInsDel u e he, (he u.length).1]

/-- Bounds windows of `ind s` for the bounds of `bs` that count substitutions. -/
def SubWindowed (bs : List SIDBound) (s : List Bool) : Prop :=
  ∀ b ∈ bs, SIDKind.sub ∈ b.kinds → IsWindowedSum b.m b.l (ind s)

theorem common_output_imp [Inhabited α] {bs : List SIDBound} (hsub : ∀ b ∈ bs, b.kinds ⊆ {.sub})
    {u w : List α} {z : WordSchema α} (hu : z ∈ (sid bs).outputs (.fin u))
    (hw : z ∈ (sid bs).outputs (.fin w)) :
    ∃ h : u.length = w.length, ∃ s₁ s₂ : List Bool, s₁.length = u.length ∧
      s₂.length = u.length ∧ (∀ i (hi : i < u.length), u[i] ≠ w[i] →
        s₁.getD i false = true ∨ s₂.getD i false = true) ∧
      SubWindowed (effBounds bs) s₁ ∧ SubWindowed (effBounds bs) s₂ := by
  obtain ⟨e₁, he₁, rfl⟩ := mem_outputs_sid.1 hu
  obtain ⟨e₂, he₂, hz⟩ := mem_outputs_sid.1 hw
  have h₁ := noInsDel_of_isAdmissible hsub he₁
  have h₂ := noInsDel_of_isAdmissible hsub he₂
  rw [edit_fin_of_noInsDel h₁, edit_fin_of_noInsDel h₂, WordSchema.fin.injEq] at hz
  have hlen : u.length = w.length := by simpa using congrArg List.length hz
  have hwin : ∀ e : SIDPattern α, NoInsDel e → e.IsAdmissible bs → SubWindowed (effBounds bs)
      (List.ofFn fun i : Fin u.length => (e i).sub.isSome) := fun e he ha b hb hs =>
    ((isAdmissible_iff_of_noInsDel bs he).1 ha b hb).mono fun k => by
      rw [count_of_noInsDel he]
      by_cases hk : k < u.length <;>
        simp [ind, hs, List.getD_eq_getElem?_getD, hk]
  refine ⟨hlen, _, _, List.length_ofFn, List.length_ofFn, fun i hi hne => ?_,
    hwin e₁ h₁ he₁, hwin e₂ h₂ he₂⟩
  have := congrArg (·[i]?) hz
  simp only [List.getElem?_ofFn, hi, hlen ▸ hi] at this
  by_contra hc
  simp only [List.getD_eq_getElem?_getD, List.length_ofFn, hi, getElem?_pos, List.getElem_ofFn,
    Option.getD_some, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none] at hc
  rcases h₁i : (e₁ i).sub <;> rcases h₂i : (e₂ i).sub <;> simp_all

/-- The pattern that substitutes `z[k]` at the positions `k` with `s.getD k false`. -/
def subPattern [Inhabited α] (s : List Bool) (z : List α) : SIDPattern α := fun k =>
  { sub := if s.getD k false then some (z.getD k default) else none }

theorem isAdmissible_subPattern [Inhabited α] {bs : List SIDBound} {s : List Bool}
    (hs : SubWindowed (effBounds bs) s) (z : List α) : (subPattern s z).IsAdmissible bs := by
  have he : NoInsDel (subPattern s z) := fun _ => ⟨rfl, rfl⟩
  refine (isAdmissible_iff_of_noInsDel bs he).2 fun b hb => ?_
  by_cases hsb : SIDKind.sub ∈ b.kinds
  · exact (hs b hb hsb).mono fun k => by
      rw [count_of_noInsDel he]
      simp [subPattern, ind, hsb]
  · intro a
    rw [Finset.sum_eq_zero fun k _ => by simp [count_of_noInsDel he, hsb]]
    exact Nat.zero_le _

theorem common_output_of [Inhabited α] {bs : List SIDBound} {u w : List α}
    (hlen : u.length = w.length) {s₁ s₂ : List Bool}
    (hd : ∀ i (hi : i < u.length), u[i] ≠ w[i] → s₁.getD i false = true ∨ s₂.getD i false = true)
    (hs₁ : SubWindowed (effBounds bs) s₁) (hs₂ : SubWindowed (effBounds bs) s₂) :
    ∃ z, z ∈ (sid bs).outputs (.fin u) ∧ z ∈ (sid bs).outputs (.fin w) := by
  let z : List α := List.ofFn fun i : Fin u.length => if s₁.getD i false then w[i] else u[i]
  have hz : ∀ i (hi : i < u.length), z.getD i default = if s₁.getD i false then w[i] else u[i] :=
    fun i hi => by simp [z, List.getD_eq_getElem?_getD, hi]
  refine ⟨.fin z, mem_outputs_sid.2 ⟨subPattern s₁ z, isAdmissible_subPattern hs₁ z, ?_⟩,
    mem_outputs_sid.2 ⟨subPattern s₂ z, isAdmissible_subPattern hs₂ z, ?_⟩⟩
  · rw [edit_fin_of_noInsDel fun _ => ⟨rfl, rfl⟩, WordSchema.fin.injEq]
    refine List.ext_getElem (by simp [z]) fun i h₁ _ => ?_
    have hi : i < u.length := by simpa [z] using h₁
    have := hz i hi
    by_cases h : s₁.getD i false <;> simp_all [subPattern, z]
  · rw [edit_fin_of_noInsDel fun _ => ⟨rfl, rfl⟩, WordSchema.fin.injEq]
    refine List.ext_getElem (by simp [z, hlen]) fun i h₁ _ => ?_
    have hi : i < u.length := by simpa [z] using h₁
    have := hz i hi
    have hd' := hd i hi
    by_cases h₂ : s₂.getD i false <;> by_cases h : s₁.getD i false <;>
      by_cases hu : u[i] = w[i] <;> simp_all [subPattern, z]

/-! ### The joint automaton -/

variable [DecidableEq α] (bs : List SIDBound) (K : Finset (List α))

/-- The length of the bit histories: at least every window length minus one. -/
def histLen : ℕ := ((effBounds bs).map (·.l)).sum

theorem le_histLen : ∀ b ∈ effBounds bs, b.l ≤ histLen bs + 1 := fun _ hb =>
  (List.le_sum_of_mem (List.mem_map_of_mem hb)).trans (Nat.le_succ _)

/-- The states of the joint automaton: the last positions in both factorizations, the bit
histories of both substitution sets, and whether the two words already differ; `none` rejects. -/
abbrev JointState := Option (Option (CodePos K) × Option (CodePos K) ×
  List.Vector Bool (histLen bs) × List.Vector Bool (histLen bs) × Bool)

instance : DecidableEq (JointState bs K) :=
  have : DecidableEq (CodePos K) := inferInstance
  have : DecidableEq (List.Vector Bool (histLen bs)) := inferInstance
  inferInstanceAs (DecidableEq (Option (_ × _ × _ × _ × Bool)))

/-- A letter of the joint automaton: a position in each factorization and a bit of each
substitution set. -/
structure JointLetter where
  /-- The position in the first factorization. -/
  pos₁ : CodePos K
  /-- The position in the second factorization. -/
  pos₂ : CodePos K
  /-- The bit of the first substitution set. -/
  sub₁ : Bool
  /-- The bit of the second substitution set. -/
  sub₂ : Bool
  deriving DecidableEq

/-- The letters of the joint automaton as tuples. -/
def JointLetter.equiv : JointLetter K ≃ CodePos K × CodePos K × Bool × Bool where
  toFun a := (a.pos₁, a.pos₂, a.sub₁, a.sub₂)
  invFun := fun (p₁, p₂, s₁, s₂) => ⟨p₁, p₂, s₁, s₂⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (JointLetter K) := Fintype.ofEquiv _ (JointLetter.equiv K).symm

/-- The step condition of the joint automaton. -/
def StepOk (q₁ q₂ : Option (CodePos K)) (h₁ h₂ : List Bool) (a : JointLetter K) : Prop :=
  Follows q₁ a.pos₁ ∧ Follows q₂ a.pos₂ ∧
    (a.pos₁.sym ≠ a.pos₂.sym → a.sub₁ = true ∨ a.sub₂ = true) ∧
    WindowsOk (effBounds bs) (a.sub₁ :: h₁) ∧ WindowsOk (effBounds bs) (a.sub₂ :: h₂)

instance (q₁ q₂ : Option (CodePos K)) (h₁ h₂ : List Bool) (a : JointLetter K) :
    Decidable (StepOk bs K q₁ q₂ h₁ h₂ a) := by
  unfold StepOk; infer_instance

/-- The transition function of the joint automaton. -/
def jointStep : JointState bs K → JointLetter K → JointState bs K
  | none, _ => none
  | some (q₁, q₂, h₁, h₂, d), a =>
    if StepOk bs K q₁ q₂ h₁.toList h₂.toList a then
      some (some a.pos₁, some a.pos₂, push a.sub₁ h₁, push a.sub₂ h₂,
        d || decide (a.pos₁.sym ≠ a.pos₂.sym))
    else none

/-- The accepting states: both factorizations end at a codeword end and the words differ. -/
def JointAccepting : JointState bs K → Prop
  | none => False
  | some (q₁, q₂, _, _, d) => Boundary q₁ ∧ Boundary q₂ ∧ d = true

instance : DecidablePred (JointAccepting bs K)
  | none => inferInstanceAs (Decidable False)
  | some _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The joint automaton: it accepts the parallel factorizations over `K` of two different words
of equal length, with two substitution sets that cover the positions where the words differ and
respect the bounds `effBounds bs`. -/
def jointDFA : DFA (JointLetter K) (JointState bs K) where
  step := jointStep bs K
  start := some (none, none, pad _ [], pad _ [], false)
  accept := {s | JointAccepting bs K s}

instance : DecidablePred (· ∈ (jointDFA bs K).accept) :=
  inferInstanceAs (DecidablePred (JointAccepting bs K))

theorem jointDFA_step : (jointDFA bs K).step = jointStep bs K := rfl

theorem evalFrom_none (x : List (JointLetter K)) : (jointDFA bs K).evalFrom none x = none := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [DFA.evalFrom_cons]; exact ih

theorem jointAccepting_evalFrom_iff : ∀ (x : List (JointLetter K)) (q₁ q₂ : Option (CodePos K))
    (r₁ r₂ : List Bool) (d : Bool),
    JointAccepting bs K ((jointDFA bs K).evalFrom (some (q₁, q₂, pad _ r₁, pad _ r₂, d)) x) ↔
      Trace q₁ (x.map (·.pos₁)) ∧ Trace q₂ (x.map (·.pos₂)) ∧
      (∀ a ∈ x, a.pos₁.sym ≠ a.pos₂.sym → a.sub₁ = true ∨ a.sub₂ = true) ∧
      WinOk (effBounds bs) r₁ (x.map (·.sub₁)) ∧ WinOk (effBounds bs) r₂ (x.map (·.sub₂)) ∧
      (d = true ∨ ∃ a ∈ x, a.pos₁.sym ≠ a.pos₂.sym)
  | [], q₁, q₂, r₁, r₂, d => by simp [JointAccepting, Trace, WinOk]
  | a :: x, q₁, q₂, r₁, r₂, d => by
    have hp := windowsOk_pad (le_histLen bs)
    rw [DFA.evalFrom_cons, jointDFA_step, jointStep]
    split_ifs with hc
    · rw [push_pad, push_pad, jointAccepting_evalFrom_iff x]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hc
      rw [hp] at h4 h5
      simp only [List.map_cons, Trace, WinOk, List.mem_cons,
        exists_eq_or_imp, forall_eq_or_imp, Bool.or_eq_true, decide_eq_true_eq]
      tauto
    · rw [evalFrom_none]
      simp only [JointAccepting, false_iff]
      rintro ⟨h1, h2, h3, h4, h5, -⟩
      exact hc ⟨h1.1, h2.1, h3 a (List.mem_cons_self ..), (hp _ _).2 h4.1, (hp _ _).2 h5.1⟩

end SIDCorrecting

open SIDCorrecting

variable [DecidableEq α] [Inhabited α] {bs : List SIDBound}

theorem exists_mem_accepts_jointDFA_imp {K : Finset (List α)} {x : List (JointLetter K)}
    (hx : x ∈ (jointDFA bs K).accepts) :
    ∃ u ∈ finMessages (K : Set (List α)), ∃ w ∈ finMessages (K : Set (List α)), u ≠ w ∧
      ¬Disjoint ((sid bs).outputs u) ((sid bs).outputs w) := by
  have := (jointAccepting_evalFrom_iff bs K x none none [] [] false).1 hx
  obtain ⟨ht₁, ht₂, hd, hw₁, hw₂, hne⟩ := this
  obtain ⟨L₁, hL₁⟩ := (trace_none_iff _).1 ht₁
  obtain ⟨L₂, hL₂⟩ := (trace_none_iff _).1 ht₂
  have hu : x.map (·.pos₁.sym) = (L₁.map Subtype.val).flatten := by
    rw [← map_sym_flatMap_trace, ← hL₁, List.map_map]; rfl
  have hw : x.map (·.pos₂.sym) = (L₂.map Subtype.val).flatten := by
    rw [← map_sym_flatMap_trace, ← hL₂, List.map_map]; rfl
  have hmem : ∀ L : List K, ∀ w ∈ L.map Subtype.val, w ∈ (K : Set (List α)) := fun L w hw => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hw
    exact c.property
  refine ⟨.fin (x.map (·.pos₁.sym)), ⟨L₁.map Subtype.val, hmem L₁, by rw [hu]⟩,
    .fin (x.map (·.pos₂.sym)), ⟨L₂.map Subtype.val, hmem L₂, by rw [hw]⟩, ?_, ?_⟩
  · simp only [ne_eq, WordSchema.fin.injEq]
    intro h
    obtain ⟨a, ha, hne⟩ := hne.resolve_left (by simp)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact hne (by simpa [List.getElem?_eq_getElem hi] using congrArg (·[i]?) h)
  · rw [Set.not_disjoint_iff]
    refine common_output_of (s₁ := x.map (·.sub₁)) (s₂ := x.map (·.sub₂)) (by simp)
      (fun i hi hne => ?_) ((winOk_nil_iff _ _).1 hw₁) ((winOk_nil_iff _ _).1 hw₂)
    have hi' : i < x.length := by simpa using hi
    have := hd x[i] (List.getElem_mem hi') (by simpa using hne)
    simpa [List.getD_eq_getElem?_getD, hi'] using this

omit [Inhabited α] in
theorem exists_mem_accepts_jointDFA_of_traces {K : Finset (List α)} {t₁ t₂ : List (CodePos K)}
    (ht₁ : Trace none t₁) (ht₂ : Trace none t₂) (hlen : t₂.length = t₁.length)
    {s₁ s₂ : List Bool} (hs₁ : s₁.length = t₁.length) (hs₂ : s₂.length = t₁.length)
    (hd : ∀ i (hi : i < t₁.length), t₁[i].sym ≠ (t₂[i]'(hlen ▸ hi)).sym →
      s₁.getD i false = true ∨ s₂.getD i false = true)
    (hw₁ : SubWindowed (effBounds bs) s₁) (hw₂ : SubWindowed (effBounds bs) s₂)
    (hne : t₁.map CodePos.sym ≠ t₂.map CodePos.sym) : ∃ x, x ∈ (jointDFA bs K).accepts := by
  let x : List (JointLetter K) := List.ofFn fun i : Fin t₁.length =>
    ⟨t₁[i], t₂[i]'(by omega), s₁[i]'(by omega), s₂[i]'(by omega)⟩
  have hlx : x.length = t₁.length := List.length_ofFn
  have hm₁ : x.map (·.pos₁) = t₁ :=
    List.ext_getElem (by rw [List.length_map, hlx]) fun i _ _ => by simp [x]
  have hm₂ : x.map (·.pos₂) = t₂ :=
    List.ext_getElem (by rw [List.length_map, hlx, hlen]) fun i _ _ => by simp [x]
  have hm₃ : x.map (·.sub₁) = s₁ :=
    List.ext_getElem (by rw [List.length_map, hlx, hs₁]) fun i _ _ => by simp [x]
  have hm₄ : x.map (·.sub₂) = s₂ :=
    List.ext_getElem (by rw [List.length_map, hlx, hs₂]) fun i _ _ => by simp [x]
  refine ⟨x, (jointAccepting_evalFrom_iff bs K x none none [] [] false).2
    ⟨hm₁ ▸ ht₁, hm₂ ▸ ht₂, ?_, hm₃ ▸ (winOk_nil_iff _ _).2 hw₁, hm₄ ▸ (winOk_nil_iff _ _).2 hw₂,
      ?_⟩⟩
  · intro a ha hne'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hin : i < t₁.length := hlx ▸ hi
    have := hd i hin (by simpa [x] using hne')
    simpa [x, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < s₁.length by rw [hs₁]; exact hin),
      List.getElem?_eq_getElem (show i < s₂.length by rw [hs₂]; exact hin)] using this
  · right
    have : ∃ i, ∃ hi : i < t₁.length, t₁[i].sym ≠ (t₂[i]'(hlen ▸ hi)).sym := by
      by_contra hc
      push Not at hc
      exact hne (List.ext_getElem (by simp [hlen]) fun i h₁ _ => by
        simpa using hc i (by simpa using h₁))
    obtain ⟨i, hi, hne'⟩ := this
    exact ⟨x[i]'(hlx ▸ hi), List.getElem_mem _, by simpa [x] using hne'⟩

theorem exists_mem_accepts_jointDFA_of (hsub : ∀ b ∈ bs, b.kinds ⊆ {.sub})
    {K : Finset (List α)} {u w : WordSchema α} (hu : u ∈ finMessages (K : Set (List α)))
    (hw : w ∈ finMessages (K : Set (List α))) (hne : u ≠ w)
    (hnd : ¬Disjoint ((sid bs).outputs u) ((sid bs).outputs w)) :
    ∃ x, x ∈ (jointDFA bs K).accepts := by
  obtain ⟨L₁, hL₁, rfl⟩ := hu
  obtain ⟨L₂, hL₂, rfl⟩ := hw
  obtain ⟨z, hz₁, hz₂⟩ := Set.not_disjoint_iff.1 hnd
  obtain ⟨hlen, s₁, s₂, hs₁, hs₂, hd, hw₁, hw₂⟩ := common_output_imp hsub hz₁ hz₂
  let t₁ := (L₁.pmap Subtype.mk fun c h => by simpa using hL₁ c h).flatMap (trace (K := K))
  let t₂ := (L₂.pmap Subtype.mk fun c h => by simpa using hL₂ c h).flatMap (trace (K := K))
  have ht₁ : t₁.map CodePos.sym = L₁.flatten := by
    simp only [t₁, map_sym_flatMap_trace, List.map_pmap, List.pmap_eq_map, List.map_id']
  have ht₂ : t₂.map CodePos.sym = L₂.flatten := by
    simp only [t₂, map_sym_flatMap_trace, List.map_pmap, List.pmap_eq_map, List.map_id']
  have hl₁ : t₁.length = L₁.flatten.length := by rw [← ht₁, List.length_map]
  have hl₂ : t₂.length = t₁.length := by rw [hl₁, hlen, ← ht₂, List.length_map]
  have hsym : ∀ i (hi : i < t₁.length), t₁[i].sym = L₁.flatten[i]'(hl₁ ▸ hi) ∧
      (t₂[i]'(hl₂ ▸ hi)).sym = L₂.flatten[i]'(hlen ▸ hl₁ ▸ hi) := fun i hi =>
    ⟨(List.getElem_map ..).symm.trans (List.getElem_of_eq ht₁ (by simpa using hi)),
      (List.getElem_map ..).symm.trans (List.getElem_of_eq ht₂ (by simpa [hl₂] using hi))⟩
  refine exists_mem_accepts_jointDFA_of_traces ((trace_none_iff _).2 ⟨_, rfl⟩)
    ((trace_none_iff _).2 ⟨_, rfl⟩) hl₂ (hs₁.trans hl₁.symm) (hs₂.trans hl₁.symm)
    (fun i hi h => hd i (hl₁ ▸ hi) (by rwa [← (hsym i hi).1, ← (hsym i hi).2])) hw₁ hw₂ ?_
  rw [ht₁, ht₂]
  exact fun h => hne (congrArg _ h)

/-- **[JurgensenKonstantinidis1997, Theorem 4.2, p. 535], for substitution SID channels and
`η = *`.** If every bound of `bs` counts only substitutions, a finite `K` is
`(sid bs, *)`-correcting exactly when it is uniquely decodable and the joint automaton accepts
no word. Both conditions are decidable (`decidableIsCorrectingSid`). -/
theorem isCorrecting_sid_iff (hsub : ∀ b ∈ bs, b.kinds ⊆ {.sub}) (K : Finset (List α)) :
    (sid bs).IsCorrecting (K : Set (List α)) ↔
      IsUniquelyDecodable (K : Set (List α)) ∧ ¬∃ x, x ∈ (jointDFA bs K).accepts := by
  refine and_congr_right fun _ => ⟨fun h ⟨x, hx⟩ => ?_, fun h u hu w hw hne => ?_⟩
  · obtain ⟨u, hu, w, hw, hne, hnd⟩ := exists_mem_accepts_jointDFA_imp hx
    exact hnd (h u hu w hw hne)
  · by_contra hnd
    exact h (exists_mem_accepts_jointDFA_of hsub hu hw hne hnd)

/-- **[JurgensenKonstantinidis1997, Theorem 4.2, p. 535], for substitution SID channels and
`η = *`.** It is decidable whether a finite `K` is `(sid bs, *)`-correcting when every bound of
`bs` counts only substitutions: by Sardinas–Patterson and DFA emptiness. -/
def decidableIsCorrectingSid (hsub : ∀ b ∈ bs, b.kinds ⊆ {.sub}) (K : Finset (List α)) :
    Decidable ((sid bs).IsCorrecting (K : Set (List α))) :=
  decidable_of_iff _ (isCorrecting_sid_iff hsub K).symm

/-- Theorem 4.2 for the substitution channels `substitution m l` (at most `m` substitutions in
any `l` consecutive symbols), for all `m` and `l`. -/
def decidableIsCorrectingSubstitution (m l : ℕ) (K : Finset (List α)) :
    Decidable ((substitution m l : Channel α).IsCorrecting (K : Set (List α))) :=
  decidableIsCorrectingSid (by simp) K

end Channel

end Cslib.Language
