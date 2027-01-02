/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelsSIDCorrecting
import CslibFrontier.Computability.Languages.Code.Homophonic

/-!
# Deciding correcting codes for all SID channels

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Theorem 4.2, p. 535] state that for
any finite `K ⊆ X⁺` and any SID channel `γ` it is decidable whether `K` is a `(γ, *)`-correcting
code; they cite [70], which we have not consulted. We prove it for every SID channel
`Channel.sid bs` of `ChannelsSID` (substitutions, insertions and deletions, any list of bounds);
the proof is ours.

The automaton `SIDDecide.editDFA K bs` reads a common output of two messages over `K` together
with how each message produces it: each side either inserts an output symbol, consumes an input
position (a codeword position, `SIDCorrecting.CodePos K`) and emits a symbol, or deletes an input
position. Each side keeps its last codeword position and a bounded history of its per-position
error profiles, so the state space is finite even though the two inputs may drift arbitrarily far
apart. The letters carry two output tracks, the two input words, and `K` is correcting exactly
when it is uniquely decodable and every accepted run has equal tracks
(`Channel.isCorrecting_sid_iff_editDFA`). The latter is decided by the delay argument of
`Homophonic.forall_filterMap_eq_of_short`: it suffices to check runs shorter than twice the
number of states. Inserted and substituted symbols range over the symbols of `K` and `default`;
this loses nothing, since mapping every other symbol to `default` preserves common outputs.

## Main results

* `Channel.isCorrecting_sid_iff_editDFA`: Theorem 4.2 for `η = *` as a reduction to
  Sardinas–Patterson and equal output tracks of `SIDDecide.editDFA`.
* `Channel.decidableIsCorrectingSidGeneral`: the resulting decision procedure.
-/

public section

namespace Cslib.Language

open InformationTheory

variable {α : Type*}

namespace Channel

namespace SIDDecide

open SIDCorrecting

/-! ### Error profiles -/

/-- The errors at one input position, with the number of insertions counted in `N`. -/
structure Profile (N : Type) where
  /-- The number of symbols inserted before the position. -/
  ins : N
  /-- Whether the position is deleted. -/
  del : Bool
  /-- Whether the position is substituted. -/
  sub : Bool
  deriving DecidableEq

instance {N : Type} [Fintype N] : Fintype (Profile N) :=
  Fintype.ofEquiv (N × Bool × Bool)
    { toFun := fun (i, d, s) => ⟨i, d, s⟩, invFun := fun x => (x.ins, x.del, x.sub),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- A profile with an exact number of insertions. -/
abbrev Prof := Profile ℕ

/-- The errors of a profile that the bound `b` counts. -/
@[expose] def cnt (b : SIDBound) (x : Prof) : ℕ :=
  (if SIDKind.ins ∈ b.kinds then x.ins else 0) + (if SIDKind.del ∈ b.kinds ∧ x.del then 1 else 0) +
    if SIDKind.sub ∈ b.kinds ∧ x.sub then 1 else 0

/-- The profile of an edit. -/
private def profOf (x : SIDEdit α) : Prof := ⟨x.ins.length, x.del, x.sub.isSome⟩

private theorem count_eq_cnt (x : SIDEdit α) (b : SIDBound) :
    x.count b.kinds = cnt b (profOf x) := by
  simp only [SIDEdit.count, cnt, profOf]
  congr

@[simp] private theorem profOf_default : profOf (default : SIDEdit α) = ⟨0, false, false⟩ := rfl

/-- The bounds of `bs` together with `({κ}, 0, 1)` for each kind `κ` that no bound mentions. -/
@[expose] def allBounds (bs : List SIDBound) : List SIDBound :=
  bs ++ ([SIDKind.sub, .ins, .del].filter fun κ => ∀ b ∈ bs, κ ∉ b.kinds).map
    fun κ => ⟨{κ}, 0, 1⟩

private theorem isAdmissible_iff_allBounds (bs : List SIDBound) (e : SIDPattern α) :
    e.IsAdmissible bs ↔ ∀ b ∈ allBounds bs, e.Admits b := by
  constructor
  · rintro ⟨hb, hκ⟩ b hb'
    rcases List.mem_append.1 hb' with hb' | hb'
    · exact hb b hb'
    · obtain ⟨κ, hκ', rfl⟩ := List.mem_map.1 hb'
      exact hκ κ (by simpa using (List.mem_filter.1 hκ').2)
  · intro h
    refine ⟨fun b hb => h b (List.mem_append_left _ hb), fun κ hκ => h _ ?_⟩
    refine List.mem_append_right _ (List.mem_map.2 ⟨κ, List.mem_filter.2 ⟨?_, by simpa using hκ⟩,
      rfl⟩)
    cases κ <;> simp

/-- The profiles `z` (the newest first) pass the window check of every bound of `allBounds bs`. -/
abbrev Chk (bs : List SIDBound) : List Prof → Prop := WindowSums (allBounds bs) (fun _ => True) cnt

private theorem winAll_chk_nil_iff (bs : List SIDBound) (P : List Prof) :
    WinAll (Chk bs) [] P ↔ ∀ b ∈ allBounds bs,
      IsWindowedSum b.m b.l (fun k => cnt b (P.getD k ⟨0, false, false⟩)) := by
  have hg : ∀ b, (fun k => cnt b (P.getD k ⟨0, false, false⟩)) =
      fun k => (P.map (cnt b)).getD k 0 := fun b => funext fun k => by
    rcases h : P[k]? with _ | x <;> simp [List.getD_eq_getElem?_getD, h, cnt]
  simp only [Chk, winAll_windowSums_nil_iff, hg, forall_const]

/-! ### Kinds of actions and the window machine -/

/-- What one action does to the window check: an insertion, or the errors at a consumed input
position (deleted, substituted). -/
private inductive Kd where
  | ins
  | pos (d s : Bool)

/-- Adds `n` insertions to the first profile. -/
private def bumpBy (n : ℕ) : List Prof → List Prof
  | [] => []
  | x :: P => { x with ins := x.ins + n } :: P

private theorem bumpBy_bumpBy (p q : ℕ) (P : List Prof) :
    bumpBy p (bumpBy q P) = bumpBy (q + p) P := by
  cases P <;> simp [bumpBy, Nat.add_assoc]

private theorem bumpBy_zero (P : List Prof) : bumpBy 0 P = P := by cases P <;> simp [bumpBy]

/-- The profiles of the input positions `0, …, |w|` produced by the kinds `ks`. -/
private def profs : List Kd → List Prof
  | [] => [⟨0, false, false⟩]
  | .ins :: ks => bumpBy 1 (profs ks)
  | .pos d s :: ks => ⟨0, d, s⟩ :: profs ks

private theorem profs_ne_nil : ∀ ks : List Kd, profs ks ≠ []
  | [] => by simp [profs]
  | .ins :: ks => by
    have := profs_ne_nil ks
    rcases h : profs ks with _ | ⟨x, P⟩
    · exact absurd h this
    · simp [profs, h, bumpBy]
  | .pos _ _ :: _ => by simp [profs]

/-- The window checks along the kinds `ks`, with `p` pending insertions and the earlier profiles
`r` (the newest first). -/
private def WM (bs : List SIDBound) : ℕ → List Prof → List Kd → Prop
  | p, r, [] => Chk bs (⟨p, false, false⟩ :: r)
  | p, r, .ins :: ks => WM bs (p + 1) r ks
  | p, r, .pos d s :: ks => Chk bs (⟨p, d, s⟩ :: r) ∧ WM bs 0 (⟨p, d, s⟩ :: r) ks

private theorem wm_iff (bs : List SIDBound) :
    ∀ (ks : List Kd) (p : ℕ) (r : List Prof), WM bs p r ks ↔ WinAll (Chk bs) r (bumpBy p (profs ks))
  | [], p, r => by simp [WM, profs, bumpBy, WinAll]
  | .ins :: ks, p, r => by
    rw [WM, wm_iff bs ks, profs, bumpBy_bumpBy, Nat.add_comm]
  | .pos d s :: ks, p, r => by
    rw [WM, wm_iff bs ks, profs, bumpBy_zero]
    simp [bumpBy, WinAll]

/-! ### Actions of one side -/

/-- The symbols that inserted and substituted symbols are drawn from: those of `K`, and
`default`. -/
@[expose] def syms [Inhabited α] [DecidableEq α] (K : Finset (List α)) : Finset α :=
  insert default (K.biUnion fun w => w.toFinset)

variable [Inhabited α] [DecidableEq α] {K : Finset (List α)}

private theorem sym_mem_syms (p : CodePos K) : p.sym ∈ syms K := by
  simp only [syms, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset]
  exact Or.inr ⟨p.1.val, p.1.property, List.getElem_mem _⟩

/-- The retraction of `α` onto `syms K`. -/
private def toSym (K : Finset (List α)) (c : α) : syms K :=
  if h : c ∈ syms K then ⟨c, h⟩ else ⟨default, by simp [syms]⟩

private theorem toSym_sym (p : CodePos K) : (toSym K p.sym).val = p.sym := by
  unfold toSym
  split
  · rfl
  · exact absurd (sym_mem_syms p) ‹_›

variable (K) in
/-- One action of a side: insert an output symbol, consume an input position and emit a symbol
(a substitution when it differs from the input symbol), or delete an input position. -/
inductive Act where
  | ins (c : syms K)
  | pass (p : CodePos K) (c : syms K)
  | del (p : CodePos K)

namespace Act

instance : DecidableEq (Act K)
  | ins c, ins c' => decidable_of_iff (c = c') (by simp)
  | pass p c, pass p' c' => decidable_of_iff (p = p' ∧ c = c') (by simp)
  | del p, del p' => decidable_of_iff (p = p') (by simp)
  | ins _, pass _ _ | ins _, del _ | pass _ _, ins _ | pass _ _, del _ | del _, ins _
  | del _, pass _ _ => isFalse (by simp)

instance : Fintype (Act K) :=
  Fintype.ofEquiv (syms K ⊕ (CodePos K × syms K) ⊕ CodePos K)
    { toFun := fun
        | .inl c => ins c
        | .inr (.inl (p, c)) => pass p c
        | .inr (.inr p) => del p
      invFun := fun
        | ins c => .inl c
        | pass p c => .inr (.inl (p, c))
        | del p => .inr (.inr p)
      left_inv := fun x => by rcases x with _ | _ | _ <;> rfl
      right_inv := fun a => by cases a <;> rfl }

/-- The emitted output symbol. -/
@[expose, simp] def emit : Act K → Option α
  | ins c => some c.val
  | pass _ c => some c.val
  | del _ => none

/-- The consumed input position. -/
@[expose, simp] def pos? : Act K → Option (CodePos K)
  | ins _ => none
  | pass p _ => some p
  | del p => some p

/-- The effect on the window checks. -/
@[simp] private def kind : Act K → Kd
  | ins _ => .ins
  | pass p c => .pos false (decide (c.val ≠ p.sym))
  | del _ => .pos true false

end Act

/-- The error pattern of a list of actions. -/
private def patOf : List (Act K) → SIDPattern α
  | [] => fun _ => default
  | .ins c :: A => fun k => if k = 0 then { patOf A 0 with ins := c.val :: (patOf A 0).ins }
      else patOf A k
  | .pass p c :: A => fun k => match k with
      | 0 => { sub := if c.val = p.sym then none else some c.val }
      | k + 1 => patOf A k
  | .del _ :: A => fun k => match k with
      | 0 => { del := true }
      | k + 1 => patOf A k

private theorem profOf_patOf : ∀ (A : List (Act K)) (k : ℕ),
    profOf (patOf A k) = (profs (A.map Act.kind)).getD k ⟨0, false, false⟩
  | [], k => by
    rcases k with _ | k <;> simp [patOf, profs]
  | .ins c :: A, k => by
    obtain ⟨x, P, hx⟩ := List.exists_cons_of_ne_nil (profs_ne_nil (A.map Act.kind))
    have ih := profOf_patOf A
    rcases k with _ | k
    · have := ih 0
      rw [hx] at this
      simp only [patOf, List.map_cons, Act.kind, profs, hx, bumpBy, ite_true] at this ⊢
      simp only [profOf, List.length_cons] at this ⊢
      simp only [List.getD_cons_zero] at this ⊢
      rw [← this]
    · have := ih (k + 1)
      rw [hx] at this
      simpa [patOf, Act.kind, profs, hx, bumpBy] using this
  | .pass p c :: A, k => by
    rcases k with _ | k
    · simp only [patOf, List.map_cons, Act.kind, profs, profOf, List.getD_cons_zero]
      by_cases hc : c.val = p.sym <;> simp [hc]
    · simpa [patOf, Act.kind, profs] using profOf_patOf A k
  | .del p :: A, k => by
    rcases k with _ | k
    · simp [patOf, Act.kind, profs, profOf]
    · simpa [patOf, Act.kind, profs] using profOf_patOf A k

private theorem isAdmissible_patOf_iff (bs : List SIDBound) (A : List (Act K)) :
    (patOf A).IsAdmissible bs ↔ WM bs 0 [] (A.map Act.kind) := by
  rw [isAdmissible_iff_allBounds, wm_iff]
  rw [bumpBy_zero, winAll_chk_nil_iff]
  refine forall₂_congr fun b _ => ?_
  simp only [SIDPattern.Admits, count_eq_cnt, profOf_patOf]

/-- The consumed input word. -/
private def consumed (A : List (Act K)) : List α := (A.filterMap Act.pos?).map CodePos.sym

private theorem edit_patOf : ∀ A : List (Act K),
    (patOf A).editList (consumed A) ++ (patOf A (consumed A).length).ins = A.filterMap Act.emit
  | [] => by simp [consumed, patOf, SIDPattern.editList]
  | .ins c :: A => by
    have ih := edit_patOf A
    simp only [consumed, List.filterMap_cons, Act.pos?, Act.emit] at ih ⊢
    rcases h : (A.filterMap Act.pos?).map CodePos.sym with _ | ⟨a, u⟩
    · rw [h] at ih
      simpa [patOf, SIDPattern.editList] using ih
    · rw [h] at ih
      simp only [SIDPattern.editList, List.length_cons] at ih ⊢
      simp only [patOf, Nat.add_one_ne_zero, ite_false, ite_true, SIDEdit.apply] at ih ⊢
      simp only [List.cons_append, ← ih, List.append_assoc]
  | .pass p c :: A => by
    have ih := edit_patOf A
    simp only [consumed, List.filterMap_cons, Act.pos?, Act.emit, List.map_cons,
      SIDPattern.editList, List.length_cons] at ih ⊢
    rw [← ih]
    by_cases hc : c.val = p.sym <;> simp [patOf, SIDEdit.apply, hc]
  | .del p :: A => by
    have ih := edit_patOf A
    simp only [consumed, List.filterMap_cons, Act.pos?, Act.emit, List.map_cons,
      SIDPattern.editList, List.length_cons] at ih ⊢
    rw [← ih]
    simp [patOf, SIDEdit.apply]

/-! ### From error patterns to actions -/

/-- The insertion actions of the symbols `xs`, retracted to `syms K`. -/
private def insActs (K : Finset (List α)) (xs : List α) : List (Act K) :=
  xs.map fun c => .ins (toSym K c)

/-- The actions that apply the pattern `e` to the input positions `ps`, with all inserted and
substituted symbols retracted to `syms K`. -/
private def actsOf (e : SIDPattern α) : List (CodePos K) → List (Act K)
  | [] => insActs K (e 0).ins
  | p :: ps => insActs K (e 0).ins ++
      (if (e 0).del then Act.del p else .pass p (toSym K ((e 0).sub.getD p.sym))) ::
        actsOf (fun k => e (k + 1)) ps

private theorem filterMap_pos_actsOf : ∀ (e : SIDPattern α) (ps : List (CodePos K)),
    (actsOf e ps).filterMap Act.pos? = ps
  | e, [] => by simp [actsOf, insActs, List.filterMap_map, Function.comp_def]
  | e, p :: ps => by
    have := filterMap_pos_actsOf (fun k => e (k + 1)) ps
    by_cases hd : (e 0).del <;>
      simp [actsOf, insActs, List.filterMap_map, Function.comp_def, hd, this]

private theorem filterMap_emit_actsOf : ∀ (e : SIDPattern α) (ps : List (CodePos K)),
    (actsOf e ps).filterMap Act.emit =
      (e.editList (ps.map CodePos.sym) ++ (e ps.length).ins).map fun c => (toSym K c).val
  | e, [] => by
    simp [actsOf, insActs, List.filterMap_map, Function.comp_def, SIDPattern.editList]
  | e, p :: ps => by
    have := filterMap_emit_actsOf (fun k => e (k + 1)) ps
    by_cases hd : (e 0).del <;>
      simp [actsOf, insActs, List.filterMap_map, Function.comp_def, hd, this,
        SIDPattern.editList, SIDEdit.apply, List.filterMap_cons]

private theorem patOf_insActs (xs : List α) (A : List (Act K)) (k : ℕ) :
    patOf (insActs K xs ++ A) k = if k = 0 then
      { patOf A 0 with ins := xs.map (fun c => (toSym K c).val) ++ (patOf A 0).ins }
      else patOf A k := by
  induction xs generalizing k with
  | nil => split_ifs with hk <;> simp [insActs, hk]
  | cons c xs ih =>
    have h0 := ih 0
    simp only [insActs, ite_true] at h0 ih
    simp only [insActs, List.map_cons, List.cons_append, patOf]
    split_ifs with hk
    · rw [h0]
    · rw [ih k]
      simp [hk]

private theorem le_patOf_actsOf : ∀ (e : SIDPattern α) (ps : List (CodePos K)) (k : ℕ),
    (patOf (actsOf e ps) k).Le (e k)
  | e, [], k => by
    have := patOf_insActs (K := K) (e 0).ins [] k
    rw [List.append_nil] at this
    rw [actsOf, this]
    split_ifs with hk
    · subst hk
      simp [SIDEdit.Le, patOf]
    · simp [SIDEdit.Le, patOf]
  | e, p :: ps, k => by
    rw [actsOf, patOf_insActs]
    split_ifs with hk hd hd
    · subst hk
      simp [SIDEdit.Le, patOf, hd]
    · subst hk
      refine ⟨by simp [patOf], by simp [patOf], ?_⟩
      rcases h : (e 0).sub with _ | c
      · simp [patOf, toSym_sym]
      · simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      exact le_patOf_actsOf (fun k => e (k + 1)) ps k
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      exact le_patOf_actsOf (fun k => e (k + 1)) ps k

/-! ### The side machine -/

private theorem sum_le_iff_of_close {f g : Prof → ℕ} {m : ℕ}
    (h : ∀ y, f y = g y ∨ (m < f y ∧ m < g y)) (L : List Prof) :
    (L.map f).sum ≤ m ↔ (L.map g).sum ≤ m := by
  by_cases hall : ∀ y ∈ L, f y = g y
  · rw [List.map_congr_left hall]
  push Not at hall
  obtain ⟨y, hy, hne⟩ := hall
  obtain ⟨hf, hg⟩ := (h y).resolve_left hne
  have h₁ := List.le_sum_of_mem (List.mem_map_of_mem (f := f) hy)
  have h₂ := List.le_sum_of_mem (List.mem_map_of_mem (f := g) hy)
  constructor <;> intro <;> omega

variable (bs : List SIDBound)

/-- The cap on pending insertions: larger than every `m` of `allBounds bs`. -/
@[expose] def capC : ℕ := ((allBounds bs).map (·.m)).sum + 1

/-- The length of the profile history: at least every window length minus one. -/
@[expose] def histH : ℕ := ((allBounds bs).map (·.l)).sum

private theorem lt_capC : ∀ b ∈ allBounds bs, b.m < capC bs := fun _ hb =>
  Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem hb))

private theorem le_histH : ∀ b ∈ allBounds bs, b.l ≤ histH bs + 1 := fun _ hb =>
  (List.le_sum_of_mem (List.mem_map_of_mem hb)).trans (Nat.le_succ _)

/-- A profile with the insertion count capped at `capC bs`. -/
abbrev CProf := Profile (Fin (capC bs + 1))

/-- The profile of a capped profile. -/
@[expose] def toProf (y : CProf bs) : Prof := ⟨y.ins.val, y.del, y.sub⟩

/-- Caps a number at `capC bs`. -/
@[expose] def capN (p : ℕ) : Fin (capC bs + 1) := ⟨min p (capC bs), by omega⟩

/-- Caps the insertion count of a profile. -/
@[expose] def capP (x : Prof) : CProf bs := ⟨capN bs x.ins, x.del, x.sub⟩

variable (K) in
/-- The state of one side of the joint automaton. -/
structure SideState where
  /-- The last consumed codeword position, if any. -/
  last : Option (CodePos K)
  /-- The insertions pending before the next input position, capped at `capC bs`. -/
  pending : Fin (capC bs + 1)
  /-- The capped profiles of the last `histH bs` input positions (the newest first, padded). -/
  hist : List.Vector (CProf bs) (histH bs)
  deriving DecidableEq

instance : Fintype (SideState K bs) :=
  Fintype.ofEquiv (Option (CodePos K) × Fin (capC bs + 1) × List.Vector (CProf bs) (histH bs))
    { toFun := fun (q, pc, h) => ⟨q, pc, h⟩, invFun := fun s => (s.last, s.pending, s.hist),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- The history of the profiles `r` (the newest first). -/
@[expose] def histOf (r : List Prof) : List.Vector (CProf bs) (histH bs) :=
  pad (capP bs ⟨0, false, false⟩) (histH bs) (r.map (capP bs))

/-- The window checks for the newest profile `y` after the history `h`. -/
@[expose] def ChkC (y : CProf bs) (h : List.Vector (CProf bs) (histH bs)) : Prop :=
  Chk bs ((y :: h.toList).map (toProf bs))

instance (y : CProf bs) (h : List.Vector (CProf bs) (histH bs)) :
    Decidable (ChkC bs y h) := by
  unfold ChkC; infer_instance

private theorem push_histOf (x : Prof) (r : List Prof) :
    push (capP bs x) (histOf bs r) = histOf bs (x :: r) := by
  simp only [histOf, push_pad, List.map_cons]

private theorem chkC_iff (x : Prof) (r : List Prof) :
    ChkC bs (capP bs x) (histOf bs r) ↔ Chk bs (x :: r) := by
  unfold ChkC Chk WindowSums
  refine forall₂_congr fun b hb => imp_congr_right fun _ => ?_
  have hl := le_histH bs b hb
  have hm := lt_capC bs b hb
  have hclose : ∀ y, cnt b (toProf bs (capP bs y)) = cnt b y ∨
      (b.m < cnt b (toProf bs (capP bs y)) ∧ b.m < cnt b y) := fun y => by
    by_cases hy : y.ins ≤ capC bs
    · left; simp [toProf, capP, capN, min_eq_left hy]
    · by_cases hi : SIDKind.ins ∈ b.kinds
      · right; simp only [cnt, toProf, capP, capN, hi, ite_true]; omega
      · left
        simp only [cnt, hi, toProf, capP, ite_false]
        congr
  have key : ((((capP bs x :: (histOf bs r).toList).map (toProf bs)).map (cnt b)).take b.l) =
      (((x :: r).take b.l).map fun y => cnt b (toProf bs (capP bs y))) ++
        List.replicate (b.l - (r.length + 1)) 0 := by
    have hh : (histOf bs r).toList =
        ((r ++ List.replicate (histH bs) (⟨0, false, false⟩ : Prof)).map (capP bs)).take
          (histH bs) := by
      simp [histOf, pad, List.Vector.toList, List.map_replicate]
    rcases hb' : b.l with _ | l
    · simp
    simp only [hh, List.map_cons, List.take_succ_cons, List.map_take,
      List.map_map, List.take_take, min_eq_left (show l ≤ histH bs by omega), List.map_append,
      List.take_append, List.map_replicate, List.length_map, List.take_replicate]
    simp only [cnt, toProf, capP, capN, Function.comp_def, List.length_take, List.length_map,
      tsub_le_iff_right, le_add_iff_nonneg_right, zero_le, inf_of_le_left, Fin.zero_eta,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, ite_self, Bool.false_eq_true, and_false, ↓reduceIte,
      add_zero, Nat.reduceSubDiff, List.cons_append, List.cons.injEq, true_and]
    congr 2
    omega
  rw [key, List.sum_append, List.sum_replicate, smul_zero, add_zero, ← List.map_take,
    sum_le_iff_of_close hclose]

private theorem capN_succ (p : ℕ) : capN bs ((capN bs p).val + 1) = capN bs (p + 1) := by
  apply Fin.ext
  simp only [capN]
  omega

/-- A step on a consumed input position `p` with deletion flag `d` and substitution flag `sb`. -/
@[expose] def posStep (s : SideState K bs) (p : CodePos K) (d sb : Bool) :
    Option (SideState K bs) :=
  if Follows s.last p ∧ ChkC bs ⟨s.pending, d, sb⟩ s.hist then
    some ⟨some p, capN bs 0, push ⟨s.pending, d, sb⟩ s.hist⟩
  else none

/-- One step of a side. -/
@[expose] def sideStep : SideState K bs → Act K → Option (SideState K bs)
  | s, .ins _ => some ⟨s.last, capN bs (s.pending.val + 1), s.hist⟩
  | s, .pass p c => posStep bs s p false (decide (c.val ≠ p.sym))
  | s, .del p => posStep bs s p true false

/-- A side may stop: its factorization ends at a codeword end and the final window checks pass. -/
@[expose] def SideFinal : SideState K bs → Prop
  | s => Boundary s.last ∧ ChkC bs ⟨s.pending, false, false⟩ s.hist

instance : DecidablePred (SideFinal (K := K) bs) := fun _ => by
  unfold SideFinal; infer_instance

/-- Runs a side on a list of actions. -/
private def sideRun : SideState K bs → List (Act K) → Option (SideState K bs)
  | s, [] => some s
  | s, a :: A => (sideStep bs s a).bind fun t => sideRun t A

/-- A run of a side ends in a final state. -/
private def SAcc : Option (SideState K bs) → Prop
  | none => False
  | some s => SideFinal bs s

private theorem sAcc_posStep (q : Option (CodePos K)) (p : ℕ) (r : List Prof) (p' : CodePos K)
    (d sb : Bool) (A : List (Act K)) :
    SAcc bs ((posStep bs ⟨q, capN bs p, histOf bs r⟩ p' d sb).bind fun t => sideRun bs t A) ↔
      Follows q p' ∧ Chk bs (⟨p, d, sb⟩ :: r) ∧
        SAcc bs (sideRun bs ⟨some p', capN bs 0, histOf bs (⟨p, d, sb⟩ :: r)⟩ A) := by
  have hc := chkC_iff bs ⟨p, d, sb⟩ r
  simp only [capP] at hc
  rw [posStep]
  split_ifs with h
  · rw [Option.bind_some, ← hc, ← push_histOf]
    exact ⟨fun h' => ⟨h.1, h.2, h'⟩, fun h' => h'.2.2⟩
  · simp only [Option.bind_none, SAcc, false_iff]
    rintro ⟨h₁, h₂, -⟩
    exact h ⟨h₁, hc.2 h₂⟩

private theorem sAcc_sideRun_iff : ∀ (A : List (Act K)) (q : Option (CodePos K)) (p : ℕ)
    (r : List Prof), SAcc bs (sideRun bs ⟨q, capN bs p, histOf bs r⟩ A) ↔
      Trace q (A.filterMap Act.pos?) ∧ WM bs p r (A.map Act.kind)
  | [], q, p, r => by
    have := chkC_iff bs ⟨p, false, false⟩ r
    simp only [capP] at this
    simp [sideRun, SAcc, SideFinal, Trace, WM, this]
  | .ins c :: A, q, p, r => by
    simp only [sideRun, sideStep, Option.bind_some, capN_succ, List.filterMap_cons,
      Act.pos?, List.map_cons, Act.kind, WM]
    exact sAcc_sideRun_iff A q (p + 1) r
  | .pass p' c :: A, q, p, r => by
    simp only [sideRun, sideStep, sAcc_posStep, sAcc_sideRun_iff A, List.filterMap_cons,
      Act.pos?, List.map_cons, Act.kind, WM, Trace]
    tauto
  | .del p' :: A, q, p, r => by
    simp only [sideRun, sideStep, sAcc_posStep, sAcc_sideRun_iff A, List.filterMap_cons,
      Act.pos?, List.map_cons, Act.kind, WM, Trace]
    tauto

/-- The start state of a side. -/
@[expose] def sideStart : SideState K bs := ⟨none, capN bs 0, histOf bs []⟩

private theorem sAcc_sideRun_start_iff (A : List (Act K)) :
    SAcc bs (sideRun bs (sideStart bs) A) ↔
      Trace none (A.filterMap Act.pos?) ∧ (patOf A).IsAdmissible bs := by
  rw [sideStart, sAcc_sideRun_iff, isAdmissible_patOf_iff]

/-! ### The joint automaton -/

variable (K) in
/-- The states of the joint automaton: a state of each side; `none` rejects. -/
abbrev JState := Option (SideState K bs × SideState K bs)

variable (K) in
/-- A letter of the joint automaton: an optional action of each side. -/
abbrev JLetter := Option (Act K) × Option (Act K)

instance : DecidableEq (JState K bs) :=
  have : DecidableEq (CodePos K) := inferInstance
  have : DecidableEq (List.Vector (CProf bs) (histH bs)) := inferInstance
  inferInstanceAs (DecidableEq (Option (_ × _)))

/-- The symbol an optional action emits. -/
@[expose] def em (x : Option (Act K)) : Option α := x.bind Act.emit

/-- A step of a side on an optional action. -/
@[expose] def oStep (s : SideState K bs) : Option (Act K) → Option (SideState K bs)
  | none => some s
  | some a => sideStep bs s a

/-- Pairs two optional side states. -/
@[expose] def pairO (o₁ o₂ : Option (SideState K bs)) : JState K bs :=
  o₁.bind fun t₁ => o₂.map fun t₂ => (t₁, t₂)

/-- The transition function: both sides must emit the same symbol, or nothing. -/
@[expose] def jStep : JState K bs → JLetter K → JState K bs
  | none, _ => none
  | some (s₁, s₂), x => if em x.1 = em x.2 then pairO bs (oStep bs s₁ x.1) (oStep bs s₂ x.2)
      else none

/-- The accepting states: both sides may stop. -/
@[expose] def JAcc : JState K bs → Prop
  | none => False
  | some (s₁, s₂) => SideFinal bs s₁ ∧ SideFinal bs s₂

instance : DecidablePred (JAcc (K := K) bs)
  | none => inferInstanceAs (Decidable False)
  | some _ => inferInstanceAs (Decidable (_ ∧ _))

variable (K) in
/-- The joint automaton of `sid bs` and `K`: its runs are the ways in which two messages over `K`
produce one common output. -/
@[expose] def editDFA : DFA (JLetter K) (JState K bs) where
  step := jStep bs
  start := some (sideStart bs, sideStart bs)
  accept := {s | JAcc bs s}

instance : DecidablePred (· ∈ (editDFA K bs).accept) :=
  inferInstanceAs (DecidablePred (JAcc bs))

private theorem evalFrom_none (z : List (JLetter K)) : (editDFA K bs).evalFrom none z = none := by
  induction z with
  | nil => rfl
  | cons x z ih => rw [DFA.evalFrom_cons]; exact ih

private theorem bind_oStep (s : SideState K bs) (x : JLetter K) (z : List (JLetter K))
    (f : JLetter K → Option (Act K)) :
    (oStep bs s (f x)).bind (fun t => sideRun bs t (z.filterMap f)) =
      sideRun bs s ((x :: z).filterMap f) := by
  rcases h : f x with _ | a
  · simp [oStep, h]
  · simp [oStep, h, sideRun]

private theorem jAcc_evalFrom_iff : ∀ (z : List (JLetter K)) (o₁ o₂ : Option (SideState K bs)),
    JAcc bs ((editDFA K bs).evalFrom (pairO bs o₁ o₂) z) ↔ (∀ x ∈ z, em x.1 = em x.2) ∧
      SAcc bs (o₁.bind fun t => sideRun bs t (z.filterMap Prod.fst)) ∧
      SAcc bs (o₂.bind fun t => sideRun bs t (z.filterMap Prod.snd))
  | [], o₁, o₂ => by
    rcases o₁ with _ | s₁ <;> rcases o₂ with _ | s₂ <;> simp [pairO, JAcc, SAcc, sideRun]
  | x :: z, none, o₂ => by
    simp only [pairO, Option.bind_none]
    rw [evalFrom_none]
    simp [JAcc, SAcc]
  | x :: z, some s₁, none => by
    simp only [pairO, Option.bind_some, Option.map_none]
    rw [evalFrom_none]
    simp [JAcc, SAcc]
  | x :: z, some s₁, some s₂ => by
    rw [DFA.evalFrom_cons]
    change JAcc bs ((editDFA K bs).evalFrom (jStep bs (some (s₁, s₂)) x) z) ↔ _
    rw [jStep]
    split_ifs with hx
    · rw [jAcc_evalFrom_iff z, bind_oStep bs s₁ x z Prod.fst, bind_oStep bs s₂ x z Prod.snd]
      simp only [Option.bind_some, List.forall_mem_cons]
      tauto
    · simp only [evalFrom_none, JAcc, List.forall_mem_cons, false_iff]
      exact fun h => hx h.1.1

/-- The input symbol consumed by the first side. -/
@[expose] def out₁ (x : JLetter K) : Option α := x.1.bind fun a => a.pos?.map CodePos.sym

/-- The input symbol consumed by the second side. -/
@[expose] def out₂ (x : JLetter K) : Option α := x.2.bind fun a => a.pos?.map CodePos.sym

private theorem filterMap_out (f : JLetter K → Option (Act K)) (z : List (JLetter K)) :
    z.filterMap (fun x => (f x).bind fun a => a.pos?.map CodePos.sym) =
      consumed (z.filterMap f) := by
  induction z with
  | nil => rfl
  | cons x z ih =>
    rcases h : f x with _ | a
    · simp only [List.filterMap_cons, h, Option.bind_none]
      exact ih
    · rcases hp : a.pos? with _ | p <;> simp_all [consumed]

private theorem filterMap_emit_filterMap (f : JLetter K → Option (Act K)) (z : List (JLetter K)) :
    (z.filterMap f).filterMap Act.emit = z.filterMap fun x => em (f x) := by
  rw [List.filterMap_filterMap]
  rfl

/-- Two action lists with the same emitted symbols interleave into a run of letters. -/
private theorem exists_merge : ∀ (A₁ A₂ : List (Act K)),
    A₁.filterMap Act.emit = A₂.filterMap Act.emit →
    ∃ z : List (JLetter K), z.filterMap Prod.fst = A₁ ∧ z.filterMap Prod.snd = A₂ ∧
      ∀ x ∈ z, em x.1 = em x.2
  | [], [], _ => ⟨[], rfl, rfl, by simp⟩
  | a :: A₁, [], h => by
    rcases ha : a.emit with _ | c
    · obtain ⟨z, h₁, h₂, h₃⟩ := exists_merge A₁ [] (by simpa only [List.filterMap_cons, ha] using h)
      refine ⟨(some a, none) :: z, by simp [h₁], by simp [h₂], ?_⟩
      simp only [List.forall_mem_cons, em, Option.bind_some, Option.bind_none, ha]
      exact ⟨trivial, h₃⟩
    · simp only [List.filterMap_cons, ha, List.filterMap_nil, reduceCtorEq] at h
  | [], b :: A₂, h => by
    rcases hb : b.emit with _ | c'
    · obtain ⟨z, h₁, h₂, h₃⟩ := exists_merge [] A₂ (by simpa only [List.filterMap_cons, hb] using h)
      refine ⟨(none, some b) :: z, by simp [h₁], by simp [h₂], ?_⟩
      simp only [List.forall_mem_cons, em, Option.bind_some, Option.bind_none, hb]
      exact ⟨trivial, h₃⟩
    · simp only [List.filterMap_cons, hb, List.filterMap_nil, reduceCtorEq] at h
  | a :: A₁, b :: A₂, h => by
    rcases ha : a.emit with _ | c
    · obtain ⟨z, h₁, h₂, h₃⟩ := exists_merge A₁ (b :: A₂)
        (by simpa only [List.filterMap_cons, ha] using h)
      refine ⟨(some a, none) :: z, by simp [h₁], by simp [h₂], ?_⟩
      simp only [List.forall_mem_cons, em, Option.bind_some, Option.bind_none, ha]
      exact ⟨trivial, h₃⟩
    rcases hb : b.emit with _ | c'
    · obtain ⟨z, h₁, h₂, h₃⟩ := exists_merge (a :: A₁) A₂
        (by simpa only [List.filterMap_cons, hb] using h)
      refine ⟨(none, some b) :: z, by simp [h₁], by simp [h₂], ?_⟩
      simp only [List.forall_mem_cons, em, Option.bind_some, Option.bind_none, hb]
      exact ⟨trivial, h₃⟩
    simp only [List.filterMap_cons, ha, hb, List.cons.injEq] at h
    obtain ⟨z, h₁, h₂, h₃⟩ := exists_merge A₁ A₂ h.2
    refine ⟨(some a, some b) :: z, by simp [h₁], by simp [h₂], ?_⟩
    simp only [List.forall_mem_cons, em, Option.bind_some, ha, hb, h.1]
    exact ⟨trivial, h₃⟩
termination_by A₁ A₂ => A₁.length + A₂.length

private theorem filterMap_out₁ (z : List (JLetter K)) :
    z.filterMap out₁ = consumed (z.filterMap Prod.fst) := filterMap_out Prod.fst z

private theorem filterMap_out₂ (z : List (JLetter K)) :
    z.filterMap out₂ = consumed (z.filterMap Prod.snd) := filterMap_out Prod.snd z

end SIDDecide

open SIDCorrecting SIDDecide

variable [DecidableEq α] [Inhabited α] {bs : List SIDBound}

private theorem mem_outputs_of_sAcc {K : Finset (List α)} {A : List (Act K)}
    (h : (patOf A).IsAdmissible bs) :
    WordSchema.fin (A.filterMap Act.emit) ∈ (sid bs).outputs (.fin (consumed A)) :=
  mem_outputs_sid.2 ⟨patOf A, h, by rw [SIDPattern.edit, edit_patOf]⟩

private theorem exists_of_mem_accepts_editDFA {K : Finset (List α)} {z : List (JLetter K)}
    (hz : z ∈ (editDFA K bs).accepts) (hne : z.filterMap out₁ ≠ z.filterMap out₂) :
    ∃ u ∈ finMessages (K : Set (List α)), ∃ w ∈ finMessages (K : Set (List α)), u ≠ w ∧
      ¬Disjoint ((sid bs).outputs u) ((sid bs).outputs w) := by
  obtain ⟨hem, h₁, h₂⟩ := (jAcc_evalFrom_iff bs z (some (sideStart bs)) (some (sideStart bs))).1 hz
  simp only [Option.bind_some, sAcc_sideRun_start_iff] at h₁ h₂
  have hout : (z.filterMap Prod.fst).filterMap Act.emit =
      (z.filterMap Prod.snd).filterMap Act.emit := by
    rw [filterMap_emit_filterMap, filterMap_emit_filterMap]
    exact List.filterMap_congr rfl hem
  refine ⟨_, mem_finMessages_iff_trace.2 ⟨_, h₁.1, rfl⟩, _,
    mem_finMessages_iff_trace.2 ⟨_, h₂.1, rfl⟩, ?_,
    Set.not_disjoint_iff.2 ⟨_, mem_outputs_of_sAcc h₁.2, hout ▸ mem_outputs_of_sAcc h₂.2⟩⟩
  rw [filterMap_out₁, filterMap_out₂] at hne
  exact fun h => hne (WordSchema.fin.inj h)

private theorem mem_accepts_editDFA_of {K : Finset (List α)} {u w : WordSchema α}
    (hu : u ∈ finMessages (K : Set (List α))) (hw : w ∈ finMessages (K : Set (List α)))
    (hne : u ≠ w) (hnd : ¬Disjoint ((sid bs).outputs u) ((sid bs).outputs w)) :
    ∃ z ∈ (editDFA K bs).accepts, z.filterMap out₁ ≠ z.filterMap out₂ := by
  obtain ⟨ps₁, ht₁, rfl⟩ := mem_finMessages_iff_trace.1 hu
  obtain ⟨ps₂, ht₂, rfl⟩ := mem_finMessages_iff_trace.1 hw
  obtain ⟨z', hz₁, hz₂⟩ := Set.not_disjoint_iff.1 hnd
  obtain ⟨e₁, he₁, rfl⟩ := mem_outputs_sid.1 hz₁
  obtain ⟨e₂, he₂, hz⟩ := mem_outputs_sid.1 hz₂
  simp only [SIDPattern.edit, WordSchema.fin.injEq, List.length_map] at hz
  obtain ⟨z, h₁, h₂, h₃⟩ := exists_merge (actsOf e₁ ps₁) (actsOf e₂ ps₂) (by
    rw [filterMap_emit_actsOf, filterMap_emit_actsOf, hz])
  refine ⟨z, (jAcc_evalFrom_iff bs z (some (sideStart bs)) (some (sideStart bs))).2
    ⟨h₃, ?_, ?_⟩, ?_⟩
  · simp only [Option.bind_some, sAcc_sideRun_start_iff, h₁, filterMap_pos_actsOf]
    exact ⟨ht₁, he₁.of_le (le_patOf_actsOf e₁ _)⟩
  · simp only [Option.bind_some, sAcc_sideRun_start_iff, h₂, filterMap_pos_actsOf]
    exact ⟨ht₂, he₂.of_le (le_patOf_actsOf e₂ _)⟩
  · rw [filterMap_out₁, filterMap_out₂, h₁, h₂, consumed, consumed, filterMap_pos_actsOf,
      filterMap_pos_actsOf]
    exact fun h => hne (congrArg _ h)

/-- **[JurgensenKonstantinidis1997, Theorem 4.2, p. 535], for `η = *`.** For every SID channel
`sid bs` and every finite `K`, `K` is `(sid bs, *)`-correcting exactly when it is uniquely
decodable and every accepted run of the joint automaton `SIDDecide.editDFA K bs` consumes the same
input word on both sides. This reduction is original; the chapter only cites [70]. -/
theorem isCorrecting_sid_iff_editDFA (bs : List SIDBound) (K : Finset (List α)) :
    (sid bs).IsCorrecting (K : Set (List α)) ↔ IsUniquelyDecodable (K : Set (List α)) ∧
      ∀ z ∈ (editDFA K bs).accepts, z.filterMap out₁ = z.filterMap out₂ := by
  refine and_congr_right fun _ => ⟨fun h z hz => ?_, fun h u hu w hw hne => ?_⟩
  · by_contra hne
    obtain ⟨u, hu, w, hw, hne, hnd⟩ := exists_of_mem_accepts_editDFA hz hne
    exact hnd (h u hu w hw hne)
  · by_contra hnd
    obtain ⟨z, hz, hne'⟩ := mem_accepts_editDFA_of hu hw hne hnd
    exact hne' (h z hz)

/-- The run condition of `isCorrecting_sid_iff_editDFA` only needs runs shorter than twice the
number of states (the delay argument `Homophonic.forall_filterMap_eq_of_short`). -/
theorem forall_accepts_editDFA_iff (bs : List SIDBound) (K : Finset (List α)) :
    (∀ z ∈ (editDFA K bs).accepts, z.filterMap out₁ = z.filterMap out₂) ↔
      ∀ n < 2 * Fintype.card (JState K bs), ∀ v : List.Vector (JLetter K) n,
        JAcc bs ((editDFA K bs).eval v.toList) →
          v.toList.filterMap out₁ = v.toList.filterMap out₂ :=
  ⟨fun h n _ v hv => h v.toList hv, fun h z hz =>
    Homophonic.forall_filterMap_eq_of_short _ _ _
      (fun z hz hlen => h z.length hlen ⟨z, rfl⟩ (by exact hz)) hz⟩

/-- **[JurgensenKonstantinidis1997, Theorem 4.2, p. 535], for `η = *`.** It is decidable whether
a finite `K` is `(γ, *)`-correcting for any SID channel `γ = sid bs`. -/
@[expose] def decidableIsCorrectingSidGeneral (bs : List SIDBound) (K : Finset (List α)) :
    Decidable ((sid bs).IsCorrecting (K : Set (List α))) :=
  decidable_of_iff _ ((isCorrecting_sid_iff_editDFA bs K).trans
    (and_congr_right fun _ => forall_accepts_editDFA_iff bs K)).symm

end Channel

end Cslib.Language
