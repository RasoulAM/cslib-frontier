/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelsZeta

/-!
# Channels on word schemata of all index sets

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §3] define a channel as a binary
relation on the instances `𝓘(X^♦)` of all word schemata (Definition 3.1, p. 522), whose index sets
are finite, `ω`, `-ω` or `ζ` (p. 517). The module Channels models the part on `𝓘(X^{≤ω})`
(`Channel`), and the module ChannelsZeta the part on bi-infinite instances (`ZetaChannel`). This
file models the whole relation.

* `AnySchema α`: a word schema with any index set: a finite or right-infinite `WordSchema`, a
  left-infinite schema (index set `-ω = {…, -1, 0}`, stored as the ω-sequence `k ↦ w(-k)`), or a
  bi-infinite schema `ℤ → α`.
* `AnySchema.toInst w n`: the instance `[w, n]` (p. 517) as a partial map `ℤ → Option α`, and
  `AnyInstance α`, the maps of this form. Equal instances are the same element of `AnyInstance α`;
  so all instances of the empty word schema coincide, and the instances of a bi-infinite schema
  are those of its shifts.
* `AnySchema.Equiv`: the equivalence `w ∼ v` of word schemata (p. 517).
* `AnySchema.append`: the concatenation `uv` (p. 518), defined when `u ∈ X^{≤-ω}` and
  `v ∈ X^{≤ω}`. We let the empty word schema `λ` be neutral on both sides; the table on p. 516
  leaves `𝔬 + (-ω)`, `ω + 𝔬`, `𝔬 + ζ` and `ζ + 𝔬` undefined. The source's proof of the `ζ` part
  of Proposition 4.1 (p. 533) applies `𝒫₂` with an empty right context to a bi-infinite
  schema, that is, it uses `ζ + 𝔬`.
* `AnySchema.reverse`: reading a word schema backwards, mirroring the positions at `0`. This is
  the duality of p. 519, which exchanges `ω` and `-ω`.
* `FullChannel α`, `FullChannel.IsStationary`, `FullChannel.outputs`: Definition 3.1.
* `FullChannel.PreservesFiniteness`, `FullChannel.IsContextIndependent`,
  `FullChannel.EmptyToEmpty`: conditions `𝒫₀`, `𝒫₂` and `𝒫₃` (p. 523), in the unguarded
  (total-input) form used for `Channel`.
* `FullChannel.toChannel`, `FullChannel.toZetaChannel`: the parts of a channel on `𝓘(X^{≤ω})` and
  on bi-infinite instances, and `FullChannel.mirror`: the dual channel, which reads inputs and
  outputs backwards. Its part on `𝓘(X^{≤ω})` is the part of `γ` on `𝓘(X^{≤-ω})`, read backwards.

## Main results

* `AnySchema.equiv_of_toInst_eq`: an instance determines its word schema up to equivalence, and
  `AnySchema.append₃_reverse`: reading `uvw` backwards gives the concatenation of the reversals,
  up to equivalence.
* `FullChannel.outputs_mirror`: the outputs of the dual channel are the reversed outputs on the
  reversed input; `𝒫₀` and `𝒫₃` pass to the dual channel.
* `FullChannel.IsContextIndependent.hasContextIndependentOutputs`: by `𝒫₂`, `uv'w ∈ ⟨uvw⟩_γ`
  whenever `v' ∈ ⟨v⟩_γ`. This consequence of `𝒫₂` (`FullChannel.HasContextIndependentOutputs`)
  passes to the dual channel (`FullChannel.HasContextIndependentOutputs.mirror`). `𝒫₂` itself
  places the origin of `uvw` as on p. 518, which is not symmetric under reading backwards.
* `FullChannel.outputs_toChannel`, `FullChannel.outputs_toZetaChannel`: the outputs of the parts
  of a channel, and `FullChannel.IsStationary.toChannel`,
  `FullChannel.PreservesFiniteness.toChannel`, `FullChannel.EmptyToEmpty.toChannel`:
  stationarity, `𝒫₀` and `𝒫₃` pass to the part on `𝓘(X^{≤ω})`.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §§2–3.
-/

@[expose] public section

namespace Cslib.Language

open Cslib.ωSequence

variable {α : Type*}

/-- A word schema over `α` with any index set [JurgensenKonstantinidis1997, §2, p. 517]: an
element of `S(X^♦)`. A left-infinite schema `w` (index set `-ω = {…, -1, 0}`) is stored as the
ω-sequence `k ↦ w(-k)`. -/
inductive AnySchema (α : Type*) where
  /-- A finite or right-infinite word schema. -/
  | ofSchema (w : WordSchema α)
  /-- The left-infinite word schema `w` with `w(-k) = s k`. -/
  | neg (s : ωSequence α)
  /-- A bi-infinite word schema. -/
  | bi (y : ℤ → α)

namespace AnySchema

/-- The empty word schema `λ`. -/
abbrev nil : AnySchema α := ofSchema (.fin [])

/-- The instance `[w, n]` [JurgensenKonstantinidis1997, p. 517], the map `n + I_w → α` with
`[w, n](i + n) = w(i)`, as a partial map on `ℤ`. -/
def toInst : AnySchema α → ℤ → ℤ → Option α
  | ofSchema (.fin w), n => fun i => if n ≤ i then w[(i - n).toNat]? else none
  | ofSchema (.inf s), n => fun i => if n ≤ i then some (s (i - n).toNat) else none
  | neg s, n => fun i => if i ≤ n then some (s (n - i).toNat) else none
  | bi y, n => fun i => some (y (i - n))

/-- Equivalence `w ∼ v` of word schemata [JurgensenKonstantinidis1997, p. 517]: equal up to a
shift of the index set. Only bi-infinite schemata have equivalent schemata other than
themselves. -/
def Equiv : AnySchema α → AnySchema α → Prop
  | bi y, bi y' => ∃ j : ℤ, ∀ i, y i = y' (j + i)
  | u, w => u = w

/-- The concatenation `uv` of word schemata [JurgensenKonstantinidis1997, p. 518], defined when
`u ∈ X^{≤-ω}` and `v ∈ X^{≤ω}`; the empty word schema is neutral on both sides. For nonempty
`u` and `v`, the origin of `uv` is that of `u` if `u` is finite, that of `v` if `u` is
left-infinite and `v` is right-infinite, and the last position otherwise; if one of them is
empty, it is that of the other. -/
def append : AnySchema α → AnySchema α → Option (AnySchema α)
  | ofSchema (.fin u), ofSchema v => some (ofSchema (.fin u ++ v))
  | ofSchema (.fin []), y => some y
  | y, ofSchema (.fin []) => some y
  | neg s, ofSchema (.fin v) => some (neg (v.reverse ++ω s))
  | neg s, ofSchema (.inf t) =>
    some (bi fun i => if 0 ≤ i then t i.toNat else s (-i - 1).toNat)
  | _, _ => none

/-- The concatenation `uvw`, when it is defined. -/
def append₃ (u v w : AnySchema α) : Option (AnySchema α) :=
  (u.append v).bind (·.append w)

/-- Reading a word schema backwards [JurgensenKonstantinidis1997, p. 519, duality]: the
positions are mirrored at `0`, except that a finite word is reversed as a word. -/
def reverse : AnySchema α → AnySchema α
  | ofSchema (.fin w) => ofSchema (.fin w.reverse)
  | ofSchema (.inf s) => neg s
  | neg s => ofSchema (.inf s)
  | bi y => bi fun i => y (-i)

/-- The time of the reversed instance: `[w, n]` read backwards is `[w.reverse, w.mirrorTime n]`
(`toInst_reverse`). -/
def mirrorTime : AnySchema α → ℤ → ℤ
  | ofSchema (.fin w), n => -n - w.length + 1
  | _, n => -n

@[simp]
theorem reverse_reverse (y : AnySchema α) : y.reverse.reverse = y := by
  rcases y with (w | s) | s | y <;> simp [reverse]

theorem reverse_injective : Function.Injective (reverse : AnySchema α → AnySchema α) :=
  Function.LeftInverse.injective reverse_reverse

theorem toInst_reverse (y : AnySchema α) (n : ℤ) :
    y.reverse.toInst (y.mirrorTime n) = fun i => y.toInst n (-i) := by
  funext i
  rcases y with (w | s) | s | y
  · simp only [reverse, mirrorTime, toInst]
    by_cases h₁ : -n - w.length + 1 ≤ i <;> by_cases h₂ : n ≤ -i
    · simp only [h₁, h₂, ite_true]
      rw [List.getElem?_reverse (by omega)]
      congr 1
      omega
    · simp only [h₁, h₂, ite_true, ite_false]
      exact List.getElem?_eq_none (by simp; omega)
    · simp only [h₁, h₂, ite_true, ite_false]
      exact (List.getElem?_eq_none (by omega)).symm
    · simp [h₁, h₂]
  · simp only [reverse, mirrorTime, toInst]
    by_cases h : i ≤ -n
    · simp only [h, show n ≤ -i by omega, ite_true]
      congr 2
      omega
    · simp [h, show ¬n ≤ -i by omega]
  · simp only [reverse, mirrorTime, toInst]
    by_cases h : -n ≤ i
    · simp only [h, show -i ≤ n by omega, ite_true]
      congr 2
      omega
    · simp [h, show ¬-i ≤ n by omega]
  · simp only [reverse, mirrorTime, toInst]
    congr 2
    omega

theorem mirrorTime_surjective (y : AnySchema α) : Function.Surjective y.mirrorTime := by
  intro m
  rcases y with (w | s) | s | y
  · exact ⟨-m - w.length + 1, by simp only [mirrorTime]; omega⟩
  all_goals exact ⟨-m, by simp [mirrorTime]⟩

end AnySchema

/-- An instance of a word schema [JurgensenKonstantinidis1997, p. 517]: a partial map on `ℤ`
of the form `AnySchema.toInst w n`. -/
def AnyInstance (α : Type*) : Type _ :=
  {f : ℤ → Option α // ∃ w : AnySchema α, ∃ n, w.toInst n = f}

namespace AnySchema

/-- The instance `[w, n]`. -/
def atTime (w : AnySchema α) (n : ℤ) : AnyInstance α := ⟨w.toInst n, w, n, rfl⟩

theorem atTime_nil (n n' : ℤ) : (nil : AnySchema α).atTime n = nil.atTime n' := by
  refine Subtype.ext (funext fun i => ?_)
  simp [atTime, toInst]

theorem Equiv.eq_or {u w : AnySchema α} (h : u.Equiv w) :
    u = w ∨ ∃ y y' : ℤ → α, ∃ j : ℤ, u = bi y ∧ w = bi y' ∧ ∀ i, y i = y' (j + i) := by
  rcases u with u | s | y <;> rcases w with w | s' | y'
  case bi.bi => exact .inr ⟨y, y', h.choose, rfl, rfl, h.choose_spec⟩
  all_goals exact .inl h

theorem Equiv.refl (u : AnySchema α) : u.Equiv u := by
  rcases u with u | s | y
  exacts [rfl, rfl, ⟨0, fun i => by simp⟩]

/-- Equivalent word schemata have the same instances, up to a shift of the time. -/
theorem Equiv.atTime {u w : AnySchema α} (h : u.Equiv w) :
    ∃ j : ℤ, ∀ n, u.atTime n = w.atTime (n - j) := by
  rcases h.eq_or with rfl | ⟨y, y', j, rfl, rfl, hj⟩
  · exact ⟨0, fun n => by rw [sub_zero]⟩
  refine ⟨j, fun n => Subtype.ext (funext fun i => ?_)⟩
  simp only [AnySchema.atTime, toInst, hj]
  congr 2
  omega

theorem Equiv.symm {u w : AnySchema α} (h : u.Equiv w) : w.Equiv u := by
  rcases h.eq_or with rfl | ⟨y, y', j, rfl, rfl, hj⟩
  · exact Equiv.refl _
  exact ⟨-j, fun i => by rw [hj]; congr 1; omega⟩

theorem Equiv.trans {u v w : AnySchema α} (h : u.Equiv v) (h' : v.Equiv w) : u.Equiv w := by
  rcases h.eq_or with rfl | ⟨y, y', j, rfl, rfl, hj⟩
  · exact h'
  rcases h'.eq_or with rfl | ⟨_, y'', j', h₁, rfl, hj'⟩
  · exact ⟨j, hj⟩
  cases h₁
  exact ⟨j' + j, fun i => by rw [hj, hj', add_assoc]⟩

theorem equiv_iff_eq {u w : AnySchema α} (hu : ∀ y, u ≠ bi y) : u.Equiv w ↔ u = w := by
  refine ⟨fun h => ?_, fun h => h ▸ Equiv.refl u⟩
  rcases h.eq_or with h | ⟨y, -, -, rfl, -⟩
  exacts [h, absurd rfl (hu y)]

theorem Equiv.reverse {u w : AnySchema α} (h : u.Equiv w) : u.reverse.Equiv w.reverse := by
  rcases h.eq_or with rfl | ⟨y, y', j, rfl, rfl, hj⟩
  · exact Equiv.refl _
  exact ⟨-j, fun i => by simp only [hj]; congr 1; omega⟩

/-- The two ways of reading `u (L) v` backwards, for `u` left-infinite and `v` right-infinite,
differ by a shift. -/
private theorem equiv_bi_reverse (L : List α) (s r : ωSequence α) :
    (bi fun i => if 0 ≤ i then s i.toNat else (L ++ω r) ((-i).toNat - 1)).Equiv
      (bi fun i => if i ≤ 0 then r (-i).toNat else (L.reverse ++ω s) (i.toNat - 1)) := by
  refine ⟨L.length + 1, fun i => ?_⟩
  by_cases hi : 0 ≤ i
  · simp only [hi, ite_true, show ¬(L.length + 1 + i ≤ 0) by omega, ite_false]
    rw [get_append_right' (by simp; omega)]
    congr 1
    simp only [List.length_reverse]
    omega
  · simp only [hi, ite_false]
    by_cases hk : (-i).toNat - 1 < L.length
    · rw [get_append_left _ _ _ hk]
      simp only [show ¬(L.length + 1 + i ≤ 0) by omega, ite_false]
      rw [get_append_left _ _ _ (by simp; omega), List.getElem_reverse]
      congr 1
      omega
    · rw [get_append_right' (by omega)]
      simp only [show L.length + 1 + i ≤ 0 by omega, ite_true]
      congr 1
      omega

/-- Duality for concatenation: if `uvw` is defined then so is `w̃ṽũ` (reversals), and it is
equivalent to the reversal of `uvw`. -/
theorem append₃_reverse {u v w x : AnySchema α} (h : append₃ u v w = some x) :
    ∃ x₀, append₃ w.reverse v.reverse u.reverse = some x₀ ∧ x₀.Equiv x.reverse := by
  rcases u with ((_ | ⟨a, u⟩) | s) | s | y <;> rcases v with ((_ | ⟨b, v⟩) | t) | t | z <;>
    rcases w with ((_ | ⟨c, w⟩) | r) | r | q <;>
    simp only [append₃, append, reverse, Int.pred_toNat, List.append_assoc,
      List.append_eq_nil_iff, List.cons_append, List.cons_ne_self, List.nil_append,
      List.reverse_append, List.reverse_cons, List.reverse_eq_nil_iff, List.reverse_nil,
      List.reverse_reverse, Option.bind_none, Option.bind_some, Option.some.injEq,
      WordSchema.append_nil, WordSchema.fin_append_fin, WordSchema.fin_append_inf, and_false,
      append_append_ωSequence, append_eq_cons, exists_eq_left', imp_self, nil_append_ωSequence,
      reduceCtorEq] at h ⊢ <;>
    subst h <;>
    simp only [Int.neg_nonneg, List.append_assoc, List.cons_append, List.nil_append,
      List.reverse_append, List.reverse_cons, List.reverse_nil, append_append_ωSequence,
      cons_append_ωSequence, neg_neg] <;>
    try exact Equiv.refl _
  case ofSchema.fin.nil.neg.ofSchema.inf => simpa using equiv_bi_reverse [] t r
  case neg.ofSchema.fin.nil.ofSchema.inf => simpa using equiv_bi_reverse [] s r
  case neg.ofSchema.fin.cons.ofSchema.inf =>
    simpa [cons_append_ωSequence] using equiv_bi_reverse (b :: v) s r
  case neg.ofSchema.inf.ofSchema.fin.nil => simpa using equiv_bi_reverse [] s t

/-- A bi-infinite word schema has only empty contexts. -/
theorem append₃_bi {u w x : AnySchema α} {y : ℤ → α} (h : append₃ u (bi y) w = some x) :
    x = bi y := by
  rcases u with ((_ | ⟨a, u⟩) | s) | s | y₀ <;>
    simp only [append₃, append, Option.bind_none, Option.bind_some, reduceCtorEq] at h
  rcases w with ((_ | ⟨b, w⟩) | t) | t | y₁ <;>
    simp only [Option.some.injEq, reduceCtorEq] at h
  exact h.symm

/-- Concatenation respects the equivalence of the middle factor: equivalent word schemata other
than equal ones are bi-infinite, and those have only empty contexts. -/
theorem append₃_equiv {u v v' w x x' : AnySchema α} (hx : append₃ u v w = some x)
    (hx' : append₃ u v' w = some x') (h : v'.Equiv v) : x'.Equiv x := by
  rcases h.eq_or with rfl | ⟨y, y', j, rfl, rfl, hj⟩
  · simp only [hx', Option.some.injEq] at hx
    exact hx ▸ Equiv.refl _
  · rw [append₃_bi hx, append₃_bi hx']
    exact ⟨j, hj⟩

/-- The positions of the instance `[w, n]`. -/
def InDom : AnySchema α → ℤ → ℤ → Prop
  | ofSchema (.fin w), n, i => n ≤ i ∧ i < n + w.length
  | ofSchema (.inf _), n, i => n ≤ i
  | neg _, n, i => i ≤ n
  | bi _, _, _ => True

/-- The instance `[w, n]` is defined exactly at the positions `n + I_w`. -/
theorem isSome_toInst (w : AnySchema α) (n i : ℤ) : (w.toInst n i).isSome ↔ w.InDom n i := by
  rcases w with (w | s) | s | y <;> simp only [toInst, InDom]
  · by_cases h : n ≤ i
    · simp only [h, ite_true, true_and, Option.isSome_iff_ne_none, ne_eq,
        List.getElem?_eq_none_iff, not_le]
      omega
    · simp [h]
  · by_cases h : n ≤ i <;> simp [h]
  · by_cases h : i ≤ n <;> simp [h]
  · simp

private theorem inDom_iff_of_toInst_eq {u w : AnySchema α} {n m : ℤ} (h : u.toInst n = w.toInst m)
    (i : ℤ) : u.InDom n i ↔ w.InDom m i := by
  rw [← isSome_toInst, ← isSome_toInst, h]

private theorem eq_of_toInst_eq_fin {a b : α} {u w : List α} {n m : ℤ}
    (h : (ofSchema (.fin (a :: u))).toInst n = (ofSchema (.fin (b :: w))).toInst m) :
    ofSchema (.fin (a :: u)) = ofSchema (.fin (b :: w)) := by
  have h₁ := inDom_iff_of_toInst_eq h n
  have h₂ := inDom_iff_of_toInst_eq h m
  simp only [InDom, List.length_cons] at h₁ h₂
  obtain rfl : n = m := by omega
  refine congrArg (fun L => ofSchema (.fin L)) (List.ext_getElem? fun k => ?_)
  simpa [toInst] using congrFun h (n + k)

private theorem eq_of_toInst_eq_inf {s t : ωSequence α} {n m : ℤ}
    (h : (ofSchema (.inf s)).toInst n = (ofSchema (.inf t)).toInst m) :
    ofSchema (.inf s) = ofSchema (.inf t) := by
  have h₁ := inDom_iff_of_toInst_eq h n
  have h₂ := inDom_iff_of_toInst_eq h m
  simp only [InDom] at h₁ h₂
  obtain rfl : n = m := by omega
  refine congrArg (fun s => ofSchema (.inf s)) (ωSequence.ext fun k => ?_)
  simpa [toInst] using congrFun h (n + k)

private theorem eq_of_toInst_eq_neg {s t : ωSequence α} {n m : ℤ}
    (h : (neg s).toInst n = (neg t).toInst m) : neg s = neg t := by
  have h₁ := inDom_iff_of_toInst_eq h n
  have h₂ := inDom_iff_of_toInst_eq h m
  simp only [InDom] at h₁ h₂
  obtain rfl : n = m := by omega
  refine congrArg neg (ωSequence.ext fun k => ?_)
  simpa [toInst] using congrFun h (n - k)

/-- An instance determines its word schema up to equivalence (p. 517). -/
theorem equiv_of_toInst_eq {u w : AnySchema α} {n m : ℤ} (h : u.toInst n = w.toInst m) :
    u.Equiv w := by
  have hD := inDom_iff_of_toInst_eq h
  rcases u with ((_ | ⟨a, u⟩) | s) | s | y <;> rcases w with ((_ | ⟨b, w⟩) | t) | t | z
  all_goals try first
    | exact Equiv.refl _
    | exact eq_of_toInst_eq_fin h
    | exact eq_of_toInst_eq_inf h
    | exact eq_of_toInst_eq_neg h
    | (exfalso
       have := hD m
       simp only [InDom, List.length_cons, List.length_nil] at this
       omega)
    | (exfalso
       have := hD n
       simp only [InDom, List.length_cons, List.length_nil] at this
       omega)
    | (exfalso
       have := hD (max n m + u.length + 1)
       simp only [InDom, List.length_cons] at this
       omega)
    | (exfalso
       have := hD (max n m + w.length + 1)
       simp only [InDom, List.length_cons] at this
       omega)
    | (exfalso
       have := hD (min n m - 1)
       simp only [InDom, List.length_cons] at this
       omega)
    | (have := (hD (n - 1)).mpr trivial
       simp only [InDom] at this
       omega)
    | (have := (hD (n + 1)).mpr trivial
       simp only [InDom] at this
       omega)
    | (have := (hD (m - 1)).mp trivial
       simp only [InDom] at this
       omega)
    | (have := (hD (m + 1)).mp trivial
       simp only [InDom] at this
       omega)
  case bi.bi =>
    refine ⟨n - m, fun i => ?_⟩
    have := congrFun h (i + n)
    simp only [toInst, add_sub_cancel_right, Option.some.injEq] at this
    rw [this]
    congr 1
    omega

theorem Equiv.of_atTime_eq {u w : AnySchema α} {n m : ℤ} (h : u.atTime n = w.atTime m) :
    u.Equiv w :=
  equiv_of_toInst_eq (congrArg Subtype.val h)

end AnySchema

namespace AnyInstance

/-- An instance read backwards: the positions are mirrored at `0`. -/
def mirror (f : AnyInstance α) : AnyInstance α :=
  ⟨fun i => f.val (-i), by
    obtain ⟨w, n, h⟩ := f.property
    exact ⟨w.reverse, w.mirrorTime n, by rw [AnySchema.toInst_reverse, h]⟩⟩

@[simp]
theorem mirror_mirror (f : AnyInstance α) : f.mirror.mirror = f :=
  Subtype.ext (funext fun i => by simp [mirror])

theorem mirror_atTime (w : AnySchema α) (n : ℤ) :
    (w.atTime n).mirror = w.reverse.atTime (w.mirrorTime n) :=
  Subtype.ext (AnySchema.toInst_reverse w n).symm

end AnyInstance

/-- A channel over `α` [JurgensenKonstantinidis1997, Definition 3.1]: a binary relation on the
instances of all word schemata. `γ y' y` means `(y' | y) ∈ γ`: upon input `y` the channel could
output `y'`. -/
abbrev FullChannel (α : Type*) := AnyInstance α → AnyInstance α → Prop

namespace FullChannel

open AnySchema

variable (γ : FullChannel α)

/-- A channel is *stationary* [JurgensenKonstantinidis1997, Definition 3.1] if
`([y', n'] | [y, n]) ∈ γ ↔ ([y', n' - n] | [y, 0]) ∈ γ`. -/
def IsStationary : Prop :=
  ∀ (y y' : AnySchema α) (n n' : ℤ),
    γ (y'.atTime n') (y.atTime n) ↔ γ (y'.atTime (n' - n)) (y.atTime 0)

/-- The possible outputs `⟨y⟩_γ` of `γ` on input `y` [JurgensenKonstantinidis1997, p. 522]. -/
def outputs (y : AnySchema α) : Set (AnySchema α) :=
  {y' | ∃ n n' : ℤ, γ (y'.atTime n') (y.atTime n)}

/-- Two word schemata have the same type of index set (`*`, `ω`, `-ω` or `ζ`). -/
def SameIndex : AnySchema α → AnySchema α → Prop
  | ofSchema (.fin _), ofSchema (.fin _) => True
  | ofSchema (.inf _), ofSchema (.inf _) => True
  | neg _, neg _ => True
  | bi _, bi _ => True
  | _, _ => False

/-- Condition `𝒫₀` [JurgensenKonstantinidis1997, p. 523]: the channel preserves finiteness and
the type of infiniteness. -/
def PreservesFiniteness : Prop :=
  ∀ y y' : AnySchema α, y' ∈ γ.outputs y → SameIndex y' y

/-- Unguarded (total-input) condition `𝒫₂` [JurgensenKonstantinidis1997, p. 523]: if
`([v', n'] | [v, n]) ∈ γ` then `([uv'w, n'] | [uvw, n]) ∈ γ` whenever `uvw` and `uv'w` are
defined. As for `Channel.IsContextIndependent`, this omits the input-domain guards of p. 523. The
time `n` is that of the origin of `uvw` (`AnySchema.append`), as in the source. -/
def IsContextIndependent : Prop :=
  ∀ (u v v' w x x' : AnySchema α) (n n' : ℤ), append₃ u v w = some x →
    append₃ u v' w = some x' → γ (v'.atTime n') (v.atTime n) → γ (x'.atTime n') (x.atTime n)

/-- Condition `𝒫₃` [JurgensenKonstantinidis1997, p. 523]: empty input can always result in empty
output. -/
def EmptyToEmpty : Prop :=
  ∀ n n' : ℤ, γ (nil.atTime n') (nil.atTime n)

/-- The consequence of `𝒫₂` for output sets: `uv'w ∈ ⟨uvw⟩_γ` whenever `v' ∈ ⟨v⟩_γ`. Unlike
`𝒫₂` itself, it does not depend on where the origin of `uvw` is placed, and it passes to the dual
channel (`HasContextIndependentOutputs.mirror`). -/
def HasContextIndependentOutputs : Prop :=
  ∀ u v v' w x x' : AnySchema α, append₃ u v w = some x → append₃ u v' w = some x' →
    v' ∈ γ.outputs v → x' ∈ γ.outputs x

variable {γ}

theorem IsContextIndependent.hasContextIndependentOutputs (h : γ.IsContextIndependent) :
    γ.HasContextIndependentOutputs :=
  fun u v v' w x x' hx hx' ⟨n, n', hv⟩ => ⟨n, n', h u v v' w x x' n n' hx hx' hv⟩

/-- Outputs are taken up to equivalence of word schemata. -/
theorem mem_outputs_of_equiv {y y' z' : AnySchema α} (h : y'.Equiv z') (hy : y' ∈ γ.outputs y) :
    z' ∈ γ.outputs y := by
  obtain ⟨n, n', hγ⟩ := hy
  obtain ⟨j, hj⟩ := h.atTime
  exact ⟨n, n' - j, hj n' ▸ hγ⟩

/-- Equivalent inputs have the same outputs. -/
theorem outputs_eq_of_equiv {y z : AnySchema α} (h : y.Equiv z) : γ.outputs y = γ.outputs z := by
  obtain ⟨j, hj⟩ := h.atTime
  ext y'
  refine ⟨fun ⟨n, n', hγ⟩ => ⟨n - j, n', hj n ▸ hγ⟩, fun ⟨n, n', hγ⟩ => ⟨n + j, n', ?_⟩⟩
  rwa [hj, add_sub_cancel_right]

variable (γ)

/-- The dual channel [JurgensenKonstantinidis1997, p. 519, duality]: it reads inputs and outputs
backwards. -/
def mirror : FullChannel α := fun y' y => γ y'.mirror y.mirror

@[simp]
theorem mirror_mirror : γ.mirror.mirror = γ := by
  funext y' y
  simp [mirror]

theorem mirror_atTime (y y' : AnySchema α) (n n' : ℤ) :
    γ.mirror (y'.atTime n') (y.atTime n) ↔
      γ (y'.reverse.atTime (y'.mirrorTime n')) (y.reverse.atTime (y.mirrorTime n)) := by
  simp only [mirror, AnyInstance.mirror_atTime]

/-- The outputs of the dual channel are the reversed outputs on the reversed input. -/
theorem outputs_mirror (y : AnySchema α) :
    γ.mirror.outputs y = AnySchema.reverse ⁻¹' γ.outputs y.reverse := by
  ext y'
  refine ⟨fun ⟨n, n', h⟩ => ⟨_, _, (γ.mirror_atTime y y' n n').mp h⟩, fun ⟨m, m', h⟩ => ?_⟩
  obtain ⟨n, rfl⟩ := y.mirrorTime_surjective m
  obtain ⟨n', rfl⟩ := y'.mirrorTime_surjective m'
  exact ⟨n, n', (γ.mirror_atTime y y' n n').mpr h⟩

variable {γ}

theorem sameIndex_reverse {u w : AnySchema α} : SameIndex u.reverse w.reverse ↔ SameIndex u w := by
  rcases u with (u | u) | s | y <;> rcases w with (w | w) | s' | y' <;> simp [SameIndex, reverse]

theorem PreservesFiniteness.mirror (h : γ.PreservesFiniteness) : γ.mirror.PreservesFiniteness :=
  fun y y' hy => sameIndex_reverse.mp (h _ _ (by rwa [outputs_mirror] at hy))

theorem EmptyToEmpty.mirror (h : γ.EmptyToEmpty) : γ.mirror.EmptyToEmpty := by
  intro n n'
  simpa only [FullChannel.mirror_atTime, AnySchema.reverse, List.reverse_nil] using h _ _

theorem HasContextIndependentOutputs.mirror (h : γ.HasContextIndependentOutputs) :
    γ.mirror.HasContextIndependentOutputs := by
  intro u v v' w x x' hx hx' hv
  rw [outputs_mirror] at hv ⊢
  obtain ⟨X, hX, hXe⟩ := append₃_reverse hx
  obtain ⟨X', hX', hXe'⟩ := append₃_reverse hx'
  rw [Set.mem_preimage, ← outputs_eq_of_equiv hXe]
  exact mem_outputs_of_equiv hXe' (h _ _ _ _ _ _ hX hX' hv)

variable (γ)

/-- The part of `γ` on instances of finite and right-infinite word schemata. -/
def toChannel : Channel α := fun y' y =>
  γ ((ofSchema y'.schema).atTime y'.pos) ((ofSchema y.schema).atTime y.pos)

theorem toChannel_atTime (y y' : WordSchema α) (n n' : ℤ) :
    γ.toChannel (y'.atTime n') (y.atTime n) ↔
      γ ((ofSchema y').atTime n') ((ofSchema y).atTime n) := by
  have key : ∀ (w : WordSchema α) (n : ℤ),
      (ofSchema (w.atTime n).schema).atTime (w.atTime n).pos = (ofSchema w).atTime n := by
    intro w n
    rcases w with (_ | ⟨a, w⟩) | s
    exacts [atTime_nil _ _, rfl, rfl]
  simp only [toChannel, key]

theorem outputs_toChannel (y : WordSchema α) :
    γ.toChannel.outputs y = ofSchema ⁻¹' γ.outputs (ofSchema y) := by
  ext y'
  simp only [Channel.outputs, Set.mem_ofPred_eq, toChannel_atTime]
  rfl

variable {γ} in
theorem IsStationary.toChannel (h : γ.IsStationary) : γ.toChannel.IsStationary := by
  intro y y' n n'
  simp only [toChannel_atTime]
  exact h _ _ _ _

variable {γ} in
theorem PreservesFiniteness.toChannel (h : γ.PreservesFiniteness) :
    γ.toChannel.PreservesFiniteness := by
  intro y y' hy
  rw [outputs_toChannel] at hy
  have := h _ _ hy
  rcases y with _ | _ <;> rcases y' with _ | _ <;> simp_all [SameIndex, WordSchema.IsFin]

variable {γ} in
theorem EmptyToEmpty.toChannel (h : γ.EmptyToEmpty) : γ.toChannel.EmptyToEmpty := by
  intro n n'
  rw [toChannel_atTime]
  exact h n n'

/-- The part of `γ` on instances of bi-infinite word schemata. -/
def toZetaChannel : ZetaChannel α := fun y' y => γ ((bi y').atTime 0) ((bi y).atTime 0)

theorem bi_atTime (y : ℤ → α) (n : ℤ) : (bi y).atTime n = (bi fun i => y (i - n)).atTime 0 :=
  Subtype.ext (funext fun i => by simp [atTime, toInst])

theorem outputs_toZetaChannel (y : ℤ → α) :
    γ.toZetaChannel.outputs y = bi ⁻¹' γ.outputs (bi y) := by
  ext y'
  simp only [ZetaChannel.outputs, toZetaChannel, outputs, Set.mem_ofPred_eq, Set.mem_preimage,
    ← bi_atTime]

end FullChannel

end Cslib.Language
