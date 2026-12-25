/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.AFA
public import CslibFrontier.Computability.Languages.StarFree
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Finite.List

/-!
# Loop-free alternating finite automata

An AFA is *loop-free* [Yu1997, §3.4, p. 79] if there is a total order `<` on its states such that
no state `j` depends on a state `i` with `i < j`, nor on itself. Yu's Theorem 3.5 states that a
regular language is star-free if and only if it is accepted by a loop-free AFA, citing a paper
of K. Salomaa and S. Yu for the proof.

With the chapter's AFA (§2.3.1, a state `q` reading `a` applies `g q a` to the results of all
states on the rest of the input), only the "if" part holds. In a loop-free AFA the greatest
state ignores the rest of the input, and each state only consults states above it, so on a word
`x` the result of a state is fixed by a prefix of `x` whose length is bounded by the number of
states. Hence a loop-free AFA accepts a language `L` with a bound `k` such that
`x v ∈ L ↔ x ∈ L` whenever `|x| ≥ k` (such languages are usually called *reverse definite*).
Conversely every such language is accepted by a loop-free AFA, whose states are the words of
length at most `k`. Such a language is a finite union of a finite language and of `{x} Σ*` with
`|x| = k`, hence star-free. The star-free language `Σ* a` is not of this form when there is a
second letter `b ≠ a`, so the "only if" part of Theorem 3.5 fails as printed.

## Main definitions

* `Cslib.Automata.AFA.IsLoopFree`: a loop-free AFA. The total order on the states is given by an
  injective rank in `ℕ`.
* `Cslib.Automata.AFA.ofPrefixes`: the loop-free AFA whose state `u` computes whether `u w ∈ L`
  for the remaining input `w`, for `u` of length at most `k`.

## Main results

* `Cslib.Automata.AFA.IsLoopFree.of_rank`: on finitely many states, ties in the rank may be
  allowed.
* `Cslib.Automata.AFA.IsLoopFree.exists_append_mem_accepts_iff`: membership in the language of a
  loop-free AFA is decided by a prefix of bounded length.
* `Cslib.Automata.AFA.exists_isLoopFree_accepts_eq_iff`: over a finite alphabet, the languages of
  loop-free AFA are exactly those decided by a prefix of bounded length.
* `Cslib.Language.isStarFree_of_append_mem_iff`: such languages are star-free.
* `Cslib.Automata.AFA.IsLoopFree.isStarFree_accepts`: [Yu1997, Theorem 3.5, "if" part].
* `Cslib.Automata.AFA.exists_isStarFree_forall_isLoopFree_accepts_ne`: the "only if" part of
  [Yu1997, Theorem 3.5] fails: `Σ* a` is star-free but not accepted by a loop-free AFA.

## Implementation notes

The proofs are ours; the cited paper of Salomaa and Yu was not consulted.

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §2.3, §3.4][Yu1997]
-/

public section

universe u v w

namespace Cslib.Language

variable {α : Type u}

/-- Over a finite alphabet, a language in which membership of words of length at least `k` only
depends on their prefix of length `k` is star-free: it is the union of its finite part of words
shorter than `k` and of `P Σ*`, where `P` is its finite part of words of length `k`. -/
theorem isStarFree_of_append_mem_iff [Finite α] {L : _root_.Language α} {k : ℕ}
    (hL : ∀ x v : List α, k ≤ x.length → (x ++ v ∈ L ↔ x ∈ L)) : IsStarFree L := by
  let S : _root_.Language α := {x | x ∈ L ∧ x.length < k}
  let P : _root_.Language α := {x | x ∈ L ∧ x.length = k}
  have h : S + P * ⊤ = L := by
    ext w
    rw [Language.mem_add, Language.mem_mul]
    constructor
    · rintro (⟨hw, -⟩ | ⟨x, ⟨hx, hxk⟩, v, -, rfl⟩)
      · exact hw
      · exact (hL x v hxk.ge).2 hx
    · intro hw
      rcases lt_or_ge w.length k with hwk | hwk
      · exact .inl ⟨hw, hwk⟩
      · have hk : (w.take k).length = k := List.length_take_of_le hwk
        refine .inr ⟨w.take k, ⟨(hL _ (w.drop k) hk.ge).1 ?_, hk⟩, w.drop k, trivial,
          List.take_append_drop k w⟩
        rwa [List.take_append_drop]
  rw [← h]
  exact (IsStarFree.of_finite (L := S) ((List.finite_length_lt α k).subset fun _ h => h.2)).add
    ((IsStarFree.of_finite (L := P) ((List.finite_length_eq α k).subset fun _ h => h.2)).mul
      IsStarFree.top)

end Cslib.Language

namespace Cslib.Automata.AFA

variable {α : Type u} {σ : Type v} (A : AFA α σ)

/-- A *loop-free* AFA [Yu1997, §3.4, p. 79]: there is a total order `<` on the states such that
no state `j` depends on a state `i` with `i < j`, nor on `j` itself. The order is given by an
injective rank `r : σ → ℕ` (on a finite state set every total order is of this form), and "`g q a`
does not depend on the states `p` with `r p ≤ r q`" means that `g q a` takes the same value on
any two vectors that agree on the states of larger rank. -/
@[expose] def IsLoopFree : Prop :=
  ∃ r : σ → ℕ, Function.Injective r ∧ ∀ q a (u u' : Set σ),
    (∀ p, r q < r p → (p ∈ u ↔ p ∈ u')) → (A.g q a u ↔ A.g q a u')

variable {A}

/-- On finitely many states, a rank with ties suffices for loop-freeness: if every `g q a` only
depends on the states of strictly larger rank `r`, then `A` is loop-free (break the ties by an
enumeration of the states). -/
theorem IsLoopFree.of_rank [Finite σ] (r : σ → ℕ)
    (hr : ∀ q a (u u' : Set σ), (∀ p, r q < r p → (p ∈ u ↔ p ∈ u')) → (A.g q a u ↔ A.g q a u')) :
    A.IsLoopFree := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  have hlt : ∀ q p, r q < r p → n * r q + e q < n * r p + e p := fun q p h => by
    have h1 := (e q).isLt
    have h2 : n * (r q + 1) ≤ n * r p := Nat.mul_le_mul_left n h
    rw [Nat.mul_succ] at h2
    omega
  refine ⟨fun q => n * r q + e q, fun q p h => e.injective (Fin.ext ?_),
    fun q a u u' h => hr q a u u' fun p hp => h p (hlt q p hp)⟩
  have h' := congrArg (· % n) h
  simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt (e q).isLt, Nat.mod_eq_of_lt (e p).isLt] using h'

/-- If every `g q a` only depends on the states of larger rank `r ≤ M`, then on a word `x` longer
than `M - r q` the result of `q` does not change when `x` is extended. -/
private theorem mem_evalVec_append_iff_of_rank {r : σ → ℕ} {M : ℕ} (hM : ∀ q, r q ≤ M)
    (hr : ∀ q a (u u' : Set σ), (∀ p, r q < r p → (p ∈ u ↔ p ∈ u')) → (A.g q a u ↔ A.g q a u'))
    (u : Set σ) :
    ∀ (x v : List α) (q : σ), M - r q < x.length →
      (q ∈ A.evalVec (x ++ v) u ↔ q ∈ A.evalVec x u)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: x, v, q, h =>
    hr q a _ _ fun p hp => mem_evalVec_append_iff_of_rank hM hr u x v p (by
      have := hM p
      rw [List.length_cons] at h
      omega)

/-- **Loop-free AFA read bounded prefixes**: membership in the language of a loop-free AFA with
finitely many states is decided by a prefix of bounded length. The greatest state ignores the
rest of the input, and each state only consults the states above it. -/
theorem IsLoopFree.exists_append_mem_accepts_iff [Finite σ] (hA : A.IsLoopFree) :
    ∃ k, ∀ x v : List α, k ≤ x.length → (x ++ v ∈ A.accepts ↔ x ∈ A.accepts) := by
  obtain ⟨r, -, hr⟩ := hA
  obtain ⟨M, hM⟩ := Finite.exists_le r
  exact ⟨M - r A.start + 1, fun x v hx =>
    mem_evalVec_append_iff_of_rank hM hr _ x v _ (by omega)⟩

/-- **Loop-free AFA accept star-free languages** [Yu1997, §3.4, Theorem 3.5, "if" part]: over a
finite alphabet, the language of a loop-free AFA with finitely many states is star-free. The
proof is original. -/
theorem IsLoopFree.isStarFree_accepts [Finite α] [Finite σ] (hA : A.IsLoopFree) :
    Cslib.Language.IsStarFree A.accepts :=
  let ⟨_, hk⟩ := hA.exists_append_mem_accepts_iff
  Cslib.Language.isStarFree_of_append_mem_iff hk

/-- The AFA for a language `L` whose membership is decided by prefixes of length `k`. Its states
are the words `u` of length at most `k`, the start state is `[]`, and on the remaining input `w`
the state `u` computes whether `u w ∈ L`: reading `a` it asks `u a` if `|u| < k`, and otherwise
it answers whether `u ∈ L`. -/
@[expose] def ofPrefixes (L : Language α) (k : ℕ) : AFA α {u : List α // u.length ≤ k} where
  start := ⟨[], Nat.zero_le k⟩
  accept := {u | u.val ∈ L}
  g u a U := if h : u.val.length < k then
      ⟨u.val ++ [a], by rw [List.length_append, List.length_singleton]; exact h⟩ ∈ U
    else u.val ∈ L

private theorem mem_evalVec_ofPrefixes {L : Language α} {k : ℕ}
    (hL : ∀ x v : List α, k ≤ x.length → (x ++ v ∈ L ↔ x ∈ L)) :
    ∀ (w : List α) (u : {u : List α // u.length ≤ k}),
      u ∈ (ofPrefixes L k).evalVec w (ofPrefixes L k).accept ↔ u.val ++ w ∈ L
  | [], u => by rw [List.append_nil]; exact Iff.rfl
  | a :: w, u => by
    rw [mem_evalVec_cons]
    change (if h : u.val.length < k then _ ∈ _ else u.val ∈ L) ↔ _
    split_ifs with h
    · rw [mem_evalVec_ofPrefixes hL w, List.append_assoc, List.singleton_append]
    · exact (hL u.val (a :: w) (by have := u.property; omega)).symm

theorem accepts_ofPrefixes {L : Language α} {k : ℕ}
    (hL : ∀ x v : List α, k ≤ x.length → (x ++ v ∈ L ↔ x ∈ L)) : (ofPrefixes L k).accepts = L := by
  ext w
  exact mem_evalVec_ofPrefixes hL w _

theorem ofPrefixes_isLoopFree [Finite α] (L : Language α) (k : ℕ) :
    (ofPrefixes L k).IsLoopFree := by
  have : Finite {u : List α // u.length ≤ k} := (List.finite_length_le α k).to_subtype
  refine IsLoopFree.of_rank (fun u => u.val.length) fun u a U U' h => ?_
  change (if h : _ then _ else _) ↔ (if h : _ then _ else _)
  split_ifs with hu
  · exact h _ (by simp)
  · exact Iff.rfl

/-- **Languages of loop-free AFA**: over a finite alphabet, a language is accepted by a loop-free
AFA with finitely many states if and only if, for some `k`, membership of the words of length at
least `k` only depends on their prefix of length `k`. This corrects [Yu1997, §3.4, Theorem 3.5],
where these languages are claimed to be all star-free languages. -/
theorem exists_isLoopFree_accepts_eq_iff [Finite α] {L : Language α} :
    (∃ (σ : Type u) (_ : Finite σ) (A : AFA α σ), A.IsLoopFree ∧ A.accepts = L) ↔
      ∃ k, ∀ x v : List α, k ≤ x.length → (x ++ v ∈ L ↔ x ∈ L) :=
  ⟨fun ⟨_, _, _, hA, hAL⟩ => hAL ▸ hA.exists_append_mem_accepts_iff,
    fun ⟨k, hk⟩ => ⟨_, (List.finite_length_le α k).to_subtype, ofPrefixes L k,
      ofPrefixes_isLoopFree L k, accepts_ofPrefixes hk⟩⟩

/-- **The "only if" part of [Yu1997, §3.4, Theorem 3.5] fails**: if the alphabet has two distinct
letters `a` and `b`, the star-free language `Σ* a` is not accepted by any loop-free AFA with
finitely many states, since `aᵏ⁺¹ ∈ Σ* a` but `aᵏ⁺¹ b ∉ Σ* a` for every `k`. -/
theorem exists_isStarFree_forall_isLoopFree_accepts_ne {a b : α} (hab : a ≠ b) :
    ∃ L : Language α, Cslib.Language.IsStarFree L ∧
      ∀ (τ : Type w) [Finite τ] (A : AFA α τ), A.IsLoopFree → A.accepts ≠ L := by
  refine ⟨⊤ * {[a]}, Cslib.Language.IsStarFree.top.mul (Cslib.Language.IsStarFree.char a),
    fun τ _ A hA hAL => ?_⟩
  obtain ⟨k, hk⟩ := hA.exists_append_mem_accepts_iff
  have h := hk (List.replicate (k + 1) a) [b] (by simp)
  rw [hAL] at h
  obtain ⟨x, -, y, rfl : y = [a], hxy⟩ := Language.mem_mul.1 (h.2 (Language.mem_mul.2
    ⟨List.replicate k a, trivial, [a], rfl, List.replicate_succ'.symm⟩))
  exact hab (List.singleton_inj.1 (List.append_inj' hxy rfl).2)

-- `startsWith a` is loop-free: its only state ignores the rest of the input.
private example (a : α) : (startsWith a).IsLoopFree :=
  ⟨fun _ => 0, fun _ _ _ => rfl, fun _ _ _ _ _ => Iff.rfl⟩

-- A state that copies its own result on the rest of the input is not loop-free.
private example :
    ¬ ({ start := (), accept := ∅, g := fun q _ u => q ∈ u } : AFA Bool Unit).IsLoopFree :=
  fun ⟨_, _, hr⟩ =>
    (hr () true ∅ Set.univ fun p hp => by cases p; exact absurd hp (lt_irrefl _)).2 trivial

end Cslib.Automata.AFA
