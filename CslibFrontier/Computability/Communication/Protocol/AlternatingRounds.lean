/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Protocol.Transcript
public import Mathlib.Data.Finset.Card

/-!
# Variable-length alternating round protocols

This file defines variable-length prefix-free binary message trees (`Cslib.Communication.BitTree`,
with prefix-free heavy-leaf averaging `Cslib.Communication.BitTree.exists_leaf_subset_card_ge`)
and deterministic `k`-round strictly alternating two-party protocols
(`Cslib.Communication.AlternatingProtocol`). The bridge from
`Cslib.Communication.Protocol` preserves outputs without increasing the bit budget. With one
extra round, `Cslib.Communication.AlternatingProtocol.exists_ofProtocol_preserving_word`
also preserves the full bit transcript and gives every terminal leaf a fixed output label.

## Relationship to `RoundProtocol` and `Protocol.alternate`

The communication library provides three distinct round/alternation interfaces with different
structural guarantees:

* `Cslib.Communication.Protocol.alternate` inserts a constant dummy bit whenever the next speaker in
  a `Cslib.Communication.Protocol` is out of turn. This enforces strict single-bit speaker
  alternation (including along unreachable branches) while preserving outputs, at the cost of up to
  doubling the bit count (`Cslib.Communication.Protocol.depth_alternate_le`:
  `(p.alternate turn).depth ≤ 2 * p.depth`).
* `Cslib.Communication.RoundProtocol` bounds tree depth `d` over a fixed per-step message alphabet
  `M` without forcing the two players to alternate or separating total bits communicated from round
  count (`Cslib.Communication.RoundProtocol.ofProtocol` embeds `p` of `p.depth ≤ d` with
  `M = Bool`).
* `Cslib.Communication.AlternatingProtocol` fixes an exact `k`-round strictly alternating schedule
  (first speaker holds `X`, second speaker holds `Y`, swapping each round) while allowing each round
  to transmit a variable-length prefix-free binary message (`Cslib.Communication.BitTree`),
  including zero-bit rounds (`BitTree.leaf`). The simulation
  `Cslib.Communication.AlternatingProtocol.exists_ofProtocol` groups consecutive same-speaker moves
  of any `p : Protocol X Y Z` with `p.depth ≤ k` into single `BitTree` rounds, starting with an
  empty round if Bob speaks first. It gives `P.comm ≤ p.depth` with no dummy-bit inflation.
  It can absorb a final bit into the terminal output function when no round is left to send it.

For round-elimination arguments, `Cslib.Communication.AlternatingProtocol.firstNeed` and
`Cslib.Communication.AlternatingProtocol.secondNeed` expose both regimes separately:

* When every round sends at least one bit
  (`Cslib.Communication.AlternatingProtocol.NonEmptyRounds`),
  `firstNeed_le_two_mul_comm` and `secondNeed_le_two_mul_comm` bound both budgets by `2 * P.comm`
  independently of `k`.
* When zero-bit rounds are permitted (as in the output of `exists_ofProtocol`),
  `firstNeed_le_comm_add` and `secondNeed_le_comm_add` bound the budgets by `P.comm + (k - 1)` and
  `P.comm + k`, paying only an additive `k` term rather than doubling `P.comm`.
-/

public section

namespace Cslib.Communication

/-- A variable-length prefix-free binary message tree sent in one round by a player holding `x : X`,
terminating in a continuation of type `α`. A `leaf` sends zero bits. -/
inductive BitTree (X α : Type*) where
  /-- Stop sending bits and continue with `val`. -/
  | leaf (val : α)
  /-- Send `bit x` and continue down `ifFalse` or `ifTrue`. -/
  | branch (bit : X → Bool) (ifFalse ifTrue : BitTree X α)

namespace BitTree

variable {X α : Type*}

/-- Evaluate a message tree on local input `x : X`. -/
@[expose] def eval : BitTree X α → X → α
  | .leaf a, _ => a
  | .branch bit t₀ t₁, x => cond (bit x) (t₁.eval x) (t₀.eval x)

@[simp]
theorem eval_leaf (a : α) (x : X) : (leaf a : BitTree X α).eval x = a := rfl

@[simp]
theorem eval_branch (bit : X → Bool) (t₀ t₁ : BitTree X α) (x : X) :
    (branch bit t₀ t₁).eval x = cond (bit x) (t₁.eval x) (t₀.eval x) := rfl

/-- The sequence of bits sent in this round on local input `x`. -/
@[expose] def sentBits : BitTree X α → X → List Bool
  | .leaf _, _ => []
  | .branch bit t₀ t₁, x => bit x :: cond (bit x) (t₁.sentBits x) (t₀.sentBits x)

/-- Maximum of `f` over all leaves of the tree. -/
@[expose] def maxWith (f : α → ℕ) : BitTree X α → ℕ
  | .leaf a => f a
  | .branch _ t₀ t₁ => max (t₀.maxWith f) (t₁.maxWith f)

@[simp]
theorem maxWith_leaf (f : α → ℕ) (a : α) : (leaf a : BitTree X α).maxWith f = f a := rfl

@[simp]
theorem maxWith_branch (f : α → ℕ) (bit : X → Bool) (t₀ t₁ : BitTree X α) :
    (branch bit t₀ t₁).maxWith f = max (t₀.maxWith f) (t₁.maxWith f) := rfl

/-- Maximum of `depth(leaf) + f(leaf)` over all leaves of the tree. -/
@[expose] def maxDepthAdd (f : α → ℕ) : BitTree X α → ℕ
  | .leaf a => f a
  | .branch _ t₀ t₁ => max (t₀.maxDepthAdd f) (t₁.maxDepthAdd f) + 1

@[simp]
theorem maxDepthAdd_leaf (f : α → ℕ) (a : α) : (leaf a : BitTree X α).maxDepthAdd f = f a := rfl

@[simp]
theorem maxDepthAdd_branch (f : α → ℕ) (bit : X → Bool) (t₀ t₁ : BitTree X α) :
    (branch bit t₀ t₁).maxDepthAdd f = max (t₀.maxDepthAdd f) (t₁.maxDepthAdd f) + 1 := rfl

/-- Whether the root sends at least one bit (not a zero-bit `leaf`). -/
@[expose] def IsBranch : BitTree X α → Prop
  | .leaf _ => False
  | .branch _ _ _ => True

/-- Universal predicate over all leaves of a message tree. -/
@[expose] def All (P : α → Prop) : BitTree X α → Prop
  | .leaf a => P a
  | .branch _ t₀ t₁ => t₀.All P ∧ t₁.All P

/-- `T.HasLeaf d a` states that continuation `a` occurs at a leaf of `T` of bit depth `d`. -/
inductive HasLeaf : BitTree X α → ℕ → α → Prop
  /-- Leaf at depth `0`. -/
  | leaf (a : α) : HasLeaf (.leaf a) 0 a
  /-- Descend along the `false` branch. -/
  | left (bit : X → Bool) {t₀ t₁ : BitTree X α} {d : ℕ} {a : α} :
      HasLeaf t₀ d a → HasLeaf (.branch bit t₀ t₁) (d + 1) a
  /-- Descend along the `true` branch. -/
  | right (bit : X → Bool) {t₀ t₁ : BitTree X α} {d : ℕ} {a : α} :
      HasLeaf t₁ d a → HasLeaf (.branch bit t₀ t₁) (d + 1) a

theorem HasLeaf.le_maxWith {T : BitTree X α} {d : ℕ} {a : α}
    (h : T.HasLeaf d a) (f : α → ℕ) : f a ≤ T.maxWith f := by
  induction h with
  | leaf => exact le_rfl
  | left _ _ ih => exact ih.trans (le_max_left _ _)
  | right _ _ ih => exact ih.trans (le_max_right _ _)

theorem HasLeaf.add_le_maxDepthAdd {T : BitTree X α} {d : ℕ} {a : α}
    (h : T.HasLeaf d a) (f : α → ℕ) : d + f a ≤ T.maxDepthAdd f := by
  induction h with
  | leaf => simp
  | @left _ t₀ t₁ _ _ _ ih =>
    have := le_max_left (t₀.maxDepthAdd f) (t₁.maxDepthAdd f)
    simp only [maxDepthAdd_branch]
    omega
  | @right _ t₀ t₁ _ _ _ ih =>
    have := le_max_right (t₀.maxDepthAdd f) (t₁.maxDepthAdd f)
    simp only [maxDepthAdd_branch]
    omega

private theorem maxWith_mono {f g : α → ℕ} (h : ∀ a, f a ≤ g a) (T : BitTree X α) :
    T.maxWith f ≤ T.maxWith g := by
  induction T with
  | leaf a => exact h a
  | branch _ _ _ ih₀ ih₁ => exact max_le_max ih₀ ih₁

private theorem maxDepthAdd_mono {f g : α → ℕ} (h : ∀ a, f a ≤ g a) (T : BitTree X α) :
    T.maxDepthAdd f ≤ T.maxDepthAdd g := by
  induction T with
  | leaf a => exact h a
  | branch _ _ _ ih₀ ih₁ => exact Nat.succ_le_succ (max_le_max ih₀ ih₁)

private theorem maxWith_le_of_all {P : α → Prop} {f g : α → ℕ}
    (h : ∀ a, P a → f a ≤ g a) {T : BitTree X α} (hT : T.All P) :
    T.maxWith f ≤ T.maxWith g := by
  induction T with
  | leaf a => exact h a hT
  | branch _ _ _ ih₀ ih₁ => exact max_le_max (ih₀ hT.left) (ih₁ hT.right)

private theorem maxDepthAdd_le_of_all {P : α → Prop} {f g : α → ℕ}
    (h : ∀ a, P a → f a ≤ g a) {T : BitTree X α} (hT : T.All P) :
    T.maxDepthAdd f ≤ T.maxDepthAdd g := by
  induction T with
  | leaf a => exact h a hT
  | branch _ _ _ ih₀ ih₁ => exact Nat.succ_le_succ (max_le_max (ih₀ hT.left) (ih₁ hT.right))

private theorem maxDepthAdd_add_const (f : α → ℕ) (c : ℕ) (T : BitTree X α) :
    T.maxDepthAdd (fun a ↦ f a + c) = T.maxDepthAdd f + c := by
  induction T with
  | leaf _ => rfl
  | branch _ _ _ ih₀ ih₁ => simp only [maxDepthAdd_branch, ih₀, ih₁]; omega

private theorem maxWith_add_const (f : α → ℕ) (c : ℕ) (T : BitTree X α) :
    T.maxWith (fun a ↦ f a + c) = T.maxWith f + c := by
  induction T with
  | leaf _ => rfl
  | branch _ _ _ ih₀ ih₁ => simp only [maxWith_branch, ih₀, ih₁]; omega

private theorem maxWith_le_maxDepthAdd (f : α → ℕ) (T : BitTree X α) :
    T.maxWith f ≤ T.maxDepthAdd f := by
  induction T with
  | leaf _ => exact le_rfl
  | branch _ _ _ ih₀ ih₁ => simp only [maxWith_branch, maxDepthAdd_branch]; omega

private theorem maxDepthAdd_two_mul_le (f : α → ℕ) (T : BitTree X α) :
    T.maxDepthAdd (fun a ↦ 2 * f a) ≤ 2 * T.maxDepthAdd f := by
  induction T with
  | leaf _ => exact le_rfl
  | branch _ _ _ ih₀ ih₁ => simp only [maxDepthAdd_branch]; omega

private theorem maxWith_two_add_two_mul_le (f : α → ℕ) {T : BitTree X α} (hb : T.IsBranch) :
    T.maxWith (fun a ↦ 2 + 2 * f a) ≤ 2 * T.maxDepthAdd f := by
  cases T with
  | leaf => exact hb.elim
  | branch _ t₀ t₁ =>
    have h₀ := (BitTree.maxWith_le_maxDepthAdd _ t₀).trans (BitTree.maxDepthAdd_two_mul_le f t₀)
    have h₁ := (BitTree.maxWith_le_maxDepthAdd _ t₁).trans (BitTree.maxDepthAdd_two_mul_le f t₁)
    have hm (t : BitTree X α) :
        t.maxWith (fun a ↦ 2 + 2 * f a) = t.maxWith (fun a ↦ 2 * f a) + 2 := by
      simpa only [add_comm] using BitTree.maxWith_add_const (fun a ↦ 2 * f a) 2 t
    simp only [maxWith_branch, maxDepthAdd_branch, hm]
    omega

/-- Prefix-free message averaging: for any finite set `B` of inputs, some leaf `q` at depth `d` is
reached by a subset `B₀ ⊆ B` with `|B| ≤ 2 ^ d * |B₀|`. -/
theorem exists_leaf_subset_card_ge (T : BitTree X α) (B : Finset X) :
    ∃ (d : ℕ) (q : α) (B₀ : Finset X),
      T.HasLeaf d q ∧ B₀ ⊆ B ∧ (∀ x ∈ B₀, T.eval x = q) ∧ B.card ≤ 2 ^ d * B₀.card := by
  induction T generalizing B with
  | leaf a => exact ⟨0, a, B, .leaf a, Finset.Subset.rfl, fun _ _ ↦ rfl, by simp⟩
  | branch bit t₀ t₁ ih₀ ih₁ =>
    let Bf := B.filter fun x ↦ bit x = false
    let Bt := B.filter fun x ↦ bit x = true
    have hsplit : Bf.card + Bt.card = B.card := by
      have hBt : Bt = B.filter fun x ↦ ¬(bit x = false) := by
        ext x; simp only [Finset.mem_filter, Bt]; cases bit x <;> simp
      rw [hBt, Finset.card_filter_add_card_filter_not]
    by_cases hle : Bt.card ≤ Bf.card
    · obtain ⟨d, q, B₀, hleaf, hsub, heval, hcard⟩ := ih₀ Bf
      refine ⟨d + 1, q, B₀, .left bit hleaf, hsub.trans (Finset.filter_subset _ _),
        fun x hx ↦ ?_, by rw [pow_succ', mul_assoc]; omega⟩
      simp [(Finset.mem_filter.mp (hsub hx)).right, heval x hx]
    · obtain ⟨d, q, B₀, hleaf, hsub, heval, hcard⟩ := ih₁ Bt
      refine ⟨d + 1, q, B₀, .right bit hleaf, hsub.trans (Finset.filter_subset _ _),
        fun x hx ↦ ?_, by rw [pow_succ', mul_assoc]; omega⟩
      simp [(Finset.mem_filter.mp (hsub hx)).right, heval x hx]

end BitTree

universe u w

/-- A deterministic `k`-round strictly alternating communication protocol with outputs in `Z`:
at `k = 0` the current first speaker outputs a function of their local input `X`; at `k + 1` they
send a variable-length prefix-free binary message (`BitTree`) and the two players swap roles for
the remaining `k` rounds. -/
@[expose] def AlternatingProtocol : (X Y : Type u) → (Z : Type w) → ℕ → Type (max u w)
  | X, _, Z, 0 => X → Z
  | X, Y, Z, k + 1 => BitTree X (AlternatingProtocol Y X Z k)

namespace AlternatingProtocol

variable {X Y : Type u} {Z : Type w}

/-- Run a `k`-round protocol when the first speaker holds `x : X` and the second holds `y : Y`. -/
@[expose] def run : {X Y : Type u} → {k : ℕ} → AlternatingProtocol X Y Z k → X → Y → Z
  | _, _, 0, out, x, _ => out x
  | _, _, _ + 1, msg, x, y => run (msg.eval x) y x

theorem run_zero (P : AlternatingProtocol X Y Z 0) (x : X) (y : Y) : P.run x y = P x := rfl

theorem run_succ {k : ℕ} (P : AlternatingProtocol X Y Z (k + 1)) (x : X) (y : Y) :
    P.run x y = (BitTree.eval P x).run y x := rfl

/-- Concatenate the messages actually sent, in round order, without recording empty rounds. -/
@[expose] def sentBits :
    {X Y : Type u} → {k : ℕ} → AlternatingProtocol X Y Z k → X → Y → List Bool
  | _, _, 0, _, _, _ => []
  | _, _, _ + 1, msg, x, y => BitTree.sentBits msg x ++ sentBits (msg.eval x) y x

/-- Every terminal output function is constant, including at the end of unreachable runs. -/
@[expose] def ConstantOutputs :
    {X Y : Type u} → {k : ℕ} → AlternatingProtocol X Y Z k → Prop
  | _, _, 0, out => ∃ z, out = fun _ => z
  | _, _, _ + 1, msg => msg.All ConstantOutputs

/-- Worst-case total number of bits communicated across all `k` rounds. -/
@[expose] def comm : {X Y : Type u} → {k : ℕ} → AlternatingProtocol X Y Z k → ℕ
  | _, _, 0, _ => 0
  | _, _, _ + 1, msg => msg.maxDepthAdd comm

/-- Every round transmits at least one bit (no zero-bit `BitTree.leaf` rounds). -/
@[expose] def NonEmptyRounds : {X Y : Type u} → {k : ℕ} → AlternatingProtocol X Y Z k → Prop
  | _, _, 0, _ => True
  | _, _, _ + 1, msg => msg.IsBranch ∧ msg.All NonEmptyRounds

mutual
  /-- Round-elimination log-density budget charged to the first speaker's input set. -/
  @[expose] def firstNeed : {X Y : Type u} → {k : ℕ} → AlternatingProtocol X Y Z k → ℕ
    | _, _, 0, _ => 0
    | _, _, _ + 1, msg => msg.maxDepthAdd secondNeed

  /-- Round-elimination log-density budget charged to the second player's input set. -/
  @[expose] def secondNeed : {X Y : Type u} → {k : ℕ} → AlternatingProtocol X Y Z k → ℕ
    | _, _, 0, _ => 0
    | _, _, 1, _ => 0
    | _, _, _ + 2, msg => msg.maxWith fun q ↦ 2 + firstNeed q
end

private theorem need_le_two_mul_comm_aux :
    ∀ {k : ℕ} {X Y : Type u} (P : AlternatingProtocol X Y Z k),
      P.NonEmptyRounds → P.firstNeed ≤ 2 * P.comm ∧ P.secondNeed ≤ 2 * P.comm
  | 0, _, _, _, _ => ⟨le_rfl, le_rfl⟩
  | 1, _, _, msg, hne =>
    ⟨(BitTree.maxDepthAdd_le_of_all
        (fun q hq ↦ (need_le_two_mul_comm_aux q hq).right) hne.right).trans
      (BitTree.maxDepthAdd_two_mul_le comm msg), Nat.zero_le _⟩
  | _ + 2, _, _, msg, hne =>
    ⟨(BitTree.maxDepthAdd_le_of_all
        (fun q hq ↦ (need_le_two_mul_comm_aux q hq).right) hne.right).trans
      (BitTree.maxDepthAdd_two_mul_le comm msg),
     (BitTree.maxWith_le_of_all
        (fun q hq ↦ Nat.add_le_add_left (need_le_two_mul_comm_aux q hq).left 2) hne.right).trans
      (BitTree.maxWith_two_add_two_mul_le comm hne.left)⟩

/-- Under `NonEmptyRounds`, `firstNeed` is at most `2 * P.comm`. -/
theorem firstNeed_le_two_mul_comm {k : ℕ} (P : AlternatingProtocol X Y Z k)
    (hne : P.NonEmptyRounds) : P.firstNeed ≤ 2 * P.comm :=
  (need_le_two_mul_comm_aux P hne).left

/-- Under `NonEmptyRounds`, `secondNeed` is at most `2 * P.comm`. -/
theorem secondNeed_le_two_mul_comm {k : ℕ} (P : AlternatingProtocol X Y Z k)
    (hne : P.NonEmptyRounds) : P.secondNeed ≤ 2 * P.comm :=
  (need_le_two_mul_comm_aux P hne).right

private theorem need_le_comm_add_aux :
    ∀ {k : ℕ} {X Y : Type u} (P : AlternatingProtocol X Y Z k),
      P.firstNeed ≤ P.comm + (k - 1) ∧ P.secondNeed ≤ P.comm + k
  | 0, _, _, _ => ⟨le_rfl, le_rfl⟩
  | 1, _, _, msg =>
    ⟨by simpa only [firstNeed, comm, Nat.sub_self, add_zero] using
        BitTree.maxDepthAdd_mono (fun q ↦ (need_le_comm_add_aux q).right) msg,
     Nat.zero_le _⟩
  | k + 2, _, _, msg => by
    refine ⟨(BitTree.maxDepthAdd_mono (fun q ↦ (need_le_comm_add_aux q).right) msg).trans_eq
      (BitTree.maxDepthAdd_add_const comm (k + 1) msg), ?_⟩
    calc msg.maxWith (fun q ↦ 2 + q.firstNeed)
        ≤ msg.maxWith (fun q ↦ q.comm + (k + 2)) :=
          BitTree.maxWith_mono (fun q ↦ by have := (need_le_comm_add_aux q).left; omega) msg
      _ = msg.maxWith comm + (k + 2) := BitTree.maxWith_add_const comm (k + 2) msg
      _ ≤ msg.maxDepthAdd comm + (k + 2) :=
          Nat.add_le_add_right (BitTree.maxWith_le_maxDepthAdd comm msg) _

/-- Even with zero-bit rounds, `firstNeed` is at most `P.comm + (k - 1)`. -/
theorem firstNeed_le_comm_add {k : ℕ} (P : AlternatingProtocol X Y Z k) :
    P.firstNeed ≤ P.comm + (k - 1) :=
  (need_le_comm_add_aux P).left

/-- Even with zero-bit rounds, `secondNeed` is at most `P.comm + k`. -/
theorem secondNeed_le_comm_add {k : ℕ} (P : AlternatingProtocol X Y Z k) :
    P.secondNeed ≤ P.comm + k :=
  (need_le_comm_add_aux P).right

/-! ### Bit-preserving simulation of `Cslib.Communication.Protocol` -/

private def notStartsWithBob {X Y Z : Type*} : Protocol X Y Z → Prop
  | .bob _ _ _ => False
  | _ => True

private def extractOutput {X Y Z : Type*} : (p : Protocol X Y Z) → p.depth = 0 → Z
  | .output z, _ => z
  | .alice _ _ _, h => absurd h (by simp [Protocol.depth_alice])
  | .bob _ _ _, h => absurd h (by simp [Protocol.depth_bob])

private theorem extractOutput_eq_run {X Y Z : Type*} (p : Protocol X Y Z) (h : p.depth = 0)
    (x : X) (y : Y) : extractOutput p h = p.run x y := by
  cases p with
  | output _ => rfl
  | alice _ _ _ => simp [Protocol.depth_alice] at h
  | bob _ _ _ => simp [Protocol.depth_bob] at h

/-- Absorb consecutive Alice bit moves of `p` into a single `BitTree` round, handing off at any
`output` or `bob` node via a zero-bit `BitTree.leaf` after swapping players. -/
private def ofProtocolStep {X Y : Type u} {Z : Type w} (k : ℕ)
    (rec : ∀ {X' Y' : Type u} (p : Protocol X' Y' Z),
      notStartsWithBob p → p.depth ≤ k + 1 → AlternatingProtocol X' Y' Z k) :
    (p : Protocol X Y Z) → p.depth ≤ k + 1 → BitTree X (AlternatingProtocol Y X Z k)
  | .output z, _ => .leaf (rec (.output z) trivial (Nat.zero_le _))
  | .bob s p₀ p₁, hp =>
      .leaf (rec (Protocol.bob s p₀ p₁).swap trivial (by simpa only [Protocol.depth_swap] using hp))
  | .alice s p₀ p₁, hp =>
      .branch s
        (ofProtocolStep k rec p₀ (by simp only [Protocol.depth_alice] at hp; omega))
        (ofProtocolStep k rec p₁ (by simp only [Protocol.depth_alice] at hp; omega))

private theorem eval_ofProtocolStep_run {X Y : Type u} {Z : Type w} (k : ℕ)
    (rec : ∀ {X' Y' : Type u} (p : Protocol X' Y' Z),
      notStartsWithBob p → p.depth ≤ k + 1 → AlternatingProtocol X' Y' Z k)
    (hrec : ∀ {X' Y' : Type u} (p : Protocol X' Y' Z) (hnb : notStartsWithBob p)
      (hp : p.depth ≤ k + 1) (x : X') (y : Y'), (rec p hnb hp).run x y = p.run x y) :
    ∀ (p : Protocol X Y Z) (hp : p.depth ≤ k + 1) (x : X) (y : Y),
      ((ofProtocolStep k rec p hp).eval x).run y x = p.run x y
  | .output z, _, x, y => hrec (.output z) trivial (Nat.zero_le _) y x
  | .bob s p₀ p₁, _, x, y =>
      (hrec (Protocol.bob s p₀ p₁).swap trivial _ y x).trans (Protocol.run_swap _ x y)
  | .alice s p₀ p₁, _, x, y => by
      simp only [ofProtocolStep, BitTree.eval_branch, Protocol.run_alice]
      cases s x
      · exact eval_ofProtocolStep_run k rec hrec p₀ _ x y
      · exact eval_ofProtocolStep_run k rec hrec p₁ _ x y

private theorem maxDepthAdd_ofProtocolStep_le {X Y : Type u} {Z : Type w} (k : ℕ)
    (rec : ∀ {X' Y' : Type u} (p : Protocol X' Y' Z),
      notStartsWithBob p → p.depth ≤ k + 1 → AlternatingProtocol X' Y' Z k)
    (hrec : ∀ {X' Y' : Type u} (p : Protocol X' Y' Z) (hnb : notStartsWithBob p)
      (hp : p.depth ≤ k + 1), (rec p hnb hp).comm ≤ p.depth) :
    ∀ (p : Protocol X Y Z) (hp : p.depth ≤ k + 1),
      (ofProtocolStep k rec p hp).maxDepthAdd comm ≤ p.depth
  | .output z, _ => by
      simpa only [ofProtocolStep, BitTree.maxDepthAdd_leaf, Protocol.depth_output] using
        hrec (.output z) trivial (Nat.zero_le _)
  | .bob s p₀ p₁, hp => by
      simpa only [ofProtocolStep, BitTree.maxDepthAdd_leaf, Protocol.depth_swap] using
        hrec (Protocol.bob s p₀ p₁).swap trivial (by simpa only [Protocol.depth_swap] using hp)
  | .alice s p₀ p₁, hp => by
      have h₀ := maxDepthAdd_ofProtocolStep_le k rec hrec p₀
        (by simp only [Protocol.depth_alice] at hp; omega)
      have h₁ := maxDepthAdd_ofProtocolStep_le k rec hrec p₁
        (by simp only [Protocol.depth_alice] at hp; omega)
      simp only [ofProtocolStep, BitTree.maxDepthAdd_branch, Protocol.depth_alice]
      omega

private def ofProtocolAux {Z : Type w} :
    (k : ℕ) → {X Y : Type u} → (p : Protocol X Y Z) → notStartsWithBob p → p.depth ≤ k + 1 →
      AlternatingProtocol X Y Z k
  | 0, _, _, .output z, _, _ => fun _ ↦ z
  | 0, _, _, .alice s p₀ p₁, _, hd =>
      fun x ↦ cond (s x)
        (extractOutput p₁ (by simp only [Protocol.depth_alice] at hd; omega))
        (extractOutput p₀ (by simp only [Protocol.depth_alice] at hd; omega))
  | 0, _, _, .bob _ _ _, hnb, _ => hnb.elim
  | k + 1, _, _, .bob _ _ _, hnb, _ => hnb.elim
  | k + 1, _, _, .output z, _, _ =>
      .leaf (ofProtocolAux k (.output z) trivial (Nat.zero_le _))
  | k + 1, _, _, .alice s p₀ p₁, _, hd =>
      .branch s
        (ofProtocolStep k (fun q hq hqd ↦ ofProtocolAux k q hq hqd) p₀
          (by simp only [Protocol.depth_alice] at hd; omega))
        (ofProtocolStep k (fun q hq hqd ↦ ofProtocolAux k q hq hqd) p₁
          (by simp only [Protocol.depth_alice] at hd; omega))

private theorem ofProtocolAux_spec {Z : Type w} :
    ∀ (k : ℕ) {X Y : Type u} (p : Protocol X Y Z) (hnb : notStartsWithBob p)
      (hd : p.depth ≤ k + 1),
      (ofProtocolAux k p hnb hd).comm ≤ p.depth ∧
        ∀ (x : X) (y : Y), (ofProtocolAux k p hnb hd).run x y = p.run x y
  | 0, _, _, .output _, _, _ => ⟨le_rfl, fun _ _ ↦ rfl⟩
  | 0, _, _, .alice s p₀ p₁, _, _ =>
      ⟨Nat.zero_le _, fun x y ↦ by
        simp only [ofProtocolAux, run, Protocol.run_alice]
        cases s x <;> exact extractOutput_eq_run _ _ x y⟩
  | 0, _, _, .bob _ _ _, hnb, _ => hnb.elim
  | k + 1, _, _, .bob _ _ _, hnb, _ => hnb.elim
  | k + 1, _, _, .output z, _, _ =>
      ⟨(ofProtocolAux_spec k (.output z) trivial (Nat.zero_le _)).left,
       fun x y ↦ (ofProtocolAux_spec k (.output z) trivial (Nat.zero_le _)).right y x⟩
  | k + 1, _, _, .alice s p₀ p₁, _, hd => by
      have h₀ := maxDepthAdd_ofProtocolStep_le k (fun q hq hqd ↦ ofProtocolAux k q hq hqd)
        (fun q hq hqd ↦ (ofProtocolAux_spec k q hq hqd).left) p₀
        (by simp only [Protocol.depth_alice] at hd; omega)
      have h₁ := maxDepthAdd_ofProtocolStep_le k (fun q hq hqd ↦ ofProtocolAux k q hq hqd)
        (fun q hq hqd ↦ (ofProtocolAux_spec k q hq hqd).left) p₁
        (by simp only [Protocol.depth_alice] at hd; omega)
      refine ⟨by simp only [ofProtocolAux, comm, BitTree.maxDepthAdd_branch,
        Protocol.depth_alice]; omega, fun x y ↦ ?_⟩
      simp only [ofProtocolAux, run, BitTree.eval_branch, Protocol.run_alice]
      cases s x <;> exact eval_ofProtocolStep_run k (fun q hq hqd ↦ ofProtocolAux k q hq hqd)
        (fun q hq hqd ↦ (ofProtocolAux_spec k q hq hqd).right) _ _ x y

/-- **Bit-budget-preserving alternating-round simulation**: any deterministic bit protocol
`p : Protocol X Y Z` of depth at most `k` is simulated by a `k`-round `AlternatingProtocol`
(with `X` speaking first) of total communication `P.comm ≤ p.depth`.

Unlike `Protocol.alternate` (which inserts constant dummy bits and may double the bit count up to
`2 * p.depth`), this construction groups consecutive same-speaker bit nodes into a single `BitTree`
round and adds a leading zero-bit round when `p` starts with a `Protocol.bob` move.
If the last bit does not fit, the terminal output function may compute it without sending it. -/
theorem exists_ofProtocol {X Y : Type u} {Z : Type w} (k : ℕ)
    (p : Protocol X Y Z) (hd : p.depth ≤ k) :
    ∃ P : AlternatingProtocol X Y Z k, P.comm ≤ p.depth ∧ ∀ x y, P.run x y = p.run x y := by
  cases p with
  | output z =>
    exact ⟨ofProtocolAux k (.output z) trivial (Nat.zero_le _),
      ofProtocolAux_spec k (.output z) trivial _⟩
  | alice s p₀ p₁ =>
    exact ⟨ofProtocolAux k (.alice s p₀ p₁) trivial (Nat.le_succ_of_le hd),
      ofProtocolAux_spec k (.alice s p₀ p₁) trivial _⟩
  | bob s p₀ p₁ =>
    cases k with
    | zero => simp [Protocol.depth_bob] at hd
    | succ k' =>
      have hsw : (Protocol.bob s p₀ p₁ : Protocol X Y Z).swap.depth ≤ k' + 1 := by
        simpa only [Protocol.depth_swap] using hd
      obtain ⟨hc, hr⟩ := ofProtocolAux_spec k' (Protocol.bob s p₀ p₁).swap trivial hsw
      refine ⟨.leaf (ofProtocolAux k' (Protocol.bob s p₀ p₁).swap trivial hsw), ?_, ?_⟩
      · simpa only [comm, BitTree.maxDepthAdd_leaf, Protocol.depth_swap] using hc
      · intro x y
        simpa only [run, BitTree.eval_leaf, Protocol.run_swap] using hr y x

private theorem ofProtocolStep_word {X Y : Type u} {Z : Type w} (k : ℕ)
    (rec : ∀ {A B : Type u} (p : Protocol A B Z),
      notStartsWithBob p → p.depth ≤ k + 1 → AlternatingProtocol A B Z k)
    (hrec : ∀ {A B : Type u} (p : Protocol A B Z) (hnb : notStartsWithBob p)
      (hp : p.depth ≤ k + 1), p.depth ≤ k →
      (rec p hnb hp).ConstantOutputs ∧ ∀ x y, (rec p hnb hp).sentBits x y = p.sentBits x y) :
    ∀ (p : Protocol X Y Z) (hp : p.depth ≤ k + 1), p.depth ≤ k →
      (ofProtocolStep k rec p hp).All ConstantOutputs ∧
        ∀ x y, (ofProtocolStep k rec p hp).sentBits x ++
          ((ofProtocolStep k rec p hp).eval x).sentBits y x = p.sentBits x y
  | .output z, _, _ => by
    obtain ⟨hc, hw⟩ := hrec (Protocol.output z : Protocol Y X Z) trivial
      (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨hc, fun x y => hw y x⟩
  | .bob s p₀ p₁, _, hd => by
    let p : Protocol X Y Z := .bob s p₀ p₁
    have hs : p.swap.depth ≤ k := by simpa only [Protocol.depth_swap] using hd
    obtain ⟨hc, hw⟩ := hrec p.swap trivial (Nat.le_succ_of_le hs) hs
    exact ⟨hc, fun x y => (hw y x).trans (p.sentBits_swap x y)⟩
  | .alice s p₀ p₁, hp, hd => by
    obtain ⟨hc₀, hw₀⟩ := ofProtocolStep_word k rec hrec p₀
      (by simp only [Protocol.depth_alice] at hp; omega)
      (by simp only [Protocol.depth_alice] at hd; omega)
    obtain ⟨hc₁, hw₁⟩ := ofProtocolStep_word k rec hrec p₁
      (by simp only [Protocol.depth_alice] at hp; omega)
      (by simp only [Protocol.depth_alice] at hd; omega)
    refine ⟨⟨hc₀, hc₁⟩, fun x y => ?_⟩
    simp only [ofProtocolStep, BitTree.sentBits, BitTree.eval_branch, Protocol.sentBits_alice]
    cases s x <;> simp only [Bool.cond_false, Bool.cond_true, List.cons_append, hw₀, hw₁]

private theorem ofProtocolAux_word {Z : Type w} :
    ∀ (k : ℕ) {X Y : Type u} (p : Protocol X Y Z) (hnb : notStartsWithBob p)
      (hp : p.depth ≤ k + 1), p.depth ≤ k →
      (ofProtocolAux k p hnb hp).ConstantOutputs ∧
        ∀ x y, (ofProtocolAux k p hnb hp).sentBits x y = p.sentBits x y
  | 0, _, _, .output z, _, _, _ => ⟨⟨z, rfl⟩, fun _ _ => rfl⟩
  | 0, _, _, .alice _ _ _, _, _, hd => by simp [Protocol.depth_alice] at hd
  | _, _, _, .bob _ _ _, hnb, _, _ => hnb.elim
  | k + 1, X, Y, .output z, _, _, _ => by
    obtain ⟨hc, hw⟩ := ofProtocolAux_word k (.output z : Protocol Y X Z) trivial
      (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨hc, fun x y => hw y x⟩
  | k + 1, _, _, .alice s p₀ p₁, _, _, hd => by
    obtain ⟨hc₀, hw₀⟩ := ofProtocolStep_word k (fun q hq hqd => ofProtocolAux k q hq hqd)
      (fun q hq hqd h => ofProtocolAux_word k q hq hqd h) p₀
      (by simp only [Protocol.depth_alice] at hd; omega)
      (by simp only [Protocol.depth_alice] at hd; omega)
    obtain ⟨hc₁, hw₁⟩ := ofProtocolStep_word k (fun q hq hqd => ofProtocolAux k q hq hqd)
      (fun q hq hqd h => ofProtocolAux_word k q hq hqd h) p₁
      (by simp only [Protocol.depth_alice] at hd; omega)
      (by simp only [Protocol.depth_alice] at hd; omega)
    refine ⟨⟨hc₀, hc₁⟩, fun x y => ?_⟩
    simp only [ofProtocolAux, sentBits, BitTree.sentBits, BitTree.eval_branch,
      Protocol.sentBits_alice]
    cases s x <;> simp only [Bool.cond_false, Bool.cond_true, List.cons_append, hw₀, hw₁]

/-- Group consecutive bits sent by one player into a single prefix-free message without changing
any sent bits or outputs. One extra round accommodates an empty first round when Bob starts.
With that allowance the converter never evaluates an unsent bit in the terminal output. -/
theorem exists_ofProtocol_preserving_word {X Y : Type u} {Z : Type w} (k : ℕ)
    (p : Protocol X Y Z) (hd : p.depth ≤ k) :
    ∃ P : AlternatingProtocol X Y Z (k + 1), P.comm ≤ p.depth ∧ P.ConstantOutputs ∧
      ∀ x y, P.run x y = p.run x y ∧ P.sentBits x y = p.sentBits x y := by
  have starts {A B : Type u} (q : Protocol A B Z) (hnb : notStartsWithBob q)
      (n : ℕ) (hq : q.depth ≤ n) :
      let P := ofProtocolAux n q hnb (Nat.le_succ_of_le hq)
      P.comm ≤ q.depth ∧ P.ConstantOutputs ∧
        ∀ x y, P.run x y = q.run x y ∧ P.sentBits x y = q.sentBits x y := by
    obtain ⟨hc, hr⟩ := ofProtocolAux_spec n q hnb (Nat.le_succ_of_le hq)
    obtain ⟨ht, hw⟩ := ofProtocolAux_word n q hnb (Nat.le_succ_of_le hq) hq
    exact ⟨hc, ht, fun x y => ⟨hr x y, hw x y⟩⟩
  cases p with
  | output z =>
    exact ⟨ofProtocolAux (k + 1) (.output z) trivial (Nat.zero_le _),
      starts (.output z) trivial _ (Nat.zero_le _)⟩
  | alice s p₀ p₁ =>
    have hs := Nat.le_succ_of_le hd
    exact ⟨ofProtocolAux (k + 1) (.alice s p₀ p₁) trivial (Nat.le_succ_of_le hs),
      starts (.alice s p₀ p₁) trivial _ hs⟩
  | bob s p₀ p₁ =>
    let p : Protocol X Y Z := .bob s p₀ p₁
    have hs : p.swap.depth ≤ k := by simpa only [Protocol.depth_swap] using hd
    obtain ⟨hc, ht, hw⟩ := starts p.swap trivial k hs
    let tail := ofProtocolAux k p.swap trivial (Nat.le_succ_of_le hs)
    refine ⟨.leaf tail, ?_, ht, fun x y => ?_⟩
    · simpa only [comm, BitTree.maxDepthAdd_leaf, Protocol.depth_swap] using hc
    · exact ⟨(hw y x).1.trans (p.run_swap x y), (hw y x).2.trans (p.sentBits_swap x y)⟩

private example :
    ∃ P : AlternatingProtocol Unit Bool Bool 2,
      P.ConstantOutputs ∧ ∀ b, P.run () b = b ∧ P.sentBits () b = [b] := by
  let p : Protocol Unit Bool Bool := .bob id (.output false) (.output true)
  obtain ⟨P, _, hc, h⟩ := exists_ofProtocol_preserving_word 1 p (by decide)
  refine ⟨P, hc, fun b => ⟨(h () b).1.trans ?_, (h () b).2.trans ?_⟩⟩
  · cases b <;> rfl
  · simp only [p, Protocol.sentBits_bob]
    cases b <;> rfl

end AlternatingProtocol

end Cslib.Communication
