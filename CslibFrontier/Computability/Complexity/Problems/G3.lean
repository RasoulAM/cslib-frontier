/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Logics.Propositional.DNF.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Order.FiniteFixedPoint
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# The Boolean formula game G₃

Can player I force player II to run out of legal flips? Each player owns a disjoint block of
Boolean variables and has a losing formula. A losing formula is a disjunction of terms, each a
conjunction of at most twelve literals. Starting from the supplied assignment and turn, a player
must flip one of their variables. The flip is legal exactly when the mover's formula is false
afterward. The other formula does not restrict that flip, and neither formula ends the game at
the initial assignment [Stockmeyer and Chandra, §3, pp. 157–158][StockmeyerChandra1979].

The player with no legal flip loses. First mark positions where II has no legal reply. Then
mark positions where I has a legal flip to a marked position, or where every legal flip of II
goes to a marked position. A mark gives a win for I within finitely many moves. Continuing
forever is not a win for I [Stockmeyer and Chandra, §2, p. 155][StockmeyerChandra1979].

The formulas and the lengths of both variable blocks stay fixed, so a position in this marking
procedure needs only an assignment and a turn bit. With a unary budget `B`, the checker lists
at most `B` such words, rejects malformed records, and spends polynomial time in the padded
input. Padding by `2 ^ n` covers every position, where `n` is the framed input length. This
gives deterministic time `2 ^ O(n)` for the framed encoding below. It does not transfer the
paper's sharper bound or its log-space completeness result under its encoding-size conventions
[Stockmeyer and Chandra, §3, p. 159][StockmeyerChandra1979].

## Main definitions

* `Cslib.Complexity.G3Instance`, `Cslib.Complexity.encG3Binary`: positions and their encoding.
* `Cslib.Complexity.G3Instance.Valid`, `Cslib.Complexity.G3Instance.Legal`: decidable validity and
  legality of flips.
* `Cslib.Complexity.G3Instance.WinsWithin`: finite winning stages.
* `Cslib.Complexity.G3`: the valid instances on which player I forces a win.

## Main results

* `Cslib.Complexity.G3_mem_E`: the framed game is decidable in deterministic time `2 ^ O(n)`.

## References

* [Stockmeyer and Chandra, *Provably Difficult Combinatorial Games*][StockmeyerChandra1979]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-- A position of G₃, including both players' fixed losing formulas. Variables are numbered
starting from zero in the concatenation of the two assignment blocks. -/
structure G3Instance where
  /-- `true` for player II's turn, `false` for player I's. -/
  secondToMove : Bool
  /-- The values of the variables owned by player I. -/
  firstBits : List Bool
  /-- The values of the variables owned by player II. -/
  secondBits : List Bool
  /-- The formula that must be false after player I flips a variable. -/
  firstLoses : DNF ℕ
  /-- The formula that must be false after player II flips a variable. -/
  secondLoses : DNF ℕ

/-- The framed fields of a G₃ position: turn, assignment blocks in player order, then losing
formulas in player order with binary variable indices. -/
enc_structure encG3Binary : G3Instance where
  secondToMove : encBool,
  firstBits : encBits,
  secondBits : encBits,
  firstLoses : (encDNFOver encNat),
  secondLoses : (encDNFOver encNat)

namespace G3Instance

/-- The formulas and their terms are nonempty, every term has at most twelve literal occurrences,
and every literal refers to a variable in one of the two blocks. A player may own no variables. -/
@[expose] def Valid (p : G3Instance) : Prop :=
  let arity := p.firstBits.length + p.secondBits.length
  let validDNF (f : DNF ℕ) :=
    !f.isEmpty && f.all fun t =>
      !t.isEmpty && decide (t.length ≤ 12) && t.all (fun l => decide (l.1 < arity))
  validDNF p.firstLoses = true ∧ validDNF p.secondLoses = true

instance (p : G3Instance) : Decidable p.Valid := by
  unfold Valid
  infer_instance

/-- The assignment read by either formula. Its value outside the blocks is irrelevant on valid
instances. -/
@[expose] def assignment (p : G3Instance) (j : ℕ) : Bool :=
  ((p.firstBits ++ p.secondBits)[j]?).getD false

/-- The number of variables owned by the player to move. -/
@[expose] def ownedSize (p : G3Instance) : ℕ :=
  if p.secondToMove then p.secondBits.length else p.firstBits.length

/-- Flip a variable by its local index in the mover's block and change turns. `Legal` restricts
this update to in-range indices and tests the mover's losing formula. -/
@[expose] def flip (p : G3Instance) (i : ℕ) : G3Instance :=
  if p.secondToMove then
    { p with secondToMove := false
             secondBits := p.secondBits.set i (!(p.secondBits[i]?.getD false)) }
  else
    { p with secondToMove := true
             firstBits := p.firstBits.set i (!(p.firstBits[i]?.getD false)) }

/-- A flip is legal if it uses an owned variable and the mover's losing formula is false on the
new assignment. -/
@[expose] def Legal (p : G3Instance) (i : ℕ) : Prop :=
  i < p.ownedSize ∧
    (if p.secondToMove then p.secondLoses else p.firstLoses).eval (p.flip i).assignment = false

instance (p : G3Instance) (i : ℕ) : Decidable (p.Legal i) := by
  unfold Legal
  infer_instance

/-- The finite winning stages for player I. Stage zero contains positions where II has no legal
flip; stage `n + 1` retains previous wins and adds positions won by a legal move into stage `n`
on I's turn, or by every legal move going into stage `n` on II's. -/
def WinsWithin : ℕ → G3Instance → Prop
  | 0, p => p.secondToMove = true ∧ ∀ j, ¬ p.Legal j
  | n + 1, p => WinsWithin n p ∨
      (if p.secondToMove then ∀ i, p.Legal i → WinsWithin n (p.flip i)
       else ∃ i, p.Legal i ∧ WinsWithin n (p.flip i))

/-- Player I wins in zero moves exactly when II is to move and has no legal flip. -/
theorem winsWithin_zero_iff {p : G3Instance} :
    WinsWithin 0 p ↔ p.secondToMove = true ∧ ∀ i, ¬ p.Legal i :=
  Iff.rfl

/-- In addition to earlier wins, the next stage accepts a winning legal choice on I's turn,
or requires every legal reply to be winning on II's turn. -/
theorem winsWithin_succ_iff {p : G3Instance} {n : ℕ} :
    WinsWithin (n + 1) p ↔ WinsWithin n p ∨
      (if p.secondToMove then ∀ i, p.Legal i → WinsWithin n (p.flip i)
       else ∃ i, p.Legal i ∧ WinsWithin n (p.flip i)) :=
  Iff.rfl

/-- Player I forces a win if the position is in a finite winning stage. -/
def ForcesWin (p : G3Instance) : Prop := ∃ n, WinsWithin n p

/-- A certificate of any finite winning stage gives a forced win, and conversely. -/
theorem forcesWin_iff {p : G3Instance} : p.ForcesWin ↔ ∃ n, WinsWithin n p :=
  Iff.rfl

end G3Instance

/-- Stockmeyer and Chandra's G₃: valid records from which player I can force a win. -/
def G3 : Set G3Instance := {p | p.Valid ∧ p.ForcesWin}

theorem mem_G3 {p : G3Instance} : p ∈ G3 ↔ p.Valid ∧ p.ForcesWin := Iff.rfl

namespace G3

open Cslib.BitString ComputableInPolyTime

/-! ### Finite marking with fixed formulas and block lengths -/

/-- A turn bit followed by the two assignment blocks. -/
private abbrev Word := List Bool

private def width (p : G3Instance) : ℕ :=
  p.firstBits.length + p.secondBits.length + 1

private def pack (p : G3Instance) : Word :=
  p.secondToMove :: (p.firstBits ++ p.secondBits)

private def unpack (p : G3Instance) (w : Word) : G3Instance where
  secondToMove := w.headD false
  firstBits := w.tail.take p.firstBits.length
  secondBits := w.tail.drop p.firstBits.length
  firstLoses := p.firstLoses
  secondLoses := p.secondLoses

private theorem length_pack (p : G3Instance) : (pack p).length = width p := by
  simp only [pack, width, List.length_cons, List.length_append]

private theorem unpack_pack (p q : G3Instance) (hfirst : q.firstBits.length = p.firstBits.length)
    (hf : q.firstLoses = p.firstLoses) (hg : q.secondLoses = p.secondLoses) :
    unpack p (pack q) = q := by
  cases q with
  | mk t xs ys f g =>
    change xs.length = p.firstBits.length at hfirst
    change f = p.firstLoses at hf
    change g = p.secondLoses at hg
    simp only [pack, unpack, List.headD_cons, List.tail_cons, ← hfirst, List.take_left,
      List.drop_left, ← hf, ← hg]

private theorem unpack_lengths {p : G3Instance} {w : Word} (hw : w.length = width p) :
    (unpack p w).firstBits.length = p.firstBits.length ∧
      (unpack p w).secondBits.length = p.secondBits.length := by
  unfold width at hw
  constructor
  · simp only [unpack, List.length_take, List.length_tail]
    omega
  · simp only [unpack, List.length_drop, List.length_tail]
    omega

private theorem move_closed {p : G3Instance} {w : Word} (hw : w.length = width p) (i : ℕ) :
    (pack ((unpack p w).flip i)).length = width p ∧
      unpack p (pack ((unpack p w).flip i)) = (unpack p w).flip i := by
  have ⟨h₁, h₂⟩ := unpack_lengths hw
  let q := unpack p w
  have hm : (q.flip i).firstBits.length = p.firstBits.length ∧
      (q.flip i).secondBits.length = p.secondBits.length ∧
      (q.flip i).firstLoses = p.firstLoses ∧ (q.flip i).secondLoses = p.secondLoses := by
    unfold G3Instance.flip
    split
    · exact ⟨h₁, by simpa only [List.length_set] using h₂, rfl, rfl⟩
    · exact ⟨by simpa only [List.length_set] using h₁, h₂, rfl, rfl⟩
  obtain ⟨hfirst, hsecond, hf, hg⟩ := hm
  refine ⟨?_, unpack_pack _ _ hfirst hf hg⟩
  rw [length_pack]
  change (q.flip i).firstBits.length + (q.flip i).secondBits.length + 1 = width p
  rw [hfirst, hsecond, width]

private theorem width_le_frame (p : G3Instance) : width p ≤ (encG3Binary p).length := by
  simp only [width, encG3Binary_apply, encG3BinaryFields, length_encProd, encBool_apply,
    encBits_apply, List.length_singleton]
  omega

private def candidates (p : G3Instance) (B : ℕ) : List Word :=
  ((List.range B).map (binaryWord (width p))).filter (fun w => decide (w.length = width p))

private theorem candidates_length (p : G3Instance) (B : ℕ) : (candidates p B).length ≤ B := by
  unfold candidates
  calc
    _ ≤ ((List.range B).map (binaryWord (width p))).length := List.filter_sublist.length_le
    _ = B := by simp only [List.length_map, List.length_range]

private def fullBudget (p : G3Instance) : ℕ :=
  2 ^ (encG3Binary p).length

private theorem mem_candidates_full {p : G3Instance} {w : Word} :
    w ∈ candidates p (fullBudget p) ↔ w.length = width p := by
  rw [candidates, List.mem_filter]
  constructor
  · intro h
    exact of_decide_eq_true h.2
  · intro hw
    refine ⟨List.mem_map.mpr ⟨binaryValue w, ?_, ?_⟩, decide_eq_true hw⟩
    · apply List.mem_range.mpr
      have h := binaryValue_lt_two_pow w
      rw [hw] at h
      exact h.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (width_le_frame p))
    · simpa only [hw] using binaryWord_binaryValue w

private def next (q : G3Instance) (marked : Word → Bool) : Bool :=
  if q.secondToMove then
    (List.range q.ownedSize).all fun i => !decide (q.Legal i) || marked (pack (q.flip i))
  else
    (List.range q.ownedSize).any fun i => decide (q.Legal i) && marked (pack (q.flip i))

private theorem next_spec {q : G3Instance} {marked : Word → Bool} {P : G3Instance → Prop}
    (h : ∀ i, q.Legal i → (marked (pack (q.flip i)) = true ↔ P (q.flip i))) :
    next q marked = true ↔
      (if q.secondToMove then ∀ i, q.Legal i → P (q.flip i)
       else ∃ i, q.Legal i ∧ P (q.flip i)) := by
  cases ht : q.secondToMove with
  | false =>
    simp only [next, ht, Bool.false_eq_true, ite_false, List.any_eq_true,
      List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨i, _, hi, hm⟩
      exact ⟨i, hi, (h i hi).mp hm⟩
    · rintro ⟨i, hi, hp⟩
      exact ⟨i, hi.1, hi, (h i hi).mpr hp⟩
  | true =>
    simp only [next, ht, ↓reduceIte, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · intro hall i hi
      exact (h i hi).mp ((hall i hi.1).resolve_left (fun hn => hn hi))
    · intro hall i _
      by_cases hj : q.Legal i
      · exact Or.inr ((h i hj).mpr (hall i hj))
      · exact Or.inl hj

private def keep (p : G3Instance) (marked : Word → Bool) (w : Word) : Bool :=
  marked w || next (unpack p w) marked

private def markStep (p : G3Instance) (found marked : List Word) : List Word :=
  found.filter (keep p (fun w => decide (w ∈ marked)))

private theorem iterate_sublist (p : G3Instance) (found : List Word) (n : ℕ) :
    List.Sublist ((markStep p found)^[n] []) found := by
  cases n with
  | zero => exact List.nil_sublist _
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact List.filter_sublist

private theorem mem_stages (p : G3Instance) {found : List Word}
    (hfull : ∀ w, w ∈ found ↔ w.length = width p) (n : ℕ) :
    ∀ w ∈ found, w ∈ (markStep p found)^[n + 1] [] ↔
      G3Instance.WinsWithin n (unpack p w) := by
  induction n with
  | zero =>
    intro w hw
    rw [zero_add, Function.iterate_one, markStep, List.mem_filter, and_iff_right hw]
    have hnext := next_spec (q := unpack p w) (P := fun _ => False)
      (marked := fun _ => false) (fun _ _ => by simp only [Bool.false_eq_true])
    simp only [keep, List.not_mem_nil, decide_false, Bool.false_or, hnext,
      G3Instance.winsWithin_zero_iff]
    cases (unpack p w).secondToMove <;> simp
  | succ n ih =>
    intro w hw
    rw [Function.iterate_succ_apply', markStep, List.mem_filter, and_iff_right hw,
      G3Instance.winsWithin_succ_iff]
    simp only [keep, Bool.or_eq_true, decide_eq_true_eq, ih w hw]
    refine or_congr Iff.rfl (next_spec fun i _ => ?_)
    obtain ⟨hlen, hdecode⟩ := move_closed ((hfull w).mp hw) i
    rw [decide_eq_true_eq, ih _ ((hfull _).mpr hlen), hdecode]

/-- The list step as an extensive map on finite sets, for the stabilization bound. -/
private def finStep (p : G3Instance) (U s : Finset Word) : Finset Word :=
  s ∪ U.filter (fun w => keep p (fun u => decide (u ∈ s)) w = true)

private theorem finStep_extensive (p : G3Instance) (U s : Finset Word) :
    s ⊆ finStep p U s :=
  Finset.subset_union_left

private theorem finStep_bounded (p : G3Instance) (U s : Finset Word) (hs : s ⊆ U) :
    finStep p U s ⊆ U :=
  Finset.union_subset hs (Finset.filter_subset _ _)

private theorem toFinset_markStep (p : G3Instance) {found marked : List Word}
    (hs : List.Subset marked found) :
    (markStep p found marked).toFinset = finStep p found.toFinset marked.toFinset := by
  ext w
  simp only [markStep, finStep, List.mem_toFinset, List.mem_filter, Finset.mem_union,
    Finset.mem_filter]
  refine ⟨Or.inr, fun h => h.elim ?_ id⟩
  intro hm
  exact ⟨hs hm, by simp only [keep, hm, decide_true, Bool.true_or]⟩

private theorem toFinset_iterate (p : G3Instance) (found : List Word) (n : ℕ) :
    ((markStep p found)^[n] []).toFinset = (finStep p found.toFinset)^[n] ∅ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact toFinset_markStep p (iterate_sublist p found n).subset

private theorem finStep_later (p : G3Instance) (U : Finset Word) {n : ℕ} (hn : U.card ≤ n) :
    (finStep p U)^[n] ∅ = (finStep p U)^[U.card] ∅ := by
  have hfixed := Finset.iterate_fixed_of_subset (s₀ := (∅ : Finset Word))
    (finStep_extensive p U) (finStep_bounded p U) (Finset.empty_subset U)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact Function.iterate_fixed hfixed k

private theorem iterate_subset_at_budget (p : G3Instance) (B m : ℕ) :
    (finStep p (candidates p B).toFinset)^[m] ∅ ⊆
      (finStep p (candidates p B).toFinset)^[B + 1] ∅ := by
  let U := (candidates p B).toFinset
  have hcard : U.card ≤ B := (List.toFinset_card_le _).trans (candidates_length p B)
  change (finStep p U)^[m] ∅ ⊆ (finStep p U)^[B + 1] ∅
  by_cases h : m ≤ B + 1
  · have hmono : Monotone (fun k : ℕ => (finStep p U)^[k] ∅) :=
      monotone_nat_of_le_succ fun k => by
        rw [Function.iterate_succ_apply']
        exact finStep_extensive p U _
    exact hmono h
  · rw [finStep_later p U (by omega : U.card ≤ m),
      finStep_later p U (by omega : U.card ≤ B + 1)]

private def paddedMark (p : G3Instance) (B : ℕ) : Bool :=
  decide (pack p ∈ (markStep p (candidates p B))^[B + 1] [])

private theorem paddedMark_full_iff (p : G3Instance) :
    paddedMark p (fullBudget p) = true ↔ p.ForcesWin := by
  have hfound (w : Word) : w ∈ candidates p (fullBudget p) ↔ w.length = width p :=
    mem_candidates_full
  have hp := (hfound _).mpr (length_pack p)
  have hd : unpack p (pack p) = p := unpack_pack p p rfl rfl rfl
  rw [paddedMark, decide_eq_true_eq, G3Instance.forcesWin_iff]
  constructor
  · intro hm
    exact ⟨fullBudget p, by simpa only [hd] using (mem_stages p hfound _ _ hp).mp hm⟩
  · rintro ⟨n, hn⟩
    have hm := (mem_stages p hfound n _ hp).mpr (by simpa only [hd] using hn)
    have hmem := List.mem_toFinset.mpr hm
    rw [toFinset_iterate] at hmem
    apply List.mem_toFinset.mp
    rw [toFinset_iterate]
    exact iterate_subset_at_budget p (fullBudget p) (n + 1) hmem

private def paddedChecker (x : G3Instance × ℕ) : Bool :=
  decide x.1.Valid && paddedMark x.1 x.2

private theorem paddedChecker_full_iff (p : G3Instance) :
    paddedChecker (p, 2 ^ (encG3Binary p).length) = true ↔ p ∈ G3 := by
  change (decide p.Valid && paddedMark p (fullBudget p)) = true ↔ p ∈ G3
  simp only [Bool.and_eq_true, decide_eq_true_eq, paddedMark_full_iff, mem_G3]

/-! ### Time bound in the framed encoding -/

/-- The framed list of turn-and-assignment words. -/
private abbrev encWords := encList encBits

/-- Losing formulas with binary variable indices. -/
private abbrev encFormula := encDNFOver encNat

/-- Terms of a losing formula with binary variable indices. -/
private abbrev encTerm := encTermOver encNat

/-- Literals with binary variable indices. -/
private abbrev encLiteral := encProd encNat encBool

/-- A framed position followed by a unary move index or marking budget. -/
private abbrev encPositionUnary := encProd encG3Binary encUnary

private theorem width_polyTime : ComputableInPolyTime width encG3Binary encUnary := by
  unfold width
  exact unary_add' (unary_add' (length_bits.comp (encG3Binary_firstBits_polyTime id'))
    (length_bits.comp (encG3Binary_secondBits_polyTime id'))) (const 1)

private theorem pack_polyTime : ComputableInPolyTime pack encG3Binary encBits :=
  bitsCons (encG3Binary_secondToMove_polyTime id')
    (bitsAppend (encG3Binary_firstBits_polyTime id') (encG3Binary_secondBits_polyTime id'))

private theorem unpack_polyTime :
    ComputableInPolyTime (fun x : G3Instance × Word => unpack x.1 x.2)
      (encProd encG3Binary encBits) encG3Binary := by
  have hp := fst encG3Binary encBits
  have hw := snd encG3Binary encBits
  have hfirst := length_bits.comp (encG3Binary_firstBits_polyTime hp)
  have htail := bitsTail.comp hw
  unfold unpack
  exact encG3Binary_mk_polyTime (bitsHeadDWithInput hw (const false))
    (bitsTakeWithInput htail hfirst) (bitsDropWithInput htail hfirst)
    (encG3Binary_firstLoses_polyTime hp) (encG3Binary_secondLoses_polyTime hp)

private theorem candidates_polyTime :
    ComputableInPolyTime (fun x : G3Instance × ℕ => candidates x.1 x.2)
      encPositionUnary encWords := by
  have hw := width_polyTime.comp (fst encG3Binary encUnary)
  have hwords := mapWith (binaryWord_polyTime (fst encUnary encNat) (snd encUnary encNat)) hw
    (range_binary' (snd encG3Binary encUnary))
  unfold candidates
  exact filterWith (unary_decide_eq (length_bits.comp (snd encUnary encBits))
    (fst encUnary encBits)) hw hwords

private theorem ownedSize_polyTime :
    ComputableInPolyTime G3Instance.ownedSize encG3Binary encUnary :=
  (encG3Binary_secondToMove_polyTime id').ite
    (length_bits.comp (encG3Binary_secondBits_polyTime id'))
    (length_bits.comp (encG3Binary_firstBits_polyTime id'))

private theorem flipBlock_polyTime :
    ComputableInPolyTime (fun x : Word × ℕ => x.1.set x.2 (!(x.1[x.2]?.getD false)))
      (encProd encBits encUnary) encBits := by
  have hword := fst encBits encUnary
  have hidx := snd encBits encUnary
  have hbit := bool_not.comp (bitsGetDWithInput hword hidx false)
  simp_rw [List.set_eq_take_append_cons_drop]
  simpa only [List.getD_eq_getElem?_getD, Function.comp_apply] using
    ite_decide (unary_lt' hidx (length_bits.comp hword))
    (bitsAppend (bitsTakeWithInput hword hidx)
      (bitsCons hbit (bitsDropWithInput hword (unary_add' hidx (const 1))))) hword

private theorem flip_polyTime :
    ComputableInPolyTime (fun x : G3Instance × ℕ => x.1.flip x.2)
      encPositionUnary encG3Binary := by
  have hp := fst encG3Binary encUnary
  have hi := snd encG3Binary encUnary
  have hf := encG3Binary_firstBits_polyTime hp
  have hs := encG3Binary_secondBits_polyTime hp
  have hφ := encG3Binary_firstLoses_polyTime hp
  have hψ := encG3Binary_secondLoses_polyTime hp
  unfold G3Instance.flip
  exact (encG3Binary_secondToMove_polyTime hp).ite
    (encG3Binary_mk_polyTime (const false) hf (flipBlock_polyTime.comp (hs.prod hi)) hφ hψ)
    (encG3Binary_mk_polyTime (const true) (flipBlock_polyTime.comp (hf.prod hi)) hs hφ hψ)

private theorem assignment_polyTime :
    ComputableInPolyTime (fun x : G3Instance × ℕ => x.1.assignment x.2)
      (encProd encG3Binary encNat) encBool := by
  have hp := fst encG3Binary encNat
  let word (x : G3Instance × ℕ) := x.1.firstBits ++ x.1.secondBits
  have hw : ComputableInPolyTime word (encProd encG3Binary encNat) encBits :=
    bitsAppend (encG3Binary_firstBits_polyTime hp) (encG3Binary_secondBits_polyTime hp)
  have hcap := binary_min_unary' (length_bits.comp hw) (snd encG3Binary encNat)
  refine (bitsGetDWithInput hw hcap false).of_enc_eq fun x => ?_
  change encBool ((word x)[x.2]?.getD false) =
    encBool ((word x).getD (min (word x).length x.2) false)
  rw [List.getD_eq_getElem?_getD]
  by_cases h : x.2 < (word x).length
  · rw [Nat.min_eq_right h.le]
  · have h' := Nat.le_of_not_gt h
    rw [Nat.min_eq_left h', List.getElem?_eq_none h', List.getElem?_eq_none le_rfl]

private theorem legal_polyTime :
    ComputableInPolyTime (fun x : G3Instance × ℕ => decide (x.1.Legal x.2))
      encPositionUnary encBool := by
  have hp := fst encG3Binary encUnary
  have hφ := (encG3Binary_secondToMove_polyTime hp).ite
    (encG3Binary_secondLoses_polyTime hp) (encG3Binary_firstLoses_polyTime hp)
  have hneg := (DNF.computableInPolyTime_negate encNat).comp hφ
  have hσ := assignment_polyTime.comp
    ((flip_polyTime.comp (fst encPositionUnary encNat)).prod (snd encPositionUnary encNat))
  have heval := CNF.computableInPolyTime_eval
    (σ := fun x : G3Instance × ℕ => (x.1.flip x.2).assignment) hneg hσ
  refine (bool_and' (unary_lt' (snd encG3Binary encUnary) (ownedSize_polyTime.comp hp))
    heval).of_enc_eq fun x => ?_
  simp only [G3Instance.Legal, Bool.decide_and, Function.comp_apply, DNF.eval_negate]
  congr 2

private theorem validDNF_polyTime :
    ComputableInPolyTime (fun x : ℕ × DNF ℕ =>
      !x.2.isEmpty && x.2.all fun t =>
        !t.isEmpty && decide (t.length ≤ 12) && t.all (fun l => decide (l.1 < x.1)))
      (encProd encNat encFormula) encBool := by
  have hterm := snd encNat encTerm
  have htest := binary_lt' (snd (encProd encNat encTerm) encLiteral).fst'
    (fst (encProd encNat encTerm) encLiteral).fst'
  have htermValid := bool_and'
    (bool_and' (bool_not.comp ((listIsEmpty' encLiteral).comp hterm))
      (unary_le' ((length_list encLiteral).comp hterm) (const 12)))
    (allWithInput (test := fun x l => decide (l.1 < x.1)) hterm htest)
  have hform := snd encNat encFormula
  exact bool_and' (bool_not.comp ((listIsEmpty' encTerm).comp hform))
    (allWith htermValid (fst encNat encFormula) hform)

private theorem valid_polyTime :
    ComputableInPolyTime (fun p : G3Instance => decide p.Valid) encG3Binary encBool := by
  have harity := unary_to_binary.comp
    (unary_add' (length_bits.comp (encG3Binary_firstBits_polyTime id'))
      (length_bits.comp (encG3Binary_secondBits_polyTime id')))
  refine (bool_and' (validDNF_polyTime.comp (harity.prod (encG3Binary_firstLoses_polyTime id')))
    (validDNF_polyTime.comp (harity.prod (encG3Binary_secondLoses_polyTime id')))).of_enc_eq
    fun p => congrArg encBool (Bool.eq_iff_iff.mpr ?_)
  simp only [G3Instance.Valid, decide_eq_true_eq, Bool.and_eq_true, Function.comp_apply]

/-- The fixed position paired with the current list of marked words. -/
private abbrev encPositionMarks := encProd encG3Binary encWords

private theorem next_polyTime :
    ComputableInPolyTime
      (fun x : G3Instance × List Word => next x.1 (fun w => decide (w ∈ x.2)))
      encPositionMarks encBool := by
  have hp := fst encG3Binary encWords
  have hx := fst encPositionMarks encUnary
  have hmove := hx.fst'.prod (snd encPositionMarks encUnary)
  have hsucc := pack_polyTime.comp (flip_polyTime.comp hmove)
  have hlegal := legal_polyTime.comp hmove
  have hmarked := decide_mem hx.snd' hsucc
  have howned := range.comp (ownedSize_polyTime.comp hp)
  unfold next
  exact (encG3Binary_secondToMove_polyTime hp).ite
    (allWithInput howned (bool_or' (bool_not.comp hlegal) hmarked))
    (anyWithInput howned (bool_and' hlegal hmarked))

private theorem markStep_polyTime :
    ComputableInPolyTime
      (fun x : (G3Instance × List Word) × List Word => markStep x.1.1 x.1.2 x.2)
      (encProd encPositionMarks encWords) encWords := by
  let encRound := encProd encPositionMarks encWords
  have hin := fst encRound encBits
  have hw := snd encRound encBits
  have hnew := unpack_polyTime.comp (hin.fst'.fst'.prod hw)
  have hstay := decide_mem hin.snd' hw
  unfold markStep keep
  exact filterWithInput (fst encPositionMarks encWords).snd'
    (bool_or' hstay (next_polyTime.comp (hnew.prod hin.snd')))

private theorem computableInPolyTime_paddedChecker :
    ComputableInPolyTime paddedChecker encPositionUnary encBool := by
  have hp := fst encG3Binary encUnary
  have hcount := unary_add' (snd encG3Binary encUnary) (const 1)
  have hrounds := iterateWith (step := fun p marked => markStep p.1 p.2 marked)
    (hp.prod candidates_polyTime) hcount (const []) markStep_polyTime
    candidates_polyTime.polyBounded_length
    (fun x i _ => length_encList_sublist encBits (iterate_sublist x.1 (candidates x.1 x.2) i))
  exact bool_and' (valid_polyTime.comp hp) (decide_mem hrounds (pack_polyTime.comp hp))

end G3

/-- G₃ is decidable in deterministic time `2 ^ O(n)` for the framed encoding `encG3Binary`. -/
theorem G3_mem_E : G3 ∈ E encG3Binary := by
  have hν : ComputableInPolyTime (fun p : G3Instance => (encG3Binary p).length)
      encG3Binary encUnary :=
    ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.of_eq (f := encG3Binary) fun _ => rfl)
  obtain ⟨C, D, h⟩ := G3.computableInPolyTime_paddedChecker.exists_computableInO_pad hν
  have hset : {p : G3Instance | G3.paddedChecker (p, 2 ^ (encG3Binary p).length) = true} = G3 :=
    Set.ext G3.paddedChecker_full_iff
  rw [← hset]
  refine mem_E_iff.2 ⟨2 * D, DTIME_mono_of_le_mul_add (C := C) (fun _ => le_rfl)
    (setOf_mem_DTIME_of_computableInO (t := fun n => C * 2 ^ (2 * D * n) + C) h fun p => ?_)⟩
  let n := (encG3Binary p).length
  calc
    C * 2 ^ (D * n) * (n + 1) ^ D ≤ C * 2 ^ (D * n) * (2 ^ n) ^ D := by
      gcongr
      exact Nat.lt_two_pow_self
    _ = C * 2 ^ (2 * D * n) := by ring
    _ ≤ _ := Nat.le_add_right _ _

/-! ### Boundary cases -/

private def firstWin : G3Instance :=
  ⟨false, [false, false], [false], [[(1, false)]], [[(2, true)], [(2, false)]]⟩

/-- Both losing formulas initially hold. I's first choice is forbidden, but the second flip is
legal; II loses because the second formula forbids II's only flip. -/
private example :
    firstWin.firstLoses.eval firstWin.assignment = true ∧
      firstWin.secondLoses.eval firstWin.assignment = true ∧
      ¬ firstWin.Legal 0 ∧ firstWin ∈ G3 := by
  refine ⟨by decide, by decide, by decide, mem_G3.mpr ⟨by decide, 1, ?_⟩⟩
  apply G3Instance.winsWithin_succ_iff.mpr
  refine Or.inr ?_
  change ∃ i, firstWin.Legal i ∧ G3Instance.WinsWithin 0 (firstWin.flip i)
  refine ⟨1, by decide, G3Instance.winsWithin_zero_iff.mpr ⟨rfl, ?_⟩⟩
  intro j hj
  have hj' : j < 1 := hj.1
  have : j = 0 := by omega
  subst j
  exact (by decide : ¬ (firstWin.flip 1).Legal 0) hj

private def firstStuck : G3Instance :=
  ⟨false, [false], [false], [[(0, true)]], [[(1, true)]]⟩

/-- I's only flip is forbidden, even though I's formula is false before it. -/
private example :
    firstStuck.Valid ∧ firstStuck.firstLoses.eval firstStuck.assignment = false ∧
      firstStuck ∉ G3 := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  obtain ⟨n, hn⟩ := G3Instance.forcesWin_iff.mp (mem_G3.mp h).2
  induction n with
  | zero => cases (G3Instance.winsWithin_zero_iff.mp hn).1
  | succ n ih =>
    rcases G3Instance.winsWithin_succ_iff.mp hn with hs | hs
    · exact ih hs
    · change ∃ j, firstStuck.Legal j ∧ G3Instance.WinsWithin n (firstStuck.flip j) at hs
      obtain ⟨j, hj, _⟩ := hs
      have hj' : j < 1 := hj.1
      have : j = 0 := by omega
      subst j
      exact (by decide : ¬ firstStuck.Legal 0) hj

/-- A player may own no variables; II stuck at the initial position loses at stage zero. -/
private example :
    (⟨true, [false], [], [[(0, true)]], [[(0, false)]]⟩ : G3Instance) ∈ G3 := by
  refine mem_G3.mpr ⟨by decide, 0, G3Instance.winsWithin_zero_iff.mpr ⟨rfl, ?_⟩⟩
  intro j hj
  exact Nat.not_lt_zero j hj.1

private def cycling (t x y : Bool) : G3Instance :=
  ⟨t, [x], [y], [[(0, true), (0, false)]], [[(0, true), (0, false)]]⟩

private theorem cycling_legal_zero (t x y : Bool) : (cycling t x y).Legal 0 := by
  cases t <;> cases x <;> cases y <;> decide

private theorem cycling_not_wins (n : ℕ) (t x y : Bool) :
    ¬ G3Instance.WinsWithin n (cycling t x y) := by
  induction n generalizing t x y with
  | zero =>
    exact fun h => (G3Instance.winsWithin_zero_iff.mp h).2 0 (cycling_legal_zero t x y)
  | succ n ih =>
    intro h
    rcases G3Instance.winsWithin_succ_iff.mp h with h | h
    · exact ih t x y h
    cases t with
    | false =>
      change ∃ j, (cycling false x y).Legal j ∧
        G3Instance.WinsWithin n ((cycling false x y).flip j) at h
      obtain ⟨j, hj, hw⟩ := h
      have hj' : j < 1 := hj.1
      have : j = 0 := by omega
      subst j
      exact ih true (!x) y hw
    | true =>
      exact ih false x (!y) (h 0 (cycling_legal_zero true x y))

/-- When each player can always flip their only variable, play cycles and I cannot force a win. -/
private example : (cycling false false false).Valid ∧ cycling false false false ∉ G3 := by
  refine ⟨by decide, fun h => ?_⟩
  obtain ⟨n, hn⟩ := G3Instance.forcesWin_iff.mp (mem_G3.mp h).2
  exact cycling_not_wins n false false false hn

private theorem not_mem_G3_of_invalid {p : G3Instance} (h : ¬ p.Valid) : p ∉ G3 :=
  fun hw => h (mem_G3.mp hw).1

/-- Empty formulas, empty terms, thirteen literal occurrences, and out-of-range indices all
make the record a non-instance. -/
private example :
    { firstWin with firstLoses := [] } ∉ G3 ∧
    { firstWin with firstLoses := [[]] } ∉ G3 ∧
    { firstWin with firstLoses := [List.replicate 13 (0, true)] } ∉ G3 ∧
    { firstWin with secondLoses := [[(3, true)]] } ∉ G3 :=
  ⟨not_mem_G3_of_invalid (by decide), not_mem_G3_of_invalid (by decide),
    not_mem_G3_of_invalid (by decide), not_mem_G3_of_invalid (by decide)⟩

end Cslib.Complexity
