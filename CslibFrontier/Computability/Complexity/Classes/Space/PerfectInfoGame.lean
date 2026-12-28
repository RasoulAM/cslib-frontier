/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.PerfectInformation
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Complexity.Classes.Alternation.MoveBlocks
import CslibFrontier.Computability.Complexity.Classes.Alternation.Savitch
import CslibFrontier.Computability.Complexity.Classes.Alternation.TQBF
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Games of perfect information with computable rules are in `PSPACE`

A family of games of perfect information (`Cslib.GameTheory.PerfectInfoGame`), one for each
instance, is given by computable rules (`Cslib.Complexity.GameFamily`) when its moves are numbers,
every legal move is among a list of candidate moves of the instance, a test decides which candidates
are legal after a sequence of moves, and no play has more moves than there are candidates.
`Cslib.Complexity.GameFamily.exists_isWinning_mem_PSPACE` shows that the instances on which a given
player has a winning strategy form a problem in `PSPACE`, when the candidate moves, the legality
test, the player to move and the winner are polynomial-time.

The proof plays the game as a game of single-bit moves
(`Cslib.Complexity.IsGameVerifier.mem_PSPACE`): with `B` candidate moves, a move is a block of
`2 * B` single-bit moves (`Cslib.Complexity.moverBits`), whose bits of the player to move name the
index of a candidate. The existential player of the game of single-bit moves plays for the given
player. A play is replayed from the sequence of moves; naming a candidate that is not legal loses,
and a finished play is decided by its winner. The replay of `B + 1` blocks is won by the existential
player exactly when backward induction (`Cslib.GameTheory.PerfectInfoGame.CanWin`) says that the
given player can force a win, that is, when they have a winning strategy. Since the candidate moves
are polynomial-time, there are polynomially many of them, and so polynomially many single-bit
moves.

## Main definitions

* `Cslib.Complexity.GameFamily`: a family of games of perfect information given by computable
  rules.

## Main results

* `Cslib.Complexity.GameFamily.exists_isWinning_mem_PSPACE`: the instances on which the given player
  has a winning strategy form a problem in `PSPACE`.

## References

* [A. K. Chandra, D. C. Kozen, L. J. Stockmeyer, *Alternation*][ChandraKozenStockmeyer1981]
-/

public section

namespace Cslib.Complexity

open GameTheory

/-- **A family of games of perfect information given by computable rules**: for every instance
`x`, a game `game x` whose moves are numbers, a list `moves x` of candidate moves, and a test
`legal x h a` of the candidate `a` after the moves `h`. The legal moves are the candidates that pass
the test, and no play has more moves than there are candidates. -/
structure GameFamily (α : Type) where
  /-- The game of an instance. -/
  game : α → PerfectInfoGame ℕ
  /-- The candidate moves of an instance. -/
  moves : α → List ℕ
  /-- The test of a candidate move after a sequence of moves. -/
  legal : α → List ℕ → ℕ → Bool
  /-- The legal moves are the candidates that pass the test. -/
  append_mem_tree_iff : ∀ x h, h ∈ (game x).tree → ∀ a,
    h ++ [a] ∈ (game x).tree ↔ a ∈ moves x ∧ legal x h a = true
  /-- No play has more moves than there are candidates. -/
  length_le : ∀ x h, h ∈ (game x).tree → h.length ≤ (moves x).length

namespace GameFamily

open Turing.MultiTapeTM

/-! ### Moves named by bits -/

variable {α : Type} (F : GameFamily α) (b : α → Bool)

/-- The candidate named by the bits `bits`. -/
private def move (x : α) (bits : List Bool) : ℕ := (F.moves x).getD (choice bits) 0

/-- The bits `bits` name a candidate that is legal after the moves `h`. -/
private def legalBits (x : α) (h : List ℕ) (bits : List Bool) : Bool :=
  decide (choice bits < (F.moves x).length) && F.legal x h (F.move x bits)

/-- The play after the moves `h` is over: no candidate is legal. -/
private def isOver (x : α) (h : List ℕ) : Bool := (F.moves x).all fun a => !F.legal x h a

/-- The player `b x` is to move after the moves `h`. -/
private def mover (x : α) (h : List ℕ) : Bool := (F.game x).turn h == b x

variable {F}

private theorem isOver_eq_true_iff {x : α} {h : List ℕ} (hh : h ∈ (F.game x).tree) :
    F.isOver x h = true ↔ (F.game x).IsOver h := by
  simp only [isOver, List.all_eq_true, Bool.not_eq_true', PerfectInfoGame.IsOver,
    F.append_mem_tree_iff x h hh, not_and, Bool.not_eq_true]

private theorem legalBits_eq_true_iff {x : α} {h : List ℕ} {bits : List Bool} :
    F.legalBits x h bits = true ↔
      ∃ hi : choice bits < (F.moves x).length, F.legal x h (F.moves x)[choice bits] = true := by
  simp only [legalBits, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hl⟩
    exact ⟨hi, by rwa [move, List.getD_eq_getElem _ _ hi] at hl⟩
  · rintro ⟨hi, hl⟩
    exact ⟨hi, by rwa [move, List.getD_eq_getElem _ _ hi]⟩

/-- **The legal bits of the player to move are their moves.** -/
private theorem exists_legalBits_iff {x : α} {h : List ℕ} {R : ℕ → Prop} :
    (∃ bits : List Bool, bits.length = (F.moves x).length ∧ F.legalBits x h bits = true ∧
        R (F.move x bits)) ↔ ∃ a ∈ F.moves x, F.legal x h a = true ∧ R a := by
  constructor
  · rintro ⟨bits, -, hl, hR⟩
    obtain ⟨hi, hl⟩ := legalBits_eq_true_iff.1 hl
    rw [move, List.getD_eq_getElem _ _ hi] at hR
    exact ⟨_, List.getElem_mem hi, hl, hR⟩
  · rintro ⟨a, ha, hl, hR⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    refine ⟨choiceBits (F.moves x).length i, length_choiceBits hi, ?_, ?_⟩
    · exact legalBits_eq_true_iff.2 ⟨by rwa [choice_choiceBits], by simpa [choice_choiceBits]⟩
    · rwa [move, choice_choiceBits, List.getD_eq_getElem _ _ hi]

/-- **The legal bits of the other player are their moves.** -/
private theorem forall_legalBits_iff {x : α} {h : List ℕ} {R : ℕ → Prop} :
    (∀ bits : List Bool, bits.length = (F.moves x).length → F.legalBits x h bits = true →
        R (F.move x bits)) ↔ ∀ a ∈ F.moves x, F.legal x h a = true → R a := by
  have := not_iff_not.mpr (exists_legalBits_iff (F := F) (x := x) (h := h) (R := fun v => ¬R v))
  simpa only [not_exists, not_and, Classical.not_not] using this

/-! ### Replaying a play -/

/-- A play: its outcome once it is over (`some true` when the player `b x` has won), and its
moves. -/
private abbrev Play : Type := Option Bool × List ℕ

variable (F) in
/-- The play after a move by the bits `bits` of the player to move after the moves `h`: a finished
play is decided by its winner; otherwise the candidate the bits name is played if it is legal, and
otherwise the player to move loses. -/
private def next (x : α) (h : List ℕ) (bits : List Bool) : Play :=
  if F.isOver x h then (some ((F.game x).winner h == b x), h)
  else if F.legalBits x h bits then (none, h ++ [F.move x bits])
  else (some !F.mover b x h, h)

variable (F) in
/-- **One block of single-bit moves**: a play that is over stays over, and otherwise the player to
move moves by their bits in the block. The existential player plays for `b x`. -/
private def step (x : α) (st : Play) (block : List Bool) : Play :=
  if st.1.isSome then st
  else F.next b x st.2 (moverBits (F.moves x).length (F.mover b x st.2) block)

private theorem foldl_step_some (x : α) (o : Bool) (h : List ℕ) :
    ∀ bs : List (List Bool), bs.foldl (F.step b x) (some o, h) = (some o, h)
  | [] => rfl
  | _ :: bs => by
    simp only [List.foldl_cons, step, Option.isSome_some, ↓reduceIte]
    exact foldl_step_some x o h bs

/-- One block of the game of single-bit moves, from the moves `h` of a play that is not over: the
rest of the game is won after a legal move exactly when the player `b x` can force a win after it,
and after an illegal move exactly when the player to move is not `b x`. -/
private theorem alternation_next {x : α} {r : ℕ} {h : List ℕ} (hh : h ∈ (F.game x).tree)
    (hov : ¬ F.isOver x h = true)
    (ih : ∀ h' : List ℕ, h' ∈ (F.game x).tree → (F.moves x).length < h'.length + r →
      (Alternation true (List.replicate (2 * (F.moves x).length * r) 1) (fun z =>
          ((blocks (F.moves x).length r z).foldl (F.step b x) (none, h')).1.getD false = true) ↔
        (F.game x).CanWin (b x) r h'))
    (hr : (F.moves x).length < h.length + (r + 1)) (bits : List Bool) :
    Alternation true (List.replicate (2 * (F.moves x).length * r) 1) (fun rest =>
        ((blocks (F.moves x).length r rest).foldl (F.step b x)
          (F.next b x h bits)).1.getD false = true) ↔
      if F.legalBits x h bits then (F.game x).CanWin (b x) r (h ++ [F.move x bits])
      else (!F.mover b x h) = true := by
  by_cases hl : F.legalBits x h bits = true
  · simp only [next, hov, Bool.false_eq_true, ↓reduceIte, hl]
    obtain ⟨hi, hl'⟩ := legalBits_eq_true_iff.1 hl
    have hmv : F.move x bits = (F.moves x)[choice bits] := List.getD_eq_getElem _ _ hi
    have hmem : h ++ [F.move x bits] ∈ (F.game x).tree :=
      (F.append_mem_tree_iff x h hh _).2 ⟨hmv ▸ List.getElem_mem hi, hmv ▸ hl'⟩
    have hlen : (F.moves x).length < (h ++ [F.move x bits]).length + r := by
      rw [List.length_append, List.length_singleton]
      omega
    exact ih _ hmem hlen
  · simp only [next, hov, Bool.false_eq_true, ↓reduceIte, hl, foldl_step_some, Option.getD_some]
    exact alternation_const

/-- **The game of single-bit moves is backward induction over the game**: from the moves `h` of a
play, with fewer than `r` moves left, the existential player wins the game of `r` blocks of `2 * B`
single-bit moves, `B` the number of candidate moves, exactly when the player `b x` can force a win
in `r` moves. -/
private theorem alternation_foldl_step (x : α) :
    ∀ (r : ℕ) (h : List ℕ), h ∈ (F.game x).tree → (F.moves x).length < h.length + r →
      (Alternation true (List.replicate (2 * (F.moves x).length * r) 1) (fun z =>
          ((blocks (F.moves x).length r z).foldl (F.step b x) (none, h)).1.getD false = true) ↔
        (F.game x).CanWin (b x) r h)
  | 0, h, hh, hr => absurd (F.length_le x h hh) (by omega)
  | r + 1, h, hh, hr => by
    obtain ⟨m, hm⟩ : ∃ m, F.mover b x h = m := ⟨_, rfl⟩
    have hP (z : List Bool) :
        ((blocks (F.moves x).length (r + 1) z).foldl (F.step b x) (none, h)).1.getD false = true ↔
          ((blocks (F.moves x).length r (z.drop (2 * (F.moves x).length))).foldl (F.step b x)
            (F.next b x h (moverBits (F.moves x).length m z))).1.getD false = true := by
      simp only [blocks_succ, List.foldl_cons, step, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, moverBits_take, hm]
    rw [show 2 * (F.moves x).length * (r + 1) =
        2 * (F.moves x).length + 2 * (F.moves x).length * r by ring, List.replicate_add,
      alternation_congr hP]
    by_cases hov : F.isOver x h = true
    · have hc : ∀ bits, F.next b x h bits = (some ((F.game x).winner h == b x), h) := fun _ => by
        simp [next, hov]
      simp only [hc, foldl_step_some, Option.getD_some]
      rw [alternation_const,
        PerfectInfoGame.canWin_iff_of_isOver ((isOver_eq_true_iff hh).1 hov), beq_iff_eq]
    have hO : ¬ (F.game x).IsOver h := fun h' => hov ((isOver_eq_true_iff hh).2 h')
    have hnext := F.alternation_next b hh hov (alternation_foldl_step x r) hr
    have hcan : ∀ R : ℕ → Prop, (∃ a ∈ F.moves x, F.legal x h a = true ∧ R a) ↔
        ∃ a, h ++ [a] ∈ (F.game x).tree ∧ R a := fun R => by
      simp only [F.append_mem_tree_iff x h hh, and_assoc]
    simp only [PerfectInfoGame.CanWin, hO, false_implies, true_and, not_false_eq_true,
      forall_const]
    cases m
    · have hturn : ¬ (F.game x).turn h = b x := by
        intro e
        simp [mover, e] at hm
      rw [alternation_moverBits_false (F := fun bits rest =>
        ((blocks (F.moves x).length r rest).foldl
        (F.step b x) (F.next b x h bits)).1.getD false = true), ite_eq_right hturn]
      have hy (y : List Bool) :
          Alternation true (List.replicate (2 * (F.moves x).length * r) 1) (fun rest =>
            ((blocks (F.moves x).length r rest).foldl (F.step b x)
              (F.next b x h y)).1.getD false = true) ↔
            (F.legalBits x h y = true → (F.game x).CanWin (b x) r (h ++ [F.move x y])) := by
        by_cases hl : F.legalBits x h y = true
        · simp [hnext y, hl]
        · simp [hnext y, hl, hm]
      simp only [hy]
      rw [forall_legalBits_iff (R := fun a => (F.game x).CanWin (b x) r (h ++ [a]))]
      have := not_iff_not.mpr (hcan fun a => ¬(F.game x).CanWin (b x) r (h ++ [a]))
      simpa only [not_exists, not_and, Classical.not_not] using this
    · have hturn : (F.game x).turn h = b x := by simpa [mover] using hm
      rw [alternation_moverBits_true (F := fun bits rest =>
        ((blocks (F.moves x).length r rest).foldl
        (F.step b x) (F.next b x h bits)).1.getD false = true), ite_eq_left hturn]
      have hy (y : List Bool) :
          Alternation true (List.replicate (2 * (F.moves x).length * r) 1) (fun rest =>
            ((blocks (F.moves x).length r rest).foldl (F.step b x)
              (F.next b x h y)).1.getD false = true) ↔
            (F.legalBits x h y = true ∧ (F.game x).CanWin (b x) r (h ++ [F.move x y])) := by
        by_cases hl : F.legalBits x h y = true
        · simp [hnext y, hl]
        · simp [hnext y, hl, hm]
      simp only [hy]
      rw [exists_legalBits_iff (R := fun a => (F.game x).CanWin (b x) r (h ++ [a])), hcan]

/-! ### The game verifier -/

variable (F) in
/-- **The winning condition of the game as a game of single-bit moves**: the replay of one more
block than there are candidate moves, from the empty play. -/
private def verifier (q : α × List Bool) : Bool :=
  ((blocks (F.moves q.1).length ((F.moves q.1).length + 1) q.2).foldl (F.step b q.1)
    (none, [])).1.getD false

/-- **The replay is a game verifier** of the instances on which the player `b x` has a winning
strategy, with `2 * (n + 1) ^ 2` single-bit moves on instances of encoded length `n`, when an
instance has no more candidate moves than its encoded length. -/
private theorem isGameVerifier_verifier {enc : α ↪ List Bool} {q : Polynomial ℕ}
    (hlen : ∀ x, (F.moves x).length ≤ q.eval (enc x).length) :
    IsGameVerifier enc (q * (q + 1)) (F.verifier b)
      {x | ∃ σ : (F.game x).Strategy (b x), σ.IsWinning} := by
  intro x
  set N := (enc x).length
  set n := (F.moves x).length
  have hle : 2 * n * (n + 1) ≤ 2 * (q * (q + 1)).eval N := by
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (hlen x) (Nat.add_le_add_right (hlen x) 1))
  rw [← Nat.add_sub_cancel' hle, List.replicate_add,
    alternation_append_iff fun z => by rw [sum_replicate_one, verifier, verifier, blocks_take]]
  rw [Set.mem_ofPred_eq, PerfectInfoGame.exists_isWinning_iff_canWin (n := n + 1)
    fun h hh => (F.length_le x h hh).trans (Nat.le_succ n)]
  exact (alternation_foldl_step b x (n + 1) [] (F.game x).nil_mem
    (by simp only [List.length_nil, Nat.zero_add]; exact Nat.lt_succ_self _)).symm

/-! ### Polynomial time -/

section PolyTime

open ComputableInPolyTime

/-- Plays encoded as framed pairs `(outcome, moves)`. -/
private abbrev encPlay : Play ↪ List Bool := encProd (encSilentOption encBool) (encList encNat)

/-- **A block adds at most one candidate move to a play.** -/
private theorem length_encPlay_step_le (x : α) (st : Play) (block : List Bool) :
    (encPlay (F.step b x st block)).length ≤
      (encPlay st).length + 2 * (encList encNat (F.moves x)).length + 4 := by
  obtain ⟨o, h⟩ := st
  simp only [step]
  split_ifs with ho
  · omega
  · have ho' : o = none := by cases o <;> simp_all
    subst ho'
    simp only [next]
    split_ifs with hov hl
    · enc_len
    · obtain ⟨hi, -⟩ := legalBits_eq_true_iff.1 hl
      have hmem : F.move x (moverBits (F.moves x).length (F.mover b x h) block) ∈ F.moves x := by
        rw [move, List.getD_eq_getElem _ _ hi]
        exact List.getElem_mem hi
      have h₁ := sum_length_le_length_encList encNat (F.moves x)
      have h₂ := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => (encNat a).length) hmem)
      enc_len [encList_append] at h₁ h₂ ⊢
    · enc_len

variable {enc : α ↪ List Bool}

/-- **The replay is polynomial-time** when the candidate moves, the legality test, the player to
move, the winner and the player `b` are. -/
private theorem computableInPolyTime_verifier
    (hmoves : ComputableInPolyTime F.moves enc (encList encNat))
    (hlegal : ComputableInPolyTime (fun p : (α × List ℕ) × ℕ => F.legal p.1.1 p.1.2 p.2)
      (encProd (encProd enc (encList encNat)) encNat) encBool)
    (hturn : ComputableInPolyTime (fun p : α × List ℕ => (F.game p.1).turn p.2)
      (encProd enc (encList encNat)) encBool)
    (hwinner : ComputableInPolyTime (fun p : α × List ℕ => (F.game p.1).winner p.2)
      (encProd enc (encList encNat)) encBool)
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (F.verifier b) (encProd enc encBits) encBool := by
  let encStep : ((α × List Bool) × Play) × List Bool ↪ List Bool :=
    encProd (encProd (encProd enc encBits) encPlay) encBits
  have hX : ComputableInPolyTime (fun p : ((α × List Bool) × Play) × List Bool => p.1.1.1)
      encStep enc := by polytime
  have hH : ComputableInPolyTime (fun p : ((α × List Bool) × Play) × List Bool => p.1.2.2)
      encStep (encList encNat) := by polytime
  have hXH := hX.prod hH
  have hM : ComputableInPolyTime (fun p : ((α × List Bool) × Play) × List Bool =>
      F.moves p.1.1.1) encStep (encList encNat) := hmoves.comp hX
  have hB : ComputableInPolyTime (fun p : ((α × List Bool) × Play) × List Bool =>
      (F.moves p.1.1.1).length) encStep encUnary := (length_list _).comp hM
  have hmover : ComputableInPolyTime (fun p : ((α × List Bool) × Play) × List Bool =>
      F.mover b p.1.1.1 p.1.2.2) encStep encBool := by
    have := hturn.comp hXH
    have := hb.comp hX
    unfold mover
    polytime
  have hbits := computableInPolyTime_moverBits hB hmover (snd _ _)
  have hchoice := idxOfWithInput hbits (const true)
  have hmove : ComputableInPolyTime (fun p : ((α × List Bool) × Play) × List Bool =>
      F.move p.1.1.1 (moverBits (F.moves p.1.1.1).length (F.mover b p.1.1.1 p.1.2.2) p.2))
      encStep encNat := listGetDWithInput hM hchoice 0
  have hlb : ComputableInPolyTime (fun p : ((α × List Bool) × Play) × List Bool =>
      F.legalBits p.1.1.1 p.1.2.2 (moverBits (F.moves p.1.1.1).length
        (F.mover b p.1.1.1 p.1.2.2) p.2)) encStep encBool :=
    bool_and' (unary_lt' hchoice hB) (hlegal.comp (hXH.prod hmove))
  have hover : ComputableInPolyTime (fun p : ((α × List Bool) × Play) × List Bool =>
      F.isOver p.1.1.1 p.1.2.2) encStep encBool :=
    allWithInput hM (bool_not.comp (hlegal.comp ((hXH.comp (fst _ _)).prod (snd _ _))))
  have hwin := hwinner.comp hXH
  have hbx := hb.comp hX
  have hnext : ComputableInPolyTime (fun p : ((α × List Bool) × Play) × List Bool =>
      F.next b p.1.1.1 p.1.2.2 (moverBits (F.moves p.1.1.1).length
        (F.mover b p.1.1.1 p.1.2.2) p.2)) encStep encPlay := by
    unfold next
    exact ite' hover (by polytime) (ite' hlb (by polytime) (by polytime))
  have hst : ComputableInPolyTime (fun p : ((α × List Bool) × Play) × List Bool => p.1.2)
      encStep encPlay := by polytime
  have hstep : ComputableInPolyTime (fun p : ((α × List Bool) × Play) × List Bool =>
      F.step b p.1.1.1 p.1.2 p.2) encStep encPlay := by
    unfold step
    exact ite' (optionIsSome ((fst _ _).comp hst)) hst hnext
  have hBq : ComputableInPolyTime (fun q : α × List Bool => (F.moves q.1).length)
      (encProd enc encBits) encUnary := (length_list _).comp (hmoves.comp (fst _ _))
  have hblocks : ComputableInPolyTime
      (fun q : α × List Bool => blocks (F.moves q.1).length ((F.moves q.1).length + 1) q.2)
      (encProd enc encBits) (encList encBits) := by
    polytime [blocks]
  have hfold := foldlWithInput_of_bounded_growth (encA := encBits) (encL := encList encBits)
    (step := fun q : α × List Bool => F.step b q.1)
    (by polytime : ComputableInPolyTime (fun _ : α × List Bool => ((none, []) : Play))
      (encProd enc encBits) encPlay)
    ⟨hblocks, hstep, inferInstance, inferInstance⟩
    (growth := fun q => 2 * (encList encNat (F.moves q.1)).length + 4)
    ⟨((PolyBounded.const 2).mul (hmoves.comp (fst _ _)).polyBounded_length).add
      (PolyBounded.const 4), fun q st blk _ => by
        have := length_encPlay_step_le (F := F) b q.1 st blk
        omega⟩
  unfold verifier
  exact optionGetDWithInput ((fst _ _).comp hfold) (const false)

end PolyTime

/-- **Games of perfect information with polynomial-time rules are decided in polynomial space**:
the instances on which the player `b x` has a winning strategy form a problem in `PSPACE`, when the
candidate moves, the legality test, the player to move, the winner and the player `b` are
polynomial-time. -/
theorem exists_isWinning_mem_PSPACE {enc : α ↪ List Bool}
    (hmoves : ComputableInPolyTime F.moves enc (encList encNat))
    (hlegal : ComputableInPolyTime (fun p : (α × List ℕ) × ℕ => F.legal p.1.1 p.1.2 p.2)
      (encProd (encProd enc (encList encNat)) encNat) encBool)
    (hturn : ComputableInPolyTime (fun p : α × List ℕ => (F.game p.1).turn p.2)
      (encProd enc (encList encNat)) encBool)
    (hwinner : ComputableInPolyTime (fun p : α × List ℕ => (F.game p.1).winner p.2)
      (encProd enc (encList encNat)) encBool)
    (hb : ComputableInPolyTime b enc encBool) :
    {x | ∃ σ : (F.game x).Strategy (b x), σ.IsWinning} ∈ PSPACE enc := by
  obtain ⟨q, hq⟩ := hmoves.polyBounded_length.exists_polynomial
  exact (isGameVerifier_verifier b (q := q) fun x =>
    (length_le_length_encList encNat (F.moves x)).trans (hq x)).mem_PSPACE
      (computableInPolyTime_verifier b hmoves hlegal hturn hwinner hb)

end GameFamily

end Cslib.Complexity
