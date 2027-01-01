/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating.Space
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.AlternatingQueryMachine.Guess
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.AlternatingNative

/-!
# Compiling alternating query machines into alternating Turing machines

An alternating query machine (`Turing.AlternatingQueryMachine`) with linear-space callbacks
compiles to an alternating Turing machine with finitely many states. If the start state is
computable in space `O(S)` and a positive input has an accepting tree with `O(B)`-bit states,
the native machine has an accepting tree in space `O(S + B)`. More strongly, if all reachable
states have `O(S)` bits and every branch halts, the native machine decides the same language
in all-path space `O(S)`. The abstract state stays on the work tapes and the input is read in
place, so `S` may be logarithmic.

The compilation reuses the nondeterministic compiler unchanged
(`Turing.NondeterministicQueryMachine.exists_localRoutines`) on the guessing machine
(`Turing.AlternatingQueryMachine.guess`), whose rounds first guess the player of the state, checking
the guess against `M.universal` and rejecting a wrong one, and then make the move. The alternating
native machine (`Turing.NondeterministicQueryMachine.Native.altMachine`) records the guess in one
bit of finite control and makes the following move universal exactly when the guess was `true`.
An existential guess with one surviving branch followed by a move of the guessed player is a move
of the player of the state, so the native machine accepts exactly when the alternating query
machine does, by induction on the labelling (`Turing.AlternatingQueryMachine.AcceptsFrom`) one way
and on the number of moves (`Turing.MultiTapeATM.AcceptsWithin`) the other.

The accepting-tree version is the compiler step of the deterministic-time to alternating-space
direction of [Chandra, Kozen and Stockmeyer, Theorem 3.4][ChandraKozenStockmeyer1981]; it does
not require all branches of the simulation to halt.

## Main results

* `Turing.AlternatingQueryMachine.exists_acceptingWindowCompiler`: preserves acceptance and
  transports a bounded accepting tree.
* `Turing.AlternatingQueryMachine.exists_decidesInSpace`: the all-path compiler for deciders.

## References

* [A. K. Chandra, D. C. Kozen, L. J. Stockmeyer, *Alternation*][ChandraKozenStockmeyer1981]
-/

public section

namespace Turing.AlternatingQueryMachine

open MultiTapeTM ComputableInSpaceWithOutput NondeterministicQueryMachine

variable {α σ : Type} {enc : α ↪ List Bool} {encS : σ ↪ List Bool}

private theorem length_encGuessState_le (s : σ) (p : Option Bool) :
    (encGuessState encS (s, p)).length ≤ 2 * (encS s).length + 6 := by
  have hp : (encSilentOption encBool p).length ≤ 4 := by
    cases p <;> simp [encSilentOption_none, encSilentOption_some, encBool_apply]
  simp only [encGuessState, length_encProd]
  omega

private theorem acceptsInWindow_of_restrict (M : AlternatingQueryMachine σ)
    {start : α → σ × Option Bool} {S : α → ℕ}
    (R : LocalRoutines M.guess start enc (encGuessState encS) S) (a : α)
    {B r : ℕ} (hbudget : R.c * (S a + 2 * (2 * B + 6)) ≤ r) {s : σ}
    (h : (M.restrict (fun s => (encS s).length ≤ B)).AcceptsFrom (enc a) s) :
    R.toRoutineTables.atm.AcceptsInWindow r
      (R.toRoutineTables.boundaryCfg M.guess (enc a) (s, none) none) := by
  let T := R.toRoutineTables
  let x := enc a
  have hlen (s : σ × Option Bool) (hs : (encS s.1).length ≤ B) :
      (encGuessState encS s).length ≤ 2 * B + 6 := by
    rcases s with ⟨s, p⟩
    exact (length_encGuessState_le s p).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hs) 6)
  have hpass {s s' : σ × Option Bool} (g : Option Bool) (b : Bool)
      (hs : (encS s.1).length ≤ B) (hs' : (encS s'.1).length ≤ B)
      (hh : M.guess.halted s = false) (he : M.guess.step x s b = s')
      (ha : T.atm.AcceptsInWindow r (T.boundaryCfg M.guess x s' (Native.nextGuess g b))) :
      T.atm.AcceptsInWindow r (T.atm.next b (T.boundaryCfg M.guess x s g)) := by
    obtain ⟨t, ht⟩ := R.pass_spec a s b true
    have hb : R.c * (S a + (encGuessState encS s).length +
        (encGuessState encS (M.guess.step x s b)).length) ≤ r := by
      rw [he]
      exact (Nat.mul_le_mul_left _ (by
        have := hlen s hs
        have := hlen s' hs'
        omega)).trans hbudget
    apply T.acceptsInWindow_next_boundaryCfg M.guess x s hh g b (ht.mono le_rfl hb)
    rwa [he]
  have hround (s : σ) (hs : (encS s).length ≤ B) (hh : M.halted s = false)
      (hchildren : if M.universal s then ∀ b, (encS (M.step x s b)).length ≤ B ∧
        T.atm.AcceptsInWindow r (T.boundaryCfg M.guess x (M.step x s b, none) none)
        else ∃ b, (encS (M.step x s b)).length ≤ B ∧
          T.atm.AcceptsInWindow r (T.boundaryCfg M.guess x (M.step x s b, none) none)) :
      T.atm.AcceptsInWindow r (T.boundaryCfg M.guess x (s, none) none) := by
    let g := M.universal s
    have hfirst : M.guess.step x (s, none) g = (s, some true) := by
      simp [M.guess_step_none x hh, g]
    have hchild (b : Bool) (hb : (encS (M.step x s b)).length ≤ B)
        (ha : T.atm.AcceptsInWindow r (T.boundaryCfg M.guess x (M.step x s b, none) none)) :
        T.atm.AcceptsInWindow r (T.atm.next b (T.boundaryCfg M.guess x (s, some true) (some g))) :=
      hpass (some g) b hs hb (by simp [guess, hh]) (M.guess_step_some_true x hh b) ha
    apply T.acceptsInWindow_boundaryCfg_of_live M.guess x (s, none) (by simp [guess, hh]) none
    refine ⟨g, hpass none g hs hs (by simp [guess, hh]) hfirst ?_⟩
    apply T.acceptsInWindow_boundaryCfg_of_live M.guess x (s, some true)
      (by simp [guess, hh]) (some g)
    by_cases hg : g = true
    · rw [ite_eq_left (show M.universal s = true from hg)] at hchildren
      rw [hg, ite_eq_left rfl]
      intro b
      simpa only [hg] using hchild b (hchildren b).1 (hchildren b).2
    · rw [ite_eq_right (show M.universal s ≠ true from hg)] at hchildren
      have hgf : g = false := Bool.eq_false_of_not_eq_true hg
      rw [hgf, ite_eq_right (by simp)]
      obtain ⟨b, hb, ha⟩ := hchildren
      exact ⟨b, by simpa only [hgf] using hchild b hb ha⟩
  have hallowed {s : σ}
      (h : (M.restrict fun s => (encS s).length ≤ B).AcceptsFrom x s) :
      (encS s).length ≤ B := ((M.acceptsFrom_restrict_iff x _).mp h).1
  suffices ht : (encS s).length ≤ B ∧
      T.atm.AcceptsInWindow r (T.boundaryCfg M.guess x (s, none) none) from ht.2
  induction h with
  | @halt s hh ha =>
    have hs := hallowed (s := s) (.halt hh ha)
    have hh' : M.halted s = true := by simpa only [restrict, hs, ↓reduceIte] using hh
    have ha' : M.accept s = true := by simpa only [restrict, hs, ↓reduceIte] using ha
    obtain ⟨t, ht⟩ := R.final_spec a (s, none) false
    have hb : R.c * (S a + (encGuessState encS (s, none)).length) ≤ r :=
      (Nat.mul_le_mul_left _ (by have := hlen (s, none) hs; omega)).trans hbudget
    exact ⟨hs, T.acceptsInWindow_boundaryCfg_of_halted M.guess x _ (by simp [guess, hh'])
      (by simpa [guess] using ha') none (ht.mono le_rfl hb)⟩
  | @existsChoice s b hh hu h ih =>
    have hs := hallowed (s := s) (.existsChoice b hh hu h)
    have hh' : M.halted s = false := by simpa only [restrict, hs, ↓reduceIte] using hh
    change M.universal s = false at hu
    rw [M.step_restrict_of_allowed x (p := fun s => (encS s).length ≤ B) hs] at ih
    refine ⟨hs, hround s hs hh' ?_⟩
    simp only [hu, Bool.false_eq_true, ↓reduceIte]
    exact ⟨b, ih⟩
  | @forallChoice s hh hu h ih =>
    have hs := hallowed (s := s) (.forallChoice hh hu h)
    have hh' : M.halted s = false := by simpa only [restrict, hs, ↓reduceIte] using hh
    change M.universal s = true at hu
    refine ⟨hs, hround s hs hh' ?_⟩
    simp only [hu, ↓reduceIte]
    intro b
    have hb := ih b
    rw [M.step_restrict_of_allowed (enc a) (p := fun s => (encS s).length ≤ B) hs b] at hb
    exact hb

/-- The guessing machine accepts, through the alternating native machine, exactly the states from
which `M` accepts. -/
private theorem acceptsFrom_iff_exists_acceptsWithin (M : AlternatingQueryMachine σ)
    {start : α → σ × Option Bool} {S : α → ℕ}
    (R : LocalRoutines M.guess start enc (encGuessState encS) S) (a : α) (s : σ) :
    M.AcceptsFrom (enc a) s ↔ ∃ n, R.toRoutineTables.atm.AcceptsWithin n
      (R.toRoutineTables.boundaryCfg M.guess (enc a) (s, none) none) := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := h.exists_restrict fun s => (encS s).length
    exact (acceptsInWindow_of_restrict M R a (B := B) le_rfl hB).exists_acceptsWithin
  · rintro ⟨n, hn⟩
    have hlive {s : σ} (hh : M.halted s = false) {p : Option Bool} (hp : p ≠ some false) :
        M.guess.halted (s, p) = false := by
      rcases p with _ | ⟨_ | _⟩ <;> simp_all [guess]
    have hround (s : σ × Option Bool) (hh : M.guess.halted s = false) (g : Option Bool) :=
      R.toRoutineTables.exists_acceptsWithin_boundaryCfg_of_live M.guess (enc a) s hh g
        (fun b => (R.pass_spec a s b true).imp fun _ ht => ⟨_, ht⟩)
    have hfinal (s : σ × Option Bool) (hh : M.guess.halted s = true) (g : Option Bool) :=
      R.toRoutineTables.exists_acceptsWithin_boundaryCfg_of_halted M.guess (enc a) s hh g
        (Classical.choose_spec (R.final_spec a s false))
    induction n using Nat.strong_induction_on generalizing s with | _ n ih => ?_
    cases hh : M.halted s with
    | true =>
      obtain ⟨τ, hτ⟩ := hfinal (s, none) (by simp [hh]) none
      exact .halt hh (by simpa [guess] using ((hτ n).mp hn).2)
    | false =>
      rcases n with _ | m
      · exact absurd hn (MultiTapeATM.not_acceptsWithin_zero _ rfl)
      obtain ⟨τ, hτ⟩ := hround (s, none) (hlive hh (by simp)) none
      rw [hτ, ite_eq_right (by simp)] at hn
      obtain ⟨g, _, hn⟩ := hn
      rw [M.guess_step_none (enc a) hh] at hn
      cases hgu : (g == M.universal s) with
      | false =>
        rw [hgu] at hn
        obtain ⟨τ', hτ'⟩ :=
          hfinal (s, some false) (by simp) (Native.nextGuess none g)
        exact absurd ((hτ' _).mp hn).2 Bool.false_ne_true
      | true =>
        rw [hgu] at hn
        obtain ⟨τ₁, hτ₁⟩ :=
          hround (s, some true) (hlive hh (by simp)) (Native.nextGuess none g)
        rcases hm' : m - τ g with _ | m'
        · exact absurd (hm' ▸ hn) (MultiTapeATM.not_acceptsWithin_zero _ rfl)
        rw [hm', hτ₁] at hn
        cases g
        · rw [show Native.nextGuess none false = some false from rfl, ite_eq_right (by simp)] at hn
          obtain ⟨b, _, hn⟩ := hn
          rw [M.guess_step_some_true (enc a) hh b] at hn
          exact .existsChoice b hh (beq_iff_eq.mp hgu).symm (ih _ (by omega) _ hn)
        · rw [show Native.nextGuess none true = some true from rfl, ite_eq_left rfl] at hn
          refine .forallChoice hh (beq_iff_eq.mp hgu).symm fun b => ?_
          have hnb := (hn b).2
          rw [M.guess_step_some_true (enc a) hh b] at hnb
          exact ih _ (by omega) _ hnb

/-- The native query compiler preserves ordinary acceptance, even if some abstract branches run
forever or grow without bound. If a positive instance has an accepting tree whose abstract
states encode in at most `B` bits, the native machine has an accepting tree in a work window of
radius `O(S + B)`. It need not compute `B`; the same machine works for every window witness. -/
theorem exists_acceptingWindowCompiler (M : AlternatingQueryMachine σ)
    (hquery : ComputableInSpaceWithOutput M.query encS encNat fun s => (encS s).length)
    (hnext : ComputableInSpaceWithOutput M.next (encProd encS encReadChoice) encS
      fun p => (encProd encS encReadChoice p).length)
    (hhalted : ComputableInSpaceWithOutput M.halted encS encBool fun s => (encS s).length)
    (haccept : ComputableInSpaceWithOutput M.accept encS encBool fun s => (encS s).length)
    (huniversal : ComputableInSpaceWithOutput M.universal encS encBool fun s => (encS s).length)
    (start : α → σ) (S : α → ℕ) (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (hstart : ComputableInSpaceWithOutput start enc encS S) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (atm : MultiTapeATM k Bool State) (c : ℕ),
      ∀ a, (atm.Accepts (enc a) ↔ M.AcceptsFrom (enc a) (start a)) ∧ ∀ B,
        (M.restrict (fun s => (encS s).length ≤ B)).AcceptsFrom (enc a) (start a) →
        atm.AcceptsInWindow (c * (S a + B)) (atm.toPTM.toNTM.initCfg (enc a)) := by
  let start' : α → σ × Option Bool := fun a => (start a, none)
  obtain ⟨R⟩ := M.guess.exists_localRoutines (M.guess_query_inSpace hquery)
    (M.guess_next_inSpace hnext huniversal) (M.guess_halted_inSpace hhalted)
    (M.guess_accept_inSpace haccept) start' S hlog (budget_prod hstart (budget_const none))
  let T := R.toRoutineTables
  let : Finite T.SI := T.finiteI
  let : ∀ b, Finite (T.SP b) := T.finiteP
  let : Finite T.SF := T.finiteF
  refine ⟨T.k, Native.State T.SI T.SP T.SF × Option Bool, inferInstance, T.atm,
    13 * R.c, fun a => ?_⟩
  obtain ⟨t, hI⟩ := R.initial_spec a
  refine ⟨(T.accepts_atm_iff M.guess (enc a) (start' a) hI).trans
    (acceptsFrom_iff_exists_acceptsWithin M R a (start a)).symm, fun B h => ?_⟩
  have hS : 1 ≤ S a := (Nat.le_add_left _ _).trans (hlog a)
  have hbound : R.c * (S a + 2 * (2 * B + 6)) ≤ 13 * R.c * (S a + B) :=
    (Nat.mul_le_mul_left _ (by omega : S a + 2 * (2 * B + 6) ≤ 13 * (S a + B))).trans_eq
      (by ring)
  have hs := ((M.acceptsFrom_restrict_iff (enc a) _).mp h).1
  have hlen := length_encGuessState_le (encS := encS) (start a) (none : Option Bool)
  have hIbound : R.c * (S a + (encGuessState encS (start' a)).length) ≤
      13 * R.c * (S a + B) := by
    refine (Nat.mul_le_mul_left _ ?_).trans hbound
    change S a + (encGuessState encS (start a, none)).length ≤ S a + 2 * (2 * B + 6)
    omega
  exact T.acceptsInWindow_init M.guess (enc a) (start' a) (hI.mono le_rfl hIbound)
    (acceptsInWindow_of_restrict M R a hbound h)

/-- **Compiling alternating query machines into alternating Turing machines.** Let `M` be an
alternating query machine whose callbacks (query, step, halting, acceptance and player) are
computed within linear space in the state, started on the input `enc a` in a state `start a`
computable within space `S a ≥ log₂ |enc a| + 1`. If every state reached from `start a` has at most
`c * S a` bits and every branch from `start a` halts within `time a` steps, then some alternating
Turing machine with a binary alphabet and finitely many states decides, within space `O(S)` and
with every branch halting, the problem of whether `M` accepts from `start a`
[Chandra, Kozen and Stockmeyer, Theorem 3.4][ChandraKozenStockmeyer1981]. The abstract state is
kept on the work tapes, never in finite control, and the input is read in place; the bound `time`
is used only in the proof. -/
theorem exists_decidesInSpace (M : AlternatingQueryMachine σ)
    (hquery : ComputableInSpaceWithOutput M.query encS encNat fun s => (encS s).length)
    (hnext :
      ComputableInSpaceWithOutput M.next
      (encProd encS NondeterministicQueryMachine.encReadChoice) encS
      fun p => (encProd encS NondeterministicQueryMachine.encReadChoice p).length)
    (hhalted : ComputableInSpaceWithOutput M.halted encS encBool fun s => (encS s).length)
    (haccept : ComputableInSpaceWithOutput M.accept encS encBool fun s => (encS s).length)
    (huniversal : ComputableInSpaceWithOutput M.universal encS encBool fun s => (encS s).length)
    (start : α → σ) (time : α → ℕ)
    (hhalt : ∀ a (choices : List Bool), time a ≤ choices.length →
      M.halted (M.replay (enc a) choices (start a)) = true)
    {A : Set α} (hcorrect : ∀ a, a ∈ A ↔ M.AcceptsFrom (enc a) (start a))
    (S : α → ℕ) (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (hstart : ComputableInSpaceWithOutput start enc encS S)
    (hsize : ∃ c, ∀ a (choices : List Bool),
      (encS (M.replay (enc a) choices (start a))).length ≤ c * S a) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (atm : MultiTapeATM k Bool State) (c : ℕ),
      atm.DecidesInSpace enc A fun a => c * S a := by
  obtain ⟨c, hc⟩ := hsize
  have hS (a : α) : 1 ≤ S a := (Nat.le_add_left _ _).trans (hlog a)
  let start' : α → σ × Option Bool := fun a => (start a, none)
  have hsize' : ∀ a (choices : List Bool),
      (encGuessState encS ((M.guess.withInit (start' a)).run (enc a) choices)).length ≤
        (2 * c + 6) * S a := by
    intro a choices
    obtain ⟨choices', p', h⟩ := M.guess_replay (enc a) choices (start a) none
    rw [run_withInit, h]
    exact (length_encGuessState_le _ p').trans (by nlinarith [hc a choices', hS a])
  obtain ⟨L⟩ := M.guess.exists_localRoutines (M.guess_query_inSpace hquery)
    (M.guess_next_inSpace hnext huniversal) (M.guess_halted_inSpace hhalted)
    (M.guess_accept_inSpace haccept) start' S hlog (budget_prod hstart (budget_const none))
  let R := L.toRoutines (2 * c + 6) hsize'
  let : Finite R.SI := R.finiteI
  let : ∀ b, Finite (R.SP b) := R.finiteP
  let : Finite R.SF := R.finiteF
  refine ⟨R.k, Native.State R.SI R.SP R.SF × Option Bool, inferInstance, R.atm,
    R.k * (2 * R.c + 1), fun a => ⟨(R.runsInSpace_atm a).mono ?_, ?_⟩,
    fun a => R.exists_runsInTime_atm a (time := 2 * time a) fun choices hlen => ?_⟩
  · calc R.k * (2 * (R.c * S a) + 1) ≤ R.k * ((2 * R.c + 1) * S a) :=
          Nat.mul_le_mul_left _ (by nlinarith only [hS a])
      _ = R.k * (2 * R.c + 1) * S a := by ring
  · obtain ⟨_, hI⟩ := L.initial_spec a
    change (a ∈ A ↔ L.toRoutineTables.atm.Accepts (enc a))
    rw [hcorrect a, L.toRoutineTables.accepts_atm_iff M.guess (enc a) (start' a) hI]
    exact acceptsFrom_iff_exists_acceptsWithin M L a (start a)
  · rw [run_withInit]
    exact M.guess_halted_replay (hhalt a) choices hlen.ge

end Turing.AlternatingQueryMachine
