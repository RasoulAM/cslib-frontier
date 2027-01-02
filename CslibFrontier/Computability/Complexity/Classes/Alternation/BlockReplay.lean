/-
Copyright (c) 2026 David Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating.BlockReplay
import CslibFrontier.Computability.Complexity.Classes.Alternation.Game

/-!
# Acceptance by replaying whole alternation phases

This is the machine-to-verifier step of [Arora and Barak, Claim 5.11][AroraBarak07],
printed p. 96 (PDF p. 112), in the native multitape model. It does not construct an alternating
machine from a verifier or identify the complexity classes in the claim.

An entire stretch of states of one polarity can be played from a single word of choices.
The word is long enough to reach the next switch or halt; leftover bits are irrelevant.
Since all choices in that stretch have the same quantifier, quantifying over the word
is equivalent to quantifying over the stretch one choice at a time.

## Main results

* `Turing.MultiTapeATM.accepts_iff_alternation_blockGameVerifier`: a machine that halts and
  switches at most `r` times on every branch accepts exactly when its verifier wins the game
  of `r + 1` words.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, January 2007
  draft][AroraBarak07]
-/

public section

namespace Turing.MultiTapeATM

open Cslib.Complexity MultiTapeTM

variable {k : ℕ} {State : Type} {input : List Bool}

private abbrev acceptsFrom (atm : MultiTapeATM k Bool State) (c : Cfg k Bool State input) :
    Prop :=
  ∃ n, atm.AcceptsWithin n c

private theorem acceptsFrom_iff (atm : MultiTapeATM k Bool State) {t : ℕ}
    {c : Cfg k Bool State input} (ht : atm.HaltsWithin t c) :
    acceptsFrom atm c ↔ atm.AcceptsWithin t c :=
  ⟨fun ⟨_, h⟩ => h.of_halted_stepCoins ht, fun h => ⟨t, h⟩⟩

private theorem acceptsFrom_halted (atm : MultiTapeATM k Bool State)
    {c : Cfg k Bool State input} (h : c.state = none) :
    acceptsFrom atm c ↔ c.output = [true] :=
  (acceptsFrom_iff atm (haltsWithin_zero.mpr h)).trans (atm.acceptsWithin_of_halted h)

private theorem phase_accepts_of_stopped (atm : MultiTapeATM k Bool State) (u : Bool) (width : ℕ)
    {c : Cfg k Bool State input} (h : c.state.map atm.universal ≠ some u) :
    acceptsFrom atm c ↔
      Alternation (!u) [width] (fun w => acceptsFrom atm (atm.replayPhase u w c)) := by
  simp only [atm.replayPhase_of_stopped u h, alternation_const]

private theorem phase_accepts (atm : MultiTapeATM k Bool State) (u : Bool) {t width : ℕ}
    {c : Cfg k Bool State input} (ht : atm.HaltsWithin t c) (hw : t ≤ width) :
    acceptsFrom atm c ↔
      Alternation (!u) [width] (fun w => acceptsFrom atm (atm.replayPhase u w c)) := by
  induction t generalizing width c with
  | zero =>
    exact phase_accepts_of_stopped atm u width (by simp [haltsWithin_zero.mp ht])
  | succ t ih =>
    by_cases h : c.state.map atm.universal = some u
    · have hne : c.state ≠ none := by
        intro hz
        simp [hz] at h
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hne
      have hu : atm.universal q = u := by
        simpa only [hq, Option.map_some, Option.some.injEq] using h
      cases width with
      | zero => simp at hw
      | succ width =>
        have hstep (b : Bool) := haltsWithin_succ.mp ht b
        have hchild (b : Bool) : atm.AcceptsWithin t (atm.next b c) ↔
            Alternation (!u) [width] (fun w => acceptsFrom atm (atm.replayPhase u w
              (atm.next b c))) :=
          (acceptsFrom_iff atm (hstep b)).symm.trans (ih (hstep b) (Nat.le_of_succ_le_succ hw))
        rw [acceptsFrom_iff atm ht]
        cases u with
        | false =>
          rw [atm.acceptsWithin_succ_of_existential hq hu]
          simp only [Bool.not_false, alternation_true_cons, alternation_nil, List.append_nil]
            at hchild ⊢
          constructor
          · rintro ⟨b, hb⟩
            obtain ⟨w, hlen, hwin⟩ := (hchild b).mp hb
            exact ⟨b :: w, by simp [hlen], by simpa only [replayPhase, ite_eq_left h] using hwin⟩
          · rintro ⟨w, hlen, hwin⟩
            obtain ⟨b, w, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
            exact ⟨b, (hchild b).mpr
              ⟨w, by simpa using hlen, by simpa only [replayPhase, ite_eq_left h] using hwin⟩⟩
        | true =>
          rw [atm.acceptsWithin_succ_of_universal hq hu]
          simp only [Bool.not_true, alternation_false_cons, alternation_nil, List.append_nil]
            at hchild ⊢
          constructor
          · intro hwin w hlen
            obtain ⟨b, w, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
            simpa only [replayPhase, ite_eq_left h] using
              (hchild b).mp (hwin b) w (by simpa using hlen)
          · intro hwin b
            refine (hchild b).mpr fun w hlen => ?_
            simpa only [replayPhase, ite_eq_left h] using hwin (b :: w) (by simp [hlen])
    · exact phase_accepts_of_stopped atm u width h

private theorem quantify_phase {q : Bool} {width : ℕ} {ws : List ℕ}
    {P Q : List Bool → Prop}
    (h : ∀ w, w.length = width → (P w ↔ Alternation (!q) ws (fun v => Q (w ++ v)))) :
    Alternation q [width] P ↔ Alternation q (width :: ws) Q := by
  cases q with
  | false =>
    simp only [alternation_false_cons, alternation_nil, List.append_nil]
    exact forall_congr' fun w => imp_congr_right (h w)
  | true =>
    simp only [alternation_true_cons, alternation_nil, List.append_nil]
    exact exists_congr fun w => and_congr_right (h w)

private theorem replayBlocks_append (atm : MultiTapeATM k Bool State) {width : ℕ}
    (i : ℕ) (u : Bool) {w v : List Bool} (hw : w.length = width)
    (c : Cfg k Bool State input) :
    atm.replayBlocks width (i + 1) u (w ++ v) c =
      atm.replayBlocks width i (!u) v (atm.replayPhase u w c) := by
  rw [replayBlocks, List.take_left' hw, List.drop_left' hw]

private theorem opposite_polarity (atm : MultiTapeATM k Bool State)
    {u q} {c : Cfg k Bool State input} (h : c.state.map atm.universal ≠ some u)
    (hq : c.state = some q) : atm.universal q = !u :=
  Bool.eq_not_iff.mpr fun he => h (by simp [hq, he])

private theorem accepts_blocks (atm : MultiTapeATM k Bool State) (u : Bool) {r t width : ℕ}
    {c : Cfg k Bool State input} (ht : atm.HaltsWithin t c)
    (hs : ∀ coins, atm.switchCount u coins c ≤ r) (hw : t ≤ width) :
    acceptsFrom atm c ↔ Alternation (!u) (List.replicate (r + 1) width)
      (fun z => (atm.replayBlocks width (r + 1) u z c).output = [true]) := by
  induction r generalizing u c with
  | zero =>
    rw [List.replicate_succ]
    refine (phase_accepts atm u ht hw).trans (quantify_phase fun w hlen => ?_)
    let d := atm.replayPhase u w c
    obtain ⟨hstop, _, hsw⟩ := atm.replayPhase_spec u ht hs (w := w) (by rwa [hlen])
    change d.state.map atm.universal ≠ some u at hstop
    have hd : d.state = none := by
      cases hh : d.state with
      | none => rfl
      | some q =>
        have he := opposite_polarity atm hstop hh
        have hz : atm.switchCount u [] d ≤ 0 := hsw []
        simp [switchCount, hh, he] at hz
    rw [List.replicate_zero, alternation_nil, replayBlocks_append atm 0 u hlen c, replayBlocks]
    exact acceptsFrom_halted atm hd
  | succ r ih =>
    rw [List.replicate_succ]
    refine (phase_accepts atm u ht hw).trans (quantify_phase fun w hlen => ?_)
    let d := atm.replayPhase u w c
    obtain ⟨hstop, htime, hsw⟩ := atm.replayPhase_spec u ht hs (w := w) (by rwa [hlen])
    simp only [replayBlocks_append atm (r + 1) u hlen c, Bool.not_not]
    change acceptsFrom atm d ↔ Alternation u (List.replicate (r + 1) width)
      (fun z => (atm.replayBlocks width (r + 1) (!u) z d).output = [true])
    cases hd : d.state with
    | none =>
      simp only [atm.replayBlocks_of_halted _ _ _ _ hd, alternation_const]
      exact acceptsFrom_halted atm hd
    | some q =>
      have he := opposite_polarity atm hstop hd
      have hremain (coins : List Bool) : atm.switchCount (!u) coins d ≤ r := by
        have hcost : atm.switchCount u coins d = 1 + atm.switchCount (!u) coins d := by
          cases coins <;> simp [switchCount, hd, he]
        have h : atm.switchCount u coins d ≤ r + 1 := hsw coins
        rw [hcost] at h
        omega
      simpa only [Bool.not_not] using ih (!u) htime hremain

/-- Replay `r + 1` words of length `width a`, starting with the initial state's polarity.
The same machine must halt within `width a` and make at most `r` switches on every branch,
including rejecting branches. A halt before the last word leaves all later words unused. -/
theorem accepts_iff_alternation_blockGameVerifier (atm : MultiTapeATM k Bool State)
    {α : Type} (enc : α ↪ List Bool) (a : α) {r : ℕ} (width : α → ℕ)
    (ht : atm.toPTM.toNTM.RunsInTime (enc a) (width a))
    (hs : ∀ coins : List Bool,
      atm.switchCount (atm.universal atm.toPTM.initial) coins
        (atm.toPTM.toNTM.initCfg (enc a)) ≤ r) :
    atm.Accepts (enc a) ↔
      Alternation (!(atm.universal atm.toPTM.initial)) (List.replicate (r + 1) (width a))
        (fun w => atm.blockGameVerifier enc (r + 1) width (a, w) = true) := by
  exact (accepts_blocks atm (atm.universal atm.toPTM.initial)
    (runsInTime_iff_haltsWithin.mp ht) hs le_rfl).trans
      (alternation_congr fun _ => by simp only [blockGameVerifier, decide_eq_true_eq])

private def replayExample (u : Bool) : MultiTapeATM 0 Bool Bool where
  toPTM :=
    { initial := false
      tr := fun q x _ _ b =>
        if q then .step ⟨0, Fin.elim0, some false, none⟩ Empty.elim Empty.elim
        else if b then .step ⟨0, Fin.elim0, some (x.getD false), none⟩ Empty.elim Empty.elim
        else .step ⟨0, Fin.elim0, none, some true⟩ Empty.elim Empty.elim }
  universal q := if q then !u else u

private example (u b : Bool) (padding : List Bool) :
    (replayExample u).blockGameVerifier encBits 2 (fun _ => 2) ([b], true :: padding) = b := by
  let atm := replayExample u
  let c := atm.toPTM.toNTM.initCfg [b]
  let d := atm.next true c
  have hc : c.state.map atm.universal = some u := rfl
  have hsym : c.inputSymbol = some b := by
    change (Cfg.init false [b]).inputSymbol = some b
    simp
  have hd : d.state = none ∧ d.output = [b] := by
    dsimp only [d]
    rw [atm.next_of_state (c := c) (q := false) rfl]
    change (none : Option Bool) = none ∧ (Option.some (c.inputSymbol.getD false)).toList = [b]
    rw [hsym]
    exact ⟨rfl, rfl⟩
  have htake : (true :: padding).take 2 = true :: padding.take 1 := rfl
  change decide ((atm.replayBlocks 2 2 u (true :: padding) c).output = [true]) = b
  rw [replayBlocks, htake, replayPhase, ite_eq_left hc]
  change decide ((atm.replayBlocks 2 1 (!u) ((true :: padding).drop 2)
    (atm.replayPhase u (padding.take 1) d)).output = [true]) = b
  rw [atm.replayPhase_of_stopped u (by simp [hd.1]),
    atm.replayBlocks_of_halted _ _ _ _ hd.1, hd.2]
  cases b <;> decide

private example (u : Bool) :
    let atm := replayExample u
    let c := atm.toPTM.toNTM.initCfg [true]
    let coins := [false, false]
    let d := atm.toPTM.stepCoins coins c
    d.state = none ∧ d.output = [false] ∧ 0 < atm.switchCount u coins c := by
  let atm := replayExample u
  let c := atm.toPTM.toNTM.initCfg [true]
  let m := atm.next false c
  let d := atm.next false m
  change d.state = none ∧ d.output = [false] ∧ 0 < atm.switchCount u [false, false] c
  have hc : c.state = some false := rfl
  have hm : m.state = some true ∧ m.output = [] := by
    dsimp only [m]
    rw [atm.next_of_state hc]
    exact ⟨rfl, rfl⟩
  have hd : d.state = none ∧ d.output = [false] := by
    dsimp only [d]
    rw [atm.next_of_state hm.1]
    change (none : Option Bool) = none ∧ m.output ++ [false] = [false]
    rw [hm.2]
    exact ⟨rfl, rfl⟩
  refine ⟨hd.1, hd.2, ?_⟩
  have h₀ : atm.universal false = u := rfl
  have h₁ : atm.universal true = !u := rfl
  simp only [switchCount, hc, h₀, ↓reduceIte, Nat.zero_add]
  change 0 < atm.switchCount u [false] m
  simp [switchCount, hm.1, h₁, show (atm.next false m).state = none from hd.1]

end Turing.MultiTapeATM
