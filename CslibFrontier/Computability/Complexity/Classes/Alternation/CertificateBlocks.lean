/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating.BlockReplay
import CslibFrontier.Computability.Complexity.Classes.Alternation.Game
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step

/-!
# Guessing blocks of certificates on a native alternating machine

In the `GuessVerify` frame, each cell that will receive a certificate bit initially stores its
owner. Three machine steps process the cell: move from its tag, read the owner, and write the
chosen bit. Only the write depends on the choice. The tape then contains the same verifier input
as in ordinary guess-then-verify. For `L` bits, scanning and the terminator cost `3 * L + 1`
steps, and rewinding from the terminator costs `2 * L + 2` steps.

## Main results

* `Turing.MultiTapeATM.certificateBlocks_spec`: given deterministic preparation and verification,
  this machine plays the block game within `tprep + 5 * widths.sum + 3 + tverify` steps on every
  branch.
* `Turing.MultiTapeATM.certificateBlocks_switchCount_le`: every coin prefix changes owner at most
  `widths.length - 1` times.
* `Turing.MultiTapeATM.computableInPolyTime_certificateBlockFrame`: the preparation word for fixed
  polynomial block widths is computable in polynomial time.

The prepared word and every filled frame have the same length `2 * widths.sum + 1 + input.length`.
A verifier timed on the filled word therefore has one polynomial input-size bound for all choices,
not just for accepting transcripts.

## Switch invariant

Preparation stays with the first owner; rewind and verification stay with the last scheduled
owner. Within a block, the first write state can change the owner, but subsequent tag, read, and
write states keep it. A block can therefore spend at most one entry charge, and spends none if
it is empty. The block induction reserves one switch per scheduled boundary, even when a
zero-width block is skipped or the terminator passes directly to the last owner.

The empty-coin equation also inspects the current running state: a prefix ending at the first
write state of a new owner, or at the rewind handover, already counts the switch. Halt has no
owner, and neither rejection nor padding after halt affects the switches already counted.
-/

public section

namespace Turing.MultiTapeATM

open MultiTapeTM GuessVerify Cslib.Complexity

/-- The owner of block `i`, starting at `first`; `true` means universal. -/
def certificateBlockOwner : Bool → ℕ → Bool
  | first, 0 => first
  | first, i + 1 => certificateBlockOwner (!first) i

/-- The owner markers for alternating blocks of the given widths. A zero-width block contributes
no cells but still changes the owner of the following block. -/
def certificateBlockMarkers : Bool → List ℕ → List Bool
  | _, [] => []
  | first, n :: ns => List.replicate n first ++ certificateBlockMarkers (!first) ns

section Phases

variable {k : ℕ} {S₁ S₂ : Type} {B : Fin k} {prep : MultiTapeTM k Bool S₁}
  {verify : MultiTapeTM k Bool S₂} {input : List Bool} {first last : Bool}

private noncomputable def atFrame (B : Fin k) (verify : MultiTapeTM k Bool S₂)
    (input done todo : List Bool) (state : GuessState) (offset : ℕ) :
    Cfg k Bool (S₁ ⊕ GuessState ⊕ RewindWorkState ⊕ S₂) input :=
  lift S₁ B verify (cfg B (some state) (delimit (done ++ todo) ++ input) (2 * done.length + offset))

private theorem atFrame_state (done todo : List Bool) (s : GuessState) (pos : ℕ) :
    (atFrame (S₁ := S₁) B verify input done todo s pos).state = some (.inr (.inl s)) := rfl

private theorem markerOwner (s : GuessState) :
    (guessVerify B prep verify (.markers first last)).universal (.inr (.inl s)) =
      (match s with | .tag u | .read u | .move u => u) := by
  cases s <;> rfl

private theorem next_marker_tag (done todo : List Bool) (previous u b : Bool) :
    (guessVerify B prep verify (.markers first last)).next b
      (atFrame B verify input done (u :: todo) (.tag previous) 0) =
    atFrame B verify input done (u :: todo) (.read previous) 1 := by
  unfold atFrame
  rw [next_lift (by simp [cfg]) _ (.markers first last)]
  apply congrArg (lift S₁ B verify)
  rw [MultiTapeTM.step_of_state rfl]
  simp only [guess, MultiTapeTM.tr_ofTr, Cfg.workTapeSymbols, cfg, Function.update_self,
    tapeOfList_ofNat, Nat.add_zero, getElem?_delimit_append_cons]
  tm_step

private theorem next_marker_read (done todo : List Bool) (previous u b : Bool) :
    (guessVerify B prep verify (.markers first last)).next b
      (atFrame B verify input done (u :: todo) (.read previous) 1) =
    atFrame B verify input done (u :: todo) (.move u) 1 := by
  have hread : (delimit (done ++ u :: todo) ++ input)[2 * done.length + 1]? = some u := by
    rw [delimit_append_cons, List.append_assoc,
      List.getElem?_append_right (by rw [length_flatMap_pair]; omega), length_flatMap_pair]
    simp
  unfold atFrame
  rw [next_lift (by simp [cfg]) _ (.markers first last)]
  apply congrArg (lift S₁ B verify)
  rw [MultiTapeTM.step_of_state rfl]
  simp only [guess, MultiTapeTM.tr_ofTr, Cfg.workTapeSymbols, cfg, Function.update_self,
    tapeOfList_ofNat, hread]
  tm_step

private theorem next_marker_write (done todo : List Bool) (u b : Bool) :
    (guessVerify B prep verify (.markers first last)).next b
      (atFrame B verify input done (u :: todo) (.move u) 1) =
    atFrame B verify input (done ++ [b]) todo (.tag u) 0 := by
  unfold atFrame
  rw [next_lift (by simp [cfg]) _ (.markers first last)]
  let w := delimit (done ++ u :: todo) ++ input
  have hstep : (guess B b (.markers first last)).step
      (cfg (input := input) B (some (.move u)) w (2 * done.length + 1)) =
      cfg B (some (.tag u)) (w.set (2 * done.length + 1) b) (2 * done.length + 1 + 1) := by
    rw [MultiTapeTM.step_of_state rfl]
    simp only [guess, MultiTapeTM.tr_ofTr, cfg]
    tm_step [tapeOfList_set w (lt_length_delimit_append_cons done todo input u)]
  rw [hstep, show w.set (2 * done.length + 1) b = delimit (done ++ b :: todo) ++ input from
    set_delimit_append_cons done todo input u b,
    show 2 * done.length + 1 + 1 = 2 * (done ++ [b]).length + 0 by
      simp only [List.length_append, List.length_singleton]
      omega]
  simp only [List.append_assoc, List.singleton_append]

private theorem switchCount_rewind (c : Cfg k Bool (RewindWorkState ⊕ S₂) input)
    (previous : Bool) (coins : List Bool) :
    (guessVerify B prep verify (.markers first last)).switchCount previous coins
      ((c.mapState (Option.map .inr)).mapState (Option.map .inr)) ≤
      if last = previous then 0 else 1 := by
  let atm := guessVerify B prep verify (.markers first last)
  let embed (d : Cfg k Bool (RewindWorkState ⊕ S₂) input) :
      Cfg k Bool (S₁ ⊕ GuessState ⊕ RewindWorkState ⊕ S₂) input :=
    (d.mapState (Option.map .inr)).mapState (Option.map .inr)
  change atm.switchCount previous coins (embed c) ≤ _
  induction coins generalizing c previous with
  | nil =>
    cases hs : c.state with
    | none => simp [switchCount, embed, Cfg.mapState, hs]
    | some q => simp [switchCount, embed, Cfg.mapState, hs, atm, guessVerify, ofTMs, isUniversal]
  | cons b coins ih =>
    cases hs : c.state with
    | none => simp [switchCount, embed, Cfg.mapState, hs]
    | some q =>
      have hstate : (embed c).state = some (.inr (.inr q)) := by
        simp only [embed, Cfg.mapState, hs, Option.map_some]
      have howner : atm.universal (.inr (.inr q)) = last := rfl
      have hnext : atm.next b (embed c) = embed ((rewindVerify B verify).step c) := by
        dsimp only [atm, embed]
        rw [guessVerify, next_ofTMs, machine, step_combine_right, step_combine_right]
      simpa only [switchCount, hstate, howner, hnext, ↓reduceIte, Nat.add_zero] using
        Nat.add_le_add_left (ih ((rewindVerify B verify).step c) last)
          (if last = previous then 0 else 1)

/-- A block spends at most its entry charge. After its first write, the induction starts with
the block's own owner, so no additional charge is needed within the block. -/
private theorem switchCount_markerBlock (r : ℕ) (u : Bool) (todo : List Bool) (budget : ℕ)
    (hrest : ∀ done previous coins, (guessVerify B prep verify (.markers first last)).switchCount
      previous coins (atFrame B verify input done todo (.tag previous) 0) ≤
      (if u = previous then 0 else 1) + budget) :
    ∀ done previous coins, (guessVerify B prep verify (.markers first last)).switchCount
      previous coins (atFrame B verify input done (List.replicate r u ++ todo) (.tag previous) 0) ≤
      (if u = previous then 0 else 1) + budget := by
  induction r with
  | zero => simpa only [List.replicate_zero, List.nil_append] using hrest
  | succ r ih =>
    intro done previous coins
    simp only [List.replicate_succ, List.cons_append]
    rcases coins with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b, coins⟩⟩⟩
    · simp [switchCount, atFrame_state, markerOwner]
    · simp [switchCount, atFrame_state, markerOwner, next_marker_tag]
    · simpa only [switchCount, atFrame_state, markerOwner, next_marker_tag,
        next_marker_read, ↓reduceIte, Nat.zero_add] using
        Nat.le_add_right (if u = previous then 0 else 1) budget
    · have h := ih (done ++ [b]) u coins
      simp only [↓reduceIte, Nat.zero_add] at h
      simpa only [switchCount, atFrame_state, markerOwner, next_marker_tag,
        next_marker_read, next_marker_write, ↓reduceIte, Nat.zero_add] using
        Nat.add_le_add_left h (if u = previous then 0 else 1)

private theorem switchCount_certificateBlocks (widths : List ℕ) (u : Bool)
    (hLast : last = certificateBlockOwner u (widths.length - 1)) :
    ∀ done previous coins, (guessVerify B prep verify (.markers first last)).switchCount
      previous coins (atFrame B verify input done (certificateBlockMarkers u widths)
        (.tag previous) 0) ≤ (if u = previous then 0 else 1) + (widths.length - 1) := by
  induction widths generalizing u with
  | nil =>
    have hlast : last = u := hLast
    intro done previous coins
    cases coins with
    | nil => simp [certificateBlockMarkers, switchCount, atFrame_state, markerOwner]
    | cons b coins =>
      simp only [certificateBlockMarkers, switchCount, atFrame_state, markerOwner, ↓reduceIte,
        Nat.zero_add, List.length_nil, Nat.zero_sub, Nat.add_zero, ← hlast]
      simp only [atFrame, List.append_nil, Nat.add_zero, next_lift_halt]
      exact switchCount_rewind (B := B) (prep := prep) (first := first) (last := last)
        (cfg (input := input) B (some (rewindVerify B verify).q₀) (delimit done ++ input)
          (2 * done.length)) previous coins
  | cons r rs ih =>
    simp only [certificateBlockMarkers]
    apply switchCount_markerBlock (budget := rs.length)
    cases rs with
    | nil => exact ih u hLast
    | cons s ss =>
      intro done previous coins
      exact (ih (!u) hLast done previous coins).trans (by
        change (if (!u) = previous then 0 else 1) + ss.length ≤
          (if u = previous then 0 else 1) + (ss.length + 1)
        split <;> omega)

/-- Every branch of the certificate machine has at most `widths.length - 1` owner changes.
An empty block may be skipped, and coins after halt do not change the count. -/
theorem certificateBlocks_switchCount_le (first : Bool) (widths : List ℕ) {tprep : ℕ}
    (hprep : prep.runFrom (Cfg.init prep.q₀ input) tprep = wordsCfg input none
      (Function.update (fun _ => []) B (delimit (certificateBlockMarkers first widths) ++ input))
      []) :
    let mode := GuessMode.markers first (certificateBlockOwner first (widths.length - 1))
    let atm := guessVerify B prep verify mode
    ∀ coins, atm.switchCount (atm.universal atm.toPTM.initial) coins
      (atm.toPTM.toNTM.initCfg input) ≤ widths.length - 1 := by
  dsimp only
  let last := certificateBlockOwner first (widths.length - 1)
  let mode := GuessMode.markers first last
  let atm := guessVerify B prep verify mode
  let trace (j : ℕ) := (machine B prep verify false mode).step^[j] (atm.toPTM.toNTM.initCfg input)
  obtain ⟨u, huLe, hu⟩ := exists_haltsAt (tm := prep) (cfg := Cfg.init prep.q₀ input)
    (t := tprep) (congrArg Cfg.state hprep)
  obtain ⟨hdet, hstart⟩ := prepare_spec (verify := verify) hu
    ((hu.runFrom_eq huLe).symm.trans hprep) mode
  change trace u = atFrame B verify input [] (certificateBlockMarkers first widths) (.tag first) 0
    at hstart
  have hbound (m j : ℕ) (coins : List Bool) (hj : j + m = u) :
      atm.switchCount first coins (trace j) ≤ widths.length - 1 := by
    induction m generalizing j coins with
    | zero =>
      rw [show j = u from hj, hstart]
      simpa only [↓reduceIte, Nat.zero_add] using
        switchCount_certificateBlocks (B := B) (prep := prep) (verify := verify) (input := input)
          (first := first) (last := last) widths first rfl [] first coins
    | succ m ih =>
      have hj' : j < u := by omega
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (hu.not_halted hj')
      have hrun : trace j = (prep.runFrom (Cfg.init prep.q₀ input) j).mapState
          (handOver ((guess B false mode).seq (rewindVerify B verify)).q₀) :=
        hu.runFrom_combine_left (handOver_some _) hj'.le
      have hs : (trace j).state = some (.inl q) := by
        simp only [hrun, Cfg.mapState, hq, handOver_some]
      have ho : atm.universal (.inl q) = first := rfl
      cases coins with
      | nil => simp [switchCount, hs, ho]
      | cons b coins =>
        have hstep : atm.next b (trace j) = trace (j + 1) := hdet j hj' b
        simpa only [switchCount, hs, ho, ↓reduceIte, Nat.zero_add, hstep] using
          ih (j + 1) coins (by omega)
  exact fun coins => hbound u 0 coins (Nat.zero_add u)

private theorem acceptsWithin_markerBlock (r : ℕ) (u : Bool) (todo : List Bool) (n : ℕ) :
    ∀ (done : List Bool) (previous : Bool),
    (guessVerify B prep verify (.markers first last)).AcceptsWithin (3 * r + n)
      (atFrame B verify input done (List.replicate r u ++ todo) (.tag previous) 0) ↔
    if u then ∀ z : List Bool, z.length = r →
      (guessVerify B prep verify (.markers first last)).AcceptsWithin n
        (atFrame B verify input (done ++ z) todo (.tag (if r = 0 then previous else u)) 0)
    else ∃ z : List Bool, z.length = r ∧
      (guessVerify B prep verify (.markers first last)).AcceptsWithin n
        (atFrame B verify input (done ++ z) todo (.tag (if r = 0 then previous else u)) 0) := by
  induction r with
  | zero =>
    intro done previous
    cases u <;> simp [List.length_eq_zero_iff]
  | succ r ih =>
    intro done previous
    rw [show 3 * (r + 1) + n = 3 * r + n + 1 + 1 + 1 by omega]
    simp only [List.replicate_succ, List.cons_append, Nat.succ_ne_zero, ↓reduceIte]
    rw [acceptsWithin_succ_of_next_eq (next_marker_tag _ _ _ _),
      acceptsWithin_succ_of_next_eq (next_marker_read _ _ _ _)]
    have hs := atFrame_state (S₁ := S₁) (B := B) (verify := verify) (input := input)
      done (u :: (List.replicate r u ++ todo)) (.move u) 1
    have hnext (b : Bool) := ih (done ++ [b]) u
    simp only [ite_self, List.append_assoc, List.singleton_append] at hnext
    cases u
    · rw [acceptsWithin_succ_of_existential _ hs rfl]
      simp only [next_marker_write, hnext, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨b, z, hz, h⟩
        exact ⟨b :: z, by simp [hz], h⟩
      · rintro ⟨z, hz, h⟩
        obtain ⟨b, z, rfl⟩ := List.exists_cons_of_length_eq_add_one hz
        exact ⟨b, z, by simpa using hz, h⟩
    · rw [acceptsWithin_succ_of_universal _ hs rfl]
      simp only [next_marker_write, hnext, ↓reduceIte]
      constructor
      · intro h z hz
        obtain ⟨b, z, rfl⟩ := List.exists_cons_of_length_eq_add_one hz
        exact h b z (by simpa using hz)
      · exact fun h b z hz => h (b :: z) (by simp [hz])

private theorem acceptsWithin_certificateBlocks (widths : List ℕ) (n : ℕ) :
    ∀ (done : List Bool) (u previous : Bool),
    (guessVerify B prep verify (.markers first last)).AcceptsWithin (3 * widths.sum + 1 + n)
      (atFrame B verify input done (certificateBlockMarkers u widths) (.tag previous) 0) ↔
    Alternation (!u) widths fun z =>
      (guessVerify B prep verify (.markers first last)).AcceptsWithin n
        (lift S₁ B verify (cfg (input := input) B none (delimit (done ++ z) ++ input)
          (2 * (done.length + widths.sum)))) := by
  induction widths with
  | nil =>
    intro done u previous
    rw [show 3 * ([] : List ℕ).sum + 1 + n = n + 1 from Nat.add_comm 1 n, alternation_nil]
    simpa only [atFrame, certificateBlockMarkers, List.append_nil, List.sum_nil, Nat.add_zero] using
      acceptsWithin_succ_of_next_eq (n := n) (next_lift_halt (B := B) (prep := prep)
        (verify := verify) (input := input) done previous (mode := .markers first last))
  | cons r rs ih =>
    intro done u previous
    simp only [certificateBlockMarkers, List.sum_cons]
    rw [show 3 * (r + rs.sum) + 1 + n = 3 * r + (3 * rs.sum + 1 + n) by omega,
      acceptsWithin_markerBlock]
    have hrest (z : List Bool) (hz : z.length = r) :
        (guessVerify B prep verify (.markers first last)).AcceptsWithin (3 * rs.sum + 1 + n)
          (atFrame B verify input (done ++ z) (certificateBlockMarkers (!u) rs)
            (.tag (if r = 0 then previous else u)) 0) ↔
        Alternation u rs fun v =>
          (guessVerify B prep verify (.markers first last)).AcceptsWithin n
            (lift S₁ B verify (cfg (input := input) B none (delimit (done ++ (z ++ v)) ++ input)
              (2 * (done.length + (r + rs.sum))))) := by
      have hlen : (done ++ z).length + rs.sum = done.length + (r + rs.sum) := by
        rw [List.length_append, hz, Nat.add_assoc]
      simpa only [Bool.not_not, List.append_assoc, hlen] using
        ih (done ++ z) (!u) (if r = 0 then previous else u)
    cases u
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, alternation_true_cons]
      exact exists_congr fun z => and_congr_right (hrest z)
    · simp only [↓reduceIte, Bool.not_true, alternation_false_cons]
      exact forall_congr' fun z => imp_congr_right (hrest z)

private theorem haltsWithin_markers (markers : List Bool) (n : ℕ) (done : List Bool)
    (previous : Bool)
    (h : ∀ z : List Bool, z.length = markers.length →
      (guessVerify B prep verify (.markers first last)).HaltsWithin n
        (lift S₁ B verify (cfg (input := input) B none (delimit (done ++ z) ++ input)
          (2 * (done ++ z).length)))) :
    (guessVerify B prep verify (.markers first last)).HaltsWithin (3 * markers.length + 1 + n)
      (atFrame B verify input done markers (.tag previous) 0) := by
  induction markers generalizing done previous with
  | nil =>
    rw [show 3 * ([] : List Bool).length + 1 + n = n + 1 from Nat.add_comm 1 n, haltsWithin_succ]
    simpa only [atFrame, List.append_nil, Nat.add_zero, next_lift_halt, forall_const] using h [] rfl
  | cons u todo ih =>
    rw [List.length_cons, show 3 * (todo.length + 1) + 1 + n =
      (3 * todo.length + 1 + n) + 1 + 1 + 1 by omega]
    simp only [haltsWithin_succ, next_marker_tag, next_marker_read, forall_const, next_marker_write]
    exact fun b => ih (done ++ [b]) u fun z hz => by
      simpa only [List.append_assoc, List.singleton_append] using
        h (b :: z) (by simp only [List.length_cons, hz])

/-- The prepared marker schedule has exactly as many cells as the eventual certificate. -/
theorem length_certificateBlockMarkers (first : Bool) (widths : List ℕ) :
    (certificateBlockMarkers first widths).length = widths.sum := by
  induction widths generalizing first with
  | nil => rfl
  | cons r rs ih =>
    simp only [certificateBlockMarkers, List.length_append, List.length_replicate, ih,
      List.sum_cons]

/-- Given deterministic preparation of the owner markers and deterministic verification on the
filled frame, the native machine plays the certificate game. The clock comes from the same
machine and bounds both accepting and rejecting branches. No source-model or polynomial-time
realization of the deterministic phases is asserted here. -/
theorem certificateBlocks_spec (first : Bool) (widths : List ℕ) {tprep tverify : ℕ}
    {V : List Bool → Bool}
    (hprep : prep.runFrom (Cfg.init prep.q₀ input) tprep = wordsCfg input none
      (Function.update (fun _ => []) B (delimit (certificateBlockMarkers first widths) ++ input))
      [])
    (hverify : ∀ z : List Bool, z.length = widths.sum →
      let out := verify.runFrom (wordsCfg input (some verify.q₀)
        (Function.update (fun _ => []) B (delimit z ++ input)) []) tverify
      out.state = none ∧ out.output = [V z]) :
    let mode := GuessMode.markers first (certificateBlockOwner first (widths.length - 1))
    let atm := guessVerify B prep verify mode
    let init := atm.toPTM.toNTM.initCfg input
    ∃ T ≤ tprep + (5 * widths.sum + 3 + tverify),
      atm.HaltsWithin T init ∧
      (atm.AcceptsWithin T init ↔ Alternation (!first) widths fun z => V z = true) := by
  dsimp only
  let mode := GuessMode.markers first (certificateBlockOwner first (widths.length - 1))
  obtain ⟨u, huLe, hu⟩ := exists_haltsAt (tm := prep) (cfg := Cfg.init prep.q₀ input)
    (t := tprep) (congrArg Cfg.state hprep)
  obtain ⟨hdet, hstart⟩ := prepare_spec (verify := verify) hu
    ((hu.runFrom_eq huLe).symm.trans hprep) mode
  change _ = atFrame B verify input [] (certificateBlockMarkers first widths) (.tag first) 0
    at hstart
  refine ⟨u + (3 * widths.sum + 1 + (2 * widths.sum + 2 + tverify)), by omega, ?_, ?_⟩
  · rw [haltsWithin_add_iff_of_next_eq hdet, hstart]
    have hguess := haltsWithin_markers (B := B) (prep := prep) (verify := verify) (input := input)
      (first := first) (last := certificateBlockOwner first (widths.length - 1))
      (certificateBlockMarkers first widths) (2 * widths.sum + 2 + tverify) [] first
    rw [length_certificateBlockMarkers] at hguess
    refine hguess fun z hz => ?_
    simpa only [List.nil_append, hz] using
      haltsWithin_lift_none (S₁ := S₁) (prep := prep)
        (two_mul_length_le_length_delimit_append z input) (hverify z hz).1 mode
  · rw [acceptsWithin_add_iff_of_next_eq hdet, hstart]
    refine (acceptsWithin_certificateBlocks (B := B) (prep := prep) (verify := verify)
      (input := input) (first := first) (last := certificateBlockOwner first (widths.length - 1))
      widths _ [] first first).trans (alternation_congr_of_length fun z hz => ?_)
    simpa only [List.nil_append, List.length_nil, zero_add, hz, (hverify z hz).2,
      List.singleton_inj] using
      acceptsWithin_lift_none (S₁ := S₁) (prep := prep)
        (two_mul_length_le_length_delimit_append z input) (hverify z hz).1 mode

-- Even without a writable cell, the terminator switches from the first owner to the last.
private example :
    let widths : List ℕ := [0, 0]
    let atm := guessVerify B prep verify
      (.markers false (certificateBlockOwner false (widths.length - 1)))
    let start := atFrame (S₁ := S₁) B verify input []
      (certificateBlockMarkers false widths) (.tag false) 0
    atm.switchCount false [false] start = 1 := by
  let atm := guessVerify B prep verify (.markers false true)
  let c := atFrame (S₁ := S₁) B verify input [] [] (.tag false) 0
  let d := lift S₁ B verify (cfg (input := input) B none (delimit [] ++ input) 0)
  change atm.switchCount false [false] c = 1
  have hc : c.state = some (.inr (.inl (.tag false))) := rfl
  have hd : d.state = some (.inr (.inr (rewindVerify B verify).q₀)) := rfl
  have hnext : atm.next false c = d :=
    next_lift_halt (B := B) (prep := prep) (verify := verify) (input := input)
      [] false false (.markers false true)
  have hcOwner : atm.universal (.inr (.inl (.tag false))) = false := rfl
  have hdOwner : atm.universal (.inr (.inr (rewindVerify B verify).q₀)) = true := rfl
  simpa only [switchCount, hc, hcOwner, hnext, hd, hdOwner] using
    (show (if false = false then 0 else 1) + (if true = false then 0 else 1) = (1 : ℕ) by decide)

end Phases

/-- Compute the prepared word `delimit markers ++ enc a` in polynomial time. Each polynomial in
`ps` gives one block width at the encoded input length; `first` is the first block's owner
(`true` for universal), even if its width is zero. -/
theorem computableInPolyTime_certificateBlockFrame {α : Type} (enc : α ↪ List Bool)
    (first : Bool) (ps : List (Polynomial ℕ)) :
    ComputableInPolyTime
      (fun a => delimit (certificateBlockMarkers first (ps.map fun p => p.eval (enc a).length))
        ++ enc a) enc encBits := by
  open ComputableInPolyTime in
  have hmarkers (ps : List (Polynomial ℕ)) :
      ∀ u : Bool, ComputableInPolyTime
        (fun a => certificateBlockMarkers u (ps.map fun p => p.eval (enc a).length))
        enc encBits := by
    induction ps with
    | nil => exact fun _ => const []
    | cons p ps ih =>
      intro u
      simp only [List.map_cons, certificateBlockMarkers]
      exact bitsAppend (by fun_prop) (ih (!u))
  exact ((hmarkers ps first).prod ComputableInPolyTime.id').of_enc_eq fun _ => rfl

end Turing.MultiTapeATM
