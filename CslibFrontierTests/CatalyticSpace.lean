/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.CPrL
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.StepMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InputLength

/-!
# Checked catalytic runs, admissibility, and boundary witnesses

Tests the canonical `Cslib.Complexity.{CSPACE, CL, CNSPACE, CPrSPACE}` and
`Cslib.Complexity.CatalyticStep` model:
* active catalyst mutation and restoration (`flipRestore`) at the tight `c = 1 = 2 ^ 0` boundary,
* failure when restoration is omitted (`flipNoRestore`),
* separation at the `c ≤ 2 ^ s` addressability boundary (`trivialReject` satisfies
  `DecidesCatalytically` at `(s = 0, c = 2)`, yet `CSPACE` is empty whenever `c n > 2 ^ s n`
  while nonempty at the tight holding boundaries `(s = 0, c = 1)` and `(s = 1, c = 2)`),
* positive admissibility and soundness witnesses (polynomial and exponential `2 ^ n` catalyst
  bounds, `CSPACE_subset_DSPACE`, and `CSPACE_mono_catalyst`),
* negative separation witnesses showing non-`O(s)`-space-computable catalyst lengths yield empty
  `CSPACE`, `CNSPACE`, and `CPrSPACE` classes (including an unconditional Cantor diagonalization
  witness `H : ℕ → Bool` whose bound satisfies `2 * (n + 3) + (H n).toNat ≤ 2 ^ (n + 3)` and
  `DecidesCatalytically` yet yields empty catalytic classes), and
* cell-occupancy boundaries of `catalyticTape`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.CatalyticSpace

open Cslib.Complexity Cslib.Complexity.CatalyticStep Turing Turing.MultiTapeTM

private def put (bit : Bool) (emit state : Option Bool) : Turing.Action 1 Bool (Option Bool) :=
  ⟨0, fun _ => (some (some bit), 0), emit, state.map some⟩

private def flipRestore : MultiTapeTM 1 Bool (Option Bool) :=
  MultiTapeTM.ofTr none fun state input work =>
    match state with
    | none =>
      let bit := (work 0).getD false
      put (!bit) none (some bit)
    | some bit => put bit (some (input.getD false)) none

private def cfg (inputBit cell : Bool) (state : Option (Option Bool)) (out : List Bool) :
    Cfg 1 Bool (Option Bool) [inputBit] where
  state := state
  inputPos := 1
  workTapes _ := catalyticTape [cell]
  workTapePos _ := 0
  output := out

private theorem catalyticTape_singleton (b : Bool) :
    catalyticTape [b] = Function.update (fun _ => none) 0 (some b) := by
  funext z
  by_cases hz : z = 0
  · subst hz
    simp [catalyticTape]
  · rw [Function.update_of_ne hz]
    by_cases h0 : 0 ≤ z
    · simp only [catalyticTape, h0, ↓reduceIte]
      exact List.getElem?_eq_none (by
        simp only [List.length_singleton]
        omega)
    · simp [catalyticTape, h0]

private theorem put_apply (inputBit old new : Bool) (state : Option (Option Bool))
    (emit next : Option Bool) (out : List Bool) :
    (put new emit next).apply (cfg inputBit old state out) =
      cfg inputBit new (next.map some) (out ++ emit.toList) := by
  refine Cfg.ext rfl ?_ ?_ ?_ rfl
  · simp [cfg, Turing.Action.apply, put]
  · funext i
    change Function.update (catalyticTape [old]) 0 (some new) = catalyticTape [new]
    simp [catalyticTape_singleton]
  · funext i
    rfl

private theorem step_flip (a b : Bool) :
    flipRestore.step (cfg a b (some none) []) = cfg a (!b) (some (some b)) [] := by
  rw [step_of_state (rfl : (cfg a b (some none) []).state = some none), flipRestore, tr_ofTr]
  change (put (!(Option.getD (catalyticTape [b] 0) false)) none
    (some (Option.getD (catalyticTape [b] 0) false))).apply (cfg a b (some none) []) = _
  simpa [catalyticTape] using put_apply a b (!b) (some none) none (some b) []

private theorem step_restore (a b : Bool) :
    flipRestore.step (cfg a (!b) (some (some b)) []) = cfg a b none [a] := by
  rw [step_of_state (rfl : (cfg a (!b) (some (some b)) []).state = some (some b)),
    flipRestore, tr_ofTr]
  change (put b (some ((cfg a (!b) (some (some b)) []).inputSymbol.getD false))
    none).apply (cfg a (!b) (some (some b)) []) = _
  have h : (cfg a (!b) (some (some b)) []).inputSymbol = some a :=
    inputSymbolInner 0 rfl (by simp)
  simpa [h] using put_apply a (!b) b (some (some b)) (some a) none []

private theorem flipRestore_init_eq (a b : Bool) :
    catalyticInit flipRestore [a] [b] = cfg a b (some none) [] := by
  refine Cfg.ext rfl rfl ?_ rfl rfl
  funext i
  have hi : i = Fin.last 0 := Fin.ext (by omega)
  subst hi
  simp [catalyticInit, cfg]

private theorem flipRestore_iter (a b : Bool) :
    ∀ t : ℕ, flipRestore.step^[t] (catalyticInit flipRestore [a] [b]) =
      match t with
      | 0 => cfg a b (some none) []
      | 1 => cfg a (!b) (some (some b)) []
      | _ + 2 => cfg a b none [a]
  | 0 => flipRestore_init_eq a b
  | 1 => by
    rw [Function.iterate_one, flipRestore_init_eq, step_flip]
  | 2 => by
    rw [Function.iterate_succ_apply', Function.iterate_one, flipRestore_init_eq, step_flip,
      step_restore]
  | t + 3 => by
    rw [Function.iterate_succ_apply', flipRestore_iter a b (t + 2)]
    exact step_of_halt rfl

/-- The `flipRestore` machine actively flips and restores its 1-bit catalyst, deciding
`{b : Bool | b = true}` at the tight `c = 1 = 2 ^ 0` addressability boundary. -/
private theorem flipRestore_mem_CSPACE :
    {b : Bool | b = true} ∈ CSPACE encBool (fun _ => 0) (fun _ => 1) := by
  refine ⟨AdmissibleCatalystBound.const (fun _ => by norm_num),
    0, Option Bool, inferInstance, flipRestore, fun a τ hτ => ?_⟩
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hτ
  refine ⟨fun _ i => Fin.elim0 i, fun t => ?_, 2, ?_, ?_, ?_⟩
  · change IsBinaryCatalytic 1
      ((flipRestore.step^[t] (catalyticInit flipRestore [a] [b])).workTapes (Fin.last 0))
      ((flipRestore.step^[t] (catalyticInit flipRestore [a] [b])).workTapePos (Fin.last 0))
    rw [flipRestore_iter a b t]
    match t with
    | 0 => exact isBinaryCatalytic_catalyticTape [b]
    | 1 => exact isBinaryCatalytic_catalyticTape [!b]
    | _ + 2 => exact isBinaryCatalytic_catalyticTape [b]
  · change (flipRestore.step^[2] (catalyticInit flipRestore [a] [b])).Halted
    rw [flipRestore_iter a b 2]
    rfl
  · change (flipRestore.step^[2] (catalyticInit flipRestore [a] [b])).workTapes (Fin.last 0) = _
    rw [flipRestore_iter a b 2]
    rfl
  · change (flipRestore.step^[2] (catalyticInit flipRestore [a] [b])).output = _
    rw [flipRestore_iter a b 2]
    cases a <;> simp [cfg]

/-- The output reads the input bit and is independent of the catalyst's initial bit, placing
`{b : Bool | b = true}` in canonical `CL encBool`. -/
example : {b : Bool | b = true} ∈ CL encBool :=
  ⟨0, 1, by simpa only [zero_mul, Polynomial.eval_one] using flipRestore_mem_CSPACE⟩

/-- A one-step machine that flips the borrowed bit without restoring it. -/
private def flipNoRestore : MultiTapeTM 1 Bool Unit :=
  MultiTapeTM.ofTr () fun _ input work =>
    ⟨0, fun _ => (some (some !((work 0).getD false)), 0), some (input.getD false), none⟩

private theorem flipNoRestore_step (a b : Bool) :
    flipNoRestore.step (catalyticInit flipNoRestore [a] [b]) =
      { state := none
        inputPos := 1
        workTapes := fun _ => catalyticTape [!b]
        workTapePos := fun _ => 0
        output := [a] } := by
  rw [step_of_state (rfl : (catalyticInit flipNoRestore [a] [b]).state = some ()),
    flipNoRestore, tr_ofTr]
  refine Cfg.ext rfl ?_ ?_ ?_ ?_
  · simp [Turing.Action.apply, catalyticInit]
  · funext i
    have hi : i = Fin.last 0 := Fin.ext (by omega)
    subst hi
    change Function.update (catalyticTape [b]) 0 (some !((catalyticTape [b] 0).getD false)) =
      catalyticTape [!b]
    simp [catalyticTape, catalyticTape_singleton]
  · funext i
    rfl
  · simp [Turing.Action.apply, catalyticInit]

private theorem flipNoRestore_iter (a b : Bool) (t : ℕ) :
    flipNoRestore.step^[t + 1] (catalyticInit flipNoRestore [a] [b]) =
      flipNoRestore.step (catalyticInit flipNoRestore [a] [b]) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, flipNoRestore_step]
    exact step_of_halt rfl

/-- Failing to restore the catalyst violates `DecidesCatalytically`. -/
example : ¬ DecidesCatalytically flipNoRestore encBool {b : Bool | b = true}
    (fun _ => 0) (fun _ => 1) := by
  intro hdec
  obtain ⟨_, _, T, hhalt, hrest, _⟩ := hdec true [false] rfl
  cases T with
  | zero => exact Option.some_ne_none () hhalt
  | succ t =>
    change (flipNoRestore.step^[t + 1] (catalyticInit flipNoRestore [true] [false])).workTapes
        (Fin.last 0) = catalyticTape [false] at hrest
    rw [flipNoRestore_iter, flipNoRestore_step] at hrest
    have h0 := congrFun hrest 0
    simp [catalyticTape] at h0

/-- A 1-state `k = 0` machine that immediately halts rejecting without touching its catalyst. -/
private def trivialReject : MultiTapeTM 1 Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ _ => ⟨0, fun _ => (none, 0), some false, none⟩

private theorem trivialReject_step (w τ : List Bool) :
    trivialReject.step (catalyticInit trivialReject w τ) =
      { catalyticInit trivialReject w τ with state := none, output := [false] } := by
  rw [step_of_state (rfl : (catalyticInit trivialReject w τ).state = some ()),
    trivialReject, tr_ofTr]
  refine Cfg.ext rfl ?_ ?_ ?_ ?_
  · simp [Turing.Action.apply, catalyticInit]
  · funext i
    simp [Turing.Action.apply, catalyticInit]
  · funext i
    simp [Turing.Action.apply, catalyticInit]
  · simp [Turing.Action.apply, catalyticInit]

private theorem trivialReject_iter (w τ : List Bool) :
    ∀ t : ℕ, trivialReject.step^[t] (catalyticInit trivialReject w τ) =
      match t with
      | 0 => catalyticInit trivialReject w τ
      | _ + 1 => { catalyticInit trivialReject w τ with state := none, output := [false] }
  | 0 => rfl
  | 1 => by
    rw [Function.iterate_one]
    exact trivialReject_step w τ
  | t + 2 => by
    rw [Function.iterate_succ_apply', trivialReject_iter w τ (t + 1)]
    exact step_of_halt rfl

private theorem trivialReject_decides (s c : List Bool → ℕ) :
    DecidesCatalytically trivialReject encBits ∅ s c := by
  intro w τ hτ
  refine ⟨fun _ i => Fin.elim0 i, fun t => ?_, 1, ?_, ?_, ?_⟩
  · change IsBinaryCatalytic (c w)
      ((trivialReject.step^[t] (catalyticInit trivialReject w τ)).workTapes (Fin.last 0))
      ((trivialReject.step^[t] (catalyticInit trivialReject w τ)).workTapePos (Fin.last 0))
    rw [trivialReject_iter w τ t]
    cases t <;> simpa [catalyticInit, hτ] using isBinaryCatalytic_catalyticTape τ
  · change (trivialReject.step^[1] (catalyticInit trivialReject w τ)).Halted
    rw [trivialReject_iter w τ 1]
  · change (trivialReject.step^[1] (catalyticInit trivialReject w τ)).workTapes (Fin.last 0) = _
    rw [trivialReject_iter w τ 1]
    simp [catalyticInit]
  · change (trivialReject.step^[1] (catalyticInit trivialReject w τ)).output = _
    rw [trivialReject_iter w τ 1]
    simp

/-- Addressability boundary check: `trivialReject` satisfies `DecidesCatalytically` even at
`(s = 0, c = 2)`, yet `CSPACE encBits (fun _ => 0) (fun _ => 2) = ∅` because `2 ≤ 2 ^ 0` fails,
whereas both tight holding boundaries `(s = 0, c = 1)` and `(s = 1, c = 2)` admit `∅`. -/
example :
    DecidesCatalytically trivialReject encBits ∅ (fun _ => 0) (fun _ => 2) ∧
      (∅ : Set (List Bool)) ∉ CSPACE encBits (fun _ => 0) (fun _ => 2) ∧
      CSPACE encBits (fun _ => 0) (fun _ => 2) = ∅ ∧
      (∅ : Set (List Bool)) ∈ CSPACE encBits (fun _ => 0) (fun _ => 1) ∧
      (∅ : Set (List Bool)) ∈ CSPACE encBits (fun _ => 1) (fun _ => 2) := by
  have hempty : CSPACE encBits (fun _ => 0) (fun _ => 2) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ h => by
      have : 2 ≤ 2 ^ 0 := h.1.addr 0
      omega
  refine ⟨trivialReject_decides _ _, ?_, hempty, ?_, ?_⟩
  · rw [hempty]
    exact Set.notMem_empty _
  · exact ⟨AdmissibleCatalystBound.const (fun _ => by norm_num), 0, Unit, inferInstance,
      trivialReject, trivialReject_decides _ _⟩
  · exact ⟨AdmissibleCatalystBound.const (fun _ => by norm_num), 0, Unit, inferInstance,
      trivialReject, trivialReject_decides _ _⟩

/-- Exponential catalyst admissibility witness: `c(n) = 2 ^ n` is admissible for clean space
`s(n) = n + 1`. -/
private theorem admissible_twoPow :
    AdmissibleCatalystBound (fun n => n + 1) (fun n => 2 ^ n) := by
  refine ⟨fun n => Nat.pow_le_pow_right (by decide) (Nat.le_succ n), ?_⟩
  have hlen : ComputableInSpaceWithOutput (fun x : List Bool => x.length) encBits encNat
      (fun x => x.length + 1) :=
    (inputLength_inSpace encBits).mono_le fun x =>
      Nat.add_le_add_right (Nat.log2_le_self x.length) 1
  exact ComputableInSpaceWithOutput.budget_twoPow hlen (BigOLe.of_le fun x => Nat.le_succ x.length)

/-- Positive admissibility and soundness witnesses: polynomial (`n ^ 2 + 1`) and exponential
(`2 ^ n`) catalysts are admissible, `CSPACE_subset_DSPACE` places `flipRestore`'s language into
`DSPACE`, and `CSPACE_mono_catalyst` lifts `∅` from a 1-bit catalyst to a `2 ^ n`-bit catalyst. -/
example :
    (∃ d : ℕ, (∅ : Set (List Bool)) ∈
      CSPACE encBits (fun n => d * (Nat.log2 n + 1)) (fun n => n ^ 2 + 1)) ∧
    (∅ : Set (List Bool)) ∈ CSPACE encBits (fun n => n + 1) (fun n => 2 ^ n) ∧
    ({b : Bool | b = true} ∈ DSPACE encBool (fun _ => 0 + 1)) ∧
    (∃ D : ℕ, (∅ : Set (List Bool)) ∈ CSPACE encBits (fun n => D * (n + 2)) (fun n => 2 ^ n)) := by
  obtain ⟨d, hpoly⟩ := AdmissibleCatalystBound.of_poly_log (Polynomial.X ^ 2 + 1)
  have hbase : (∅ : Set (List Bool)) ∈ CSPACE encBits (fun n => n + 1) (fun _ => 1) :=
    ⟨AdmissibleCatalystBound.const (fun _ => Nat.one_le_two_pow), 0, Unit, inferInstance,
      trivialReject, trivialReject_decides _ _⟩
  obtain ⟨D, hmono⟩ := CSPACE_mono_catalyst (enc := encBits) (s := fun n => n + 1)
    (c₁ := fun _ => 1) (c₂ := fun n => 2 ^ n) (fun _ => Nat.one_le_two_pow) admissible_twoPow
  refine ⟨⟨d, ?_, 0, Unit, inferInstance, trivialReject, trivialReject_decides _ _⟩,
    ⟨admissible_twoPow, 0, Unit, inferInstance, trivialReject, trivialReject_decides _ _⟩,
    CSPACE_subset_DSPACE flipRestore_mem_CSPACE, ⟨D, hmono hbase⟩⟩
  simpa only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    using hpoly

/-- Negative uniformity check: whenever `c` is not `O(s)`-space computable, `DecidesCatalytically`
still holds for `trivialReject`, yet `CSPACE`, `CNSPACE`, and `CPrSPACE` are all empty. -/
example (s c : ℕ → ℕ)
    (hnc : ¬ ComputableInSpaceWithOutput (fun x : List Bool => c x.length) encBits encNat
      (fun x => s x.length)) :
    DecidesCatalytically trivialReject encBits ∅ (fun w => s w.length) (fun w => c w.length) ∧
      CSPACE encBits s c = ∅ ∧ CNSPACE encBits s c = ∅ ∧ CPrSPACE encBits s c = ∅ :=
  ⟨trivialReject_decides _ _,
    Set.eq_empty_iff_forall_notMem.mpr fun _ h => hnc h.1.computable,
    Set.eq_empty_iff_forall_notMem.mpr fun _ h => hnc h.1.computable,
    Set.eq_empty_iff_forall_notMem.mpr fun _ h => hnc h.1.computable⟩

private def signToFin : SignType → Fin 3
  | .neg => 0
  | .zero => 1
  | .pos => 2

private theorem signToFin_injective : Function.Injective signToFin := by
  rintro (_ | _ | _) (_ | _ | _) h <;> first | rfl | exact absurd h (by decide)

private noncomputable def tmKey {k m : ℕ} (tm : MultiTapeTM k Bool (Fin m)) :
    Fin m × (Fin m → Option Bool → (Fin k → Option Bool) →
      Fin 3 × (Fin k → Option (Option Bool) × Fin 3) × Option Bool × Option (Fin m)) :=
  (tm.q₀, fun q inp work =>
    let a := tm.tr q inp work
    (signToFin a.inputTape, fun i => ((a.workTapes i).1, signToFin (a.workTapes i).2),
      a.output, a.state))

private theorem tmKey_injective {k m : ℕ} : Function.Injective (@tmKey k m) := by
  rintro ⟨⟨q₁, Tr₁⟩, hdet₁⟩ ⟨⟨q₂, Tr₂⟩, hdet₂⟩ h
  have hq : q₁ = q₂ := congrArg Prod.fst h
  have htr : ∀ q inp work,
      MultiTapeTM.tr ⟨⟨q₁, Tr₁⟩, hdet₁⟩ q inp work =
      MultiTapeTM.tr ⟨⟨q₂, Tr₂⟩, hdet₂⟩ q inp work := by
    intro q inp work
    have ha := congrFun (congrFun (congrFun (congrArg Prod.snd h) q) inp) work
    rcases h1 : MultiTapeTM.tr ⟨⟨q₁, Tr₁⟩, hdet₁⟩ q inp work with ⟨i₁, w₁, o₁, s₁⟩
    rcases h2 : MultiTapeTM.tr ⟨⟨q₂, Tr₂⟩, hdet₂⟩ q inp work with ⟨i₂, w₂, o₂, s₂⟩
    simp only [tmKey, h1, h2, Prod.mk.injEq] at ha
    rcases ha with ⟨hi, hw, rfl, rfl⟩
    have hi' : i₁ = i₂ := signToFin_injective hi
    have hw' : w₁ = w₂ := funext fun j => by
      have hj := congrFun hw j
      simp only [Prod.mk.injEq] at hj
      exact Prod.ext hj.1 (signToFin_injective hj.2)
    subst hi'
    subst hw'
    rfl
  have hTr : Tr₁ = Tr₂ := funext fun q => funext fun inp => funext fun work => funext fun act =>
    propext ((MultiTapeTM.tr_iff (tm := ⟨⟨q₁, Tr₁⟩, hdet₁⟩)).trans
      ((by rw [htr] : _ ↔ _).trans (MultiTapeTM.tr_iff (tm := ⟨⟨q₂, Tr₂⟩, hdet₂⟩)).symm))
  subst hq
  subst hTr
  rfl

private noncomputable def diagBit (c : Σ k m : ℕ, MultiTapeTM k Bool (Fin m)) (n : ℕ) : Bool :=
  open scoped Classical in
  decide (¬ ∃ t, (c.2.2.runFrom (c.2.2.initCfg (List.replicate n false)) t).Halted ∧
    (c.2.2.runFrom (c.2.2.initCfg (List.replicate n false)) t).output.headI = true)

private theorem diagBit_not_computable {e : ℕ → Σ k m : ℕ, MultiTapeTM k Bool (Fin m)}
    (he : Function.Surjective e) :
    ¬ ComputableInSpaceWithOutput
      (fun x : List Bool => 2 * (x.length + 3) + (diagBit (e x.length) x.length).toNat)
      encBits encNat (fun x => x.length + 3) := by
  classical
  rintro ⟨_, _, ⟨k, State, hFin, tm, htm⟩, _⟩
  let _ : Fintype State := Fintype.ofFinite State
  let eS : State ≃ Fin (Fintype.card State) := Fintype.equivFin State
  let tm' : MultiTapeTM k Bool (Fin (Fintype.card State)) := tm.relabel eS
  obtain ⟨n, hn⟩ := he ⟨k, Fintype.card State, tm'⟩
  have hcomp : tm.Computes (List.replicate n false)
      (encNat (2 * (n + 3) + (diagBit (e n) n).toNat)) := by
    simpa [encBits, List.length_replicate] using (htm (List.replicate n false)).1
  obtain ⟨t, htH, htOut⟩ := hcomp
  have hrun : tm'.runFrom (tm'.initCfg (List.replicate n false)) t =
      (tm.runFrom (tm.initCfg (List.replicate n false)) t).mapState (Option.map eS) :=
    runFrom_relabel tm eS (tm.initCfg (List.replicate n false)) t
  have htH' : (tm'.runFrom (tm'.initCfg (List.replicate n false)) t).Halted := by
    rw [hrun]
    simpa [Cfg.Halted, Cfg.mapState] using htH
  have htOut' : (tm'.runFrom (tm'.initCfg (List.replicate n false)) t).output =
      encNat (2 * (n + 3) + (diagBit (e n) n).toNat) := by
    rw [hrun]
    simpa [Cfg.mapState] using htOut
  have hhead : (encNat (2 * (n + 3) + (diagBit (e n) n).toNat)).headI = diagBit (e n) n := by
    rw [encNat_apply, ← Nat.bodd_eq_bits_head]
    cases diagBit (e n) n <;> simp
  have huniq : ∀ t', (tm'.runFrom (tm'.initCfg (List.replicate n false)) t').Halted →
      (tm'.runFrom (tm'.initCfg (List.replicate n false)) t').output =
        encNat (2 * (n + 3) + (diagBit (e n) n).toNat) := fun t' ht' => by
    rcases le_total t t' with hle | hle
    · rw [runFrom_eq_of_halt tm' _ hle htH', htOut']
    · rw [← runFrom_eq_of_halt tm' _ hle ht', htOut']
  have hdef : diagBit (e n) n = decide (¬ ∃ t',
      (tm'.runFrom (tm'.initCfg (List.replicate n false)) t').Halted ∧
      (tm'.runFrom (tm'.initCfg (List.replicate n false)) t').output.headI = true) := by
    rw [hn]
    rfl
  cases hHn : diagBit (e n) n
  · obtain ⟨t', ht', htrue⟩ : ∃ t',
        (tm'.runFrom (tm'.initCfg (List.replicate n false)) t').Halted ∧
        (tm'.runFrom (tm'.initCfg (List.replicate n false)) t').output.headI = true := by
      simpa [hHn] using hdef
    rw [huniq t' ht', hhead, hHn] at htrue
    exact Bool.false_ne_true htrue
  · have hfalse : (tm'.runFrom (tm'.initCfg (List.replicate n false)) t).output.headI = false :=
      (by simpa [hHn] using hdef : ∀ t',
        (tm'.runFrom (tm'.initCfg (List.replicate n false)) t').Halted →
        (tm'.runFrom (tm'.initCfg (List.replicate n false)) t').output.headI = false) t htH'
    rw [htOut', hhead, hHn] at hfalse
    exact Bool.false_ne_true hfalse.symm

/-- Unconditional Cantor diagonalization separation: there exists `H : ℕ → Bool` such that the
catalyst bound `c(n) = 2 * (n + 3) + (H n).toNat` satisfies the addressability bound
`c(n) ≤ 2 ^ (n + 3)` and `DecidesCatalytically`, yet `CSPACE`, `CNSPACE`, and `CPrSPACE` at
`(s(n) = n + 3, c)` are all empty because `c` is not computable. -/
example :
    ∃ H : ℕ → Bool,
      (∀ n, 2 * (n + 3) + (H n).toNat ≤ 2 ^ (n + 3)) ∧
      DecidesCatalytically trivialReject encBits ∅
        (fun w => w.length + 3) (fun w => 2 * (w.length + 3) + (H w.length).toNat) ∧
      CSPACE encBits (fun n => n + 3) (fun n => 2 * (n + 3) + (H n).toNat) = ∅ ∧
      CNSPACE encBits (fun n => n + 3) (fun n => 2 * (n + 3) + (H n).toNat) = ∅ ∧
      CPrSPACE encBits (fun n => n + 3) (fun n => 2 * (n + 3) + (H n).toNat) = ∅ := by
  have : ∀ k m, Finite (MultiTapeTM k Bool (Fin m)) := fun k m => by
    have : DecidableEq (Fin k → Option Bool) := Fintype.decidablePiFintype
    have : Fintype ((Fin k → Option Bool) →
        Fin 3 × (Fin k → Option (Option Bool) × Fin 3) × Option Bool × Option (Fin m)) :=
      inferInstance
    exact @Finite.of_injective _ _ (Finite.of_fintype _) (@tmKey k m) tmKey_injective
  have : Nonempty (Σ k m : ℕ, MultiTapeTM k Bool (Fin m)) :=
    ⟨⟨0, 1, MultiTapeTM.ofTr 0 fun _ _ _ => ⟨0, Fin.elim0, none, none⟩⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Σ k m : ℕ, MultiTapeTM k Bool (Fin m))
  have hnc := diagBit_not_computable he
  refine ⟨fun n => diagBit (e n) n, fun n => ?_, trivialReject_decides _ _,
    Set.eq_empty_iff_forall_notMem.mpr fun _ h => hnc h.1.computable,
    Set.eq_empty_iff_forall_notMem.mpr fun _ h => hnc h.1.computable,
    Set.eq_empty_iff_forall_notMem.mpr fun _ h => hnc h.1.computable⟩
  dsimp only
  have hpow : 2 * (n + 3) + 1 ≤ 2 ^ (n + 3) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.add_right_comm, pow_succ]
      omega
  have hbit : (diagBit (e n) n).toNat ≤ 1 := by cases diagBit (e n) n <;> decide
  omega

/-- Boundary check: an empty catalyst has no occupied cells, while a one-bit catalyst occupies
cell `0` and leaves the boundary cells `-1` and `1` blank. -/
example (b : Bool) :
    (catalyticTape [] 0).isSome = false ∧
    (catalyticTape [b] (-1)).isSome = false ∧
    (catalyticTape [b] 0).isSome = true ∧
    (catalyticTape [b] 1).isSome = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [catalyticTape]

end CslibFrontierTests.CatalyticSpace
