/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.SpaceNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.WordSpace
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Framed native routines for nondeterministic query machines

The abstract state is framed on a work tape. Initialization writes the input-dependent start
and runs the same continuation evaluator used after each pass. The initial transformation time
is the sum of these two phases; dispatch adds one deterministic check. An initially halted state
therefore takes no binary choice. Each deterministic pass reads the input in place, performs one
selected transition, and writes the continuation flag. Only the finalizer emits. Each invocation
pays for the input scan and for its incoming and outgoing state encodings. If all reachable states
fit in `O(S)` bits, this gives one `O(S)` bound for every invocation.

## Main definitions

* `Turing.NondeterministicQueryMachine.LocalRoutines`: bounds for individual invocations.
* `Turing.NondeterministicQueryMachine.Routines`: one space bound over reachable states.

## Main results

* `Turing.NondeterministicQueryMachine.exists_localRoutines`: compiles the callbacks and proves
  a bound for one invocation.
* `Turing.NondeterministicQueryMachine.exists_routines`: specializes the local compiler when
  there is one space bound for all reachable boundary states.
-/

@[expose] public section

namespace Turing.NondeterministicQueryMachine

open MultiTapeTM QueryMachine.Simulation

/-- The native query-loop routines and their common representation at round boundaries. -/
structure RoutineTables (σ : Type) where
  /-- The shared number of work tapes. -/
  k : ℕ
  /-- Finite control of the initialization routine. -/
  SI : Type
  /-- Finite control of each binary-choice pass routine. -/
  SP : Bool → Type
  /-- Finite control of the final verdict routine. -/
  SF : Type
  finiteI : Finite SI
  finiteP : ∀ b, Finite (SP b)
  finiteF : Finite SF
  /-- The initialization machine writes the encoded start and reuses the continuation evaluator
  to set its halt flag before dispatch. -/
  I : MultiTapeTM k Bool SI
  /-- The pass machine selected by one nondeterministic bit. -/
  P : (b : Bool) → MultiTapeTM k Bool (SP b)
  /-- The machine emitting the final verdict. -/
  F : MultiTapeTM k Bool SF
  /-- The tape holding the continuation flag. -/
  C : Fin k
  /-- The encoded abstract state and flag at the common tape origins. -/
  boundary : σ → Bool → (Fin k → List Bool)
  boundary_flag : ∀ s b, boundary s b C = flagWord b
  boundary_injective : ∀ s b s' b', boundary s b = boundary s' b' → s = s'

/-- Concrete finite routines sharing a common linear space budget on every reachable state. -/
structure Routines {α σ : Type} (M : NondeterministicQueryMachine σ) (start : α → σ)
    (enc : α ↪ List Bool) (S : α → ℕ) extends RoutineTables σ where
  /-- A common coefficient for the routines' space windows. -/
  c : ℕ
  initial_spec : ∀ a, ∃ t, TransformsInSpace I
    (fun inp ws => inp = enc a ∧ ws = fun _ => [])
    (fun _ _ ws' e => ws' = boundary (start a) (!M.halted (start a)) ∧ e = []) t (c * S a)
  pass_spec : ∀ a s, (M.withInit (start a)).Reachable (enc a) s → ∀ choice flag, ∃ t,
    TransformsInSpace (P choice)
    (fun inp ws => inp = enc a ∧ ws = boundary s flag)
    (fun _ _ ws' e => ws' = boundary (M.step (enc a) s choice)
      (!M.halted (M.step (enc a) s choice)) ∧ e = []) t (c * S a)
  final_spec : ∀ a s, (M.withInit (start a)).Reachable (enc a) s → ∀ flag, ∃ t,
    TransformsInSpace F
    (fun inp ws => inp = enc a ∧ ws = boundary s flag)
    (fun _ _ _ e => e = [M.accept s]) t (c * S a)

/-- Native routines with a bound for one invocation, independent of other states a run might
visit. The input budget pays for scanning the input with a binary counter and for computing the
start state. A pass also pays for the encodings of both the incoming and the outgoing states. -/
structure LocalRoutines {α σ : Type} (M : NondeterministicQueryMachine σ) (start : α → σ)
    (enc : α ↪ List Bool) (encS : σ ↪ List Bool) (S : α → ℕ) extends RoutineTables σ where
  /-- A common coefficient for the per-invocation space bounds. -/
  c : ℕ
  initial_spec : ∀ a, ∃ t, TransformsInSpace I
    (fun inp ws => inp = enc a ∧ ws = fun _ => [])
    (fun _ _ ws' e => ws' = boundary (start a) (!M.halted (start a)) ∧ e = []) t
    (c * (S a + (encS (start a)).length))
  pass_spec : ∀ a s choice flag, ∃ t, TransformsInSpace (P choice)
    (fun inp ws => inp = enc a ∧ ws = boundary s flag)
    (fun _ _ ws' e => ws' = boundary (M.step (enc a) s choice)
      (!M.halted (M.step (enc a) s choice)) ∧ e = []) t
    (c * (S a + (encS s).length + (encS (M.step (enc a) s choice)).length))
  final_spec : ∀ a s flag, ∃ t, TransformsInSpace F
    (fun inp ws => inp = enc a ∧ ws = boundary s flag)
    (fun _ _ _ e => e = [M.accept s]) t (c * (S a + (encS s).length))

/-- Compile callbacks to native query routines without a global bound on the state sizes. -/
theorem exists_localRoutines {α σ : Type} {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    (M : NondeterministicQueryMachine σ)
    (hquery : ComputableInSpaceWithOutput M.query encS encNat fun s => (encS s).length)
    (hnext : ComputableInSpaceWithOutput M.next
      (encProd encS encReadChoice) encS
      fun p => (encProd encS encReadChoice p).length)
    (hhalted : ComputableInSpaceWithOutput M.halted encS encBool fun s => (encS s).length)
    (haccept : ComputableInSpaceWithOutput M.accept encS encBool fun s => (encS s).length)
    (start : α → σ) (S : α → ℕ) (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (hstart : ComputableInSpaceWithOutput start enc encS S) :
    Nonempty (LocalRoutines M start enc encS S) := by
  classical
  have hS1 (a : α) : 1 ≤ S a := (Nat.le_add_left _ _).trans (hlog a)
  have hstart' : ComputableInSpaceWithOutput (fun a => (⟨start a, 0, none⟩ : PassState σ)) enc
      (encPass encS) S :=
    encPass_mk_budget encS hstart (.budget_const 0) (.budget_const none)
  have frame : ComputableInSpaceWithOutput id (encPass encS) (encDelimited (encPass encS))
      (fun s => (encPass encS s).length) :=
    .of_inO (.of_linear (.of_delimit fun _ => rfl))
  have unframe : ComputableInSpaceWithOutput id (encDelimited (encPass encS)) (encPass encS)
      (fun s => (encDelimited (encPass encS) s).length) :=
    .of_inO (.of_linear (.of_undelimit fun _ => by simp))
  -- The initializer reads the physical input. Each later callback reads the designated state tape.
  obtain ⟨TI, cI, ⟨kI, SI, _, tmI, hI⟩, -⟩ := Internal.NormalForm.space
    (frame.budget_comp_linear hstart')
  obtain ⟨kN, makeN⟩ := (frame.budget_comp_linear (passNext_inSpace hquery false)).exists_writeWork
  choose kPN makePN using fun b => (frame.budget_comp_linear
    ((passEnd_inSpace hnext hhalted b).budget_comp_linear unframe)).exists_writeWork
  obtain ⟨kC, makeC⟩ :=
    ((ComputableInSpaceWithOutput.of_inO (.of_linear linear_flagWord)).budget_comp_linear
    ((passCont_inSpace hhalted false).budget_comp_linear unframe)).exists_writeWork
  obtain ⟨kF, makeF⟩ :=
    ((passFinish_inSpace haccept false).budget_comp_linear unframe).exists_emitWork
  obtain ⟨m, hm⟩ : ∃ m, m = kI + kN + kPN false + kPN true + kC + kF + 1 := ⟨_, rfl⟩
  let V : Fin (m + 4) := ⟨m, by omega⟩
  let N : Fin (m + 4) := ⟨m + 1, by omega⟩
  let W : Fin (m + 4) := ⟨m + 2, by omega⟩
  let C : Fin (m + 4) := ⟨m + 3, by omega⟩
  have ⟨hVN, hVW, hNW, hVC⟩ : V ≠ N ∧ V ≠ W ∧ N ≠ W ∧ V ≠ C := by simp [V, N, W, C, Fin.ext_iff]
  obtain ⟨eI, heI⟩ := Fin.exists_embedding_eq (K := m + 4) (by omega) (Fin.last kI) V
  obtain ⟨SN, _, tmN, tN, cN, hN⟩ := makeN _ (by omega) V N hVN
  choose SPN finitePN tmPN tPN cPN hPN using fun b =>
    makePN b (m + 4) (by cases b <;> omega) V N hVN
  let : ∀ b, Finite (SPN b) := finitePN
  obtain ⟨SC, _, tmC, tC, cC, hC⟩ := makeC _ (by omega) V C hVC
  obtain ⟨SF, _, tmF, tF, cF, hF⟩ := makeF _ (by omega) V
  have hI₀ := fun a => (hI a).outputToWord_onTape heI
  obtain ⟨D, hD⟩ : ∃ D, D = cI + cN + cC + cF + cPN true + cPN false + m + 100 := ⟨_, rfl⟩
  have hscan (a : α) (s : σ) {A : ℕ} (hSA : S a ≤ A) (hs : (encS s).length ≤ A) (b : Bool)
      (j : ℕ) (hj : j ≤ (enc a).length) :
      (encPass encS (streamState (⟨s, 0, none⟩ : PassState σ)
        (passNext (M.withChoice b)) (enc a) j)).length ≤ 8 * A := by
    rw [QueryMachine.Simulation.streamState_passNext _ _ _ hj]
    exact length_passState_le (enc a) (c := 1) (by rwa [one_mul]) ((hlog a).trans hSA) hj _
  have hboundary (a : α) (s : σ) {A : ℕ} (hSA : S a ≤ A) (hs : (encS s).length ≤ A) :
      (encPass encS ⟨s, 0, none⟩).length ≤ 8 * A := by
    simpa only [streamState_zero] using hscan a s hSA hs false 0 (Nat.zero_le _)
  -- One workspace envelope covers all framed callback arguments and all scratch tapes.
  obtain ⟨U, hU_eq⟩ : ∃ U : ℕ → ℕ, ∀ A, U A = D * (8 * A + 1) := ⟨_, fun _ => rfl⟩
  have hcallback {A c n : ℕ} (hc : c ≤ D) (hn : n + 1 ≤ 4 * (8 * A + 1)) :
      c * (n + 1) ≤ 4 * U A :=
    (Nat.mul_le_mul hc hn).trans_eq (by rw [hU_eq]; ring)
  have hframed {A c n : ℕ} (hc : c ≤ D) (hn : n ≤ 8 * A) :
      c * (2 * n + 1 + 1) ≤ 4 * U A := hcallback hc (by omega)
  have hsmall (A : ℕ) : m + 100 + 8 * A ≤ U A := by
    rw [hU_eq]
    have := Nat.mul_le_mul_right (8 * A + 1) (show m + 100 ≤ D by omega)
    nlinarith only [this]
  obtain ⟨G, hG_eq⟩ : ∃ G, G = 1000 * (m + 5) * D * 9 := ⟨_, rfl⟩
  have hG {A k : ℕ} (hA : 1 ≤ A) (hk_le : k ≤ 1000 * (m + 5)) : k * U A ≤ G * A := by
    rw [hU_eq, hG_eq]
    calc k * (D * (8 * A + 1)) ≤ 1000 * (m + 5) * (D * (9 * A)) :=
          Nat.mul_le_mul hk_le (Nat.mul_le_mul_left D (by omega))
      _ = 1000 * (m + 5) * D * 9 * A := by ring
  have hflag (x : Bool) : (flagWord x).length ≤ 1 := by cases x <;> simp [flagWord]
  let B (s : σ) (flag : Bool) := passTapes V C
    (delimit (encPass encS (⟨s, 0, none⟩ : PassState σ))) (flagWord flag)
  refine ⟨{ k := m + 4
            SI := _
            SP := fun b => _
            SF := _
            finiteI := inferInstance
            finiteP := fun _ => inferInstance
            finiteF := inferInstance
            I := (tmI.outputToWord.extendTapes eI).seq tmC
            P := fun b => passTM (⟨(), fun _ bit => (none, some bit)⟩ : InputReader Bool Unit)
              (nop (m + 4) Bool) tmN (nop (m + 4) Bool) (tmPN b) tmC V N W C hVN hVW hNW
            F := ((clearWork Bool).extendTapes (tapeEmb C)).seq tmF
            C := C
            boundary := B
            boundary_flag := fun s b => by simp [B, passTapes]
            boundary_injective := ?_
            c := G
            initial_spec := ?_
            pass_spec := ?_
            final_spec := ?_ }⟩
  · intro s b s' b' h
    have hv := congrFun h V
    simp only [B, passTapes, Function.update_of_ne hVC, Function.update_self] at hv
    exact congrArg PassState.state ((encPass encS).injective (delimit_injective hv))
  · intro a
    let A := S a + (encS (start a)).length
    have hSA : S a ≤ A := Nat.le_add_right ..
    have hlen := hboundary a (start a) hSA (Nat.le_add_left _ _)
    have hcont := (hC (⟨start a, 0, none⟩ : PassState σ)).imp
      (Q' := fun _ _ ws' e => ws' = B (start a) (!M.halted (start a)) ∧ e = [])
      (fun _ _ h => h)
      (fun _ _ _ _ hw ⟨hw', he⟩ => ⟨by rw [hw', hw]; rfl, he⟩) le_rfl le_rfl
    refine ⟨_, ((hI₀ a).seq_eq hcont).imp (fun _ _ h => h)
      (fun _ _ _ _ _ h => by simpa [B, passTapes] using h)
      le_rfl (le_trans ?_ (hG (A := A) ((hS1 a).trans hSA) (k := 50) (by omega)))⟩
    have hi := hcallback (A := A) (c := cI) (n := S a) (by omega) (by omega)
    have hc := hframed (c := cC) (by omega) hlen
    have := hsmall A
    enc_len [id_eq, encDelimited_apply] at hc hlen ⊢
  · intro a s b flag
    let q (j : ℕ) := streamState (⟨s, 0, none⟩ : PassState σ)
      (passNext (M.withChoice false)) (enc a) j
    let s' := M.step (enc a) s b
    let q' : PassState σ := ⟨s', 0, none⟩
    let A := S a + (encS s).length + (encS s').length
    have hSA : S a ≤ A := by dsimp only [A]; omega
    have hend : passEnd (M.withChoice b) (q (enc a).length) = q' :=
      M.passEnd_streamState (enc a) b s
    have hq (j : ℕ) (hj : j ≤ (enc a).length) : (encPass encS (q j)).length ≤ 8 * A :=
      hscan a s hSA (by dsimp only [A]; omega) false j hj
    have hq' : (encPass encS q').length ≤ 8 * A :=
      hboundary a s' hSA (Nat.le_add_left _ _)
    have hqn := hq (enc a).length le_rfl
    have hsm := hsmall A
    have hspace {j : ℕ} (hj : j ≤ (enc a).length) (bit : Bool) :
        cN * ((encProd (encPass encS) encBool (q j, bit)).length + 1) ≤ 4 * U A := by
      apply hcallback (by omega)
      have := hq j hj
      enc_len at this ⊢
    have hloop := transformsTapesAt_streamLoop_encoded
      (⟨(), fun _ bit => (none, some bit)⟩ : InputReader Bool Unit)
      (fun bit => [bit]) (fun _ => List.cons_ne_nil _ _)
      (fun bit rest => by simp [InputReader.read]) hVN hVW hNW
      (⟨s, 0, none⟩ : PassState σ) (enc a) (passNext (M.withChoice false))
      (fun _ => ([] : List Bool))
      (fun _ inp ws out _ => transformsInSpace_nop _ Bool inp ws out trivial) hN
      (roundCost := fun j => 1 + tN (q j, (enc a).getD j false) +
        12 * ((encPass encS (q j)).length + (encPass encS (q (j + 1))).length + 1) + 32)
      (sMax := m + 4 + 4 * U A) (lMax := 8 * A)
      (fun j hj => by rw [List.getD_eq_getElem _ false hj]; exact le_rfl)
      (fun j hj => Nat.add_le_add_left (hspace hj.le _) _) hq
      (fun _ _ => by
        simp only [encBool_apply, List.length_singleton]
        exact (hS1 a).trans (hSA.trans (by omega)))
    simp only [List.flatMap_singleton'] at hloop
    have hloop' := hloop.imp (fun _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h) le_rfl
      (Nat.add_le_add_right (Nat.mul_le_mul_left (2 * (m + 4)) (by omega : _ ≤ 100 * U A)) _)
    have hNe := hPN b (q (enc a).length)
    simp only [id_eq, hend] at hNe
    have h := transformsTapes_passTM hVN hVW hNW hVC (enc a)
      (delimit (encPass encS (⟨s, 0, none⟩ : PassState σ)))
      (delimit (encPass encS (q (enc a).length))) [] []
      (delimit (encPass encS q')) (flagWord flag) (flagWord (!M.halted s'))
      (by simpa only [streamEmit_const_nil] using hloop')
      (fun inp ws out _ => transformsInSpace_nop _ Bool inp ws out trivial) hNe (hC q')
    refine ⟨_, h.imp (fun _ _ h => h) (fun _ _ _ _ _ h => by simpa only [List.nil_append] using h)
      le_rfl (le_trans ?_ (hG (A := A) ((hS1 a).trans hSA) le_rfl))⟩
    have := hflag flag
    have hne := hframed (c := cPN b) (by cases b <;> omega) hqn
    have hc := hframed (c := cC) (by omega) hq'
    have hMU : 2 * (m + 4) * (100 * U A) + 200 * U A ≤ 1000 * (m + 5) * U A := by
      calc _ = (200 * m + 1000) * U A := by ring
           _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    enc_len [encDelimited_apply] at hqn hq' hne hc ⊢
  · intro a s flag
    let A := S a + (encS s).length
    have hSA : S a ≤ A := Nat.le_add_right ..
    let v := delimit (encPass encS (⟨s, 0, none⟩ : PassState σ))
    have hlen := hboundary a s hSA (Nat.le_add_left _ _)
    have hclear := (transformsInSpace_clearWork_tapeEmb C (flagWord flag)).imp
      (P' := fun inp ws => inp = enc a ∧ ws = B s flag)
      (Q' := fun _ _ ws' e => ws' = Function.update (fun _ => []) V v ∧ e = [])
      (fun _ _ ⟨_, h⟩ => by simp [h, B, passTapes])
      (fun _ _ _ _ ⟨_, hw⟩ ⟨hw', he⟩ =>
        ⟨by simpa only [hw', hw, B, passTapes, Function.update_idem, v] using passTapes_nil hVC v,
          he⟩)
      le_rfl le_rfl
    have hfinish := (hF (⟨s, 0, none⟩ : PassState σ)).imp
      (Q' := fun _ _ ws' e => ws' = Function.update (fun _ => []) V v ∧ e = [M.accept s])
      (fun _ _ h => h) (fun _ _ _ _ hw ⟨hw', he⟩ => ⟨hw'.trans hw, he⟩) le_rfl le_rfl
    refine ⟨_, (hclear.seq_eq hfinish).imp (fun _ _ h => h)
      (fun _ _ _ _ _ h => by simpa using h.2) le_rfl
      (le_trans ?_ (hG (A := A) ((hS1 a).trans hSA) (k := 20) (by omega)))⟩
    have hf := hframed (c := cF) (by omega) hlen
    have := hflag flag
    have := hsmall A
    enc_len [encDelimited_apply] at hlen hf ⊢

/-- A uniform state-size bound gives a common window for the same routine tables, since both
endpoints of every reachable pass are in the bound. -/
def LocalRoutines.toRoutines {α σ : Type} {M : NondeterministicQueryMachine σ}
    {start : α → σ} {enc : α ↪ List Bool} {encS : σ ↪ List Bool} {S : α → ℕ}
    (R : LocalRoutines M start enc encS S) (c : ℕ) (hc : ∀ a choices,
      (encS ((M.withInit (start a)).run (enc a) choices)).length ≤ c * S a) :
    Routines M start enc S :=
  let hreach (a : α) (s : σ) (hs : (M.withInit (start a)).Reachable (enc a) s) :
      (encS s).length ≤ c * S a := by obtain ⟨coins, rfl⟩ := hs; exact hc a coins
  let hscale (a : α) {m : ℕ} (hm : m ≤ (2 * c + 1) * S a) :
      R.c * m ≤ (R.c * (2 * c + 1)) * S a :=
    (Nat.mul_le_mul_left _ hm).trans_eq (by ring)
  { toRoutineTables := R.toRoutineTables
    c := R.c * (2 * c + 1)
    initial_spec := fun a => by
      obtain ⟨t, ht⟩ := R.initial_spec a
      have hlen := hreach a (start a) ((M.withInit (start a)).reachable_init _)
      exact ⟨t, ht.mono le_rfl (hscale a (by nlinarith only [hlen]))⟩
    pass_spec := fun a s hs b flag => by
      obtain ⟨t, ht⟩ := R.pass_spec a s b flag
      have hlen := hreach a s hs
      have hlen' := hreach a (M.step (enc a) s b) (Reachable.step _ (enc a) hs b)
      exact ⟨t, ht.mono le_rfl (hscale a (by nlinarith only [hlen, hlen']))⟩
    final_spec := fun a s hs flag => by
      obtain ⟨t, ht⟩ := R.final_spec a s flag
      have hlen := hreach a s hs
      exact ⟨t, ht.mono le_rfl (hscale a (by nlinarith only [hlen]))⟩ }

/-- Compile local callbacks with a uniform bound on the sizes of reachable states. -/
theorem exists_routines {α σ : Type} {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    (M : NondeterministicQueryMachine σ)
    (hquery : ComputableInSpaceWithOutput M.query encS encNat fun s => (encS s).length)
    (hnext : ComputableInSpaceWithOutput M.next
      (encProd encS encReadChoice) encS
      fun p => (encProd encS encReadChoice p).length)
    (hhalted : ComputableInSpaceWithOutput M.halted encS encBool fun s => (encS s).length)
    (haccept : ComputableInSpaceWithOutput M.accept encS encBool fun s => (encS s).length)
    (start : α → σ) (S : α → ℕ) (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (hstart : ComputableInSpaceWithOutput start enc encS S)
    (hsize : ∃ c, ∀ a choices,
      (encS ((M.withInit (start a)).run (enc a) choices)).length ≤ c * S a) :
    Nonempty (Routines M start enc S) := by
  obtain ⟨R⟩ := M.exists_localRoutines hquery hnext hhalted haccept start S hlog hstart
  obtain ⟨c, hc⟩ := hsize
  exact ⟨R.toRoutines c hc⟩

end Turing.NondeterministicQueryMachine
