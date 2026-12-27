/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Loop
public import CslibFrontier.Computability.WordRAM.Realization.Random

/-!
# Runtime-bounded loops with private coins

`RealizesRand.iterate` realizes a runtime-bounded loop whose body is a memory client with private
coins. The loop is any family `loop d n a` satisfying the iteration equations
`loop d 0 a = pure a` and `loop d (n + 1) a = body (d, a) >>= loop d n`. The client need not be
rewritten into a canonical form: a recursive client such as `link methods (contractTimes n)`
satisfies these equations directly. The native code is the loop of `Realizes.iterateRuntime`
(`loopEmit`) around the body's emitter.

Every body run must satisfy the body's domain, and the body's time and `rand` budgets must stay
within the uniform per-iteration budgets `T` and `R`, at every state that the loop reaches with
positive probability. With `n` iterations the loop then takes `n * (T + 1)` units of time and at
most `n * R` `rand` calls on every path. Its law is the law of the loop's run.

## Main definitions

* `RealizesRand.LoopGood`, `RealizesRand.LoopInv`, `RealizesRand.LoopBodyPost`: shared
  per-iteration budget predicate, loop invariant, and single-iteration postcondition for `loopEmit`.

## Main results

* `RealizesRand.loopBody_law`, `RealizesRand.loop_step_inv`: single-iteration `ExecRandLaw` and
  invariant-restoration lemmas for `loopBody`.
* `RealizesRand.Spec.iterate`, `RealizesRand.iterate`: emitter-level (`loopEmit`) and existential
  runtime-bounded loop realization from one uniform body certificate.

The rule is original infrastructure over the existing native loop and `ExecRandLaw`.
-/

public section

namespace Cslib.WordRAM.Realization

open Cslib.DataStructure

variable {δ σ : Type} {k l : ℕ}

namespace RealizesRand

/-- Per-iteration domain and budget obligation for the next `j` iterations of `loop d₀` starting
from `(a, s)`. -/
@[expose] def LoopGood (loop : δ → ℕ → σ → ProbOracleComp Memory.Op.Result σ)
    (safe : ℕ → δ × σ → Memory.State → Prop) (time calls : δ × σ → Memory.State → ℕ)
    (w : ℕ) (d₀ : δ) (T₀ R₀ j : ℕ) (a : σ) (s : Memory.State) : Prop :=
  ∀ i < j, ∀ b s',
    (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run (loop d₀ i a) s).support →
      safe w (d₀, b) s' ∧ time (d₀, b) s' ≤ T₀ ∧ calls (d₀, b) s' ≤ R₀

/-- Register-and-state invariant carried across the `j` remaining iterations of `loopEmit`. -/
structure LoopInv {r n : ℕ} (input : δ ↪ (Fin k → ℕ)) (output : σ ↪ (Fin l → ℕ))
    (loop : δ → ℕ → σ → ProbOracleComp Memory.Op.Result σ)
    (safe : ℕ → δ × σ → Memory.State → Prop) (time calls : δ × σ → Memory.State → ℕ)
    (frontier : Fin r) (src : Fin (k + l + 1) → Fin r) (tmp : Fin (l + (l + n + 3) + 1) → Fin r)
    (w : ℕ) (d₀ : δ) (T₀ R₀ : ℕ) (x : Data r) (j : ℕ) (a : σ) (s : Memory.State)
    (y : Data r) : Prop where
  /-- All registers and memory cells of `y` fit `w` bits. -/
  bounded : y.Bounded w
  /-- The memory abstraction of `y` equals `s`. -/
  mem_eq : memoryState frontier y = s
  /-- The environment input registers hold `input d₀`. -/
  env_eq : ∀ i : Fin k, y.regs (src ⟨i.val, by omega⟩) = input d₀ i
  /-- The state slots hold `output a`. -/
  state_eq : ∀ i : Fin l, y.regs (tmp (stateSlot i)) = output a i
  /-- The counter slot holds the remaining iteration count `j`. -/
  ctr_eq : y.regs (tmp (counterSlot l n)) = j
  /-- The zero slot holds `0`. -/
  zero_eq : y.regs (tmp (zeroSlot l n)) = 0
  /-- Every reachable state in the next `j` iterations meets `safe` and `(T₀, R₀)`. -/
  good : LoopGood loop safe time calls w d₀ T₀ R₀ j a s
  /-- The remaining `j` iterations are demonically valid from `s`. -/
  valid : (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s (loop d₀ j a)
  /-- Every register outside `frontier` and `tmp` matches the entry state `x`. -/
  frame : ∀ i, i ≠ frontier → (∀ t, tmp t ≠ i) → y.regs i = x.regs i

/-- Postcondition of one `loopBody` iteration before decoding the next loop state from `ν`. -/
def LoopBodyPost {r n : ℕ} (input : δ ↪ (Fin k → ℕ))
    (frontier : Fin r) (src : Fin (k + l + 1) → Fin r) (tmp : Fin (l + (l + n + 3) + 1) → Fin r)
    (w : ℕ) (d₀ : δ) (x : Data r) (j : ℕ) (ν : PMF ((Fin l → ℕ) × Memory.State))
    (y' : Data r) : Prop :=
  y'.Bounded w ∧ (∀ i : Fin k, y'.regs (src ⟨i.val, by omega⟩) = input d₀ i) ∧
    y'.regs (tmp (counterSlot l n)) = j ∧ y'.regs (tmp (zeroSlot l n)) = 0 ∧
    (∀ i, i ≠ frontier → (∀ t, tmp t ≠ i) → y'.regs i = x.regs i) ∧
    ((fun i : Fin l => y'.regs (tmp (stateSlot i))), memoryState frontier y') ∈ ν.support

/-- Unpack one non-final iteration of `LoopInv` and establish `ExecRandLaw` for `loopBody`
(body execution followed by the register-only copy-and-decrement tail). -/
theorem loopBody_law {r n C w j T₀ R₀ : ℕ}
    {input : δ ↪ (Fin k → ℕ)} {output : σ ↪ (Fin l → ℕ)}
    {body : δ × σ → ProbOracleComp Memory.Op.Result σ}
    {loop : δ → ℕ → σ → ProbOracleComp Memory.Op.Result σ}
    (hzero : ∀ d a, loop d 0 a = pure a)
    (hsucc : ∀ d m a, loop d (m + 1) a = body (d, a) >>= loop d m)
    {safe : ℕ → δ × σ → Memory.State → Prop} {time calls : δ × σ → Memory.State → ℕ}
    {emit : ∀ {r : ℕ}, Fin r → (Fin (k + l) → Fin r) → (Fin (l + n + 1) → Fin r) → Code .exact r}
    {frontier : Fin r} {src : Fin (k + l + 1) → Fin r} {tmp : Fin (l + (l + n + 3) + 1) → Fin r}
    (hi : Function.Injective tmp) (hd : ∀ i t, src i ≠ tmp t)
    (hf : ∀ t, tmp t ≠ frontier) (hs : ∀ i, src i ≠ frontier)
    (he : Spec .exact body (appendWords input output) output safe time calls n C emit)
    {d₀ : δ} {a : σ} {s : Memory.State} {x y : Data r}
    (hI : LoopInv input output loop safe time calls frontier src tmp w d₀ T₀ R₀ x (j + 1) a s y) :
    let D := (Memory.spec w).toRandomized.withCoins
    let ν := (D.run (body (d₀, a)) s).map fun (b, s') => (output b, s')
    safe w (d₀, a) s ∧ time (d₀, a) s ≤ T₀ ∧ calls (d₀, a) s ≤ R₀ ∧
      D.toSpec.DemonicValid s (body (d₀, a)) ∧
      (∀ b s', (b, s') ∈ (D.run (body (d₀, a)) s).support →
        D.toSpec.DemonicValid s' (loop d₀ j b)) ∧
      ExecRandLaw w (loopBody emit frontier src tmp) y
        (LoopBodyPost input frontier src tmp w d₀ x j ν)
        (C * (time (d₀, a) s + 1) + (l + 3)) (calls (d₀, a) s + 0)
        (fun v => (fun i : Fin l => v.regs (tmp (stateSlot i)), memoryState frontier v)) ν := by
  intro D ν
  obtain ⟨_, hrun⟩ := loopEmit_instantiate emit he hi hd hf hs
  have hself : (a, s) ∈ (D.run (loop d₀ 0 a) s).support := by
    rw [hzero, RandomizedSpec.run_pure]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  obtain ⟨hsafe₀, htime₀, hcalls₀⟩ := hI.good 0 (Nat.succ_pos j) a s hself
  have hyv := hI.valid
  rw [hsucc] at hyv
  obtain ⟨hvB, hvL⟩ := StateTransitionSpec.DemonicValid.of_bind
    (show D.toSpec.DemonicValid s ((body (d₀, a)).bind (loop d₀ j)) from hyv)
  have hB := ((hrun w (d₀, a) y hI.bounded
    (regs_comp_append_eq_appendWords input output hI.env_eq hI.state_eq)
    (hI.mem_eq ▸ hsafe₀) (hI.mem_eq ▸ hvB)).withBounded hI.bounded).withSupport
  rw [hI.mem_eq] at hB
  let obs : Data r → (Fin l → ℕ) × Memory.State :=
    fun v => (fun i => v.regs (tmp (stateSlot i)), memoryState frontier v)
  have hbody : ExecRandLaw w (loopBody emit frontier src tmp) y
      (LoopBodyPost input frontier src tmp w d₀ x j ν)
      (C * (time (d₀, a) s + 1) + (l + 3)) (calls (d₀, a) s + 0) obs (ν.bind PMF.pure) := by
    refine ExecRandLaw.seq hB fun u ⟨⟨huf, hub⟩, husup⟩ => ?_
    obtain ⟨y', ht, htm, hts, htc, htz, htf⟩ :=
      loopBody_tail frontier tmp hi hf w j hub hI.ctr_eq huf
    have hobs : obs y' =
        ((fun i : Fin l => u.regs (tmp (bodySlot (Fin.castAdd (n + 1) i)))),
          memoryState frontier u) :=
      Prod.ext (funext hts) htm
    rw [← hobs]
    exact ExecRandLaw.of_execWithin ht ⟨ht.bounded hub,
      fun i => (htf _ (hs _) fun _ => (hd _ _).symm).trans (hI.env_eq i), htc,
      htz.trans hI.zero_eq, fun i hif htmp => (htf i hif htmp).trans (hI.frame i hif htmp),
      hobs.symm.subst (motive := (· ∈ ν.support)) husup⟩
  rw [PMF.bind_pure] at hbody
  refine ⟨hsafe₀, htime₀, hcalls₀, hvB, fun b s' hmem => ?_, hbody⟩
  obtain ⟨tr, hrunB⟩ := D.exists_clientRun_of_mem_support hvB hmem
  exact hvL b s' tr hrunB

/-- Decode a supported `LoopBodyPost` outcome back into a supported body outcome `(b, s')` and
`LoopInv` for the remaining `j` iterations. -/
theorem loop_step_inv {r n w j T₀ R₀ : ℕ}
    {input : δ ↪ (Fin k → ℕ)} {output : σ ↪ (Fin l → ℕ)}
    {body : δ × σ → ProbOracleComp Memory.Op.Result σ}
    {loop : δ → ℕ → σ → ProbOracleComp Memory.Op.Result σ}
    (hsucc : ∀ d m a, loop d (m + 1) a = body (d, a) >>= loop d m)
    {safe : ℕ → δ × σ → Memory.State → Prop} {time calls : δ × σ → Memory.State → ℕ}
    {frontier : Fin r} {src : Fin (k + l + 1) → Fin r} {tmp : Fin (l + (l + n + 3) + 1) → Fin r}
    {d₀ : δ} {a : σ} {s : Memory.State} {x y' : Data r}
    (hgood : LoopGood loop safe time calls w d₀ T₀ R₀ (j + 1) a s)
    (hvL : ∀ b s',
      (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run (body (d₀, a)) s).support →
      (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s' (loop d₀ j b))
    (hpost : LoopBodyPost input frontier src tmp w d₀ x j
      (((Memory.spec w).toRandomized.withCoins.run (body (d₀, a)) s).map
        fun (b, s') => (output b, s')) y') :
    ∃ b s',
      (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run (body (d₀, a)) s).support ∧
      LoopInv input output loop safe time calls frontier src tmp w d₀ T₀ R₀ x j b s' y' := by
  obtain ⟨hy'b, hy'e, hy'c, hy'z, hy'Q, hy'sup⟩ := hpost
  obtain ⟨⟨b, s'⟩, hmem, hb⟩ := (PMF.mem_support_map_iff _ _ _).mp hy'sup
  obtain ⟨hbout, hbs⟩ := Prod.mk.inj hb
  refine ⟨b, s', hmem, ⟨hy'b, hbs.symm, hy'e, fun i => (congrFun hbout i).symm, hy'c, hy'z,
    fun i hi b' s'' hmem' => hgood (i + 1) (by omega) b' s'' ?_, hvL b s' hmem, hy'Q⟩⟩
  rw [hsucc, RandomizedSpec.run_bind, PMF.mem_support_bind_iff]
  exact ⟨(b, s'), hmem, hmem'⟩

/-- Emitter-level loop contract: `loopEmit emit` realizes a runtime-bounded loop from a specified
body emitter `emit` satisfying `RealizesRand.Spec`. -/
theorem Spec.iterate (input : δ ↪ (Fin k → ℕ)) (output : σ ↪ (Fin l → ℕ))
    {body : δ × σ → ProbOracleComp Memory.Op.Result σ}
    {loop : δ → ℕ → σ → ProbOracleComp Memory.Op.Result σ}
    (hzero : ∀ d a, loop d 0 a = pure a)
    (hsucc : ∀ d n a, loop d (n + 1) a = body (d, a) >>= loop d n)
    {safe : ℕ → δ × σ → Memory.State → Prop} {time calls : δ × σ → Memory.State → ℕ}
    (T R : (δ × σ) × ℕ → Memory.State → ℕ) {n C : ℕ}
    {emit : ∀ {r : ℕ}, Fin r → (Fin (k + l) → Fin r) → (Fin (l + n + 1) → Fin r) → Code .exact r}
    (he : Spec .exact body (appendWords input output) output safe time calls n C emit) :
    Spec .exact (fun ((d, a), fuel) => loop d fuel a)
      (((appendWords input output).prodMap (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding).trans
        (Fin.appendEquiv (k + l) 1).toEmbedding) output
      (fun w ((d, a), fuel) s => ∀ j < fuel, ∀ b s',
        (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run (loop d j a) s).support →
          safe w (d, b) s' ∧ time (d, b) s' ≤ T ((d, a), fuel) s ∧
            calls (d, b) s' ≤ R ((d, a), fuel) s)
      (fun ((d, a), fuel) s => fuel * (T ((d, a), fuel) s + 1))
      (fun ((d, a), fuel) s => fuel * R ((d, a), fuel) s)
      (l + n + 3) (C + l + 5) (loopEmit emit) := by
  intro r frontier src tmp hi hd hf hs
  let ctr := tmp (counterSlot l n)
  let zero := tmp (zeroSlot l n)
  refine ⟨(loopEmit_instantiate emit he hi hd hf hs).1, ?_⟩
  intro w ⟨⟨d₀, a₀⟩, fuel⟩ x hx hin hsafe hv
  let D := (Memory.spec w).toRandomized.withCoins
  let T₀ := T ((d₀, a₀), fuel) (memoryState frontier x)
  let R₀ := R ((d₀, a₀), fuel) (memoryState frontier x)
  let K := C * (T₀ + 1) + l + 5
  let Q : Data r → Prop := fun y => ∀ i, i ≠ frontier → (∀ j, tmp j ≠ i) → y.regs i = x.regs i
  let obs (y : Data r) := (fun i : Fin l => y.regs (tmp (stateSlot i)), memoryState frontier y)
  let F : σ × Memory.State → (Fin l → ℕ) × Memory.State := fun (b, s) => (output b, s)
  have key : ∀ j a s y,
      LoopInv input output loop safe time calls frontier src tmp w d₀ T₀ R₀ x j a s y →
      ExecRandLaw w (.loop (.lt zero ctr) (loopBody emit frontier src tmp)) y Q (j * K + 2)
        (j * R₀) obs ((D.run (loop d₀ j a) s).map F) := by
    intro j
    induction j with
    | zero =>
      intro a s y hI
      have hexit : ¬(Cond.lt zero ctr).Holds y := fun hc =>
        Nat.not_lt_zero _ (lt_of_lt_of_eq (Cond.holds_lt.mp hc) hI.ctr_eq)
      refine ((ExecRandLaw.loop_exit (body := loopBody emit frontier src tmp) (P := Q) (f := obs)
        hexit hI.frame).mono (fun _ h => h) (by omega)
        (Nat.zero_le _)).congr_law ?_
      rw [hzero, RandomizedSpec.run_pure, PMF.pure_map]
      exact congrArg PMF.pure (Prod.ext (funext hI.state_eq) hI.mem_eq)
    | succ j ih =>
      intro a s y hI
      obtain ⟨-, htime₀, hcalls₀, -, hvL, hbody⟩ := loopBody_law hzero hsucc hi hd hf hs he hI
      have : Nonempty σ := ⟨a⟩
      let κ : (Fin l → ℕ) × Memory.State → PMF ((Fin l → ℕ) × Memory.State) := fun (v, s') =>
        (D.run (loop d₀ j (Function.invFun output v)) s').map F
      have hdecode := fun b => Function.leftInverse_invFun output.injective b
      have hcond : (Cond.lt zero ctr).Holds y := Cond.holds_lt.mpr
        (lt_of_eq_of_lt hI.zero_eq (lt_of_lt_of_eq (Nat.succ_pos j) hI.ctr_eq.symm))
      refine ((ExecRandLaw.loop_iter (κ := κ) (Q := Q) (f := obs) (T₂ := j * K + 2)
        (R₂ := j * R₀) hcond hbody fun y' hpost => ?_).mono (fun _ h => h) ?_ ?_).congr_law ?_
      · obtain ⟨b, s', -, hI'⟩ := loop_step_inv hsucc hI.good hvL hpost
        have hst : (fun i : Fin l => y'.regs (tmp (stateSlot i))) = output b := funext hI'.state_eq
        dsimp only [κ]
        rw [hst, hdecode, hI'.mem_eq]
        exact ih b s' y' hI'
      · dsimp only [K]
        nlinarith [Nat.mul_le_mul_left C (Nat.add_le_add_right htime₀ 1)]
      · nlinarith [Nat.succ_mul j R₀]
      · change ((D.run (body (d₀, a)) s).map F).bind κ = (D.run (loop d₀ (j + 1) a) s).map F
        rw [PMF.bind_map, hsucc, RandomizedSpec.run_bind, PMF.map_bind]
        exact congrArg _ (funext fun ⟨b, s'⟩ => by simp only [Function.comp_apply, κ, F, hdecode])
  obtain ⟨x₁, x₂, z, h₁, h₂, h₃, hzb, hzm, hze, hzs, hzc, hzz, hzf⟩ :=
    loopEmit_entry input output hi hd hf hx hin
  have hloop := ExecRandLaw.seq_det h₁ (ExecRandLaw.seq_det h₂ (ExecRandLaw.seq_det h₃
    (key fuel a₀ (memoryState frontier x) z ⟨hzb, hzm, hze, hzs, hzc, hzz, hsafe, hv, hzf⟩)))
  refine hloop.mono (fun _ h => h) ?_ le_rfl
  change l + 1 + (1 + (1 + (fuel * (C * (T₀ + 1) + l + 5) + 2))) ≤
    (C + l + 5) * (fuel * (T₀ + 1) + 1)
  nlinarith [Nat.zero_le (fuel * T₀ * (l + 5))]

/-- **Loops.** One uniform body certificate realizes a runtime-bounded loop, given by its
iteration equations. The visible domain asks for the body's domain and per-iteration budgets at
every supported state reached after fewer than `fuel` iterations. -/
theorem iterate (input : δ ↪ (Fin k → ℕ)) (output : σ ↪ (Fin l → ℕ))
    {body : δ × σ → ProbOracleComp Memory.Op.Result σ}
    {loop : δ → ℕ → σ → ProbOracleComp Memory.Op.Result σ}
    (hzero : ∀ d a, loop d 0 a = pure a)
    (hsucc : ∀ d n a, loop d (n + 1) a = body (d, a) >>= loop d n)
    {safe : ℕ → δ × σ → Memory.State → Prop} {time calls : δ × σ → Memory.State → ℕ}
    (T R : (δ × σ) × ℕ → Memory.State → ℕ)
    (h : RealizesRand .exact body (appendWords input output) output safe time calls) :
    RealizesRand .exact (fun ((d, a), fuel) => loop d fuel a)
      (((appendWords input output).prodMap (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding).trans
        (Fin.appendEquiv (k + l) 1).toEmbedding) output
      (fun w ((d, a), fuel) s => ∀ j < fuel, ∀ b s',
        (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run (loop d j a) s).support →
          safe w (d, b) s' ∧ time (d, b) s' ≤ T ((d, a), fuel) s ∧
            calls (d, b) s' ≤ R ((d, a), fuel) s)
      (fun ((d, a), fuel) s => fuel * (T ((d, a), fuel) s + 1))
      (fun ((d, a), fuel) s => fuel * R ((d, a), fuel) s) :=
  let ⟨_, _, _, he⟩ := h
  ⟨_, _, _, Spec.iterate input output hzero hsucc T R he⟩

end RealizesRand

end Cslib.WordRAM.Realization
