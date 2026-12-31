/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.TapePacket.Descriptors
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.TapePacket.Evaluator
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.TapePacket.Capacity
import CslibFrontier.Foundations.Data.Nat.CeilDiv

/-!
# Simulating a clocked tape machine by guarded register operations

For a fixed machine and clock the same register program works for every initial control
and every initial tape. It returns the control and head coordinates, and answers single
queries to the final tapes. Out-of-box queries (`∃ l, T < (x l).natAbs`) short-circuit
directly to the initial tape without touching the call stack.

The measured quantity `Program.cost` is homogeneously in bits: it sums the explicit binary
bank size `3 * P.digits * P.width` and the stack bit allowance `P.credit`, where each
suspended call frame reserves `P.callBits` bits and each suspended packet-fetch frame
additionally reserves `P.fetchBits` bits. `Program.stateEncoding` injects the full register
bank together with the maximum concurrent stack state into `Fin P.cost → Bool`.

This is an intermediate abstract register-evaluator step: local table lookup and field
arithmetic have denotational semantics here, leaving their uniform implementation and the
visited-work-tape bound of a native `DSPACE` decider open.

## Main definitions

* `Program` packages the schedule parameters, field modulus, and register kernel independently
  of all initial inputs, with `Program.bankEncoding` flattening the three field registers into
  `3 * digits * width` bits and `Program.stateEncoding` flattening the bank together with
  `Program.StackState` into `Program.cost` bits.
* `Program.executeWith` and `Program.execute` are exposed wrappers around `Kernel.simulate`.

## Main results

* `Program.execute_eq` proves exact simulation of `Heads.unbounded` at budget `Program.credit`
  whenever `Program.source` matches `Heads.bounded`.
* `Program.executeWith_tape_of_lt_callBits` proves that insufficient stack credit (below
  `Program.callBits`, including `0`) causes `Kernel.reserve` to skip in-box cell queries and
  return `false`.
* `Program.executeWith_tape_of_outside_box` proves that out-of-box queries short-circuit directly
  to the initial tape for every credit allowance.
* `Heads.exists_abstractRegisterSimulation` chooses integral parameters and a prime field, and
  proves exact abstract register simulation with an integer power bound on the homogeneous bit
  cost `Program.cost`.
-/

public section

namespace Cslib.TapePacket

/-- Controller for the clock box, using a translated nonnegative coordinate per axis. -/
abbrev BoxControl (ι Q : Type*) (d T : ℕ) := Controller ι d Q (Fin (2 * T + 1))

/-- The data of a guarded simulation. The program contains no tape input, computed
histories or cell values. The machine is part of the register kernel. -/
structure Program (ι Q : Type*) (d T w : ℕ) where
  /-- Cube side, also the number of steps per chunk. -/
  side : ℕ
  /-- Target number of steps per round, rounded up to whole chunks. -/
  quota : ℕ
  /-- Number of replies in a full epoch. -/
  length : ℕ
  /-- Digits per register. -/
  digits : ℕ
  /-- Width of each field element in the register bank. -/
  width : ℕ
  /-- Common field modulus. -/
  modulus : ℕ
  /-- The modulus defines a field. -/
  prime : Fact modulus.Prime
  /-- Every residue has a fixed-width binary representation. -/
  fits : modulus ≤ 2 ^ width
  /-- Only positive chunk sizes are used. -/
  positive : 0 < side
  /-- There is at least one full chunk per untruncated round. -/
  chunk : side ≤ quota
  /-- There is at least one full quota per untruncated epoch. -/
  round : quota ≤ length
  /-- Every epoch length stays within `2 * T`, keeping chunk sides and round quotas at most
  `2 * T` so speculative packet addresses stay in `[-7 * T, 7 * T]^d` when head positions lie
  in `[-T, T]^d`. -/
  bound : length ≤ 2 * T
  /-- The common kernel for the entire run. -/
  kernel : letI := prime
           Kernel ι (BoxControl ι Q d T) (ZMod modulus) d length
             (quota ⌈/⌉ side) side w digits (digits * (2 ^ w - 1) + 1)

variable {ι Q : Type*} {d T w : ℕ}

namespace Program

variable (P : Program ι Q d T w)

/-- Bit width charged for one optional suspended `CallFrame`, covering the frame tag,
both outer and inner masking-layer node indices and field coefficients, destination digit,
optional tape index, and bounded coordinate in `[-7 * T, 7 * T]^d`. -/
@[expose] def callBits [Fintype ι] : ℕ :=
  4 + 4 * P.width + Nat.clog 2 P.digits + Nat.clog 2 (Fintype.card ι) +
    d * Nat.clog 2 (14 * T + 1)

/-- Additional bit width charged for one optional suspended `FetchFrame`, covering the
packet slot index, guessed controller state, box coordinates, and chunk-walk trits. -/
@[expose] def fetchBits [Fintype ι] [Fintype Q] : ℕ :=
  1 + P.width + Nat.clog 2 (Fintype.card Q) +
    d * Fintype.card ι * Nat.clog 2 (2 * T + 1) +
    2 * (d * Fintype.card ι) * (P.quota ⌈/⌉ P.side)

/-- Stack bit allowance covering up to `E * (R + 1)` concurrent suspended call frames and
up to `E` concurrent suspended packet-fetch frames, homogeneously in bits. -/
@[expose] def credit [Fintype ι] [Fintype Q] : ℕ :=
  let E := T ⌈/⌉ P.length
  let R := P.length ⌈/⌉ P.quota
  E * (R + 1) * P.callBits + E * P.fetchBits

/-- Total bit budget for the three field registers together with the guarded call stack. -/
@[expose] def cost [Fintype ι] [Fintype Q] : ℕ := 3 * P.digits * P.width + P.credit

/-- Binary storage of all three registers with no loss of information. -/
@[expose] def bankEncoding :
    Bank (ZMod P.modulus) P.digits ↪ (Fin (3 * P.digits * P.width) → Bool) :=
  letI := P.prime
  Bank.bits P.fits

/-- Maximum concurrent stack state for a run of `P` across `T ⌈/⌉ P.length` epochs and
`P.length ⌈/⌉ P.quota` rounds per epoch. Its `CallFrame.coord` field encodes coordinates in
`[-7 * T, 7 * T]^d`; when `P.source = M.bounded T` (so every controller position satisfies
`(P.source.pos c i l).natAbs ≤ T`), `P.bound` (`P.side ≤ P.quota ≤ P.length ≤ 2 * T`) and
`Cslib.TapePacket.address_le` guarantee no speculative packet address exceeds
`[-7 * T, 7 * T]^d`. -/
abbrev StackState :=
  StackConfig ι (BoxControl ι Q d T) (ZMod P.modulus) d T
    (P.quota ⌈/⌉ P.side) P.side P.digits (P.digits * (2 ^ w - 1) + 1)
    (T ⌈/⌉ P.length) (P.length ⌈/⌉ P.quota)

private theorem nodes_le_modulus : P.digits * (2 ^ w - 1) + 1 ≤ P.modulus := by
  let := P.prime
  have hcard := Fintype.card_le_of_injective P.kernel.nodes P.kernel.nodes.injective
  rw [Fintype.card_fin, Fintype.card_units, ZMod.card] at hcard
  omega

private theorem slots_card_le_width [Fintype ι] :
    Fintype.card (Slots ι d (P.quota ⌈/⌉ P.side) P.side) ≤ 2 ^ P.width := by
  let := P.prime
  have hcard : Fintype.card (Slots ι d (P.quota ⌈/⌉ P.side) P.side) ≤ P.digits * w := by
    refine (Fintype.card_le_of_injective P.kernel.slot P.kernel.slot.injective).trans_eq ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hw : w ≤ 2 ^ w - 1 := by
    have := Nat.lt_two_pow_self (n := w)
    omega
  exact hcard.trans ((Nat.mul_le_mul_left _ hw).trans (by
    have := P.nodes_le_modulus.trans P.fits
    omega))

private theorem callFrame_card_le [Fintype ι] :
    letI := P.prime
    Fintype.card (Option (CallFrame ι (ZMod P.modulus) d T P.digits
      (P.digits * (2 ^ w - 1) + 1))) ≤ 2 ^ P.callBits := by
  let := P.prime
  have hk : P.digits * (2 ^ w - 1) + 1 ≤ 2 ^ P.width := P.nodes_le_modulus.trans P.fits
  have hF : Fintype.card (ZMod P.modulus) ≤ 2 ^ P.width := by
    rw [ZMod.card]
    exact P.fits
  have hm : P.digits ≤ 2 ^ Nat.clog 2 P.digits := Nat.le_pow_clog (by decide : 1 < 2) _
  have hι : Fintype.card ι + 1 ≤ 2 ^ (Nat.clog 2 (Fintype.card ι) + 1) := by
    have h1 := Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card ι)
    have h2 := Nat.one_le_two_pow (n := Nat.clog 2 (Fintype.card ι))
    rw [Nat.pow_succ]
    omega
  have hx : (14 * T + 1) ^ d ≤ 2 ^ (d * Nat.clog 2 (14 * T + 1)) :=
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) d).trans_eq
      (by rw [← Nat.pow_mul, Nat.mul_comm])
  let e := 3 + 4 * P.width + Nat.clog 2 P.digits + Nat.clog 2 (Fintype.card ι) +
    d * Nat.clog 2 (14 * T + 1)
  have hprod : Fintype.card (CallFrame ι (ZMod P.modulus) d T P.digits
      (P.digits * (2 ^ w - 1) + 1)) ≤ 2 ^ e := by
    rw [CallFrame.card]
    refine (Nat.mul_le_mul (show 4 ≤ 2 ^ 2 by decide) (Nat.mul_le_mul hk (Nat.mul_le_mul hF
      (Nat.mul_le_mul hk (Nat.mul_le_mul hF (Nat.mul_le_mul hι (Nat.mul_le_mul hx hm))))))).trans ?_
    simp only [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Fintype.card_option]
  have hpos := Nat.one_le_two_pow (n := e)
  have he1 : e + 1 = P.callBits := by
    unfold callBits
    omega
  rw [← he1, Nat.pow_succ]
  omega

private theorem fetchFrame_card_le [Fintype ι] [Fintype Q] :
    Fintype.card (Option (FetchFrame ι (BoxControl ι Q d T) d (P.quota ⌈/⌉ P.side) P.side)) ≤
      2 ^ P.fetchBits := by
  classical
  let e := P.width + Nat.clog 2 (Fintype.card Q) + d * Fintype.card ι * Nat.clog 2 (2 * T + 1) +
    2 * (d * Fintype.card ι) * (P.quota ⌈/⌉ P.side)
  have hcand : Fintype.card (Candidates ι (BoxControl ι Q d T) d (P.quota ⌈/⌉ P.side)) ≤
      2 ^ (Nat.clog 2 (Fintype.card Q) + d * Fintype.card ι * Nat.clog 2 (2 * T + 1) +
        2 * (d * Fintype.card ι) * (P.quota ⌈/⌉ P.side)) := by
    simp only [Candidates, BoxControl, Fintype.card_prod, Controller.card, Fintype.card_fun,
      Fintype.card_fin]
    rw [← Nat.pow_mul 3, ← Nat.pow_mul 3]
    have hq := Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card Q)
    have hx := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (2 * T + 1))
      (d * Fintype.card ι)
    have ht := Nat.pow_le_pow_left (show 3 ≤ 2 ^ 2 by decide)
      (d * Fintype.card ι * (P.quota ⌈/⌉ P.side))
    refine (Nat.mul_le_mul (Nat.mul_le_mul hq hx) ht).trans ?_
    rw [← Nat.pow_mul 2, ← Nat.pow_mul 2, ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by
      rw [Nat.mul_comm (Nat.clog 2 (2 * T + 1)), ← Nat.mul_assoc 2])
  have hprod : Fintype.card (FetchFrame ι (BoxControl ι Q d T) d (P.quota ⌈/⌉ P.side) P.side) ≤
      2 ^ e := by
    rw [FetchFrame.card]
    refine (Nat.mul_le_mul hcand P.slots_card_le_width).trans ?_
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Fintype.card_option]
  have hpos := Nat.one_le_two_pow (n := e)
  have he1 : e + 1 = P.fetchBits := by
    unfold fetchBits
    omega
  rw [← he1, Nat.pow_succ]
  omega

/-- Lossless binary encoding of the three field registers together with the maximum
concurrent stack of suspended call and packet-fetch frames, in exactly `P.cost` bits.
When `P.source = M.bounded T` (so every head position satisfies `(P.source.pos c i l).natAbs ≤ T`),
`P.bound` and `Cslib.TapePacket.address_le` ensure every speculative packet query stays within
the `[-7 * T, 7 * T]^d` coordinate range represented by `P.StackState`. -/
noncomputable def stateEncoding [Fintype ι] [Fintype Q] :
    Bank (ZMod P.modulus) P.digits × P.StackState ↪ (Fin P.cost → Bool) :=
  open Classical in
  letI := P.prime
  let stackEmb : P.StackState ↪ (Fin P.credit → Bool) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact StackConfig.card_le P.callFrame_card_le P.fetchFrame_card_le le_rfl))
  (P.bankEncoding.prodMap stackEmb).trans <|
    (Equiv.sumArrowEquivProdArrow (Fin (3 * P.digits * P.width)) (Fin P.credit)
      Bool).symm.toEmbedding.trans <|
      (Equiv.piCongrLeft' (fun _ => Bool) finSumFinEquiv).toEmbedding

/-- The finite controller whose transition table the program replays. -/
@[expose] def source : Machine ι d (BoxControl ι Q d T) :=
  letI := P.prime
  P.kernel.machine

private theorem unbounded_tape_of_outside_box (M : Heads ι d Q) (q : Q)
    (x : ι → (Fin d → ℤ) → Bool) (t : ℕ) :
    (∀ i l, ((M.unbounded.step^[t] ⟨⟨q, fun _ _ => 0⟩, x⟩).state.head i l).natAbs ≤ t) ∧
      ∀ i a, (¬ ∀ l, (a l).natAbs ≤ t) →
        (M.unbounded.step^[t] ⟨⟨q, fun _ _ => 0⟩, x⟩).tape i a = x i a := by
  induction t with
  | zero =>
    refine ⟨fun _ _ => by simp, fun _ _ _ => rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    set st := M.unbounded.step^[t] ⟨⟨q, fun _ _ => 0⟩, x⟩
    refine ⟨fun i l => ?_, fun i a ha => ?_⟩
    · have h1 := ih.1 i l
      have h2 := (M.move st.state.control (fun j => st.tape j (st.state.head j)) i l).isLt
      dsimp only [Machine.step, Heads.unbounded]
      omega
    · have hne : a ≠ st.state.head i := by
        intro heq
        apply ha
        intro l
        rw [heq]
        exact (ih.1 i l).trans (Nat.le_succ t)
      have ha' : ¬ ∀ l, (a l).natAbs ≤ t := by
        intro hle
        exact ha fun l => (hle l).trans (Nat.le_succ t)
      dsimp only [Machine.step, Heads.unbounded]
      rw [ite_eq_right hne]
      exact ih.2 i a ha'

variable [Fintype ι] [Fintype Q]

/-- Evaluate the initial control and the read-only source of initial symbols under an
explicit stack bit budget `u`. -/
@[expose] noncomputable def executeWith (u : ℕ) (q : Q) (x : ι → (Fin d → ℤ) → Bool) :
    Snapshot ι d (Controller ι d Q ℤ) :=
  open Classical in
  letI := P.prime
  let a := P.kernel.simulate P.callBits P.fetchBits (P.length ⌈/⌉ P.quota) T
    (T ⌈/⌉ P.length) u ⟨Controller.initial T q, x⟩
  ⟨a.state.decode, a.tape⟩

/-- Evaluate the initial control and the read-only source of initial symbols with the
program's allocated stack credit `P.credit`. -/
@[expose] noncomputable def execute (q : Q) (x : ι → (Fin d → ℤ) → Bool) :
    Snapshot ι d (Controller ι d Q ℤ) :=
  P.executeWith P.credit q x

/-- For every layout with the requested machine, the concrete bit budget `P.credit` is high
enough for both final queries, including when a quota or the last epoch overshoots the clock. -/
theorem execute_eq (M : Heads ι d Q) (h : P.source = M.bounded T)
    (q : Q) (x : ι → (Fin d → ℤ) → Bool) :
    P.execute q x = M.unbounded.step^[T] ⟨⟨q, fun _ _ => 0⟩, x⟩ := by
  classical
  let := P.prime
  change P.kernel.machine = M.bounded T at h
  have hq := P.positive.trans_le P.chunk
  have hL := hq.trans_le P.round
  have hr : P.length ≤ P.length ⌈/⌉ P.quota * (P.quota ⌈/⌉ P.side * P.side) :=
    (Nat.le_ceilDiv_mul hq).trans (Nat.mul_le_mul_left _ (Nat.le_ceilDiv_mul P.positive))
  have hout : ∀ i a, (¬ ∀ l, (a l).natAbs ≤ T) →
      (P.kernel.machine.step^[T] ⟨Controller.initial T q, x⟩).tape i a = x i a := by
    intro i a ha
    rw [h]
    have hrun := congrArg (fun s => s.tape i a) (M.run_bounded T q x)
    dsimp only at hrun
    rw [hrun]
    exact (unbounded_tape_of_outside_box M q x T).2 i a ha
  unfold execute executeWith
  dsimp only
  rw [P.kernel.simulate_eq P.callBits P.fetchBits _ T _ P.credit _ hout
    ((min_le_right T P.length).trans hr) (Nat.le_ceilDiv_mul hL) le_rfl, h]
  exact M.run_bounded T q x

/-- When the supplied stack credit is below `P.callBits` (for instance `u = 0`), every in-box
cell query is skipped by `Kernel.reserve` and evaluates to `false`. -/
theorem executeWith_tape_of_lt_callBits (u : ℕ) (q : Q) (x : ι → (Fin d → ℤ) → Bool)
    (i : ι) (a : Fin d → ℤ) (hu : u < P.callBits)
    (ha : ∀ l, (a l).natAbs ≤ T) :
    (P.executeWith u q x).tape i a = false := by
  classical
  let := P.prime
  have hL : 0 < P.length := P.positive.trans_le (P.chunk.trans P.round)
  have hT : 0 < T := by
    have := P.bound
    omega
  have hE : 0 < T ⌈/⌉ P.length := by
    have hmul := Nat.le_ceilDiv_mul (a := T) hL
    by_contra hz
    have hzero : T ⌈/⌉ P.length = 0 := by omega
    rw [hzero, Nat.zero_mul] at hmul
    omega
  exact P.kernel.simulate_tape_of_lt_callCost P.callBits P.fetchBits
    (P.length ⌈/⌉ P.quota) T (T ⌈/⌉ P.length) u ⟨Controller.initial T q, x⟩ i a hE hu ha

/-- Any cell query outside `[-T, T]^d` short-circuits directly to the initial tape `x i a`
for every budget `u` (including `u = 0`), without entering the recursive call stack. -/
theorem executeWith_tape_of_outside_box (u : ℕ) (q : Q) (x : ι → (Fin d → ℤ) → Bool)
    (i : ι) (a : Fin d → ℤ) (ha : ∃ l, T < (a l).natAbs) :
    (P.executeWith u q x).tape i a = x i a := by
  classical
  let := P.prime
  exact P.kernel.simulate_tape_of_outside_box P.callBits P.fetchBits
    (P.length ⌈/⌉ P.quota) T (T ⌈/⌉ P.length) u ⟨Controller.initial T q, x⟩ i a ha

end Program

private theorem credit_le [Fintype ι] [Fintype Q] (P : Program ι Q d T w)
    (hT : T < 2 ^ w) (ha : Fintype.card ι ≤ 2 ^ w)
    (hs : Fintype.card Q ≤ 2 ^ w) (hv : P.width ≤ (11 + 4 * d) * w) (z M : ℕ) :
    P.credit ≤ (60 + 25 * d + 2 * (d * Fintype.card ι)) *
      mixedCost d T 0 w P.side P.quota P.length z M := by
  let := P.prime
  have hw : 0 < w := P.kernel.single.2.pos
  have h2 : 2 ≤ 2 ^ w := Nat.le_self_pow hw.ne' 2
  have hle := P.nodes_le_modulus.trans P.fits
  have hd_clog : Nat.clog 2 P.digits ≤ P.width := Nat.clog_le_of_le_pow
    ((Nat.le_mul_of_pos_right P.digits (by omega : 0 < 2 ^ w - 1)).trans (by omega))
  have ha_clog := Nat.clog_le_of_le_pow ha
  have hs_clog := Nat.clog_le_of_le_pow hs
  have hx_clog := Nat.clog_le_of_le_pow (signed_coordinate_le hT)
  have h14_clog : Nat.clog 2 (14 * T + 1) ≤ 5 * w := (Nat.clog_le_of_le_pow
    ((Nat.pow_add 2 w 4).symm ▸ (by omega : 14 * T + 1 ≤ 2 ^ w * 2 ^ 4))).trans (by omega)
  let K := 60 + 25 * d + 2 * (d * Fintype.card ι)
  have hcall : P.callBits ≤ K * w := by
    have := Nat.mul_le_mul_left d h14_clog
    have := Nat.mul_le_mul_left 5 hv
    have := Nat.mul_le_mul_right w (show 60 + 25 * d ≤ K by omega)
    grind only [Program.callBits]
  have hfetch : P.fetchBits ≤ K * (w + P.quota ⌈/⌉ P.side + z) := by
    have := Nat.mul_le_mul_left (d * Fintype.card ι) hx_clog
    have := Nat.mul_le_mul_right w (show 13 + 4 * d + 2 * (d * Fintype.card ι) ≤ K by omega)
    have := Nat.mul_le_mul_right (P.quota ⌈/⌉ P.side) (show 2 * (d * Fintype.card ι) ≤ K by omega)
    grind only [Program.fetchBits]
  have hE : T ⌈/⌉ P.length ≤ 1 + T ⌈/⌉ P.length + 0 ⌈/⌉ M := by omega
  have hR : P.length ⌈/⌉ P.quota + 1 ≤ 1 + P.length ⌈/⌉ P.quota + M ⌈/⌉ z := by omega
  have h1 := (Nat.mul_le_mul (Nat.mul_le_mul hE hR) hcall).trans_eq
    (by rw [← Nat.mul_assoc, Nat.mul_comm _ K, Nat.mul_assoc K])
  have h2' := (Nat.mul_le_mul hE hfetch).trans_eq
    (by rw [← Nat.mul_assoc, Nat.mul_comm _ K, Nat.mul_assoc K])
  simp only [Program.credit, mixedCost]
  exact ((Nat.add_le_add h1 h2').trans_eq (Nat.mul_add K _ _).symm).trans
    (Nat.mul_le_mul_left K (by omega))

private theorem cost_pow_le {B A W : ℕ} (hd : 0 < d) (hb : B ≤ A * W)
    (hs : W ^ (3 * d - 1) ≤ (4 * (6 ^ d + 25)) ^ (3 * d - 1) * T ^ (2 * d - 1) * w ^ d ∨
      W ^ 3 ≤ (4 * (6 ^ d + 25)) ^ 3 * T * 0 * w) :
    B ^ (3 * d - 1) ≤ (A * (4 * (6 ^ d + 25))) ^ (3 * d - 1) * T ^ (2 * d - 1) * w ^ d := by
  have h : W ^ (3 * d - 1) ≤ (4 * (6 ^ d + 25)) ^ (3 * d - 1) * T ^ (2 * d - 1) * w ^ d := by
    rcases hs with hs | hs
    · exact hs
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.le_zero, Nat.pow_eq_zero] at hs
    rw [hs.1, Nat.zero_pow (by omega)]
    exact Nat.zero_le _
  refine (Nat.pow_le_pow_left hb _).trans ?_
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_assoc _ _ (T ^ _), Nat.mul_assoc _ _ (w ^ _)]
  exact Nat.mul_le_mul_left _ h

/-- Factor in the integer bit-cost bound, depending only on the fixed number of tapes and
dimension. The first summand pays for all three packed registers; the second pays for the
bit-accurate suspended call and packet-fetch stack frames. -/
@[expose] def simulationFactor (a d : ℕ) : ℕ :=
  (3 * (11 + 4 * d) * (4 + 2 * (d * a) + a) + (60 + 25 * d + 2 * (d * a))) *
    (4 * (6 ^ d + 25))

/-- Intermediate abstract register-evaluator simulation step (leaving uniform local lookup
and native `MultiTapeTM`/`DSPACE` lowering open): a single program for the clock and
transition table works for all initial states and tapes. The bound is on the homogeneous
bit cost `P.cost` covering both the three-register binary bank and every suspended call
and packet-fetch frame (witnessed by `P.stateEncoding`). At dimension two its fifth power
is at most a fixed constant times `T ^ 3 * w ^ 2`. -/
theorem Heads.exists_abstractRegisterSimulation [Fintype ι] [DecidableEq ι] [Fintype Q]
    (M : Heads ι d Q) (hd : 0 < d) (hw : 0 < w) (hwT : w ≤ T) (hT : T < 2 ^ w)
    (ha : Fintype.card ι ≤ 2 ^ w) (hs : Fintype.card Q ≤ 2 ^ w) :
    ∃ P : Program ι Q d T w, P.source = M.bounded T ∧ P.length ≤ 2 * T ∧
      P.width ≤ (11 + 4 * d) * w ∧
      Fintype.card (Slots ι d (P.quota ⌈/⌉ P.side) P.side) ≤ 2 ^ P.width ∧
      Fintype.card (Candidates ι (BoxControl ι Q d T) d (P.quota ⌈/⌉ P.side)) ≤
        2 ^ ((1 + 2 * (d * Fintype.card ι)) * (w + P.quota ⌈/⌉ P.side)) ∧
      P.cost ^ (3 * d - 1) ≤
        simulationFactor (Fintype.card ι) d ^ (3 * d - 1) * T ^ (2 * d - 1) * w ^ d ∧
      ∀ q x, P.execute q x = M.unbounded.step^[T] ⟨⟨q, fun _ _ => 0⟩, x⟩ := by
  obtain ⟨b, q, L, z, N, hb, hbq, hql, hlt, _, _, hpow⟩ :=
    exists_mixed_budget hd hw hwT (Nat.zero_le T)
  obtain ⟨m, v, hm, hhist, hslot, hmod, hv, hbank⟩ :=
    exists_capacity (z := z) (M := N) hT ha hs hb (hbq.trans hql) hql hlt
  obtain ⟨p, hp, hgrid, hsize, ⟨α⟩⟩ := exists_prime_nodes m w
  let : Fact p.Prime := hp
  have hc : Fintype.card (History ι (BoxControl ι Q d T) L) ≤
      Fintype.card (Fin m → Fin w → Bool) := by
    refine (History.card_le _ _ _).trans ?_
    unfold BoxControl
    rw [Controller.card, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← Nat.pow_mul, Nat.mul_comm w m]
    exact hhist
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le hc
  have hi : Fintype.card (Slots ι d (q ⌈/⌉ b) b) ≤ Fintype.card (Fin m × Fin w) := by
    rw [Slots.card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hslot
  obtain ⟨slot⟩ := Function.Embedding.nonempty_of_card_le hi
  let P : Program ι Q d T w :=
    ⟨b, q, L, m, v, p, hp, hsize.trans hmod, hb, hbq, hql, hlt,
      ⟨M.bounded T, Layout.prime hgrid, α, Nat.lt_succ_self _, enc, slot, ⟨0, hm⟩, ⟨0, hw⟩⟩⟩
  refine ⟨P, rfl, hlt, hv, Slots.card_le hslot hmod, Candidates.card_le hT hs,
    ?_, P.execute_eq M rfl⟩
  unfold simulationFactor
  refine cost_pow_le hd ?_ hpow
  rw [Nat.add_mul]
  exact Nat.add_le_add hbank (credit_le P hT ha hs hv z N)

-- Positive execution witness, failing-guard witness (`u = 0 < P.callBits <= P.credit`),
-- out-of-box short-circuit witness (`|x 0| = 2^100 > 1`), and full-state bit encoding
-- witness at `d = 1, T = 1, w = 1`.
private example :
    let M : Heads Unit 1 Unit :=
      ⟨fun _ _ => (), fun _ _ _ => true, fun _ _ _ _ => 2⟩
    let farTape : Unit → (Fin 1 → ℤ) → Bool := fun _ p => decide (p 0 = (2 : ℤ) ^ 100)
    ∃ P : Program Unit Unit 1 1 1,
      (P.execute () (fun _ _ => false)).tape () (fun _ => 0) = true ∧
      (P.execute () (fun _ _ => false)).state.head () 0 = 1 ∧
      (P.executeWith 0 () (fun _ _ => false)).tape () (fun _ => 0) = false ∧
      P.executeWith 0 () (fun _ _ => false) ≠
        M.unbounded.step^[1] ⟨⟨(), fun _ _ => 0⟩, fun _ _ => false⟩ ∧
      (P.executeWith 0 () farTape).tape () (fun _ => (2 : ℤ) ^ 100) = true ∧
      (P.execute () farTape).tape () (fun _ => (2 : ℤ) ^ 100) = true ∧
      Nonempty (Bank (ZMod P.modulus) P.digits × P.StackState ↪ (Fin P.cost → Bool)) := by
  let M : Heads Unit 1 Unit :=
    ⟨fun _ _ => (), fun _ _ _ => true, fun _ _ _ _ => 2⟩
  let farTape : Unit → (Fin 1 → ℤ) → Bool := fun _ p => decide (p 0 = (2 : ℤ) ^ 100)
  obtain ⟨P, -, -, -, -, -, -, hexec⟩ :=
    M.exists_abstractRegisterSimulation (w := 1) (T := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hposExec : (P.execute () (fun _ _ => false)).tape () (fun _ => 0) = true := by
    rw [hexec]
    decide
  have hhead : (P.execute () (fun _ _ => false)).state.head () 0 = 1 := by
    rw [hexec]
    decide
  have hfail : (P.executeWith 0 () (fun _ _ => false)).tape () (fun _ => 0) = false :=
    P.executeWith_tape_of_lt_callBits 0 () (fun _ _ => false) () (fun _ => 0)
      (by
        unfold Program.callBits
        omega) (fun _ => by decide)
  have hneq : P.executeWith 0 () (fun _ _ => false) ≠
      M.unbounded.step^[1] ⟨⟨(), fun _ _ => 0⟩, fun _ _ => false⟩ := by
    intro h
    have hbit := congrArg (fun s => s.tape () (fun _ => 0)) h
    rw [hfail, ← hexec, hposExec] at hbit
    exact Bool.false_ne_true hbit
  have hgt : (1 : ℕ) < ((2 : ℤ) ^ 100).natAbs := by decide
  have hfar0 : (P.executeWith 0 () farTape).tape () (fun _ => (2 : ℤ) ^ 100) = true := by
    rw [P.executeWith_tape_of_outside_box 0 () farTape () (fun _ => (2 : ℤ) ^ 100) ⟨0, hgt⟩]
    simp [farTape]
  have hfar1 : (P.execute () farTape).tape () (fun _ => (2 : ℤ) ^ 100) = true := by
    rw [Program.execute,
      P.executeWith_tape_of_outside_box P.credit () farTape () (fun _ => (2 : ℤ) ^ 100) ⟨0, hgt⟩]
    simp [farTape]
  exact ⟨P, hposExec, hhead, hfail, hneq, hfar0, hfar1, ⟨P.stateEncoding⟩⟩

end Cslib.TapePacket
