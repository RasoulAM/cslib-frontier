/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.TapePacket.Round
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.TapePacket.Budget

/-!
# Recursive simulation with a limited stack of calls

This original evaluator for writable tapes uses three registers and an explicitly parameterized
call-stack bit budget. At epoch zero it queries the initial tape. Later epochs reconstruct only
the cell currently being requested. External queries outside `[-T, T]^d` short-circuit directly
to the initial tape without touching the call stack. `Cslib.TapePacket.address_le` bounds internal
speculative packet addresses in `[-7 * T, 7 * T]^d` (matching `CallFrame.coord`) whenever
`b ≤ 2 * T`, `q ≤ 2 * T`, and `∀ q i l, (C.machine.pos q i l).natAbs ≤ T`.

Each suspended non-fetch recursive call reserves `callCost` bits and each suspended packet-fetch
call additionally reserves `fetchCost` bits. The guard `Kernel.reserve` skips any call whose
remaining credit is below its charge, leaving the register bank unchanged. `Kernel.simulate` and
`Kernel.simulate_eq` are parametric in `[Field F]`, `(callCost, fetchCost)`, and `C.machine.pos`;
`StackConfig.card_le` enforces finite-field (`[Fintype F]`) frame bit widths for `CallFrame` and
`FetchFrame`, and `Simulation.lean` grounds them in `ZMod P.modulus`, `Program.callBits`, and
`Program.fetchBits`. All definitions in the guarded evaluator are exposed so downstream importers
can inspect the recursion and observe budget exhaustion directly without `import all`.

These are semantics of register operations with guarded recursive calls. The cost of implementing
the local finite table lookups and field operations on a binary multitape machine is separate.

## Main definitions

* `CallFrame`, `FetchFrame`, and `StackConfig` record the finite data held in suspended call and
  packet-fetch frames, with coordinates bounded in `[-7 * T, 7 * T]^d` (`Fin (14 * T + 1)`).
* `Kernel.reserve`, `Kernel.history`, `Kernel.advance`, `Kernel.epochs`, and `Kernel.simulate`
  define the exposed credit-guarded three-register evaluator.

## Main results

* `StackConfig.card_le` bounds the number of reachable concurrent stack configurations by `2 ^ u`
  whenever the per-call and per-fetch bit charges cover optional `CallFrame` and `FetchFrame`
  bit widths.
* `Kernel.simulate_eq` proves exact execution (parametric in `[Field F]` and
  `(callCost, fetchCost)`) for every initial tape whose bounded-step run leaves cells outside
  `[-T, T]^d` unchanged, given `e * (R + 1) * callCost + e * fetchCost ≤ u`.
* `Kernel.simulate_tape_of_lt_callCost` proves that insufficient credit (`u < callCost` with
  `0 < e`) causes `Kernel.reserve` to skip in-box cell calls and return `false`.
* `Kernel.simulate_tape_of_outside_box` proves that out-of-box queries (`∃ l, T < (x l).natAbs`)
  short-circuit directly to the initial tape for every credit allowance.
-/

public section

namespace Cslib.TapePacket

/-- Suspended frame for a non-fetch recursive call (`advance.start`, `advance.cell`, or a
previous-round `history` call), storing the outer and inner masking-layer indices and scalars,
an optional tape index, a bounded cell coordinate in `[-7 * T, 7 * T]^d` (covering external
`[-T, T]^d` queries and internal speculative packet queries whenever `b ≤ 2 * T`, `q ≤ 2 * T`,
and `∀ q i l, (C.machine.pos q i l).natAbs ≤ T`, by `Cslib.TapePacket.address_le`), and a
destination register digit index. -/
structure CallFrame (ι F : Type*) (d T m k : ℕ) where
  /-- Call kind and suspension phase. -/
  phase : Fin 4
  /-- Outer masking-layer shift index. -/
  outerNode : Fin k
  /-- Outer masking-layer scalar coefficient. -/
  outerCoeff : F
  /-- Inner masking-layer shift index when suspended inside a gate body. -/
  innerNode : Fin k
  /-- Inner masking-layer scalar coefficient when suspended inside a gate body. -/
  innerCoeff : F
  /-- Active tape index for a cell query, or `none` for a history or start call. -/
  tape : Option ι
  /-- Bounded cell coordinate in `[-7 * T, 7 * T]^d`. -/
  coord : Fin d → Fin (14 * T + 1)
  /-- Destination register digit index. -/
  digit : Fin m

namespace CallFrame

noncomputable instance instFintype {ι F : Type*} [Fintype ι] [Fintype F] {d T m k : ℕ} :
    Fintype (CallFrame ι F d T m k) :=
  open Classical in
  Fintype.ofEquiv
    (Fin 4 × Fin k × F × Fin k × F × Option ι × (Fin d → Fin (14 * T + 1)) × Fin m)
    ⟨fun (ph, n1, c1, n2, c2, t, x, j) => ⟨ph, n1, c1, n2, c2, t, x, j⟩,
      fun f =>
        (f.phase, f.outerNode, f.outerCoeff, f.innerNode, f.innerCoeff, f.tape, f.coord, f.digit),
      fun _ => rfl, fun _ => rfl⟩

/-- Exact cardinality of suspended call frames. -/
theorem card (ι F : Type*) [Fintype ι] [Fintype F] (d T m k : ℕ) :
    Fintype.card (CallFrame ι F d T m k) =
      4 * (k * (Fintype.card F * (k * (Fintype.card F *
        ((Fintype.card ι + 1) * ((14 * T + 1) ^ d * m)))))) := by
  classical
  simp only [Fintype.ofEquiv_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_option, Fintype.card_fun]

end CallFrame

/-- Additional frame state held only while a packet-fetch call is suspended: the active
guessed controller/walk descriptor and the active packet slot index. -/
structure FetchFrame (ι Q : Type*) (d n b : ℕ) where
  /-- Active guessed controller and chunk-walk descriptor. -/
  candidate : Candidates ι Q d n
  /-- Active packet slot index currently being loaded. -/
  slot : Slots ι d n b

namespace FetchFrame

noncomputable instance instFintype {ι Q : Type*} [Fintype ι] [Fintype Q] {d n b : ℕ} :
    Fintype (FetchFrame ι Q d n b) :=
  open Classical in
  Fintype.ofEquiv (Candidates ι Q d n × Slots ι d n b)
    ⟨fun (c, s) => ⟨c, s⟩, fun f => (f.candidate, f.slot), fun _ => rfl, fun _ => rfl⟩

/-- Exact cardinality of suspended packet-fetch frames. -/
theorem card (ι Q : Type*) [Fintype ι] [DecidableEq ι] [Fintype Q] (d n b : ℕ) :
    Fintype.card (FetchFrame ι Q d n b) =
      Fintype.card (Candidates ι Q d n) * Fintype.card (Slots ι d n b) := by
  rw [Fintype.card_congr (show FetchFrame ι Q d n b ≃ Candidates ι Q d n × Slots ι d n b from
    ⟨fun f => (f.candidate, f.slot), fun (c, s) => ⟨c, s⟩, fun _ => rfl, fun _ => rfl⟩),
    Fintype.card_prod]

end FetchFrame

/-- Bounded stack configuration holding up to `E * (R + 1)` suspended call frames and up
to `E` suspended packet-fetch frames, matching the maxima of `Descent.bounds`. -/
structure StackConfig (ι Q F : Type*) (d T n b m k E R : ℕ) where
  /-- Suspended call frames along the active dependency path. -/
  calls : Fin (E * (R + 1)) → Option (CallFrame ι F d T m k)
  /-- Suspended packet-fetch frames (at most one per epoch). -/
  fetches : Fin E → Option (FetchFrame ι Q d n b)

namespace StackConfig

noncomputable instance instFintype {ι Q F : Type*} [Fintype ι] [Fintype Q] [Fintype F]
    {d T n b m k E R : ℕ} : Fintype (StackConfig ι Q F d T n b m k E R) :=
  open Classical in
  Fintype.ofEquiv
    ((Fin (E * (R + 1)) → Option (CallFrame ι F d T m k)) ×
      (Fin E → Option (FetchFrame ι Q d n b)))
    ⟨fun (cs, fs) => ⟨cs, fs⟩, fun s => (s.calls, s.fetches), fun _ => rfl, fun _ => rfl⟩

/-- Any bit budget covering `E * (R + 1)` optional call frames and `E` optional fetch
frames bounds the total cardinality of reachable stack configurations by `2 ^ u`. -/
theorem card_le {ι Q F : Type*} [Fintype ι] [Fintype Q] [Fintype F]
    {d T n b m k E R callCost fetchCost u : ℕ}
    (hcall : Fintype.card (Option (CallFrame ι F d T m k)) ≤ 2 ^ callCost)
    (hfetch : Fintype.card (Option (FetchFrame ι Q d n b)) ≤ 2 ^ fetchCost)
    (hu : E * (R + 1) * callCost + E * fetchCost ≤ u) :
    Fintype.card (StackConfig ι Q F d T n b m k E R) ≤ 2 ^ u := by
  classical
  rw [Fintype.ofEquiv_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]
  calc
    _ ≤ (2 ^ callCost) ^ (E * (R + 1)) * (2 ^ fetchCost) ^ E :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hcall _) (Nat.pow_le_pow_left hfetch _)
    _ = 2 ^ (E * (R + 1) * callCost + E * fetchCost) := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add,
        Nat.mul_comm callCost, Nat.mul_comm fetchCost]
    _ ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hu

end StackConfig

namespace Kernel

variable {ι Q F : Type*} [Field F] {d L n b w m k R e u : ℕ}
  (C : Kernel ι Q F d L n b w m k)

/-- A register operation parameterized by remaining stack bit credit `u`. -/
abbrev Call (F : Type*) (m : ℕ) := ℕ → F → Bank F m → Bank F m

/-- Direct unguarded scaled addition into the destination register. -/
@[expose] def direct (v : Fin m → F) : F → Bank F m → Bank F m :=
  fun c r => { r with dst := fun j => r.dst j + c * v j }

/-- Deduct `cost` bits of stack credit before entering `child`, skipping the call
and leaving the register bank unchanged when `credit < cost`. -/
@[expose] def reserve (cost : ℕ) (child : Call F m) (credit : ℕ) :
    F → Bank F m → Bank F m :=
  if cost ≤ credit then child (credit - cost) else fun _ r => r

private def Fits (R callCost fetchCost e : ℕ) (v : Option ℕ) (u : ℕ) : Prop :=
  ∀ ⦃h g⦄, Descent R e v h g → h * callCost + g * fetchCost ≤ u

private theorem reserve_adds {v : Option ℕ} {callCost fetchCost cost : ℕ}
    {p : Call F m} {x : Fin m → F}
    (h : ∀ ⦃i j⦄, Descent R e v i j → i * callCost + j * fetchCost + cost ≤ u)
    (hp : ∀ t, Fits R callCost fetchCost e v t → Adds (p t) x) : Adds (reserve cost p u) x := by
  have hc : cost ≤ u := by simpa using h (.stop _ _)
  rw [reserve, ite_eq_left hc]
  exact hp _ fun _ _ q => Nat.le_sub_of_add_le (h q)

-- Each field is a query procedure. In particular, no array of earlier answers is an input.
/-- Query interface for an epoch: a start-history call and a single-cell call. -/
structure Queries (ι F : Type*) (d m : ℕ) where
  /-- Query for the epoch-start history word. -/
  start : Call F m
  /-- Query for a single cell bit at address `x`. -/
  cell : ι → (Fin d → ℤ) → Fin m → Call F m

private structure Correct (R callCost fetchCost e : ℕ) (A : Queries ι F d m)
    (s : Snapshot ι d Q) : Prop where
  start : ∀ u, Fits R callCost fetchCost e (some 0) u →
    Adds (A.start u) (C.word (History.start L s.state))
  cell : ∀ i x j u, Fits R callCost fetchCost e none u →
    Adds (A.cell i x j u) (bitAt j (s.tape i x))

variable [Fintype ι] [Fintype Q] [DecidableEq ι] [DecidableEq Q]

/-- Guarded recursive evaluation of `r` rounds from epoch-start queries `A`.
Each round reserves `callCost` bits before recursing and `fetchCost` bits per packet fetch. -/
@[expose] noncomputable def history (callCost fetchCost : ℕ)
    (A : Queries ι F d m) (cap : ℕ) : ℕ → Call F m
  | 0 => A.start
  | r + 1 =>
    reserve callCost fun u' =>
      C.round cap (history callCost fetchCost A cap r u')
        (fun i x j => reserve fetchCost (A.cell i x j) u')

private def trace (s : Snapshot ι d Q) (cap r : ℕ) : History ι Q L :=
  run (fun v => C.machine.pos (C.machine.control v)) (C.machine.push cap)
    (History.start L s.state) s.tape (r * (n * b))

private theorem history_adds {callCost fetchCost : ℕ} {A : Queries ι F d m}
    {s : Snapshot ι d Q} (h : C.Correct R callCost fetchCost e A s)
    (cap r u : ℕ) (hu : Fits R callCost fetchCost e (some r) u) :
    Adds (C.history callCost fetchCost A cap r u) (C.word (C.trace s cap r)) := by
  induction r generalizing u with
  | zero =>
    rw [history, trace, Nat.zero_mul, run]
    exact h.start _ hu
  | succ r ih =>
    have eq (t : ℕ) : run (fun v => C.machine.pos (C.machine.control v))
          (C.machine.push cap) (History.start L s.state) s.tape (r * (n * b) + t) =
        run (fun v => C.machine.pos (C.machine.control v)) (C.machine.push cap)
          (C.trace s cap r) s.tape t := by
      induction t with
      | zero => rfl
      | succ t hi => rw [← Nat.add_assoc, run, run, hi]
    have hc : callCost ≤ u := by simpa using hu (.previous (.stop _ _))
    rw [history, reserve, ite_eq_left hc, trace, Nat.succ_mul r, eq]
    apply C.round_adds
    · refine ih _ fun i j p => ?_
      have := hu (.previous p)
      rw [Nat.succ_mul] at this
      omega
    · intro q y i t o
      refine reserve_adds (fun a c p => ?_) (h.cell i _ _)
      have := hu (.fetch p)
      rw [Nat.succ_mul, Nat.succ_mul] at this
      omega

-- A new history and a new cell have a common dependency on the completed epoch.
/-- Advance epoch queries by one epoch of length `min cap L`, reserving `callCost` bits
before entering each checkpoint call. -/
@[expose] noncomputable def advance (callCost fetchCost R cap : ℕ)
    (A : Queries ι F d m) : Queries ι F d m where
  start :=
    reserve callCost fun u' =>
      C.checkpoint (fun h _ => C.word (History.start L (C.machine.control h)))
        (C.history callCost fetchCost A cap R u') (fun j => direct (bitAt j false))
  cell i x j :=
    reserve callCost fun u' =>
      C.checkpoint (fun h a => bitAt j (C.machine.patch h i x a))
        (C.history callCost fetchCost A cap R u') (fun l => A.cell i x l u')

private theorem advance_correct {callCost fetchCost : ℕ} {A : Queries ι F d m}
    {s : Snapshot ι d Q} (h : C.Correct R callCost fetchCost e A s)
    (cap : ℕ) (hR : min cap L ≤ R * (n * b)) :
    C.Correct R callCost fetchCost (e + 1) (C.advance callCost fetchCost R cap A)
      (C.machine.step^[min cap L] s) := by
  have eq : Snapshot.mk (C.machine.control (C.trace s cap R))
      (fun i x => C.machine.patch (C.trace s cap R) i x (s.tape i x)) =
      C.machine.step^[min cap L] s := by
    have ht := C.machine.run_start cap L s (R * (n * b))
    rw [min_eq_right hR] at ht
    exact ht
  rw [← eq]
  constructor
  · intro u hu
    have hc : callCost ≤ u := by simpa using hu (.start (.stop _ _))
    dsimp only [advance]
    rw [reserve, ite_eq_left hc]
    refine C.checkpoint_adds (fun a _ => C.word (History.start L (C.machine.control a)))
      (prev := C.history callCost fetchCost A cap R (u - callCost))
      (old := fun j => direct (bitAt j false))
      (a := C.trace s cap R) (x := false) ?_ (fun _ _ => rfl)
    refine C.history_adds h cap R _ fun i j p => ?_
    have := hu (.start p)
    rw [Nat.succ_mul] at this
    omega
  · intro i x j u hu
    have hc : callCost ≤ u := by simpa using hu (.carry (.stop _ _))
    dsimp only [advance]
    rw [reserve, ite_eq_left hc]
    refine C.checkpoint_adds (fun a b => bitAt j (C.machine.patch a i x b))
      (prev := C.history callCost fetchCost A cap R (u - callCost))
      (old := fun l => A.cell i x l (u - callCost))
      (a := C.trace s cap R) (x := s.tape i x) ?_ ?_
    · refine C.history_adds h cap R _ fun a c p => ?_
      have := hu (.replay p)
      rw [Nat.succ_mul] at this
      omega
    · refine h.cell i x C.single.1 _ fun a c p => ?_
      have := hu (.carry p)
      rw [Nat.succ_mul] at this
      omega

/-- Epoch-indexed query family starting from direct reads of `s` at epoch `0`. -/
@[expose] noncomputable def epochs (callCost fetchCost R T : ℕ) (s : Snapshot ι d Q) :
    ℕ → Queries ι F d m
  | 0 => ⟨fun _ => direct (C.word (History.start L s.state)),
      fun i x j _ => direct (bitAt j (s.tape i x))⟩
  | e + 1 =>
    C.advance callCost fetchCost R (T - e * L) (epochs callCost fetchCost R T s e)

private theorem epochs_correct (callCost fetchCost R T : ℕ) (s : Snapshot ι d Q) (e : ℕ)
    (hR : min T L ≤ R * (n * b)) :
    C.Correct R callCost fetchCost e (C.epochs callCost fetchCost R T s e)
      (C.machine.step^[min T (e * L)] s) := by
  induction e with
  | zero =>
    rw [Nat.zero_mul, Nat.min_zero, Function.iterate_zero_apply, epochs]
    exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  | succ e ih =>
    rw [epochs, Nat.succ_mul, show min T (e * L + L) = min (T - e * L) L + min T (e * L)
      by omega, Function.iterate_add_apply]
    exact C.advance_correct ih _ ((min_le_min_right L (Nat.sub_le T _)).trans hR)

-- Observe just one clean destination at a time. The other registers may be reused.
/-- Read the destination register after applying `f` with scalar `1` to the zero bank. -/
@[expose] def extract (f : F → Bank F m → Bank F m) : Fin m → F :=
  (f 1 ⟨0, 0, 0⟩).dst

private theorem extract_eq {f : F → Bank F m → Bank F m} {v : Fin m → F}
    (h : Adds f v) : extract f = v := by
  simp [extract, h _ _]

/-- Injection sending each control state to its empty-epoch history word. -/
@[expose] def initialCode : Q ↪ (Fin m → F) :=
  ⟨fun q => C.word (History.start L q), fun x y h => by
      have eq : History.start (ι := ι) L x = History.start L y :=
        C.code.injective (funext fun j => C.layout.grid.injective (congrFun h j))
      exact congrArg History.initial eq⟩

/-- Recover the final control and provide random access to any bit of the final tapes.
In-box cell queries (`∀ l, (x l).natAbs ≤ T`) enter the credit-guarded recursion with
per-call charge `callCost` and per-fetch charge `fetchCost`; out-of-box queries
(`∃ l, T < (x l).natAbs`) short-circuit directly to `s.tape i x` without touching the stack. -/
@[expose] noncomputable def simulate (callCost fetchCost R T e u : ℕ) (s : Snapshot ι d Q) :
    Snapshot ι d Q :=
  open Classical in
  let A := C.epochs callCost fetchCost R T s e
  ⟨Function.extend C.initialCode id (fun _ => s.state) (extract (A.start u)),
    fun i x =>
      if ∀ l, (x l).natAbs ≤ T then
        decide (extract (A.cell i x C.single.1 u) C.single.1 = 1)
      else
        s.tape i x⟩

private theorem fits_boundary {callCost fetchCost : ℕ} {v : Option ℕ} (hv : v.getD 0 = 0)
    (hu : e * (R + 1) * callCost + e * fetchCost ≤ u) : Fits R callCost fetchCost e v u := by
  intro i j p
  obtain ⟨hi, hj⟩ := p.bounds
  rw [hv] at hi hj
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ (show i ≤ e * (R + 1) by omega))
    (Nat.mul_le_mul_right _ (show j ≤ e by omega))).trans hu

/-- Pointwise execution theorem for the guarded register program, parametric in `[Field F]`,
`(callCost, fetchCost)`, and `C.machine.pos` (finite-field frame bit widths are enforced
separately by `StackConfig.card_le`, and `Cslib.TapePacket.address_le` bounds speculative packet
addresses in `[-7 * T, 7 * T]^d` when `b ≤ 2 * T`, `q ≤ 2 * T`, and
`∀ q i l, (C.machine.pos q i l).natAbs ≤ T`). When the `T`-step run leaves cells outside
`[-T, T]^d` unchanged and the stack allowance covers `e * (R + 1)` call frames and `e`
packet-fetch frames, `simulate` agrees with `step^[T]` on the final state and every tape cell. -/
theorem simulate_eq (callCost fetchCost R T e u : ℕ) (s : Snapshot ι d Q)
    (hout : ∀ i x, (¬ ∀ l, (x l).natAbs ≤ T) → (C.machine.step^[T] s).tape i x = s.tape i x)
    (hR : min T L ≤ R * (n * b)) (he : T ≤ e * L)
    (hu : e * (R + 1) * callCost + e * fetchCost ≤ u) :
    C.simulate callCost fetchCost R T e u s = C.machine.step^[T] s := by
  have h := C.epochs_correct callCost fetchCost R T s e hR
  rw [min_eq_left he] at h
  let a := C.machine.step^[T] s
  have hs : extract ((C.epochs callCost fetchCost R T s e).start u) = C.initialCode a.state :=
    extract_eq (h.start u (fits_boundary rfl hu))
  have hb := fun i x => extract_eq (h.cell i x C.single.1 u (fits_boundary rfl hu))
  unfold simulate
  dsimp only
  rw [hs, C.initialCode.injective.extend_apply]
  classical
  suffices (fun i x =>
      if ∀ l, (x l).natAbs ≤ T then
        decide (extract ((C.epochs callCost fetchCost R T s e).cell i x C.single.1 u)
          C.single.1 = 1)
      else s.tape i x) = a.tape by
    rw [this]
    rfl
  funext i x
  by_cases hx : ∀ l, (x l).natAbs ≤ T
  · rw [ite_eq_left hx, hb]
    dsimp only [a]
    cases (C.machine.step^[T] s).tape i x <;> simp [bitAt]
  · rw [ite_eq_right hx]
    exact (hout i x hx).symm

/-- When at least one epoch is executed (`0 < e`) and credit is below `callCost`, every
in-box cell query is skipped by `reserve` and returns `false`. -/
theorem simulate_tape_of_lt_callCost (callCost fetchCost R T e u : ℕ)
    (s : Snapshot ι d Q) (i : ι) (x : Fin d → ℤ)
    (he : 0 < e) (hu : u < callCost) (hx : ∀ l, (x l).natAbs ≤ T) :
    (C.simulate callCost fetchCost R T e u s).tape i x = false := by
  obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  simp only [simulate, ite_eq_left hx, epochs, advance, reserve,
    ite_eq_right (Nat.not_le_of_gt hu), extract, Pi.zero_apply, zero_ne_one, decide_false]

/-- Any query outside `[-T, T]^d` short-circuits directly to the initial tape without
entering the recursive call stack, for every credit `u` (including `u = 0`). -/
theorem simulate_tape_of_outside_box (callCost fetchCost R T e u : ℕ)
    (s : Snapshot ι d Q) (i : ι) (x : Fin d → ℤ) (hx : ∃ l, T < (x l).natAbs) :
    (C.simulate callCost fetchCost R T e u s).tape i x = s.tape i x := by
  have hnot : ¬ ∀ l, (x l).natAbs ≤ T := by
    obtain ⟨l, hl⟩ := hx
    intro h
    exact Nat.not_le_of_gt hl (h l)
  simp only [simulate, ite_eq_right hnot]

end Kernel

end Cslib.TapePacket
