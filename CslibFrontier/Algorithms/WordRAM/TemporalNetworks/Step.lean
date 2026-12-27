/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.UpperCaseSize
public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.Queue
public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.Round
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# One step of the rounds

`stepProg` is one step of the recursion `STNU.rounds`: it picks a link, does the round for it, and
updates the queue and the stack. The answer is `0` or `1` if the checker is done, and `2` plus the
height of the stack if not.

## Main results

* `Cslib.Algorithms.WordRAM.TemporalNetworks.stepProg_spec`: the answer, or the next state.
* `Cslib.Algorithms.WordRAM.TemporalNetworks.realizes_stepProg`: the machine code.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.TemporalNetworks Cslib.Algorithms.Lean.Dijkstra
open Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci Cslib.DataStructure.PriorityQueue

variable {n m : ℕ}

/-! ### The state in memory -/

/-- The seven words of a link: its end, its activation, the addresses of its two rows, and the codes
of its upper bound, of its negated lower bound, and of their difference. There are `M` records
before the rows. -/
@[expose] def linkWords (N : STNU (Fin n) (Fin m) ℤ) (recs M : ℕ) (k : Fin m) : Fin 7 → ℕ :=
  ![N.tgt k, N.act k, recs + 3 * (M + k * n), recs + 3 * (M + m * n + k * n),
    Signed.encode (N.upper k), Signed.encode (-N.lower k), Signed.encode (N.upper k - N.lower k)]

/-- The addresses of a run: the arrays of `RoundLayout`, the marks of the unfinished links, the
stack, the links, and the free part. -/
structure Places where
  /-- The address of the ordinary edges. -/
  recs : ℕ
  /-- The address of the lower-case edges. -/
  lowers : ℕ
  /-- The address of the potential. -/
  pot : ℕ
  /-- The address of the mark of one time-point. -/
  single : ℕ
  /-- The address of the marks of the ends of links. -/
  ends : ℕ
  /-- The address of the marks of the unfinished links. -/
  todo : ℕ
  /-- The address of the stack. -/
  stack : ℕ
  /-- The address of the links. -/
  links : ℕ
  /-- The address of the free part. -/
  out : ℕ

/-- The order of the arrays in memory. The stack has room for `cap + 1` links. -/
structure StepLayout (n m R cap : ℕ) (e : HeapLayout) (D : Block) (P : Places) : Prop where
  round : RoundLayout n m R e D P.recs P.lowers P.pot P.single P.ends P.todo
  todo : P.todo + m ≤ P.stack
  stack : P.stack + cap < P.links
  links : P.links + 7 * m ≤ P.out

/-- What the memory holds between rounds. -/
structure HoldsRound (P : Places) (N : STNU (Fin n) (Fin m) ℤ) (T : STNU.Tables n m)
    (r : STNU.Rounds n m ℤ) (mem : ℕ → ℕ) : Prop where
  recs : HoldsRecords 3 P.recs ((T.records N).map recordWords) mem
  lowers : HoldsRecords 3 P.lowers (N.lowerRecords.map recordWords) mem
  pot (p : Fin n) : mem (P.pot + p) = Signed.encode r.pot[p]
  single (q : Fin n) : mem (P.single + q) = 0
  ends (q : Fin n) : mem (P.ends + q) = 0 ↔ ∀ j, N.tgt j ≠ q
  links (k : Fin m) (i : Fin 7) : mem (P.links + 7 * k + i) = linkWords N P.recs T.req.length k i
  queue : HoldsQueue P.todo P.stack r.todo r.stack mem

/-! ### The program -/

private def readLinkProg (a : ℕ) : Memory.Prog LinkData := do
  let t ← Memory.read a
  let b ← Memory.read (a + 1)
  let into ← Memory.read (a + 2)
  let start ← Memory.read (a + 3)
  let u ← Memory.read (a + 4)
  let l ← Memory.read (a + 5)
  let g ← Memory.read (a + 6)
  pure ⟨t, b, into, start, u, l, g⟩

private theorem realizes_readLinkProg :
    Realizes .exact readLinkProg WordEncoding.encode WordEncoding.encode
      (fun _ a s => a + 6 < s.frontier) (fun _ _ => 0) := by
  unfold readLinkProg
  realize
  all_goals
    have hfr := hmem.frontier_fits
    first | omega | exact hfr.of_le (by omega)

private theorem readLinkProg_spec {w links recs M : ℕ} {N : STNU (Fin n) (Fin m) ℤ} {k : Fin m}
    {s : Memory.State} (h : ∀ i : Fin 7, s.mem (links + 7 * k + i) = linkWords N recs M k i)
    (hf : links + 7 * k + 6 < s.frontier) :
    Memory.FramedTriple w s (readLinkProg (links + 7 * k)) 7 ∅ fun x t =>
      x = linkData N recs M k ∧ t = s := by
  have h₀ : s.mem (links + 7 * k) = _ := h 0
  have h₁ : s.mem (links + 7 * k + 1) = _ := h 1
  have h₂ : s.mem (links + 7 * k + 2) = _ := h 2
  have h₃ : s.mem (links + 7 * k + 3) = _ := h 3
  have h₄ : s.mem (links + 7 * k + 4) = _ := h 4
  have h₅ : s.mem (links + 7 * k + 5) = _ := h 5
  have h₆ : s.mem (links + 7 * k + 6) = _ := h 6
  unfold readLinkProg
  framed_triple [h₀, h₁, h₂, h₃, h₄, h₅, h₆]

/-- What a step of the rounds reads and writes. -/
structure StepArgs where
  /-- The heap and the distance table. -/
  memory : SearchMemory
  /-- The edges of the network. -/
  edges : EdgeArrays
  /-- The address of the potential. -/
  pot : ℕ
  /-- The address of the marks of one time-point. -/
  single : ℕ
  /-- The address of the marks of the ends of links. -/
  ends : ℕ
  /-- The number of time-points. -/
  n : ℕ
  /-- The first free address. -/
  out : ℕ
  /-- The address of the marks of the unfinished links. -/
  todo : ℕ
  /-- The address of the records of the links. -/
  links : ℕ
  /-- The address of the stack. -/
  stack : ℕ

/-- The words of `StepArgs`. -/
word_enc_structure stepArgsWords : StepArgs where
  memory : searchMemoryWords,
  edges : edgeArraysWords,
  pot : wordWords,
  single : wordWords,
  ends : wordWords,
  n : wordWords,
  out : wordWords,
  todo : wordWords,
  links : wordWords,
  stack : wordWords

/-- The arguments of the program for a memory with these places. -/
@[expose] def Places.args (P : Places) (n m R : ℕ) (e : HeapLayout) (D : Block) : StepArgs :=
  ⟨⟨e, D⟩, ⟨P.recs, R, P.lowers, m⟩, P.pot, P.single, P.ends, n, P.out, P.todo, P.links, P.stack⟩

private def linkStepProg : StepArgs × (ℕ × ℕ) × LinkData → Memory.Prog ℕ
  | (⟨mem, edges, pot, single, ends, n, out, todo, links, stack⟩, (k, depth), l) => do
    let r ← roundProg ⟨mem, edges, pot, single, ends, n, out, l⟩
    if r = 0 then pure 0 else
    let d ← advanceProg (⟨⟨todo, links, l.into, l.gap⟩, stack, edges.links⟩, k, depth)
    pure (d + 2)

private def linkStepSafe (w : ℕ) : StepArgs × (ℕ × ℕ) × LinkData → Memory.State → Prop
  | (⟨mem, edges, pot, single, ends, n, out, todo, links, stack⟩, (k, depth), l), s =>
    let x : ReduceArgs := ⟨mem, edges, pot, single, ends, n, out, l⟩
    let s₁ := (Memory.spec 0).clientState s (roundProg x)
    let y : QueueArgs × ℕ × ℕ := (⟨⟨todo, links, l.into, l.gap⟩, stack, edges.links⟩, k, depth)
    roundSafe w x s ∧ ((Memory.spec 0).clientResult s (roundProg x) ≠ 0 →
      advanceSafe w y s₁ ∧ Fits w ((Memory.spec 0).clientResult s₁ (advanceProg y) + 2))

private theorem realizes_linkStepProg :
    Realizes .exact linkStepProg (appendWords stepArgsWords WordEncoding.encode)
      WordEncoding.encode linkStepSafe (fun _ _ => 0) := by
  unfold linkStepProg
  realize [realizes_roundProg, realizes_advanceProg]
  all_goals
    obtain ⟨⟨mem, edges, pot, single, ends, n, out, todo, links, stack⟩, ⟨k, depth⟩, l⟩ := d
    obtain ⟨h₁, h₃⟩ := h
    first
    | exact h₁
    | obtain ⟨h₄, h₅⟩ := h₃ (by assumption)
      first | exact h₄ | exact h₅

/-- One step of the rounds. The number after the arguments is the height of the stack. -/
def stepProg : StepArgs × ℕ → Memory.Prog ℕ
  | (⟨mem, edges, pot, single, ends, n, out, todo, links, stack⟩, depth) => do
    let k ← pickProg ⟨todo, stack, edges.links, depth⟩
    if k = 0 then pure 1 else
    let l ← readLinkProg (links + 7 * (k - 1))
    linkStepProg (⟨mem, edges, pot, single, ends, n, out, todo, links, stack⟩, (k, depth), l)

/-- What the machine code of `stepProg` needs. -/
def stepSafe (w : ℕ) : StepArgs × ℕ → Memory.State → Prop
  | (⟨mem, edges, pot, single, ends, n, out, todo, links, stack⟩, depth), s =>
    let y : PickArgs := ⟨todo, stack, edges.links, depth⟩
    let k := (Memory.spec 0).clientResult s (pickProg y)
    let s₁ := (Memory.spec 0).clientState s (pickProg y)
    let a := links + 7 * (k - 1)
    pickSafe w y s ∧ Fits w 7 ∧ (k ≠ 0 → a + 6 < s₁.frontier ∧ Fits w a ∧
      linkStepSafe w (⟨mem, edges, pot, single, ends, n, out, todo, links, stack⟩,
        (k, depth), (Memory.spec 0).clientResult s₁ (readLinkProg a))
        ((Memory.spec 0).clientState s₁ (readLinkProg a)))

/-- Uniform `Realizes .exact` certificate for `stepProg`. -/
theorem realizes_stepProg :
    Realizes .exact stepProg (appendWords stepArgsWords WordEncoding.encode)
      WordEncoding.encode stepSafe (fun _ _ => 0) := by
  unfold stepProg
  realize [realizes_pickProg, realizes_readLinkProg, realizes_linkStepProg]
  all_goals
    obtain ⟨⟨mem, edges, pot, single, ends, n, out, todo, links, stack⟩, depth⟩ := d
    obtain ⟨h₁, h₂, h₃⟩ := h
    first
    | exact h₁
    | exact h₂.of_le (by omega)
    | obtain ⟨h₄, h₅, h₆⟩ := h₃ (by assumption)
      dsimp only at *
      first | exact h₄ | exact h₅ | exact h₆ | omega

/-! ### The result -/

/-- The unfinished links and the stack after a round for `k`. -/
private def nextQueue (N : STNU (Fin n) (Fin m) ℤ) (r : STNU.Rounds n m ℤ) (k : Fin m) :
    List (Fin m) × List (Fin m) :=
  match r.todo.find? fun j => (N.close r k)[N.act j] <
      ((N.upper k - N.lower k : ℤ) : WithTop ℤ) with
  | none => (r.todo.erase k, r.stack.tail)
  | some j => (r.todo, j :: k :: r.stack.tail)

private theorem length_nextQueue_le {N : STNU (Fin n) (Fin m) ℤ} {r : STNU.Rounds n m ℤ}
    {k : Fin m} : (nextQueue N r k).2.length ≤ r.stack.tail.length + 2 := by
  unfold nextQueue
  split <;> simp

/-- A round of the checker in terms of the link that comes first. -/
private theorem rounds_succ {N : STNU (Fin n) (Fin m) ℤ} {r : STNU.Rounds n m ℤ} {k : Fin m}
    (h : (r.stack ++ r.todo).head? = some k) (c : ℕ) :
    N.rounds (c + 1) r =
      match N.repair (fun p q => fetch finProdFinEquiv (N.reduce r k) (p, q)) r.pot (N.act k) with
      | none => false
      | some pot => N.rounds c ⟨N.reduce r k, pot, (nextQueue N r k).1, (nextQueue N r k).2⟩ := by
  obtain ⟨l, hl⟩ : ∃ l, r.stack ++ r.todo = k :: l := by
    cases e : r.stack ++ r.todo with
    | nil => simp [e] at h
    | cons a l => rw [e] at h; exact ⟨l, by simpa using h⟩
  rw [STNU.rounds]
  simp only [hl]
  split <;> rename_i e <;> rw [e]
  have hedge (j : Fin m) : fetch finProdFinEquiv (N.reduce r k) (N.act j, N.tgt k) =
      (N.close r k)[N.act j] := by
    rw [STNU.fetch_reduce, STNU.shorten_tgt]
  simp only [hedge, nextQueue]
  split <;> rename_i e' <;> simp only [e']

/-- The answer `b` and the memory after a step from `r`: the answer of the checker, or the next
state. -/
private def StepResult (P : Places) (N : STNU (Fin n) (Fin m) ℤ) (W : ℕ) (h₀ : Fin n → ℤ)
    (i R : ℕ) (r : STNU.Rounds n m ℤ) (b : ℕ) (mem : ℕ → ℕ) : Prop :=
  (b = 0 ∧ ∀ c, N.rounds (c + 1) r = false) ∨ (b = 1 ∧ ∀ c, N.rounds (c + 1) r = true) ∨
    ∃ T' r', b = r'.stack.length + 2 ∧ r'.stack.length ≤ i + 2 ∧
      (∀ c, N.rounds (c + 1) r = N.rounds c r') ∧ (T'.records N).length = R ∧
      N.Tracks W h₀ (i + 1) T' r' ∧ HoldsRound P N T' r' mem

/-- The numbers in the tables before and after the edges become shorter. -/
private theorem bounded_of_tracks {W H i B : ℕ} {T : STNU.Tables n m} {N : STNU (Fin n) (Fin m) ℤ}
    {r : STNU.Rounds n m ℤ} {h₀ : Fin n → ℤ} {k : Fin m} (hW : N.Within W)
    (hH : ∀ p, (h₀ p).natAbs ≤ H) (hB : H + (n + i + 2) * W ≤ B) (htr : N.Tracks W h₀ i T r) :
    Bounded B T N (r.pot[·]) ∧ Bounded B (T.shorten N k ((N.close r k)[·])) N (r.pot[·]) := by
  have hb₁ : (n + i + 1) * W ≤ (n + i + 2) * W := Nat.mul_le_mul_right W (by omega)
  have hb₂ : n * W ≤ (n + i + 2) * W := Nat.mul_le_mul_right W (by omega)
  have hb₀ : W ≤ (n + i + 2) * W := Nat.le_mul_of_pos_left W (by omega)
  have hlower {p q : Fin n} {c : ℤ} (hc : (p, q, (c : WithTop ℤ)) ∈ N.lowerRecords) :
      c.natAbs ≤ B := by
    simp only [STNU.lowerRecords, List.mem_map, Prod.mk.injEq] at hc
    obtain ⟨j, -, -, -, hj⟩ := hc
    have := hW.lower_nonneg j
    have := hW.lower_le j
    have := hW.upper_le j
    rw [← WithTop.coe_injective hj]
    omega
  have hpotB (p : Fin n) : (r.pot[p]).natAbs ≤ B :=
    (htr.natAbs_pot_le hW hH p).trans (by omega)
  exact ⟨⟨hpotB, fun hc => (List.mem_append.mp hc).elim
      (fun hc => (htr.natAbs_le hW hc).trans (by omega)) hlower⟩,
    ⟨hpotB, fun hc => (List.mem_append.mp hc).elim
      (fun hc => (htr.natAbs_shorten_le hW hc).trans (by omega)) hlower⟩⟩

/-- The memory after the round, which changes only the ordinary edges, the potential and the mark,
and the update of the queue holds the next state. -/
private theorem HoldsRound.next {cap : ℕ} {e : HeapLayout} {D : Block} {P : Places}
    {T : STNU.Tables n m} {N : STNU (Fin n) (Fin m) ℤ} {r r' : STNU.Rounds n m ℤ} {k : Fin m}
    {d : Fin n → WithTop ℤ} {mem mem₁ mem₂ : ℕ → ℕ} (hs : HoldsRound P N T r mem)
    (hlay : StepLayout n m (T.records N).length cap e D P)
    (h₁ : ∀ {x}, P.lowers ≤ x → x < P.out → x < P.pot ∨ P.single + n ≤ x → mem₁ x = mem x)
    (h₂ : ∀ {x}, x < P.out → x < P.todo ∨ P.links ≤ x → mem₂ x = mem₁ x)
    (hrecs : HoldsRecords 3 P.recs (((T.shorten N k d).records N).map recordWords) mem₁)
    (hpot : ∀ p : Fin n, mem₁ (P.pot + p) = Signed.encode r'.pot[p])
    (hsingle : ∀ q : Fin n, mem₁ (P.single + q) = 0)
    (hqueue : HoldsQueue P.todo P.stack r'.todo r'.stack mem₂) :
    HoldsRound P N (T.shorten N k d) r' mem₂ := by
  obtain ⟨⟨-, -, -, k₄, k₅, k₆, k₇, k₈⟩, l₁, l₂, l₃⟩ := hlay
  have hlen : ((T.shorten N k d).records N).length = (T.records N).length := by
    simp [STNU.Tables.records, STNU.Tables.shorten]
  refine ⟨hrecs.congr fun x hx hx' => ?_, hs.lowers.congr fun x hx hx' => ?_, fun p => ?_,
    fun q => ?_, fun q => ?_, fun j i => ?_, hqueue⟩
  · rw [List.length_map, hlen] at hx'
    exact h₂ (by omega) (by omega)
  · simp only [STNU.lowerRecords, List.length_map, List.length_finRange] at hx'
    exact (h₂ (by omega) (by omega)).trans (h₁ (by omega) (by omega) (by omega))
  · exact (h₂ (by omega) (by omega)).trans (hpot p)
  · exact (h₂ (by omega) (by omega)).trans (hsingle q)
  · rw [h₂ (by omega) (by omega), h₁ (by omega) (by omega) (by omega)]
    exact hs.ends q
  · exact ((h₂ (by omega) (by omega)).trans (h₁ (by omega) (by omega) (by omega))).trans
      (hs.links j i)

/-- **One step for the link `k`** that comes first. -/
private theorem linkStepProg_spec {w B W H i cap : ℕ} {e : HeapLayout}
    (hV : ValidHeap w (n + 1) (6 * (2 * B) + 1) e) {D : Block}
    (hD : Dictionary.Memory.Valid D w (n + 1) (6 * (2 * B) + 2)) {T : STNU.Tables n m}
    {N : STNU (Fin n) (Fin m) ℤ} {r : STNU.Rounds n m ℤ} {k : Fin m} {h₀ : Fin n → ℤ} {P : Places}
    {s : Memory.State}
    (hk : (r.stack ++ r.todo).head? = some k) (hlay : StepLayout n m (T.records N).length cap e D P)
    (hA : ∀ k, ¬ N.IsContingent (N.act k)) (htgt : Function.Injective N.tgt) (hW : N.Within W)
    (hH : ∀ p, (h₀ p).natAbs ≤ H) (hB : H + (n + i + 2) * W ≤ B) (htr : N.Tracks W h₀ i T r)
    (hstack : r.stack.length ≤ i + 1) (hi : i < cap) (hwf : Memory.WellFormed w s)
    (hs : HoldsRound P N T r s.mem)
    (hout : P.out + 3 * (n + 2 + 2 * (T.records N).length + m) ≤ s.frontier)
    (hfit : Fits w (s.frontier + (14 * n + 15 * (T.records N).length + 10 * m + 21)))
    (hBw : Fits w (32 * B + 16)) (hheap : EmptyHeap hV s) :
    let R := (T.records N).length
    let y := (P.args n m R e D, ((k : ℕ) + 1, r.stack.length), linkData N P.recs T.req.length k)
    ∃ c, linkStepSafe w y s ∧
      Memory.FramedTriple w s (linkStepProg y) c Set.univ fun b t =>
        StepResult P N W h₀ i R r b t.mem ∧
          EmptyHeap hV t ∧ t.frontier ≤ s.frontier + (14 * n + 15 * R + 10 * m + 21) ∧
          c + heapPotential (n + 1) e t ≤ 518 * R + 343 * m + 338 * n + 501 +
            322 * ((n + 1) * (Nat.log 2 (n + 1) + 1)) + heapPotential (n + 1) e s := by
  intro R y
  have hlay' := hlay
  obtain ⟨hround, l₁, l₂, l₃⟩ := hlay
  have hround' : RoundLayout n m R e D P.recs P.lowers P.pot P.single P.ends P.out :=
    { hround with ends := hround.ends.trans (by omega) }
  obtain ⟨k₁, k₂, -, k₄, k₅, k₆, k₇, k₈⟩ := hround
  have hkm := k.isLt
  have hstk : r.stack = [] ∨ r.stack = k :: r.stack.tail := by
    cases e : r.stack with
    | nil => exact .inl rfl
    | cons a l => rw [e] at hk; simp_all
  have htail : r.stack.tail.length ≤ i := by rw [List.length_tail]; omega
  have hU := hW.upper_le k
  have hL := hW.lower_le k
  have hL₀ := hW.lower_nonneg k
  have hka : N.act k ≠ N.tgt k := fun e => hA k ⟨k, e.symm⟩
  have hb : W ≤ (n + i + 2) * W := Nat.le_mul_of_pos_left W (by omega)
  obtain ⟨hB₁, hB₂⟩ := bounded_of_tracks hW hH hB htr
  obtain ⟨c, hsafe₃, hrun⟩ := roundProg_spec (k := k) hV hD hround' hka htgt htr.represents htr.pot
    hB₁ hB₂ (by omega) (by omega) hwf hs.recs hs.lowers hs.pot hs.single hs.ends hout hfit hBw hheap
  obtain ⟨b, s₃, hb₃, hs₃, hround₁, hmod₃, hrecs₃, hres₃, hsingle₃, hheap₃, hfr₃, hcost₃⟩ :=
    hrun.exists_eq
  have hfr₃' := hmod₃.1
  have hkeep {x : ℕ} (hx : P.lowers ≤ x) (hx' : x < P.out)
      (hne : x < P.pot ∨ P.single + n ≤ x) : s₃.mem x = s.mem x :=
    hmod₃.2 x (by omega) (by simp only [Set.mem_ofPred_eq]; omega)
  have hlinks₃ (j : Fin m) (i : Fin 7) : s₃.mem (P.links + 7 * j + i) =
      linkWords N P.recs T.req.length j i :=
    (hkeep (by omega) (by omega) (by omega)).trans (hs.links j i)
  replace hround₁ := hround₁.frame_mono (Set.subset_univ _)
  cases hrep : N.repair (fun p q => fetch finProdFinEquiv (N.reduce r k) (p, q)) r.pot
      (N.act k) with
  | none =>
    rw [hrep] at hres₃
    obtain rfl : b = 0 := hres₃
    refine ⟨c + 0, ⟨hsafe₃, fun h => absurd hb₃ h⟩, ?_⟩
    unfold linkStepProg
    dsimp only [Places.args, linkData]
    refine .bind_same (hround₁.mono le_rfl fun b t ⟨hb, ht⟩ => ?_)
    subst hb ht
    refine .pure ⟨.inl ⟨rfl, fun c => ?_⟩, hheap₃, hfr₃, hcost₃.trans ?_⟩
    swap
    · gcongr <;> omega
    rw [rounds_succ hk, hrep]
  | some pot =>
    rw [hrep] at hres₃
    obtain ⟨rfl, hpot₃⟩ := hres₃
    have hrow (p : Fin n) : s₃.mem (P.recs + 3 * (T.req.length + k * n) + 3 * p + 2) =
        Signed.encodeDist (N.close r k)[p] := by
      have := mem_into hrecs₃ k p
      simpa [STNU.Tables.shorten] using this
    have hlen : ((T.shorten N k ((N.close r k)[·])).records N).length = R := by
      simp [R, STNU.Tables.records, STNU.Tables.shorten]
    have hRn : T.req.length + k * n + n ≤ R := by
      have : k * n + n ≤ m * n := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right n k.isLt
      simp [R, STNU.Tables.records]
      omega
    obtain ⟨hsafe₄, hadv⟩ := advanceProg_spec (w := w) (s := s₃) (N := N) (cap := cap)
      (links := P.links) (row := P.recs + 3 * (T.req.length + k * n))
      (d := fun p => (N.close r k)[p]) (g := N.upper k - N.lower k)
      (hs.queue.congr (fun j => hkeep (by omega) (by omega) (by omega))
        fun j hj => hkeep (by omega) (by omega) (by omega)) hstk (by omega)
      (fun j => hlinks₃ j 1) hrow l₁ (by omega) (by omega) (by omega) (hfit.of_le (by omega))
    obtain ⟨d₄, s₄, hr₄, hs₄, hadv, hmod₄, hq, hqueue₄, hfr₄⟩ := hadv.exists_eq
    have hnext := fun c => rounds_succ (N := N) hk c
    simp only [hrep] at hnext
    have hqlen : (nextQueue N r k).2.length ≤ i + 2 := length_nextQueue_le.trans (by omega)
    replace hq : d₄ = (nextQueue N r k).2.length := hq
    replace hqueue₄ : HoldsQueue P.todo P.stack (nextQueue N r k).1 (nextQueue N r k).2 s₄.mem :=
      hqueue₄
    refine ⟨c + (3 * m + 2 + 0), ⟨hsafe₃, fun _ => ?_⟩, ?_⟩
    · rw [hs₃]
      refine ⟨hsafe₄, ?_⟩
      dsimp only [linkData]
      rw [hr₄, hq]
      exact hfit.of_le (by omega)
    unfold linkStepProg
    dsimp only [Places.args, linkData]
    refine .bind_same (hround₁.mono le_rfl fun b t ⟨hb, ht⟩ => ?_)
    subst hb ht
    rw [ite_eq_right one_ne_zero]
    refine .bind_same ((hadv.frame_mono (Set.subset_univ _)).mono le_rfl fun d u ⟨hd, hu⟩ => ?_)
    subst hd hu
    have hkeep₄ {x : ℕ} (hx : x < P.out) (hx' : x < P.todo ∨ P.links ≤ x) :
        u.mem x = t.mem x := hmod₄.2 x (by omega) (by rw [Set.mem_Icc]; omega)
    obtain ⟨hheap₄, hp₄⟩ := hheap₃.congr (t := u) (fun x hx => by
      simp only [FibonacciHeap.footprint, Finset.mem_Ico] at hx
      exact hkeep₄ (by omega) (by omega)) hmod₄.1 (hfit.of_le (by omega))
    refine .pure ⟨.inr (.inr ⟨T.shorten N k ((N.close r k)[·]), ⟨N.reduce r k, pot, _, _⟩,
      by rw [hq], hqlen, hnext, hlen, htr.round hW (hA k) hrep _ _,
      hs.next hlay' hkeep hkeep₄ hrecs₃ hpot₃ hsingle₃ hqueue₄⟩), hheap₄, by omega, by omega⟩

/-- **One step of the rounds.** The answer is `0` or `1` if that is the answer of the checker. If
not, it is `2` plus the height of the stack, and the memory holds the next state. The heap is empty
before and after, and its potential pays for the two searches. -/
theorem stepProg_spec {w B W H i cap : ℕ} {e : HeapLayout}
    (hV : ValidHeap w (n + 1) (6 * (2 * B) + 1) e) {D : Block}
    (hD : Dictionary.Memory.Valid D w (n + 1) (6 * (2 * B) + 2)) {T : STNU.Tables n m}
    {N : STNU (Fin n) (Fin m) ℤ} {r : STNU.Rounds n m ℤ} {h₀ : Fin n → ℤ} {P : Places}
    {s : Memory.State} (hlay : StepLayout n m (T.records N).length cap e D P)
    (hA : ∀ k, ¬ N.IsContingent (N.act k)) (htgt : Function.Injective N.tgt) (hW : N.Within W)
    (hH : ∀ p, (h₀ p).natAbs ≤ H) (hB : H + (n + i + 2) * W ≤ B) (htr : N.Tracks W h₀ i T r)
    (hstack : r.stack.length ≤ i + 1) (hi : i < cap) (hwf : Memory.WellFormed w s)
    (hs : HoldsRound P N T r s.mem)
    (hout : P.out + 3 * (n + 2 + 2 * (T.records N).length + m) ≤ s.frontier)
    (hfit : Fits w (s.frontier + (14 * n + 15 * (T.records N).length + 10 * m + 21)))
    (hBw : Fits w (32 * B + 16)) (hheap : EmptyHeap hV s) :
    let R := (T.records N).length
    let y := (P.args n m R e D, r.stack.length)
    ∃ c, stepSafe w y s ∧
      Memory.FramedTriple w s (stepProg y) c Set.univ fun b t =>
        ((b = 0 ∧ ∀ c, N.rounds (c + 1) r = false) ∨ (b = 1 ∧ ∀ c, N.rounds (c + 1) r = true) ∨
          ∃ T' r', b = r'.stack.length + 2 ∧ r'.stack.length ≤ i + 2 ∧
            (∀ c, N.rounds (c + 1) r = N.rounds c r') ∧ (T'.records N).length = R ∧
            N.Tracks W h₀ (i + 1) T' r' ∧ HoldsRound P N T' r' t.mem) ∧
          EmptyHeap hV t ∧ t.frontier ≤ s.frontier + (14 * n + 15 * R + 10 * m + 21) ∧
          c + heapPotential (n + 1) e t ≤ 518 * R + 344 * m + 338 * n + 509 +
            322 * ((n + 1) * (Nat.log 2 (n + 1) + 1)) + heapPotential (n + 1) e s := by
  intro R y
  obtain ⟨-, l₁, l₂, l₃⟩ := id hlay
  obtain ⟨hsafe₁, hpick⟩ := pickProg_spec (w := w) (s := s) (cap := cap) hs.queue (by omega)
    (by omega) (by omega) (hfit.of_le (by omega))
  obtain ⟨-, -, -, hr₁, hs₁⟩ := framedTriple_iff_realization.mp hpick
  have h7 : Fits w 7 := hBw.of_le (by omega)
  cases hk : (r.stack ++ r.todo).head? with
  | none =>
    rw [hk] at hpick hr₁
    refine ⟨m + 1 + 0, ⟨hsafe₁, h7, fun h => absurd hr₁ h⟩, ?_⟩
    unfold stepProg
    dsimp only [y, Places.args]
    refine .bind_same ((hpick.frame_mono (Set.subset_univ _)).mono le_rfl fun b t ⟨hb, ht⟩ => ?_)
    subst hb ht
    refine .pure ⟨.inr (.inl ⟨rfl, fun c => ?_⟩), hheap, by omega, by omega⟩
    rw [STNU.rounds, List.head?_eq_none_iff.mp hk]
  | some k =>
    rw [hk] at hpick hr₁
    have hkm := k.isLt
    have hread := readLinkProg_spec (w := w) (s := s) (hs.links k) (by omega)
    obtain ⟨-, -, -, hr₂, hs₂⟩ := framedTriple_iff_realization.mp hread
    obtain ⟨c', hsafe, h⟩ := linkStepProg_spec hV hD hk hlay hA htgt hW hH hB htr hstack hi hwf hs
      hout hfit hBw hheap
    refine ⟨m + 1 + (7 + c'), ⟨hsafe₁, h7, fun _ => ?_⟩, ?_⟩
    · rw [hr₁, hs₁]
      have hcode : linkWord (some k) - 1 = k := rfl
      simp only [hcode]
      rw [hr₂, hs₂]
      exact ⟨by omega, hfit.of_le (by omega), hsafe⟩
    unfold stepProg
    dsimp only [y, Places.args]
    refine .bind_same ((hpick.frame_mono (Set.subset_univ _)).mono le_rfl fun b t ⟨hb, ht⟩ => ?_)
    subst hb ht
    rw [ite_eq_right (show linkWord (some k) ≠ 0 from Nat.succ_ne_zero _)]
    refine .bind_same ((hread.frame_mono (Set.subset_univ _)).mono le_rfl fun b t ⟨hb, ht⟩ => ?_)
    subst hb ht
    exact h.mono le_rfl fun b t ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, by omega⟩

end Cslib.Algorithms.WordRAM.TemporalNetworks
