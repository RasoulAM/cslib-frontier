/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Cslib.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapesView
import CslibFrontier.Tactic.Space

/-!
# Deterministic catalytic space (`CSPACE`, `CL`)

Formalizes deterministic catalytic Turing machines directly on
`Turing.MultiTapeTM (k + 1) Bool State` ([BuhrmanCleveKouckyLoffSpeelman2014];
[KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definitions 1-4):

- Tapes `0, ..., k - 1` (`Fin.castSucc`) are **clean** work tapes initialized to blank (`none`),
  with head positions confined to the symmetric window `[-s, s]`
  (`Cslib.Complexity.CatalyticStep.CleanInWindow`), so the machine visits at most
  `k * (2 * s + 1)` clean cells (`O(s)` clean space).
- Tape `k` (`Fin.last k`) is an **in-place strictly binary catalytic tape** preloaded with an
  arbitrary initial string `τ : List Bool` of length `c`
  (`Cslib.Complexity.CatalyticStep.catalyticTape`,
  `Cslib.Complexity.CatalyticStep.catalyticInit`). Throughout the run, cells `0, ..., c - 1` stay
  strictly binary (`some false` or `some true`, never `none`), cells outside `[0, c)` remain
  `none`, and the catalytic head stays in `[-1, c]`
  (`Cslib.Complexity.CatalyticStep.IsBinaryCatalytic`).
- On every input `a` and every initial catalytic string `τ` of length `c a`, the low-level
  operational predicate `Cslib.Complexity.CatalyticStep.DecidesCatalytically` requires halting with
  output `[decide (a ∈ A)]` and restoring tape `Fin.last k` identically to `catalyticTape τ`.
  Because `catalyticTape` places blank (`none`) endmarkers at `-1` and `c a`, `DecidesCatalytically`
  exposes `c a` to the machine; uniformity is enforced at the class level via
  `Cslib.Complexity.AdmissibleCatalystBound`.
- `Cslib.Complexity.CSPACE` enforces `Cslib.Complexity.AdmissibleCatalystBound s c`: both the
  addressability bound `∀ n, c n ≤ 2 ^ s n`
  ([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definitions 1-3) and `O(s)`-space
  computability of the binary length `c(|w|)` from `w`, matching `CNSPACE`, `CBPSPACE`, `CPrSPACE`,
  and the oracle catalytic classes. This closes the non-uniform endmarker advice channel without
  requiring space-constructibility of `s`, restoring `CSPACE(s, c) ⊆ DSPACE(s + c)` and
  catalyst-length monotonicity. `Cslib.Complexity.CL` specializes to logarithmic clean space
  `O(log n)` and polynomial catalyst length `poly(n)` (Definition 4).

## Main definitions

* `Cslib.Complexity.CatalyticStep.catalyticTape`,
  `Cslib.Complexity.CatalyticStep.catalyticInit`: initial binary catalytic tape and preloaded
  `MultiTapeTM` configuration.
* `Cslib.Complexity.CatalyticStep.CleanInWindow`,
  `Cslib.Complexity.CatalyticStep.IsBinaryCatalytic`: clean workspace and in-place strictly
  binary catalytic invariants.
* `Cslib.Complexity.CatalyticStep.DecidesCatalytically`: low-level deterministic catalytic
  decidability on `MultiTapeTM` (with blank-delimited catalyst endmarkers).
* `Cslib.Complexity.AdmissibleCatalystBound`: addressability (`c ≤ 2 ^ s`) plus `O(s)`-space
  computability of `c`, making the catalytic class uniform.
* `Cslib.Complexity.CSPACE` and `Cslib.Complexity.CL`: deterministic catalytic space and
  catalytic logspace.

## Main results

* `Cslib.Complexity.CSPACE_mono_space`: monotonicity of `CSPACE` in the clean space bound.
* `Cslib.Complexity.CSPACE_mono_catalyst`: monotonicity of `CSPACE` in admissible catalyst lengths.
* `Cslib.Complexity.CSPACE_subset_DSPACE`: `CSPACE(s, c) ⊆ DSPACE(s + c)`.
* `Cslib.Complexity.mem_CSPACE_of_decidableInTimeAndSpace`: adjoining an untouched catalyst tape
  lifts any deterministic space-bounded decider into `CSPACE` for every admissible catalyst bound.
* `Cslib.Complexity.exists_mem_CSPACE_of_mem_DSPACE`: ordinary `DSPACE` embeds into `CSPACE`.
* `Cslib.Complexity.L_subset_CL`: deterministic logarithmic space is contained in `CL`.
* `Cslib.Complexity.compl_mem_CSPACE`, `Cslib.Complexity.compl_mem_CL`,
  `Cslib.Complexity.compl_mem_CL_iff`: closure of `CSPACE` and `CL` under complement.

## References

* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §2, Definitions 1-4, 2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Catalytic tape and step-model invariants -/

/-- A `ℤ`-indexed tape storing `τ : List Bool` on cells `0, …, τ.length - 1` and `none` outside. -/
@[expose] def catalyticTape (τ : List Bool) : ℤ → Option Bool :=
  fun z => if 0 ≤ z then τ[z.toNat]? else none

@[simp] theorem catalyticTape_nil : catalyticTape [] = fun _ => none := by
  funext z
  simp [catalyticTape]

theorem catalyticTape_injective {τ₁ τ₂ : List Bool}
    (h : catalyticTape τ₁ = catalyticTape τ₂) : τ₁ = τ₂ := by
  refine List.ext_getElem? fun i => ?_
  have hz := congrFun h (i : ℤ)
  simpa only [catalyticTape, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] using hz

/-- `catalyticTape` coincides extensionally with `Turing.tapeOfList`. -/
private theorem catalyticTape_eq_tapeOfList (τ : List Bool) :
    catalyticTape τ = tapeOfList τ := by
  funext z
  cases z <;> rfl

/-- Initial configuration of a `(k + 1)`-tape machine with `k` blank clean work tapes and tape
`Fin.last k` preloaded with the binary catalytic word `τ`. -/
@[expose] def catalyticInit {k : ℕ} {State : Type*} (tm : MultiTapeTM (k + 1) Bool State)
    (input τ : List Bool) : Cfg (k + 1) Bool State input where
  state := some tm.q₀
  inputPos := 1
  workTapes i := if i = Fin.last k then catalyticTape τ else fun _ => none
  workTapePos _ := 0
  output := []

/-- All `k` clean work-tape heads (`Fin.castSucc`) lie inside the symmetric window `[-s, s]`. -/
@[expose] def CleanInWindow {k : ℕ} {State : Type*} {input : List Bool} (s : ℕ)
    (cfg : Cfg (k + 1) Bool State input) : Prop :=
  ∀ i : Fin k, (cfg.workTapePos i.castSucc).natAbs ≤ s

/-- In-place strictly binary catalytic invariant on `c` cells: head in `[-1, c]`, cells in `[0, c)`
strictly binary (`some false` or `some true`), and cells outside `[0, c)` blank (`none`). -/
@[expose] def IsBinaryCatalytic (c : ℕ) (tape : ℤ → Option Bool) (pos : ℤ) : Prop :=
  -1 ≤ pos ∧ pos ≤ c ∧ ∀ z : ℤ, if 0 ≤ z ∧ z < c then (tape z).isSome else tape z = none

/-- Every initial binary catalytic word `τ` satisfies `IsBinaryCatalytic τ.length` at head `0`. -/
theorem isBinaryCatalytic_catalyticTape (τ : List Bool) :
    IsBinaryCatalytic τ.length (catalyticTape τ) 0 := by
  refine ⟨by omega, Int.natCast_nonneg τ.length, fun z => ?_⟩
  split_ifs with hz
  · have hlt : z.toNat < τ.length := by omega
    simp only [catalyticTape, hz.1, ↓reduceIte, List.getElem?_eq_getElem hlt, Option.isSome_some]
  · by_cases h0 : 0 ≤ z
    · simp only [catalyticTape, h0, ↓reduceIte]
      exact List.getElem?_eq_none (by omega)
    · simp [catalyticTape, h0]

/-- Low-level operational predicate stating that `tm` catalytically decides `A` (under `enc`) in
clean space `s` and catalytic space `c`: for every input `a` and every binary string `τ` of exact
length `c a`, clean heads stay within `[-s a, s a]`, the catalytic tape stays strictly binary on
`[0, c a)` with head in `[-1, c a]`, and `tm` halts with output `[decide (a ∈ A)]` while restoring
tape `Fin.last k` identically to `catalyticTape τ`.

Because `catalyticTape τ` places blank (`none`) endmarkers at `-1` and `c a`, this per-instance
predicate exposes `c a` to the machine; uniformity is enforced at the class level via
`Cslib.Complexity.AdmissibleCatalystBound`. -/
@[expose] def DecidesCatalytically {α : Type} {k : ℕ} {State : Type*}
    (tm : MultiTapeTM (k + 1) Bool State) (enc : α ↪ List Bool) (A : Set α)
    (s c : α → ℕ) : Prop :=
  ∀ (a : α) (τ : List Bool), τ.length = c a →
    (∀ t, CleanInWindow (s a) (tm.step^[t] (catalyticInit tm (enc a) τ))) ∧
    (∀ t, IsBinaryCatalytic (c a)
      ((tm.step^[t] (catalyticInit tm (enc a) τ)).workTapes (Fin.last k))
      ((tm.step^[t] (catalyticInit tm (enc a) τ)).workTapePos (Fin.last k))) ∧
    ∃ T, (tm.step^[T] (catalyticInit tm (enc a) τ)).Halted ∧
      (tm.step^[T] (catalyticInit tm (enc a) τ)).workTapes (Fin.last k) = catalyticTape τ ∧
      (tm.step^[T] (catalyticInit tm (enc a) τ)).output =
        [open scoped Classical in decide (a ∈ A)]

/-- Adapter that negates every bit emitted onto the write-only output tape. -/
private def negateOutputAdapter (k : ℕ) (State : Type) :
    MultiTapeNTM.Adapter k k Bool State State where
  read := id
  action _ a := { a with output := a.output.map (!·) }

/-! ### Reusable single-tape binary counter and endmarker-gating infrastructure -/

/-- Control states of the in-place single-tape binary increment/decrement gadget operating on
canonical `encNat` words (`Nat.bits`, least-significant bit first). -/
inductive BinCounterPhase : Type
  /-- Propagate an increment carry to the right. -/
  | incCarry
  /-- Propagate a decrement borrow to the right. -/
  | decBorrow
  /-- Peek one cell past the borrowed `true` bit to detect whether it is the MSB. -/
  | decPeek
  /-- Clear the MSB (`isTop = true`) or flip the borrowed `true` bit to `false`. -/
  | decClear (isTop : Bool)
  /-- Rewind left to cell `-1` and step back to cell `0`. -/
  | rewind
  deriving DecidableEq

instance : Finite BinCounterPhase :=
  Finite.of_equiv (Unit ⊕ Unit ⊕ Unit ⊕ Bool ⊕ Unit)
    { toFun
        | .inl () => .incCarry
        | .inr (.inl ()) => .decBorrow
        | .inr (.inr (.inl ())) => .decPeek
        | .inr (.inr (.inr (.inl b))) => .decClear b
        | .inr (.inr (.inr (.inr ()))) => .rewind
      invFun
        | .incCarry => .inl ()
        | .decBorrow => .inr (.inl ())
        | .decPeek => .inr (.inr (.inl ()))
        | .decClear b => .inr (.inr (.inr (.inl b)))
        | .rewind => .inr (.inr (.inr (.inr ())))
      left_inv := by rintro (⟨⟩ | ⟨⟩ | ⟨⟩ | b | ⟨⟩) <;> rfl
      right_inv := by rintro (_ | _ | _ | b | _) <;> rfl }

/-- One step of the single-tape binary counter gadget on `(phase, sym)` returning
`(write, move, nextPhase?)`, where `none` signals return to the host machine at head `0`. -/
private def binCounterTr (ph : BinCounterPhase) (sym : Option Bool) :
    Option (Option Bool) × SignType × Option BinCounterPhase :=
  match ph with
  | .incCarry =>
    match sym with
    | some true => (some (some false), 1, some .incCarry)
    | _ => (some (some true), -1, some .rewind)
  | .decBorrow =>
    match sym with
    | some false => (some (some true), 1, some .decBorrow)
    | some true => (none, 1, some .decPeek)
    | none => (none, 0, none)
  | .decPeek => (none, -1, some (.decClear sym.isNone))
  | .decClear isTop => (if isTop then some none else some (some false), -1, some .rewind)
  | .rewind =>
    match sym with
    | some _ => (none, -1, some .rewind)
    | none => (none, 1, none)

/-- Apply one `binCounterTr` step to a single tape-and-head configuration `(phase?, tape, pos)`. -/
def binCounterStep :
    Option BinCounterPhase × (ℤ → Option Bool) × ℤ →
    Option BinCounterPhase × (ℤ → Option Bool) × ℤ
  | (none, tape, pos) => (none, tape, pos)
  | (some ph, tape, pos) =>
    let (wr, mv, nxt) := binCounterTr ph (tape pos)
    let tape' := match wr with | none => tape | some v => Function.update tape pos v
    (nxt, tape', pos + mv)

private theorem tapeOfList_set {w : List Bool} {i : ℕ} (hi : i < w.length) (b : Bool) :
    Function.update (tapeOfList w) (i : ℤ) (some b) = tapeOfList (w.set i b) := by
  funext z
  cases z with
  | negSucc _ => simp [Function.update_of_ne]
  | ofNat n =>
    simp only [Function.update_apply, tapeOfList, Int.ofNat_eq_natCast, Nat.cast_inj]
    by_cases h : n = i
    · subst h
      simp [List.getElem?_set_self hi]
    · simp [h, List.getElem?_set_ne (Ne.symm h)]

private theorem tapeOfList_pop (pre : List Bool) (b : Bool) :
    Function.update (tapeOfList (pre ++ [b])) (pre.length : ℤ) none = tapeOfList pre := by
  funext z
  cases z with
  | negSucc _ => simp [Function.update_of_ne]
  | ofNat n =>
    simp only [Function.update_apply, tapeOfList, Int.ofNat_eq_natCast, Nat.cast_inj,
      List.getElem?_append]
    rcases lt_trichotomy n pre.length with h | rfl | h
    · simp [Nat.ne_of_lt h, h]
    · simp
    · simp [Nat.ne_of_gt h, Nat.not_lt.mpr h.le, show n - pre.length ≠ 0 by omega]

private def CounterReaches (B u : ℕ)
    (s₀ s₁ : Option BinCounterPhase × (ℤ → Option Bool) × ℤ) : Prop :=
  binCounterStep^[u] s₀ = s₁ ∧
  ∀ t ≤ u, (binCounterStep^[t] s₀).2.2.natAbs ≤ B ∧ (t < u → (binCounterStep^[t] s₀).1.isSome)

private theorem counterReaches_cons {ph : BinCounterPhase} {tp : ℤ → Option Bool} {pos : ℤ}
    {s₁ s₂ : Option BinCounterPhase × (ℤ → Option Bool) × ℤ} {u B B' : ℕ}
    (hs : binCounterStep (some ph, tp, pos) = s₁) (hp0 : pos.natAbs ≤ B') (hB : B ≤ B')
    (h : CounterReaches B u s₁ s₂) :
    CounterReaches B' (u + 1) (some ph, tp, pos) s₂ := by
  refine ⟨?_, fun t ht => ?_⟩
  · rw [Function.iterate_succ_apply, hs]
    exact h.1
  · cases t with
    | zero => exact ⟨hp0, fun _ => rfl⟩
    | succ t =>
      rw [Function.iterate_succ_apply, hs]
      exact ⟨(h.2 t (by omega)).1.trans hB, fun hlt => (h.2 t (by omega)).2 (by omega)⟩

private theorem binCounter_rewind (xs : List Bool) :
    ∀ j ≤ xs.length,
      CounterReaches (xs.length + 1) (j + 1)
        (some .rewind, tapeOfList xs, (j : ℤ) - 1) (none, tapeOfList xs, 0)
  | 0, _ => by
    have hs : binCounterStep (some .rewind, tapeOfList xs, ((0 : ℕ) : ℤ) - 1) =
        (none, tapeOfList xs, 0) := by
      simp [binCounterStep, binCounterTr, show tapeOfList xs (-1) = none from rfl]
    exact counterReaches_cons hs (by simp) le_rfl ⟨rfl, fun t ht => by
      obtain rfl : t = 0 := by omega
      exact ⟨by simp, fun h => by omega⟩⟩
  | j + 1, hj => by
    have hread : tapeOfList xs (((j + 1 : ℕ) : ℤ) - 1) = some (xs[j]'(by omega)) := by
      rw [show (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) by omega, tapeOfList_ofNat,
        List.getElem?_eq_getElem (by omega)]
    have hs : binCounterStep (some .rewind, tapeOfList xs, ((j + 1 : ℕ) : ℤ) - 1) =
        (some .rewind, tapeOfList xs, (j : ℤ) - 1) := by
      simp only [binCounterStep, hread, binCounterTr, SignType.coe_neg, SignType.coe_one]
      congr 2
      omega
    exact counterReaches_cons hs (by omega) le_rfl (binCounter_rewind xs j (by omega))

private lemma binCounterStep_set {ph ph' : BinCounterPhase} {pre suf : List Bool} {b b' : Bool}
    {mv : SignType} (htr : binCounterTr ph (some b) = (some (some b'), mv, some ph')) :
    binCounterStep (some ph, tapeOfList (pre ++ b :: suf), (pre.length : ℤ)) =
      (some ph', tapeOfList (pre ++ b' :: suf), (pre.length : ℤ) + mv) := by
  simp only [binCounterStep, tapeOfList_ofNat, List.getElem?_append_right le_rfl,
    Nat.sub_self, List.getElem?_cons_zero, htr]
  rw [tapeOfList_set (by simp), show (pre ++ b :: suf).set pre.length b' =
    pre ++ b' :: suf by simp]

private lemma counterReaches_toRewind {ph : BinCounterPhase} {tp : ℤ → Option Bool}
    {pre xs : List Bool} {B : ℕ} (hB : xs.length + 1 ≤ B) (hj : pre.length ≤ xs.length)
    (hs : binCounterStep (some ph, tp, pre.length) =
      (some .rewind, tapeOfList xs, (pre.length : ℤ) - 1)) :
    CounterReaches B (pre.length + 2) (some ph, tp, pre.length) (none, tapeOfList xs, 0) :=
  counterReaches_cons hs (by omega) hB (binCounter_rewind xs pre.length hj)

private lemma counterReaches_advance {ph : BinCounterPhase} {pre suf suf' : List Bool} {b b' : Bool}
    {u : ℕ} (htr : binCounterTr ph (some b) = (some (some b'), 1, some ph))
    (h : CounterReaches ((pre ++ [b']).length + suf.length + 2) u
      (some ph, tapeOfList ((pre ++ [b']) ++ suf), (pre ++ [b']).length)
      (none, tapeOfList ((pre ++ [b']) ++ suf'), 0)) :
    CounterReaches (pre.length + (b :: suf).length + 2) (u + 1)
      (some ph, tapeOfList (pre ++ b :: suf), pre.length)
      (none, tapeOfList (pre ++ b' :: suf'), 0) := by
  have hs := (binCounterStep_set (pre := pre) (suf := suf) htr).trans
    (by simp [List.append_assoc] : (_, _, (pre.length : ℤ) + (1 : SignType)) =
      (some ph, tapeOfList ((pre ++ [b']) ++ suf), ((pre ++ [b']).length : ℤ)))
  simp only [List.length_append, List.length_singleton] at h
  exact counterReaches_cons hs (by omega)
    (show pre.length + 1 + suf.length + 2 ≤ pre.length + (suf.length + 1) + 2 by omega)
    (by simpa [List.append_assoc] using h)

private theorem binCounter_inc (suf : List Bool) :
    ∀ pre : List Bool, ∃ u : ℕ, 1 ≤ u ∧ u ≤ pre.length + 2 * suf.length + 3 ∧
      CounterReaches (pre.length + suf.length + 2) u
        (some .incCarry, tapeOfList (pre ++ suf), pre.length)
        (none, tapeOfList (pre ++ Cslib.Encoding.bitsSucc suf), 0) := by
  induction suf with
  | nil =>
    intro pre
    exact ⟨pre.length + 2, by omega, by simp, counterReaches_toRewind (by simp) (by simp)
      (by simp [binCounterStep, binCounterTr, ← tapeOfList_append_single, sub_eq_add_neg])⟩
  | cons b rest ih =>
    intro pre
    cases b with
    | false =>
      exact ⟨pre.length + 2, by omega, show _ ≤ pre.length + 2 * (rest.length + 1) + 3 by omega,
        counterReaches_toRewind (by simp) (by simp)
          ((binCounterStep_set (ph := .incCarry) (pre := pre) (suf := rest) (b := false) rfl).trans
            (by simp [sub_eq_add_neg]))⟩
    | true =>
      obtain ⟨u, hu1, hub, hreach⟩ := ih (pre ++ [false])
      simp only [List.length_append, List.length_singleton] at hub
      exact ⟨u + 1, by omega, show _ ≤ pre.length + 2 * (rest.length + 1) + 3 by omega,
        counterReaches_advance (b := true) (b' := false) rfl hreach⟩

private theorem getLast_encNat_ne_zero {n : ℕ} (hn : n ≠ 0) :
    (encNat n).getLast (by simpa [encNat_apply] using hn) = true := by
  induction n using Nat.binaryRec with
  | zero => exact absurd rfl hn
  | bit b m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · cases b with
      | false => exact absurd (by simp [Nat.bit_val]) hn
      | true => simp [encNat_apply]
    · simpa [encNat_apply, Nat.bits_append_bit _ _ (fun h => absurd h hm),
        List.getLast_cons (by simpa using hm : m.bits ≠ [])] using ih hm

private theorem binCounter_dec (suf : List Bool) (hne : suf ≠ []) (hlast : suf.getLast hne = true) :
    ∀ pre : List Bool, ∃ u : ℕ, 1 ≤ u ∧ u ≤ pre.length + 2 * suf.length + 5 ∧
      CounterReaches (pre.length + suf.length + 2) u
        (some .decBorrow, tapeOfList (pre ++ suf), pre.length)
        (none, tapeOfList (pre ++ Cslib.Encoding.bitsPred suf), 0) := by
  induction suf with
  | nil => exact absurd rfl hne
  | cons b rest ih =>
    intro pre
    cases b with
    | true =>
      have hs1 : binCounterStep (some .decBorrow, tapeOfList (pre ++ true :: rest), pre.length) =
          (some .decPeek, tapeOfList (pre ++ true :: rest), (pre.length : ℤ) + 1) := by
        simp [binCounterStep, binCounterTr]
      have hs2 : binCounterStep (some .decPeek, tapeOfList (pre ++ true :: rest),
          (pre.length : ℤ) + 1) = (some (BinCounterPhase.decClear rest.isEmpty),
            tapeOfList (pre ++ true :: rest), (pre.length : ℤ)) := by
        rw [show (pre.length : ℤ) + 1 = ((pre.length + 1 : ℕ) : ℤ) by omega, binCounterStep,
          tapeOfList_ofNat, List.getElem?_append_right (by omega),
          show pre.length + 1 - pre.length = 1 by omega]
        cases rest <;> simp [binCounterTr]
      have hs3 : binCounterStep (some (.decClear rest.isEmpty), tapeOfList (pre ++ true :: rest),
          pre.length) = (some .rewind, tapeOfList (pre ++ Cslib.Encoding.bitsPred (true :: rest)),
            (pre.length : ℤ) - 1) := by
        cases rest with
        | nil => simp [binCounterStep, binCounterTr, Cslib.Encoding.bitsPred, tapeOfList_pop,
            sub_eq_add_neg]
        | cons c cs =>
          exact (binCounterStep_set (ph := .decClear false) (pre := pre) (suf := c :: cs)
            (b := true) rfl).trans (by simp [Cslib.Encoding.bitsPred, sub_eq_add_neg])
      have hB : (pre ++ Cslib.Encoding.bitsPred (true :: rest)).length + 1 ≤
          pre.length + (true :: rest).length + 2 := by
        simpa [List.length_append, Nat.add_assoc] using
          Nat.le_succ_of_le (Cslib.Encoding.length_bitsPred_le (true :: rest))
      exact ⟨pre.length + 4, by omega, show _ ≤ pre.length + 2 * (rest.length + 1) + 5 by omega,
        counterReaches_cons hs1 (by omega) le_rfl (counterReaches_cons hs2 (by omega) le_rfl
          (counterReaches_toRewind hB (by simp) hs3))⟩
    | false =>
      have hrne : rest ≠ [] := fun h => by simp [h] at hlast
      obtain ⟨u, hu1, hub, hreach⟩ :=
        ih hrne (by simpa [List.getLast_cons hrne] using hlast) (pre ++ [true])
      simp only [List.length_append, List.length_singleton] at hub
      exact ⟨u + 1, by omega, show _ ≤ pre.length + 2 * (rest.length + 1) + 5 by omega,
        counterReaches_advance (b := false) (b' := true) rfl hreach⟩

/-- Unified specification of `binCounterStep` for incrementing (`dir = -1`) or decrementing
(`dir = 1`, where `rem = 0` terminates in one step leaving empty `encNat 0 = []` unchanged) an
`encNat` counter tape, used by both deterministic and nondeterministic endmarker gating. -/
theorem binCounter_run {rem : ℕ} {dir : SignType} (hdir : dir ≠ 0) :
    let ph := if dir = -1 then BinCounterPhase.incCarry else BinCounterPhase.decBorrow
    let rem' := ((rem : ℤ) - dir).toNat
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ 2 * (encNat rem).length + 5 ∧
      binCounterStep^[u] (some ph, tapeOfList (encNat rem), 0) =
        (none, tapeOfList (encNat rem'), 0) ∧
      ∀ t ≤ u,
        let (ph?, _, pos) := binCounterStep^[t] (some ph, tapeOfList (encNat rem), 0)
        pos.natAbs ≤ (encNat rem).length + 2 ∧ (t < u → ph?.isSome) := by
  cases dir with
  | zero => exact absurd rfl hdir
  | neg_one =>
    obtain ⟨u, hu1, hub, hend, hpre⟩ := binCounter_inc (encNat rem) []
    simp only [List.length_nil, zero_add, List.nil_append, Nat.cast_zero] at hub hend hpre
    exact ⟨u, hu1, hub.trans (by omega), by simpa only [↓reduceIte,
      show ((rem : ℤ) - (-1 : SignType)).toNat = rem + 1 by simp,
      ← Cslib.Encoding.bitsSucc_encNat] using hend, fun t ht => by simpa using hpre t ht⟩
  | one =>
    rcases eq_or_ne rem 0 with rfl | hrem
    · refine ⟨1, le_rfl, by simp, by simp [binCounterStep, binCounterTr, encNat_apply],
        fun t ht => ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl <;>
        simp [binCounterStep, binCounterTr, encNat_apply]
    · obtain ⟨u, hu1, hub, hend, hpre⟩ := binCounter_dec (encNat rem)
        (by simpa [encNat_apply] using hrem) (getLast_encNat_ne_zero hrem) []
      simp only [List.length_nil, zero_add, List.nil_append, Nat.cast_zero] at hub hend hpre
      exact ⟨u, hu1, hub, by simpa only [show (1 : SignType) ≠ -1 by decide, ↓reduceIte,
        show ((rem : ℤ) - (1 : SignType)).toNat = rem - 1 by simp,
        ← Cslib.Encoding.bitsPred_encNat] using hend,
        fun t ht => by simpa only [show (1 : SignType) ≠ -1 by decide, ↓reduceIte] using hpre t ht⟩

/-- Translate one `(k + 1)`-tape action into a `(k + 2)`-tape endmarker-gated action on
`State ⊕ (State × BinCounterPhase)`, gating catalytic writes whenever `isEnd = true`. -/
@[expose] def gateAction {k : ℕ} {State : Type*} (isEnd : Bool)
    (act : Action (k + 1) Bool State) :
    Action (k + 2) Bool (State ⊕ (State × BinCounterPhase)) :=
  let catAct := act.workTapes (Fin.last k)
  let nextSt : Option (State ⊕ (State × BinCounterPhase)) :=
    match act.state with
    | none => none
    | some q' =>
      match catAct.2 with
      | 0 => some (.inl q')
      | -1 => some (.inr (q', .incCarry))
      | 1 => some (.inr (q', .decBorrow))
  ⟨act.inputTape,
    Fin.lastCases (if isEnd then none else catAct.1, catAct.2)
      (Fin.lastCases (none, 0) fun j => act.workTapes j.castSucc),
    act.output, nextSt⟩

/-- Lift one `binCounterTr` step onto tape `(Fin.last k).castSucc` of a `(k + 2)`-tape machine,
leaving the input head, output, and all other work tapes unchanged. -/
def gateCounterAction {k : ℕ} {State : Type*} (q : State) (ph : BinCounterPhase)
    (sym : Option Bool) : Action (k + 2) Bool (State ⊕ (State × BinCounterPhase)) :=
  let (wr, mv, nxt) := binCounterTr ph sym
  ⟨0, fun i => if i = (Fin.last k).castSucc then (wr, mv) else (none, 0), none,
    some (nxt.elim (.inl q) fun ph' => .inr (q, ph'))⟩

/-- Coupling invariant between a catalytic configuration `v` at catalyst length `c₁` and its
endmarker-gated simulation `g` on a larger catalyst `τ₂` of length `c₂ ≥ c₁`. -/
@[expose] def GateCouple {k : ℕ} {State : Type*} {w : List Bool}
    (c₁ : ℕ) (τ₂ : List Bool) (v : Cfg (k + 1) Bool State w)
    (g : Cfg (k + 2) Bool (State ⊕ (State × BinCounterPhase)) w) : Prop :=
  ∃ (physCat remTape : ℤ → Option Bool),
    (∀ z : ℤ, physCat z = if z < c₁ then v.workTapes (Fin.last k) z else catalyticTape τ₂ z) ∧
    (v.state.isSome →
      remTape = tapeOfList (encNat ((c₁ : ℤ) - v.workTapePos (Fin.last k)).toNat)) ∧
    g = ⟨v.state.map .inl, v.inputPos,
      Fin.lastCases physCat (Fin.lastCases remTape fun j => v.workTapes j.castSucc),
      Fin.lastCases (v.workTapePos (Fin.last k))
        (Fin.lastCases 0 fun j => v.workTapePos j.castSucc),
      v.output⟩

/-- Combined clean-window and binary-catalyst lift for any gated configuration whose virtual clean
tapes lie in `[-s, s]`, binary counter head lies in `[-(s + 4), s + 4]`, and physical catalyst
agrees with `v` on `[0, c₁)` and `τ₂` beyond `c₁`. -/
theorem gateCfg_clean_cat {k : ℕ} {State : Type*} {w : List Bool} {s c₁ c₂ : ℕ} {τ₂ : List Bool}
    {v : Cfg (k + 1) Bool State w} {st' : Option (State ⊕ (State × BinCounterPhase))}
    {rt pc : ℤ → Option Bool} {rp : ℤ} (hle : c₁ ≤ c₂) (hτ₂ : τ₂.length = c₂)
    (hcv : CleanInWindow s v)
    (hbv : IsBinaryCatalytic c₁ (v.workTapes (Fin.last k)) (v.workTapePos (Fin.last k)))
    (hrp : rp.natAbs ≤ s + 4)
    (hpc : ∀ z : ℤ, pc z = if z < c₁ then v.workTapes (Fin.last k) z else catalyticTape τ₂ z) :
    let g : Cfg (k + 2) Bool (State ⊕ (State × BinCounterPhase)) w :=
      ⟨st', v.inputPos, Fin.lastCases pc (Fin.lastCases rt fun j => v.workTapes j.castSucc),
        Fin.lastCases (v.workTapePos (Fin.last k))
          (Fin.lastCases rp fun j => v.workTapePos j.castSucc), v.output⟩
    CleanInWindow (s + 4) g ∧
      IsBinaryCatalytic c₂ (g.workTapes (Fin.last (k + 1))) (g.workTapePos (Fin.last (k + 1))) := by
  refine ⟨fun i => ?_, ?_⟩
  · induction i using Fin.lastCases with
    | last => simpa using hrp
    | cast j => simpa only [Fin.lastCases_castSucc] using (hcv j).trans (Nat.le_add_right s 4)
  · simp only [Fin.lastCases_last]
    refine ⟨hbv.1, hbv.2.1.trans (by exact_mod_cast hle), fun z => ?_⟩
    rw [hpc z]
    by_cases hz : z < c₁
    · simp only [hz, ↓reduceIte]
      have hvz := hbv.2.2 z
      split_ifs at hvz ⊢ <;> omega
    · simp only [hz, ↓reduceIte]
      have hτz := (isBinaryCatalytic_catalyticTape τ₂).2.2 z
      rwa [hτ₂] at hτz

/-- A `GateCouple` preserves halting and emitted output between virtual and gated configurations. -/
theorem GateCouple.halted_and_output {k : ℕ} {State : Type*} {w : List Bool} {c₁ : ℕ}
    {τ₂ : List Bool} {v : Cfg (k + 1) Bool State w}
    {g : Cfg (k + 2) Bool (State ⊕ (State × BinCounterPhase)) w}
    (hcp : GateCouple c₁ τ₂ v g) : (g.Halted ↔ v.Halted) ∧ g.output = v.output := by
  obtain ⟨_, _, _, _, rfl⟩ := hcp
  simp [Cfg.Halted]

/-- Restoration of the prefix `τ₂.take c₁` restores the full catalyst `τ₂` across `GateCouple`. -/
theorem gateCouple_restores {c₁ : ℕ} {τ₂ : List Bool} {physCat : ℤ → Option Bool}
    (hcp : ∀ z : ℤ, physCat z =
      if z < c₁ then catalyticTape (τ₂.take c₁) z else catalyticTape τ₂ z) :
    physCat = catalyticTape τ₂ := by
  funext z
  rw [hcp z]
  by_cases hz : z < c₁
  · simp only [hz, ↓reduceIte]
    cases z with
    | negSucc _ => simp [catalyticTape]
    | ofNat n =>
      change (n : ℤ) < (c₁ : ℤ) at hz
      have hn : n < c₁ := by omega
      simp [catalyticTape, List.getElem?_take_of_lt hn]
  · simp only [hz, ↓reduceIte]

/-- Single virtual-to-physical action lemma for `gateAction`: on any coupled running configuration
`g`, the virtual work symbols match `v.workTapeSymbols` and applying `gateAction` advances `v` by
`act` while preserving the split physical catalyst invariant. -/
theorem gateCouple_apply_action {k : ℕ} {State : Type*} {w : List Bool}
    {c₁ : ℕ} {τ₂ : List Bool} {v : Cfg (k + 1) Bool State w}
    {g : Cfg (k + 2) Bool (State ⊕ (State × BinCounterPhase)) w}
    (hq : v.state.isSome) (hbin : IsBinaryCatalytic c₁ (v.workTapes (Fin.last k))
      (v.workTapePos (Fin.last k)))
    (hcp : GateCouple c₁ τ₂ v g) (act : Action (k + 1) Bool State) :
    let rem := ((c₁ : ℤ) - v.workTapePos (Fin.last k)).toNat
    let isEnd := (g.workTapeSymbols (Fin.last k).castSucc).isNone
    (Fin.lastCases (if isEnd then none else g.workTapeSymbols (Fin.last (k + 1)))
      fun j => g.workTapeSymbols j.castSucc.castSucc) = v.workTapeSymbols ∧
    ∃ physCat' : ℤ → Option Bool,
      (∀ z : ℤ, physCat' z =
        if z < c₁ then (act.apply v).workTapes (Fin.last k) z else catalyticTape τ₂ z) ∧
      (gateAction isEnd act).apply g =
        ⟨(gateAction isEnd act).state, (act.apply v).inputPos,
          Fin.lastCases physCat' (Fin.lastCases (tapeOfList (encNat rem))
            fun j => (act.apply v).workTapes j.castSucc),
          Fin.lastCases ((act.apply v).workTapePos (Fin.last k))
            (Fin.lastCases 0 fun j => (act.apply v).workTapePos j.castSucc),
          (act.apply v).output⟩ := by
  obtain ⟨physCat, remTape, hphys, hremT, rfl⟩ := hcp
  have hremEq := hremT hq
  subst hremEq
  set rem := ((c₁ : ℤ) - v.workTapePos (Fin.last k)).toNat
  have hremInt : (rem : ℤ) = (c₁ : ℤ) - v.workTapePos (Fin.last k) := by
    have := hbin.2.1
    omega
  have hisEnd : (tapeOfList (encNat rem) 0).isNone = decide (rem = 0) := by
    rw [tapeOfList_zero]
    by_cases h0 : rem = 0
    · simp [h0, encNat_apply]
    · cases hb : encNat rem with
      | nil => exact absurd (by simpa [encNat_apply] using hb) h0
      | cons _ _ => simp [h0]
  refine ⟨funext fun i => ?_, ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last, Cfg.workTapeSymbols, Fin.lastCases_castSucc, hisEnd]
      by_cases hr0 : rem = 0
      · have hp : v.workTapePos (Fin.last k) = c₁ := by omega
        have hnone := hbin.2.2 (v.workTapePos (Fin.last k))
        simp only [hp, lt_self_iff_false, and_false, ↓reduceIte] at hnone
        simp [hr0, hp, hnone]
      · simp [hr0, hphys _, show v.workTapePos (Fin.last k) < c₁ by omega]
    | cast _ => simp [Cfg.workTapeSymbols]
  · refine ⟨match (if (tapeOfList (encNat rem) 0).isNone then none
          else (act.workTapes (Fin.last k)).1) with
        | none => physCat
        | some sym => Function.update physCat (v.workTapePos (Fin.last k)) sym,
      fun z => ?_, ?_⟩
    · rw [hisEnd]
      by_cases hr0 : rem = 0
      · simp only [hr0, decide_true, ↓reduceIte]
        rw [hphys z]
        split_ifs with hz
        · cases hwr : (act.workTapes (Fin.last k)).1 with
          | none => simp [Action.apply, hwr]
          | some _ => simp [Action.apply, hwr,
              Function.update_of_ne (by omega : z ≠ v.workTapePos (Fin.last k))]
        · rfl
      · simp only [hr0, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases hwr : (act.workTapes (Fin.last k)).1 with
        | none => simpa [Action.apply, hwr] using hphys z
        | some _ =>
          by_cases hzeq : z = v.workTapePos (Fin.last k)
          · subst hzeq
            simp [Action.apply, hwr, show v.workTapePos (Fin.last k) < c₁ by omega]
          · simp [Function.update_of_ne hzeq, Action.apply, hwr, hphys z]
    · refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl
      · induction i using Fin.lastCases with
        | last =>
          simp only [Action.apply, gateAction, Cfg.workTapeSymbols, Fin.lastCases_last,
            Fin.lastCases_castSucc]
          cases (tapeOfList (encNat rem) 0).isNone <;> cases (act.workTapes (Fin.last k)).1 <;> simp
        | cast j => induction j using Fin.lastCases <;> simp [Action.apply, gateAction]
      · induction i using Fin.lastCases with
        | last => simp [Action.apply, gateAction]
        | cast j => induction j using Fin.lastCases <;> simp [Action.apply, gateAction]

/-- Apply one `gateCounterAction` step, advancing only tape `(Fin.last k).castSucc` by
`binCounterStep`. -/
theorem gateCounterAction_apply {k : ℕ} {State : Type*} {w : List Bool}
    (q : State) (ph : BinCounterPhase) (inp : Fin (w.length + 2))
    (clean : Fin k → ℤ → Option Bool) (cleanPos : Fin k → ℤ)
    (catTape : ℤ → Option Bool) (catPos : ℤ) (out : List Bool)
    (remTape : ℤ → Option Bool) (remPos : ℤ) :
    (gateCounterAction (k := k) q ph (remTape remPos)).apply
      ⟨some (.inr (q, ph)), inp, Fin.lastCases catTape (Fin.lastCases remTape clean),
        Fin.lastCases catPos (Fin.lastCases remPos cleanPos), out⟩ =
      let (st', tape', pos') := binCounterStep (some ph, remTape, remPos)
      ⟨some (st'.elim (.inl q) fun ph' => .inr (q, ph')),
        inp, Fin.lastCases catTape (Fin.lastCases tape' clean),
        Fin.lastCases catPos (Fin.lastCases pos' cleanPos), out⟩ := by
  dsimp only [gateCounterAction, binCounterStep]
  rcases htr : binCounterTr ph (remTape remPos) with ⟨wr, mv, nxt⟩
  have hneLast : Fin.last (k + 1) ≠ (Fin.last k).castSucc := (Fin.castSucc_ne_last _).symm
  refine Cfg.ext rfl (by simp [Action.apply]) (funext fun i => ?_) (funext fun i => ?_)
    (by simp [Action.apply])
  · induction i using Fin.lastCases with
    | last => simp [Action.apply, hneLast]
    | cast j =>
      induction j using Fin.lastCases with
      | last => cases wr <;> simp [Action.apply]
      | cast r =>
        have hne : r.castSucc.castSucc ≠ (Fin.last k).castSucc :=
          fun h => Fin.castSucc_ne_last r (Fin.castSucc_inj.mp h)
        simp [Action.apply, hne]
  · induction i using Fin.lastCases with
    | last => simp [Action.apply, hneLast]
    | cast j =>
      induction j using Fin.lastCases with
      | last => simp [Action.apply]
      | cast r =>
        have hne : r.castSucc.castSucc ≠ (Fin.last k).castSucc :=
          fun h => Fin.castSucc_ne_last r (Fin.castSucc_inj.mp h)
        simp [Action.apply, hne]

/-- Transport `CleanInWindow (s + 4)` and `IsBinaryCatalytic c₂` across a tape embedding `emb`
preserving the last tape onto zeroed auxiliary heads. -/
theorem embed_clean_cat {kP k : ℕ} {State : Type*} {w : List Bool} {D s c₂ : ℕ}
    {emb : Fin (k + 2) ↪ Fin (kP + k + 2)} {g : Cfg (k + 2) Bool State w}
    {tapes : Fin (kP + k + 2) → ℤ → Option Bool} {heads : Fin (kP + k + 2) → ℤ}
    (hD5 : 5 ≤ D) (hembLast : emb (Fin.last (k + 1)) = Fin.last (kP + k + 1))
    (hpos0 : ∀ i, heads i = 0)
    (hgc : CleanInWindow (s + 4) g ∧
      IsBinaryCatalytic c₂ (g.workTapes (Fin.last (k + 1))) (g.workTapePos (Fin.last (k + 1)))) :
    CleanInWindow (D * (s + 1)) (embed emb g tapes heads) ∧
    IsBinaryCatalytic c₂ ((embed emb g tapes heads).workTapes (Fin.last (kP + k + 1)))
      ((embed emb g tapes heads).workTapePos (Fin.last (kP + k + 1))) := by
  refine ⟨fun i => ?_, by
    simpa [← hembLast, embed_workTapes_embed, embed_workTapePos_embed] using hgc.2⟩
  by_cases hi : i.castSucc ∈ Set.range emb
  · obtain ⟨j, hj⟩ := hi
    rw [← hj, embed_workTapePos_embed]
    induction j using Fin.lastCases with
    | last => exact (Fin.castSucc_ne_last i (by rw [← hj, hembLast])).elim
    | cast r => exact (hgc.1 r).trans (by nlinarith)
  · simp [embed, partialInv_eq_none emb hi, hpos0]

/-- Binary encoding length of the remaining catalytic distance `c₁ - pos` under `c₁ ≤ 2 ^ s`. -/
theorem encNat_rem_length_le {s c₁ : ℕ} {pos : ℤ}
    (haddr : c₁ ≤ 2 ^ s) (hlo : -1 ≤ pos) :
    (encNat ((c₁ : ℤ) - pos).toNat).length ≤ s + 2 := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have h4 : 2 ^ (s + 2) = 4 * 2 ^ s := by ring
  exact Nat.size_le.mpr (by omega)

/-- Initial `GateCouple` invariant established right after phase-0 catalyst-length preparation. -/
private theorem gateCouple_of_prep {k : ℕ} {State : Type*} {w τ₂ : List Bool} {c₁ : ℕ}
    {q₀ : State} {g : Cfg (k + 2) Bool (State ⊕ (State × BinCounterPhase)) w}
    (hst : g.state = some (.inl q₀)) (hinp : g.inputPos = 1) (hout : g.output = [])
    (hpos : ∀ i : Fin (k + 2), g.workTapePos i = 0)
    (hcat : g.workTapes (Fin.last (k + 1)) = catalyticTape τ₂)
    (hrem : g.workTapes (Fin.last k).castSucc = tapeOfList (encNat c₁))
    (hcl : ∀ j : Fin k, g.workTapes j.castSucc.castSucc = fun _ => none) :
    GateCouple c₁ τ₂
      ⟨some q₀, 1, fun i => if i = Fin.last k then catalyticTape (τ₂.take c₁) else fun _ => none,
        fun _ => 0, []⟩ g := by
  refine ⟨catalyticTape τ₂, tapeOfList (encNat c₁), fun z => ?_, fun _ => by simp,
    Cfg.ext hst hinp (funext fun i => ?_) (funext fun i => ?_) hout⟩
  · by_cases hz : z < c₁
    · simp only [hz, ↓reduceIte]
      cases z with
      | negSucc _ => simp [catalyticTape]
      | ofNat n =>
        change (n : ℤ) < c₁ at hz
        simp [catalyticTape, List.getElem?_take_of_lt (by omega : n < c₁)]
    · simp only [hz, ↓reduceIte]
  · induction i using Fin.lastCases with
    | last => simpa using hcat
    | cast j =>
      induction j using Fin.lastCases with
      | last => simpa using hrem
      | cast r => simpa [Fin.castSucc_ne_last] using hcl r
  · induction i using Fin.lastCases with
    | last => simpa using hpos (Fin.last (k + 1))
    | cast j => induction j using Fin.lastCases <;> simpa using hpos _

/-- Gating wrapper that runs `tm` on a catalyst of length `c₂ ≥ c₁` by keeping `rem = c₁ - catPos`
in binary on tape `(Fin.last k).castSucc` and hiding the physical symbol whenever `rem = 0`. -/
private noncomputable def gateTM {k : ℕ} {State : Type*} (tm : MultiTapeTM (k + 1) Bool State) :
    MultiTapeTM (k + 2) Bool (State ⊕ (State × BinCounterPhase)) :=
  MultiTapeTM.ofTr (.inl tm.q₀) fun st inp work =>
    match st with
    | .inl q =>
      let isEnd := (work (Fin.last k).castSucc).isNone
      let virt : Fin (k + 1) → Option Bool :=
        Fin.lastCases (if isEnd then none else work (Fin.last (k + 1)))
          fun j => work j.castSucc.castSucc
      gateAction isEnd (tm.tr q inp virt)
    | .inr (q, ph) => gateCounterAction q ph (work (Fin.last k).castSucc)

private theorem gateTM_counter_iter {k : ℕ} {State : Type*} {w : List Bool}
    (tm : MultiTapeTM (k + 1) Bool State) {q : State} {inp : Fin (w.length + 2)}
    {clean : Fin k → ℤ → Option Bool} {cleanPos : Fin k → ℤ}
    {catTape : ℤ → Option Bool} {catPos : ℤ} {out : List Bool}
    {ph : BinCounterPhase} {remTape : ℤ → Option Bool} {remPos : ℤ} :
    ∀ t : ℕ, (∀ i < t, (binCounterStep^[i] (some ph, remTape, remPos)).1.isSome) →
      let (st', tape', pos') := binCounterStep^[t] (some ph, remTape, remPos)
      (gateTM tm).step^[t]
        ⟨some (.inr (q, ph)), inp, Fin.lastCases catTape (Fin.lastCases remTape clean),
          Fin.lastCases catPos (Fin.lastCases remPos cleanPos), out⟩ =
        ⟨some (st'.elim (.inl q) fun ph' => .inr (q, ph')),
          inp, Fin.lastCases catTape (Fin.lastCases tape' clean),
          Fin.lastCases catPos (Fin.lastCases pos' cleanPos), out⟩
  | 0, _ => rfl
  | t + 1, hsome => by
    have ih := gateTM_counter_iter tm (q := q) (inp := inp) (clean := clean) (cleanPos := cleanPos)
      (catTape := catTape) (catPos := catPos) (out := out) (ph := ph) (remTape := remTape)
      (remPos := remPos) t fun i hi => hsome i (by omega)
    obtain ⟨ph', hph'⟩ := Option.isSome_iff_exists.mp (hsome t (by omega))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rcases hres : binCounterStep^[t] (some ph, remTape, remPos) with ⟨r1, r2, r3⟩
    rw [hres] at hph'
    simp only at hph'
    subst hph'
    rw [step_of_state (q := .inr (q, ph')) rfl, gateTM, tr_ofTr]
    simpa [Cfg.workTapeSymbols] using gateCounterAction_apply q ph' inp clean cleanPos
      catTape catPos out r2 r3

private lemma gateTM_sim_step_none {k : ℕ} {State : Type*} {w : List Bool}
    (tm : MultiTapeTM (k + 1) Bool State) {s c₁ c₂ : ℕ} {τ₂ : List Bool}
    {v : Cfg (k + 1) Bool State w}
    {g : Cfg (k + 2) Bool (State ⊕ (State × BinCounterPhase)) w}
    (hq : v.state = none) (hle : c₁ ≤ c₂) (hτ₂ : τ₂.length = c₂)
    (hclean : CleanInWindow s v)
    (hbin : IsBinaryCatalytic c₁ (v.workTapes (Fin.last k)) (v.workTapePos (Fin.last k)))
    (hcp : GateCouple c₁ τ₂ v g) :
    ∃ u : ℕ, 1 ≤ u ∧ GateCouple c₁ τ₂ (tm.step v) ((gateTM tm).step^[u] g) ∧
      ∀ t ≤ u, CleanInWindow (s + 4) ((gateTM tm).step^[t] g) ∧
        IsBinaryCatalytic c₂ (((gateTM tm).step^[t] g).workTapes (Fin.last (k + 1)))
          (((gateTM tm).step^[t] g).workTapePos (Fin.last (k + 1))) := by
  obtain ⟨pc, rt, hp, _, rfl⟩ := hcp
  rw [step_of_halt hq]
  refine ⟨1, le_rfl, ⟨pc, rt, hp, fun h => by simp [hq] at h, by
    rw [Function.iterate_one, step_of_halt (by simp [hq])]⟩, fun t _ => by
    rw [Function.iterate_fixed (step_of_halt (by simp [hq])) t]
    exact gateCfg_clean_cat hle hτ₂ hclean hbin (by simp) hp⟩

private theorem gateTM_sim_step {k : ℕ} {State : Type*} {w : List Bool}
    (tm : MultiTapeTM (k + 1) Bool State) {s c₁ c₂ : ℕ} {τ₂ : List Bool}
    {v : Cfg (k + 1) Bool State w}
    {g : Cfg (k + 2) Bool (State ⊕ (State × BinCounterPhase)) w}
    (hle : c₁ ≤ c₂) (hτ₂ : τ₂.length = c₂) (haddr : c₁ ≤ 2 ^ s)
    (hclean : CleanInWindow s v) (hclean' : CleanInWindow s (tm.step v))
    (hbin : IsBinaryCatalytic c₁ (v.workTapes (Fin.last k)) (v.workTapePos (Fin.last k)))
    (hbin' : IsBinaryCatalytic c₁ ((tm.step v).workTapes (Fin.last k))
      ((tm.step v).workTapePos (Fin.last k)))
    (hcp : GateCouple c₁ τ₂ v g) :
    ∃ u : ℕ, 1 ≤ u ∧ GateCouple c₁ τ₂ (tm.step v) ((gateTM tm).step^[u] g) ∧
      ∀ t ≤ u, CleanInWindow (s + 4) ((gateTM tm).step^[t] g) ∧
        IsBinaryCatalytic c₂ (((gateTM tm).step^[t] g).workTapes (Fin.last (k + 1)))
          (((gateTM tm).step^[t] g).workTapePos (Fin.last (k + 1))) := by
  cases hq : v.state with
  | none => exact gateTM_sim_step_none tm hq hle hτ₂ hclean hbin hcp
  | some q =>
    set act := tm.tr q v.inputSymbol v.workTapeSymbols
    have hvstep : tm.step v = act.apply v := step_of_state hq
    obtain ⟨hvirt, pc', hpc', hg1⟩ := gateCouple_apply_action (by simp [hq]) hbin hcp act
    obtain ⟨pc, _, hp, _, hgEq⟩ := hcp
    set rem := ((c₁ : ℤ) - v.workTapePos (Fin.last k)).toNat
    rw [← hvstep] at hpc' hg1
    have hgS := (by
      rw [step_of_state (q := .inl q) (by simp [hgEq, hq]), gateTM, tr_ofTr]
      dsimp only
      rw [show g.inputSymbol = v.inputSymbol by simp [hgEq, Cfg.inputSymbol], hvirt] :
        (gateTM tm).step g = (gateAction _ act).apply g).trans hg1
    have h0 : CleanInWindow (s + 4) g ∧ IsBinaryCatalytic c₂
        (g.workTapes (Fin.last (k + 1))) (g.workTapePos (Fin.last (k + 1))) :=
      hgEq ▸ gateCfg_clean_cat hle hτ₂ hclean hbin (by simp) hp
    have hpos' := congrArg (·.workTapePos (Fin.last k)) hvstep
    by_cases h1step : act.state = none ∨ (act.workTapes (Fin.last k)).2 = 0
    · refine ⟨1, le_rfl, ⟨pc', tapeOfList (encNat rem), hpc', fun hsome => ?_, ?_⟩, fun t ht => ?_⟩
      · rcases h1step with hst' | hmv0
        · exact absurd ((congrArg Cfg.state hvstep).trans hst' ▸ hsome) (by simp)
        · simp [hpos', Action.apply, hmv0, rem]
      · rw [Function.iterate_one, hgS, congrArg Cfg.state hvstep]
        rcases h1step with hst' | hmv0 <;> cases hact : act.state <;> simp_all [gateAction]
      · exact match t with
        | 0 => h0
        | 1 => by
          rw [Function.iterate_one, hgS]
          exact gateCfg_clean_cat hle hτ₂ hclean' hbin' (by simp) hpc'
        | _ + 2 => by omega
    · push Not at h1step
      obtain ⟨q', hst'⟩ := Option.ne_none_iff_exists'.mp h1step.1
      obtain ⟨u, hu1, _, hend, hpre⟩ := binCounter_run (rem := rem) h1step.2
      let ph := if (act.workTapes (Fin.last k)).2 = -1 then BinCounterPhase.incCarry else .decBorrow
      have hstG : (gateAction (g.workTapeSymbols (Fin.last k).castSucc).isNone act).state =
          some (.inr (q', ph)) := by
        cases hmv : (act.workTapes (Fin.last k)).2 <;> simp_all [gateAction, ph]
      refine ⟨u + 1, by omega, ⟨pc',
          tapeOfList (encNat ((rem : ℤ) - (act.workTapes (Fin.last k)).2).toNat), hpc', fun _ => by
          rw [hpos', Int.toNat_of_nonneg (sub_nonneg.mpr hbin.2.1)]
          simp only [Action.apply, sub_add_eq_sub_sub], by
          rw [Function.iterate_succ_apply, hgS, hstG,
            gateTM_counter_iter tm u fun i hi => (hpre i hi.le).2 hi, hend,
            (congrArg Cfg.state hvstep).trans hst']
          rfl⟩, fun t ht => match t with
        | 0 => h0
        | t + 1 => by
          rw [Function.iterate_succ_apply, hgS, hstG,
            gateTM_counter_iter tm t fun i hi => (hpre i (by omega)).2 (by omega)]
          exact gateCfg_clean_cat hle hτ₂ hclean' hbin' ((hpre t (by omega)).1.trans
            (Nat.add_le_add_right (encNat_rem_length_le haddr hbin.1) 2)) hpc'⟩

private def phase0Emb (kP k : ℕ) : Fin (kP + 1) ↪ Fin (kP + k + 2) :=
  ⟨fun i => ⟨i.val, by omega⟩, fun _ _ hij => Fin.ext (by simpa [Fin.ext_iff] using hij)⟩

private theorem gateEmb_injective (kP k : ℕ) :
    Function.Injective (Fin.lastCases (Fin.last (kP + k + 1))
      (Fin.lastCases (⟨kP, by omega⟩ : Fin (kP + k + 2))
        fun j : Fin k => ⟨kP + 1 + j.val, by omega⟩)) := by
  intro i j hij
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hij
  · rfl
  · rename_i r
    induction r using Fin.lastCases <;> simp [Fin.ext_iff] at hij <;> omega
  · rename_i r
    induction r using Fin.lastCases <;> simp [Fin.ext_iff] at hij <;> omega
  · rename_i r₁ r₂
    induction r₁ using Fin.lastCases <;> induction r₂ using Fin.lastCases <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.ext_iff] at hij
    · rfl
    · omega
    · omega
    · exact congrArg Fin.castSucc (congrArg Fin.castSucc (Fin.ext (by omega)))

private def gateEmb (kP k : ℕ) : Fin (k + 2) ↪ Fin (kP + k + 2) :=
  ⟨Fin.lastCases (Fin.last (kP + k + 1))
      (Fin.lastCases ⟨kP, by omega⟩ fun j => ⟨kP + 1 + j.val, by omega⟩),
    gateEmb_injective kP k⟩

private lemma gateEmb_rem (kP k : ℕ) :
    gateEmb kP k (Fin.last k).castSucc = phase0Emb kP k (Fin.last kP) :=
  Fin.ext (congrArg Fin.val <|
    (Fin.lastCases_castSucc (motive := fun _ => Fin (kP + k + 2)) (Fin.last k)).trans
      (Fin.lastCases_last (motive := fun _ => Fin (kP + k + 2))))

private lemma gateEmb_clean_disj (kP k : ℕ) (j : Fin k) :
    gateEmb kP k j.castSucc.castSucc ∉ Set.range (phase0Emb kP k) ∧
    gateEmb kP k j.castSucc.castSucc ≠ Fin.last (kP + k + 1) := by
  have hcs : gateEmb kP k j.castSucc.castSucc = ⟨kP + 1 + j.val, by omega⟩ :=
    (Fin.lastCases_castSucc (motive := fun _ => Fin (kP + k + 2)) j.castSucc).trans
      (Fin.lastCases_castSucc (motive := fun _ => Fin (kP + k + 2)) j)
  refine ⟨fun ⟨r, hr⟩ => ?_, fun h => ?_⟩
  · have hv : r.val = kP + 1 + j.val := (congrArg Fin.val hr).trans (congrArg Fin.val hcs)
    omega
  · have hv : kP + 1 + j.val = kP + k + 1 := (congrArg Fin.val hcs).symm.trans (congrArg Fin.val h)
    omega

/-- Phase-0 preparation machine for catalyst-length monotonicity: given an `O(s)`-space computable
catalyst length `c₁`, produces a deterministic catalytic-safe machine `tm₀` and embedding `emb`
that writes `encNat (c₁ |w|)` onto tape `emb (Fin.last k).castSucc`, leaving all other embedded
clean tapes blank, all heads at `0`, the catalyst tape untouched, and establishing `GateCouple`. -/
theorem exists_prep_encNat_catalytic {s c₁ : ℕ → ℕ}
    (hc₁ : ComputableInSpaceWithOutput (fun x : List Bool => c₁ x.length) encBits encNat
      fun x => s x.length) :
    ∃ D : ℕ, 5 ≤ D ∧ ∀ k : ℕ,
      ∃ (kP : ℕ) (StateP : Type) (_ : Finite StateP) (tm₀ : MultiTapeTM (kP + k + 2) Bool StateP)
        (emb : Fin (k + 2) ↪ Fin (kP + k + 2)),
        emb (Fin.last (k + 1)) = Fin.last (kP + k + 1) ∧
        ∀ (w τ₂ : List Bool), ∃ t₀ : ℕ,
          (tm₀.step^[t₀] (catalyticInit tm₀ w τ₂)).Halted ∧
          (∀ m < t₀, (tm₀.step^[m] (catalyticInit tm₀ w τ₂)).state.isSome) ∧
          (∀ m ≤ t₀, CleanInWindow (D * (s w.length + 1)) (tm₀.step^[m] (catalyticInit tm₀ w τ₂)) ∧
            IsBinaryCatalytic τ₂.length
              ((tm₀.step^[m] (catalyticInit tm₀ w τ₂)).workTapes (Fin.last (kP + k + 1)))
              ((tm₀.step^[m] (catalyticInit tm₀ w τ₂)).workTapePos (Fin.last (kP + k + 1)))) ∧
          (∀ i : Fin (kP + k + 2), (tm₀.step^[t₀] (catalyticInit tm₀ w τ₂)).workTapePos i = 0) ∧
          ∀ {State : Type*} (q₀ : State),
            let mid := tm₀.step^[t₀] (catalyticInit tm₀ w τ₂)
            GateCouple (c₁ w.length) τ₂
              ⟨some q₀, 1, fun i => if i = Fin.last k then catalyticTape (τ₂.take (c₁ w.length))
                else fun _ => none, fun _ => 0, []⟩
              ⟨some (.inl q₀), mid.inputPos, fun j => mid.workTapes (emb j),
                fun j => mid.workTapePos (emb j), mid.output⟩ := by
  classical
  obtain ⟨T₀, hT₀⟩ := hc₁.exists_inO
  obtain ⟨C, ⟨kP, StateP, hFinP, tmP, htmP⟩, hlenC⟩ := Internal.NormalForm.inO hT₀
  refine ⟨3 * C + kP + 12, by omega, fun k => ?_⟩
  let tm₀ := tmP.outputToWord.extendTapes (phase0Emb kP k)
  refine ⟨kP, _, inferInstance, tm₀, gateEmb kP k,
    Fin.lastCases_last (motive := fun _ => Fin (kP + k + 2)), fun w τ₂ => ?_⟩
  let initP := wordsCfg w (some tmP.outputToWord.q₀) (fun _ : Fin (kP + 1) => []) []
  obtain ⟨_, _, hrunP, ⟨rfl, rfl⟩, hspaceP⟩ :=
    transformsTapes_iff_runFrom.mp (htmP w).outputToWord w (fun _ => []) [] ⟨rfl, rfl⟩
  have hneLast (j : Fin (kP + 1)) : phase0Emb kP k j ≠ Fin.last (kP + k + 1) := fun h =>
    Nat.ne_of_lt (by omega : j.val < kP + k + 1) (congrArg Fin.val h)
  have hnmLast : Fin.last (kP + k + 1) ∉ Set.range (phase0Emb kP k) := fun ⟨j, hj⟩ => hneLast j hj
  have hrunE (m : ℕ) : tm₀.step^[m] (catalyticInit tm₀ w τ₂) = embed (phase0Emb kP k)
      (tmP.outputToWord.runFrom initP m) (catalyticInit tm₀ w τ₂).workTapes
      (catalyticInit tm₀ w τ₂).workTapePos :=
    (runFrom_extendTapes tmP.outputToWord (phase0Emb kP k) (catalyticInit tm₀ w τ₂) m).trans (by
      rw [show viewCfg (phase0Emb kP k) (catalyticInit tm₀ w τ₂) = initP from Cfg.ext rfl rfl
        (funext fun j => by simp [viewCfg, initP, wordsCfg, catalyticInit, hneLast j]) rfl rfl])
  have hrun1 := (hrunE (C * (T₀ w + 1) + (encNat (c₁ w.length)).length + 2)).trans
    (by rw [hrunP, List.append_nil])
  have hhalt1 : ∃ t, (tm₀.step^[t] (catalyticInit tm₀ w τ₂)).Halted := ⟨_, congrArg Cfg.state hrun1⟩
  have hrun_t₀ : tm₀.step^[Nat.find hhalt1] (catalyticInit tm₀ w τ₂) = _ :=
    (tm₀.runFrom_eq_of_halt _ (Nat.find_min' hhalt1 (congrArg Cfg.state hrun1))
      (Nat.find_spec hhalt1)).symm.trans hrun1
  have hpos0 (i : Fin (kP + k + 2)) :
      (tm₀.step^[Nat.find hhalt1] (catalyticInit tm₀ w τ₂)).workTapePos i = 0 :=
    hrun_t₀.symm ▸ by
      cases h : partialInv (phase0Emb kP k) i <;> simp [embed, h, wordsCfg, catalyticInit]
  refine ⟨Nat.find hhalt1, Nat.find_spec hhalt1,
    fun m hm => Option.isSome_iff_ne_none.mpr (Nat.find_min _ hm), fun m hm => ⟨fun i => ?_, ?_⟩,
    hpos0, fun q₀ => ?_⟩
  · rw [hrunE m]
    by_cases hi : i.castSucc ∈ Set.range (phase0Emb kP k)
    · obtain ⟨j, hj⟩ := hi
      rw [← hj, embed_workTapePos_embed]
      have hlt := (MultiTapeNTM.RunPath.natAbs_lt_spaceUsedByTape
        (MultiTapeNTM.RunPath.ofDeterministic tmP.outputToWord initP m) j
        (fun _ => by simp [MultiTapeNTM.RunPath.ofDeterministic, RelSeries.head, initP, wordsCfg])
        rfl).1
      have hsp := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (space_mono tmP.outputToWord initP (hm.trans (Nat.find_min' hhalt1
          (congrArg Cfg.state hrun1))))
      have hb : ((tmP.outputToWord.runFrom initP m).workTapePos j).natAbs ≤ _ :=
        (Nat.le_of_lt hlt).trans (hsp.trans hspaceP)
      nlinarith [hlenC w]
    · simp [embed, partialInv_eq_none (phase0Emb kP k) hi, catalyticInit]
  · exact (hrunE m).symm ▸ by
      simpa [embed, partialInv_eq_none (phase0Emb kP k) hnmLast, catalyticInit] using
        isBinaryCatalytic_catalyticTape τ₂
  · dsimp only
    rw [hrun_t₀]
    exact gateCouple_of_prep rfl rfl rfl (fun i => hrun_t₀ ▸ hpos0 (gateEmb kP k i))
      (by simp [gateEmb, embed, partialInv_eq_none (phase0Emb kP k) hnmLast, catalyticInit])
      (by simp [gateEmb_rem kP k, embed_workTapes_embed, wordsCfg])
      fun j => by simp [embed, partialInv_eq_none (phase0Emb kP k) (gateEmb_clean_disj kP k j).1,
        catalyticInit, (gateEmb_clean_disj kP k j).2]

private theorem gateTM_sim_iterate {k : ℕ} {State : Type*} {w τ₂ : List Bool}
    (tm : MultiTapeTM (k + 1) Bool State) {s c₁ c₂ : ℕ}
    {g₀ : Cfg (k + 2) Bool (State ⊕ (State × BinCounterPhase)) w}
    (hle : c₁ ≤ c₂) (hτ₂ : τ₂.length = c₂) (haddr : c₁ ≤ 2 ^ s)
    (hclean : ∀ t, CleanInWindow s (tm.step^[t] (catalyticInit tm w (τ₂.take c₁))))
    (hcat : ∀ t, IsBinaryCatalytic c₁
      ((tm.step^[t] (catalyticInit tm w (τ₂.take c₁))).workTapes (Fin.last k))
      ((tm.step^[t] (catalyticInit tm w (τ₂.take c₁))).workTapePos (Fin.last k)))
    (hcp0 : GateCouple c₁ τ₂ (catalyticInit tm w (τ₂.take c₁)) g₀) :
    ∀ m : ℕ, ∃ U : ℕ,
      GateCouple c₁ τ₂ (tm.step^[m] (catalyticInit tm w (τ₂.take c₁))) ((gateTM tm).step^[U] g₀) ∧
      ∀ t ≤ U, CleanInWindow (s + 4) ((gateTM tm).step^[t] g₀) ∧
        IsBinaryCatalytic c₂ (((gateTM tm).step^[t] g₀).workTapes (Fin.last (k + 1)))
          (((gateTM tm).step^[t] g₀).workTapePos (Fin.last (k + 1)))
  | 0 => by
    have ⟨pc, _, hp, _, hg⟩ := hcp0
    refine ⟨0, hcp0, fun t ht => ?_⟩
    obtain rfl : t = 0 := by omega
    rw [Function.iterate_zero, id_eq, hg]
    exact gateCfg_clean_cat hle hτ₂ (hclean 0) (hcat 0) (by simp) hp
  | m + 1 => by
    obtain ⟨U, hcpU, hpreU⟩ := gateTM_sim_iterate tm hle hτ₂ haddr hclean hcat hcp0 m
    obtain ⟨u, _, hcp', hpre'⟩ := gateTM_sim_step tm hle hτ₂ haddr
      (hclean m) (hclean (m + 1)) (hcat m) (hcat (m + 1)) hcpU
    refine ⟨U + u, ?_, fun t ht => ?_⟩
    · rw [Function.iterate_succ_apply', show U + u = u + U by omega, Function.iterate_add_apply]
      exact hcp'
    · by_cases htU : t ≤ U
      · exact hpreU t htU
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show U ≤ t by omega)
        rw [Nat.add_comm U r, Function.iterate_add_apply]
        exact hpre' r (by omega)

end Cslib.Complexity.CatalyticStep

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM CatalyticStep

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

/-- A catalyst length function `c : ℕ → ℕ` is admissible for clean space `s : ℕ → ℕ` when:
1. every catalyst cell index fits in `s(n)` bits (`∀ n, c n ≤ 2 ^ s n`), and
2. `c(|w|)` is computable in binary from any binary word `w` within clean workspace `O(s(|w|))`.

Because `catalyticTape` marks cells outside `[0, c)` as blank (`none`), requiring `c` to be
`O(s)`-space computable closes the non-uniform endmarker advice channel without requiring
space-constructibility of `s`. -/
structure AdmissibleCatalystBound (s c : ℕ → ℕ) : Prop where
  /-- Addressability bound: every catalyst index fits in `s(n)` bits. -/
  addr : ∀ n, c n ≤ 2 ^ s n
  /-- Uniform computability: binary `c(|w|)` is computable from `w` in `O(s(|w|))` space. -/
  computable : ComputableInSpaceWithOutput (fun x : List Bool => c x.length) encBits encNat
    fun x => s x.length

/-- Admissibility is monotone in the clean space bound. -/
theorem AdmissibleCatalystBound.mono_space {s₁ s₂ c : ℕ → ℕ}
    (h : AdmissibleCatalystBound s₁ c) (hs : ∀ n, s₁ n ≤ s₂ n) :
    AdmissibleCatalystBound s₂ c :=
  ⟨fun n => (h.addr n).trans (Nat.pow_le_pow_right (by omega) (hs n)),
    h.computable.mono_le fun x => hs x.length⟩

/-- Any constant catalyst length `k ≤ 2 ^ s n` is admissible. -/
theorem AdmissibleCatalystBound.const {s : ℕ → ℕ} {k : ℕ} (h : ∀ n, k ≤ 2 ^ s n) :
    AdmissibleCatalystBound s (fun _ => k) :=
  ⟨h, ComputableInSpaceWithOutput.budget_const k⟩

/-- Scaling an admissible catalyst length to `D_c * (c n + 1)` preserves admissibility whenever
the clean space bound dominates `(D_c + 2) * (s n + 1)`. -/
theorem AdmissibleCatalystBound.affine_succ {s s' c : ℕ → ℕ} {D_c : ℕ}
    (hc : AdmissibleCatalystBound s c) (hs : ∀ n, (D_c + 2) * (s n + 1) ≤ s' n) :
    AdmissibleCatalystBound s' (fun n => D_c * (c n + 1)) := by
  refine ⟨fun n => ?_, ?_⟩
  · have h1 : D_c * (c n + 1) ≤ 2 ^ ((D_c + 2) * (s n + 1)) := by
      have hcn : c n + 1 ≤ 2 ^ (s n + 1) := by
        have := hc.addr n
        have : 1 ≤ 2 ^ s n := Nat.one_le_two_pow
        rw [pow_succ]
        omega
      calc D_c * (c n + 1)
        _ ≤ 2 ^ D_c * 2 ^ (s n + 1) := Nat.mul_le_mul Nat.lt_two_pow_self.le hcn
        _ = 2 ^ (D_c + (s n + 1)) := (pow_add 2 D_c (s n + 1)).symm
        _ ≤ 2 ^ ((D_c + 2) * (s n + 1)) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    exact h1.trans (Nat.pow_le_pow_right (by omega) (hs n))
  · have hbase : ComputableInSpaceWithOutput (fun x : List Bool => c x.length) encBits encNat
        fun x => s x.length := hc.computable
    have haff : ComputableInSpaceWithOutput (fun x : List Bool => D_c * (c x.length + 1))
        encBits encNat fun x => s x.length := by space
    exact haff.mono_le fun x => (by nlinarith [hs x.length] : s x.length ≤ s' x.length)

/-- Deterministic catalytic space `CSPACE(s, c)` [BuhrmanCleveKouckyLoffSpeelman2014]: each of
the `k` clean work-tape heads stays within `[-s(|enc a|), s(|enc a|)]` (at most `k * (2 * s + 1)`
clean cells, `O(s)` clean space), while the strictly binary in-place catalytic tape has length
`c(|enc a|)` subject to `AdmissibleCatalystBound s c` (`∀ n, c n ≤ 2 ^ s n` and `O(s)`-space
computability of `c`, [KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definitions 1-3). -/
@[expose] def CSPACE (enc : α ↪ List Bool) (s c : ℕ → ℕ) : Set (Set α) :=
  {A | AdmissibleCatalystBound s c ∧
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM (k + 1) Bool State),
      DecidesCatalytically tm enc A (fun a => s (enc a).length) (fun a => c (enc a).length)}

/-- **`CL`**: deterministic catalytic logarithmic space, `CSPACE(O(log n), poly(n))`
([BuhrmanCleveKouckyLoffSpeelman2014]; [KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2,
Definition 4). -/
@[expose] def CL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (d : ℕ) (p : Polynomial ℕ),
    A ∈ CSPACE enc (fun n => d * (Nat.log2 n + 1)) (fun n => p.eval n)}

-- Addressability boundary check: violating `c ≤ 2 ^ s` leaves `CSPACE` empty.
private example : CSPACE enc (fun _ => 0) (fun _ => 2) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ h => by
    have : 2 ≤ 2 ^ 0 := h.1.addr 0
    omega

/-- Deterministic catalytic space is monotone in the clean space bound. -/
theorem CSPACE_mono_space {s₁ s₂ c : ℕ → ℕ} (h : ∀ n, s₁ n ≤ s₂ n) :
    CSPACE enc s₁ c ⊆ CSPACE enc s₂ c := by
  rintro A ⟨haddr, k, State, hFin, tm, hdec⟩
  refine ⟨haddr.mono_space h, k, State, hFin, tm, fun a τ hlen => ?_⟩
  obtain ⟨hclean, hcat, hhalt⟩ := hdec a τ hlen
  exact ⟨fun t i => (hclean t i).trans (h _), hcat, hhalt⟩

private theorem catalytic_run_space_le {k : ℕ} {State : Type*} {w τ : List Bool}
    (tm : MultiTapeTM (k + 1) Bool State) {s c : ℕ}
    (hclean : ∀ t, CleanInWindow s (tm.step^[t] (catalyticInit tm w τ)))
    (hcat : ∀ t, IsBinaryCatalytic c
      ((tm.step^[t] (catalyticInit tm w τ)).workTapes (Fin.last k))
      ((tm.step^[t] (catalyticInit tm w τ)).workTapePos (Fin.last k))) (T : ℕ) :
    (MultiTapeNTM.RunPath.ofDeterministic tm (catalyticInit tm w τ) T).space ≤
      k * (2 * s + 1) + (c + 2) := by
  let p := MultiTapeNTM.RunPath.ofDeterministic tm (catalyticInit tm w τ) T
  change ∑ i : Fin (k + 1), p.spaceUsedByTape i ≤ _
  rw [Fin.sum_univ_castSucc]
  have hcl (i : Fin k) : p.spaceUsedByTape i.castSucc ≤ 2 * s + 1 := by
    have hsub : p.visitedByTapeHead i.castSucc ⊆ Finset.Icc (-(s : ℤ)) s := fun _ hz => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
      have := hclean j.val i
      dsimp only [p, MultiTapeNTM.RunPath.ofDeterministic]
      exact Finset.mem_Icc.mpr (by omega)
    have hcard : (Finset.Icc (-(s : ℤ)) s).card = 2 * s + 1 := by
      rw [Int.card_Icc]
      omega
    exact (Finset.card_le_card hsub).trans hcard.le
  have hct : p.spaceUsedByTape (Fin.last k) ≤ c + 2 := by
    have hsub : p.visitedByTapeHead (Fin.last k) ⊆ Finset.Icc (-1 : ℤ) c := fun _ hz => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_Icc.mpr ⟨(hcat j.val).1, (hcat j.val).2.1⟩
    have hcard : (Finset.Icc (-1 : ℤ) c).card = c + 2 := by
      rw [Int.card_Icc]
      omega
    exact (Finset.card_le_card hsub).trans hcard.le
  have hsum : ∑ i : Fin k, p.spaceUsedByTape i.castSucc ≤ k * (2 * s + 1) :=
    (Finset.sum_le_sum fun i _ => hcl i).trans (by simp)
  omega

private def dspacePrepEmb (kP k : ℕ) : Fin (kP + 1) ↪ Fin (kP + k + 1) :=
  ⟨Fin.lastCases (Fin.last (kP + k)) fun i => ⟨i.val, by omega⟩, fun i j hij => by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.ext_iff, Fin.val_last] at hij
    · rfl
    · omega
    · omega
    · exact congrArg Fin.castSucc (Fin.ext (by omega))⟩

private def dspaceMainEmb (kP k : ℕ) : Fin (k + 1) ↪ Fin (kP + k + 1) :=
  ⟨Fin.lastCases (Fin.last (kP + k)) fun j => ⟨kP + j.val, by omega⟩, fun i j hij => by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.ext_iff, Fin.val_last] at hij
    · rfl
    · omega
    · omega
    · exact congrArg Fin.castSucc (Fin.ext (by omega))⟩

private lemma dspaceMainEmb_ne_last (kP k : ℕ) (j : Fin k) :
    dspaceMainEmb kP k j.castSucc ≠ Fin.last (kP + k) := fun h => by
  have hcs : dspaceMainEmb kP k j.castSucc = ⟨kP + j.val, by omega⟩ :=
    Fin.lastCases_castSucc (motive := fun _ => Fin (kP + k + 1)) j
  have hv : kP + j.val = kP + k := (congrArg Fin.val hcs).symm.trans (congrArg Fin.val h)
  omega

/-- **Catalytic space embeds into deterministic space (`CSPACE(s, c) ⊆ DSPACE(s + c)`)**:
because `c` is `O(s)`-space computable, an ordinary deterministic decider can first construct a
binary catalyst of length `c(|enc a|)` on a blank tape in `O(s + c)` space and then run the
catalytic machine directly on that tape. -/
theorem CSPACE_subset_DSPACE {s c : ℕ → ℕ} :
    CSPACE enc s c ⊆ DSPACE enc (fun n => s n + c n) := by
  classical
  rintro A ⟨haddr, k, State, hFin, tm, hdec⟩
  obtain ⟨T₀, hT₀⟩ := haddr.computable.exists_inO
  obtain ⟨C, ⟨kP, StateP, hFinP, tmP, htmP⟩, _⟩ :=
    Internal.NormalForm.inO (ComputableInOWithOutput.natToUnary.comp hT₀)
  let tm₀ := tmP.outputToWord.extendTapes (dspacePrepEmb kP k)
  let tm₁ := tm.extendTapes (dspaceMainEmb kP k)
  rw [mem_DSPACE_iff]
  refine ⟨C + 2 * k + 3, C + 2 * kP + 2 * k + 7, fun a =>
      C * (T₀ (enc a) + c (enc a).length + 1) + c (enc a).length + 2 +
        (hdec a (encUnary (c (enc a).length)) (by simp)).2.2.choose,
    kP + k + 1, _, inferInstance, tm₀.seq tm₁, fun a => ?_⟩
  obtain ⟨_, _, hrun0, ⟨rfl, rfl⟩, hspace0⟩ := transformsTapes_iff_runFrom.mp
    ((htmP (enc a)).outputToWord_onTape (e := dspacePrepEmb kP k) (V := Fin.last (kP + k))
      (Fin.lastCases_last (motive := fun _ => Fin (kP + k + 1)))) (enc a) (fun _ => []) []
    ⟨rfl, rfl⟩
  simp only [Function.comp_apply, List.append_nil, encUnary_apply,
      List.length_replicate] at hrun0 hspace0
  obtain ⟨hclean, hcat, hhaltEx⟩ := hdec a (encUnary (c (enc a).length)) (by simp)
  obtain ⟨hThalt, _, hTout⟩ := hhaltEx.choose_spec
  let mid : Cfg (kP + k + 1) Bool (StateP ⊕ RewindWorkState) (enc a) :=
    wordsCfg (enc a) none (Function.update (fun _ => []) (Fin.last (kP + k))
      (encUnary (c (enc a).length))) []
  have hview : viewCfg (dspaceMainEmb kP k) (mid.withState (some tm₁.q₀)) =
      catalyticInit tm (enc a) (encUnary (c (enc a).length)) :=
    Cfg.ext rfl rfl (funext fun i => by
      induction i using Fin.lastCases with
      | last => simp [viewCfg, Cfg.withState, mid, wordsCfg,
          show dspaceMainEmb kP k (Fin.last k) = Fin.last (kP + k) from
            Fin.lastCases_last (motive := fun _ => Fin (kP + k + 1)),
          catalyticInit, catalyticTape_eq_tapeOfList]
      | cast j => simp [viewCfg, Cfg.withState, mid, wordsCfg, dspaceMainEmb_ne_last kP k j,
          catalyticInit, Fin.castSucc_ne_last]) rfl rfl
  have hrun1 := runFrom_extendTapes tm (dspaceMainEmb kP k)
    (mid.withState (some tm₁.q₀)) hhaltEx.choose
  rw [hview] at hrun1
  have hrun0' : tm₀.runFrom (wordsCfg (enc a) (some tm₀.q₀) (fun _ => []) [])
      (C * (T₀ (enc a) + c (enc a).length + 1) + c (enc a).length + 2) = mid := by
    simpa [tm₀, mid] using hrun0
  have hseq := runFrom_seq (tm₀ := tm₀) (tm₁ := tm₁) hrun0' rfl hrun1 hThalt
  have hsp1 : (MultiTapeNTM.RunPath.ofDeterministic tm (viewCfg (dspaceMainEmb kP k)
      (mid.withState (some tm₁.q₀))) hhaltEx.choose).space ≤
      k * (2 * s (enc a).length + 1) + (c (enc a).length + 2) := by
    rw [hview]
    exact catalytic_run_space_le tm hclean hcat hhaltEx.choose
  have hsp := (space_seq_le (tm₀ := tm₀) (tm₁ := tm₁) hrun0' rfl
    (show (tm₁.runFrom _ hhaltEx.choose).Halted from hrun1 ▸ hThalt)).trans
    (Nat.add_le_add hspace0 ((space_extendTapes_le tm (dspaceMainEmb kP k)
      (mid.withState (some tm₁.q₀)) hhaltEx.choose).trans (Nat.add_le_add_right hsp1 _)))
  have hinit0 : (wordsCfg (enc a) (some tm₀.q₀) (fun _ => []) []).mapState (handOver tm₁.q₀) =
      (tm₀.seq tm₁).initCfg (enc a) :=
    Cfg.ext rfl rfl (funext fun _ => by simp [Cfg.mapState, wordsCfg, MultiTapeNTM.initCfg]) rfl rfl
  have hout := congrArg Cfg.output (hinit0 ▸ hseq)
  simp only [Cfg.mapState, embed, MultiTapeTM.runFrom] at hout
  refine computesInTimeAndSpace_iff_exists_runPath.mpr ⟨.ofDeterministic _ _ _, rfl,
    (congrArg Cfg.Halted (hinit0 ▸ hseq)).mpr (congrArg (Option.map _) hThalt),
    hout.trans (by simpa [MultiTapeTM.indicator] using hTout), le_rfl, (hinit0 ▸ hsp).trans (by
      nlinarith [show kP + k + 1 - (kP + 1) = k by omega,
        show kP + k + 1 - (k + 1) = kP by omega])⟩

/-- **Monotonicity of `CSPACE` in the catalyst length**: if `c₁ ≤ c₂` and `c₂` is admissible for
clean space `s`, then `CSPACE enc s c₁ ⊆ CSPACE enc (fun n => D * (s n + 1)) c₂` for a uniform
constant `D`. -/
theorem CSPACE_mono_catalyst {s c₁ c₂ : ℕ → ℕ}
    (hle : ∀ n, c₁ n ≤ c₂ n) (hc₂ : AdmissibleCatalystBound s c₂) :
    ∃ D : ℕ, CSPACE enc s c₁ ⊆ CSPACE enc (fun n => D * (s n + 1)) c₂ := by
  classical
  by_cases hne : (CSPACE enc s c₁).Nonempty
  · obtain ⟨A₀, hA₀⟩ := hne
    obtain ⟨D, hD5, hprep⟩ := exists_prep_encNat_catalytic hA₀.1.computable
    refine ⟨D, fun A ⟨haddr₁, k, State, hFin, tm, hdec⟩ => ?_⟩
    obtain ⟨kP, StateP, hFinP, tm₀, emb, hembLast, htm₀⟩ := hprep k
    let tm₁ := (gateTM tm).extendTapes emb
    refine ⟨hc₂.mono_space fun n => by nlinarith, kP + k + 1, _, inferInstance, tm₀.seq tm₁,
      fun a τ₂ (hτ₂ : τ₂.length = c₂ (enc a).length) => ?_⟩
    obtain ⟨hclean, hcat, T, hThalt, hTrest, hTout⟩ := hdec a (τ₂.take (c₁ (enc a).length))
      ((List.length_take).trans (hτ₂.symm ▸ min_eq_left (hle (enc a).length)))
    obtain ⟨t₀, hhalt0, _, hP0, hpos0, hcp0⟩ := htm₀ (enc a) τ₂
    let mid := tm₀.runFrom (catalyticInit tm₀ (enc a) τ₂) t₀
    obtain ⟨U, hcpU, hpreU⟩ := gateTM_sim_iterate tm
      (g₀ := viewCfg emb (mid.withState (some tm₁.q₀)))
      (hle (enc a).length) hτ₂ (haddr₁.addr (enc a).length) hclean hcat (hcp0 tm.q₀) T
    have hfin1 : ((gateTM tm).step^[U] (viewCfg emb (mid.withState (some tm₁.q₀)))).Halted :=
      hcpU.halted_and_output.1.mpr hThalt
    have hseq := runFrom_seq (tm₀ := tm₀) (tm₁ := tm₁) (rfl : tm₀.runFrom _ t₀ = mid) hhalt0
      (runFrom_extendTapes (gateTM tm) emb (mid.withState (some tm₁.q₀)) U) hfin1
    have hinit0 : (catalyticInit tm₀ (enc a) τ₂).mapState (handOver tm₁.q₀) =
        catalyticInit (tm₀.seq tm₁) (enc a) τ₂ := Cfg.ext rfl rfl rfl rfl rfl
    have hall := withState_runFrom_seq (tm₀ := tm₀) (tm₁ := tm₁)
      (P := fun c => CleanInWindow (D * (s (enc a).length + 1)) c ∧
        IsBinaryCatalytic (c₂ (enc a).length) (c.workTapes (Fin.last (kP + k + 1)))
          (c.workTapePos (Fin.last (kP + k + 1))))
      (rfl : tm₀.runFrom _ t₀ = mid) hhalt0
      (fun m hm => ⟨(hP0 m hm.le).1, hτ₂ ▸ (hP0 m hm.le).2⟩) fun n => by
        have hgc := ((le_total n U).elim (fun h => by rw [min_eq_left h]) fun h =>
          (min_eq_right h).symm ▸ runFrom_eq_of_halt (gateTM tm) _ h hfin1 :
            (gateTM tm).step^[n] _ = (gateTM tm).step^[min n U] _) ▸
          hpreU (min n U) (min_le_right n U)
        have hrunn := runFrom_extendTapes (gateTM tm) emb (mid.withState (some tm₁.q₀)) n
        have hemb := embed_clean_cat (tapes := mid.workTapes) hD5 hembLast hpos0 hgc
        rw [hrunn]
        exact hemb
    obtain ⟨pcT, _, hpcT, _, hgT⟩ := hcpU
    refine ⟨fun t => (hinit0 ▸ hall t).1, fun t => (hinit0 ▸ hall t).2, t₀ + U,
      (congrArg Cfg.Halted (hinit0 ▸ hseq)).mpr (congrArg (Option.map _) hfin1), ?_,
      by rw [show ((tm₀.seq tm₁).step^[t₀ + U] _) = _ from hinit0 ▸ hseq]
         simpa [Cfg.mapState, MultiTapeTM.runFrom, hgT] using hTout⟩
    rw [show ((tm₀.seq tm₁).step^[t₀ + U] _) = _ from hinit0 ▸ hseq]
    simp only [Cfg.mapState, ← hembLast, embed_workTapes_embed, MultiTapeTM.runFrom, hgT,
      Fin.lastCases_last]
    exact gateCouple_restores fun z => by simpa [hTrest] using hpcT z
  · exact ⟨1, fun A hA => absurd ⟨A, hA⟩ hne⟩

/-- Any problem decidable by an ordinary deterministic machine in space `space` belongs to
`CSPACE enc space catalystLength` for every admissible catalyst bound, by adjoining an untouched
catalyst tape. -/
theorem mem_CSPACE_of_decidableInTimeAndSpace {t : α → ℕ} {space catalystLength : ℕ → ℕ}
    (haddr : AdmissibleCatalystBound space catalystLength)
    (hA : MultiTapeTM.DecidableInTimeAndSpace A enc t fun a => space (enc a).length) :
    A ∈ CSPACE enc space catalystLength := by
  classical
  obtain ⟨k, State, hFin, tm, htm⟩ := hA
  refine ⟨haddr, k, State, hFin, tm.extendTapes Fin.castSuccEmb, fun a τ hτ => ?_⟩
  obtain ⟨⟨uHalt, hhalt_u, hout_u⟩, _, hspace⟩ := htm a
  have hview : viewCfg Fin.castSuccEmb
      (catalyticInit (tm.extendTapes Fin.castSuccEmb) (enc a) τ) = tm.initCfg (enc a) := by
    refine Cfg.ext rfl rfl ?_ rfl rfl
    funext i
    simp [viewCfg, catalyticInit, MultiTapeNTM.initCfg, Fin.castSucc_ne_last]
  have hrun (u : ℕ) : (tm.extendTapes Fin.castSuccEmb).step^[u]
      (catalyticInit (tm.extendTapes Fin.castSuccEmb) (enc a) τ) =
      ⟨(tm.step^[u] (tm.initCfg (enc a))).state,
       (tm.step^[u] (tm.initCfg (enc a))).inputPos,
       Fin.lastCases (catalyticTape τ) (tm.step^[u] (tm.initCfg (enc a))).workTapes,
       Fin.lastCases 0 (tm.step^[u] (tm.initCfg (enc a))).workTapePos,
       (tm.step^[u] (tm.initCfg (enc a))).output⟩ := by
    change (tm.extendTapes Fin.castSuccEmb).runFrom
      (catalyticInit (tm.extendTapes Fin.castSuccEmb) (enc a) τ) u = _
    rw [runFrom_extendTapes, embed_castSucc, hview]
    simp [catalyticInit, MultiTapeTM.runFrom]
  refine ⟨fun u i => ?_, fun u => ?_, uHalt, ?_, ?_, ?_⟩
  · rw [hrun u]
    simp only [Fin.lastCases_castSucc]
    let p : tm.toMultiTapeNTM.ComputationPath (enc a) :=
      ⟨MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg (enc a)) u, rfl⟩
    have hlt := (MultiTapeNTM.RunPath.natAbs_lt_spaceUsedByTape p.toRunPath i
      (fun _ => rfl) rfl).1
    have hle : MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath i ≤ space (enc a).length :=
      (Finset.single_le_sum (f := fun j => MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hspace p)
    exact (Nat.le_of_lt hlt).trans hle
  · rw [hrun u]
    simp only [Fin.lastCases_last, ← hτ]
    exact isBinaryCatalytic_catalyticTape τ
  · change ((tm.extendTapes Fin.castSuccEmb).step^[uHalt] _).state = none
    rw [hrun uHalt]
    exact hhalt_u
  · rw [hrun uHalt]
    simp only [Fin.lastCases_last]
  · rw [hrun uHalt]
    change (tm.runFrom (tm.initCfg (enc a)) uHalt).output = _
    rw [hout_u]
    simp [MultiTapeTM.indicator]

/-- Every problem in `DSPACE enc s` lies in `CSPACE` for an affine bound `c₁ * s n + c₂` and any
admissible catalyst length. -/
theorem exists_mem_CSPACE_of_mem_DSPACE {s : ℕ → ℕ} (hA : A ∈ DSPACE enc s) :
    ∃ c₁ c₂ : ℕ, ∀ catalystLength : ℕ → ℕ,
      AdmissibleCatalystBound (fun n => c₁ * s n + c₂) catalystLength →
      A ∈ CSPACE enc (fun n => c₁ * s n + c₂) catalystLength := by
  obtain ⟨c₁, c₂, t, hdec⟩ := hA
  exact ⟨c₁, c₂, fun _ haddr => mem_CSPACE_of_decidableInTimeAndSpace haddr hdec⟩

/-- **Deterministic logarithmic space is contained in catalytic logspace** (`L ⊆ CL`):
an ordinary logspace decider runs identically alongside an untouched `0`-bit catalyst tape. -/
theorem L_subset_CL : L enc ⊆ CL enc := by
  intro A hA
  obtain ⟨c₁, c₂, t, hdec⟩ := mem_L_iff.mp hA
  refine ⟨c₁ + c₂, 0,
    mem_CSPACE_of_decidableInTimeAndSpace
      (by simpa only [Polynomial.eval_zero] using
        AdmissibleCatalystBound.const (k := 0) fun _ => Nat.zero_le _)
      (hdec.mono (fun _ => le_rfl) fun a => by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
        omega)⟩

/-- Deterministic catalytic space is closed under complement: negating every emitted output bit
preserves the clean space window, binary catalytic invariants, and catalyst restoration. -/
theorem compl_mem_CSPACE {s c : ℕ → ℕ} (hA : A ∈ CSPACE enc s c) :
    Aᶜ ∈ CSPACE enc s c := by
  classical
  obtain ⟨haddr, k, State, hFin, tm, hdec⟩ := hA
  let tm' := tm.adapt (negateOutputAdapter (k + 1) State)
  refine ⟨haddr, k, State, hFin, tm', fun a τ hτ => ?_⟩
  obtain ⟨hclean, hcat, T, hhalt, hrest, hout⟩ := hdec a τ hτ
  let negateCfg (c : Cfg (k + 1) Bool State (enc a)) : Cfg (k + 1) Bool State (enc a) :=
    { c with output := c.output.map (!·) }
  let f : (tm.stepRel (enc a)).Hom (tm'.stepRel (enc a)) :=
    follows_adapt.stepHom negateCfg (fun _ => Option.map_id_apply) (fun _ => rfl) fun c act => by
      refine Cfg.ext rfl rfl rfl rfl ?_
      cases ho : act.output <;> simp [Action.apply, negateOutputAdapter, negateCfg, ho]
  have hstep (t : ℕ) : tm'.step^[t] (catalyticInit tm' (enc a) τ) =
      negateCfg (tm.step^[t] (catalyticInit tm (enc a) τ)) := by
    change tm'.runFrom (f (catalyticInit tm (enc a) τ)) t =
      f (tm.runFrom (catalyticInit tm (enc a) τ) t)
    exact runFrom_map f (catalyticInit tm (enc a) τ) t
  refine ⟨fun t i => ?_, fun t => ?_, T, ?_, ?_, ?_⟩
  · rw [hstep]
    exact hclean t i
  · rw [hstep]
    exact hcat t
  · change (tm'.step^[T] _).state = none
    rw [hstep]
    exact hhalt
  · rw [hstep]
    exact hrest
  · rw [hstep]
    dsimp only [negateCfg]
    rw [hout]
    simp [Set.mem_compl_iff]

/-- **Catalytic logspace is closed under complement (`coCL = CL`).** -/
theorem compl_mem_CL (hA : A ∈ CL enc) : Aᶜ ∈ CL enc := by
  obtain ⟨d, p, h⟩ := hA
  exact ⟨d, p, compl_mem_CSPACE h⟩

/-- A language lies in `CL` iff its complement lies in `CL`. -/
theorem compl_mem_CL_iff : Aᶜ ∈ CL enc ↔ A ∈ CL enc :=
  ⟨fun h => compl_compl A ▸ compl_mem_CL h, compl_mem_CL⟩

end Cslib.Complexity
