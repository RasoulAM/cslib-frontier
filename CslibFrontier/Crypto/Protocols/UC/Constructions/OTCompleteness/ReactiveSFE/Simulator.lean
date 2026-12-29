/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.DenseAuthState
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Layout
import Batteries.Data.Vector.Lemmas
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith

/-!
# Straight-Line Simulator for Multi-Round Reactive SFE

Original library construction (no cited external theorem; part of `#1212`, `#5285`, and `#10521`)
defining the computable straight-line simulator `reactiveSFESim` over `DenseAuthState n` for
`reactiveSFEProtocol` against `fReactiveSFE`, together with its unconditional
`DenseAuthState.Valid` post-state and no-outer-output guarantee and its constant `n + 2`
ideal-query budget (for all `n : ℕ`, including `n = 0`). Uniform strict-PPT certificates, the
constant global reply-length bound, and unrestricted `compSim` closure live in
`ReactiveSFE.SimPPT`; exact zero-error simulation lives in `ReactiveSFE.Simulation`.

## Lazy single-wire synchronization and constant query budget

Every activation first normalizes its `DenseAuthState n` to `M := reactiveSFECap n cfg C κ` via
`DenseAuthState.normalizeCap`. When `Cset = Finset.univ` (including `n = 0`), it executes
`DenseAuthState.stepInput` and `DenseAuthState.stepBackdoor` locally with zero ideal queries.
Otherwise:

* Corrupted-party `AuthGMWInput` activations issue no status poll; `AuthGMWInput.queryOpen` returns
  `some (.opened false)` on round zero barriers and queries `ReactiveSFEInput.query` on round
  `w / stride` (1 ideal query) on opened output wires, while all other commands run
  `DenseAuthState.stepInput` locally.
* Backdoor `AuthGMWBackQ.abort` sends `ReactiveSFEBackdoor.abort` on a nonempty corruption set
  (1 query) and is a no-op otherwise.
* Backdoor wire operations on `w < M` poll round `r := w / stride` once
  (`reactiveSFEPollSubmitted`), refresh only row `w`'s honest slots via `reactiveSFESyncWire` (dummy
  `false` bits on honest input wires), and run `DenseAuthState.stepBackdoor`. When
  `AuthGMWBackQ.deliverWire` flips round `r`'s zero barrier from `none` to `some`,
  `reactiveSFEFlushCorrupt` submits each corrupted party's extracted `wIn`-bit round-`r` input
  (`≤ n` queries). When `AuthGMWBackQ.deliverOpen` flips `opened` at `(w, p)` from `false` to `true`
  and either `p ∈ Cset` or all of `reactiveSFERoundOpenWires` for `(r, p)` are now opened to `p`,
  `reactiveSFEDeliverOpenSync` sends `ReactiveSFEBackdoor.deliver` for `(r, p)` (1 query). Total
  ideal queries per activation: at most `n + 2`, independent of `κ`, `ReactiveSFEParams`, and `C`.

## Model boundary

Static-corruption, single-session, pull-based UC model (not ITM UC [Canetti2020]). Every definition
in this module is computable (no `noncomputable` declarations) and every result holds for all
`n : ℕ` (including `n = 0`) and arbitrary (possibly non-uniform) transition-circuit families.

## Main definitions

* `Cslib.Crypto.Protocols.UC.reactiveSFERoundSpecOp`,
  `Cslib.Crypto.Protocols.UC.reactiveSFESyncWire`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEExtractInput`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEPollSubmitted`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEFlushCorrupt`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEDeliverWireSync`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEDeliverOpenSync`,
  `Cslib.Crypto.Protocols.UC.reactiveSFECorruptOpenReply`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEBackQWire?`,
  `Cslib.Crypto.Protocols.UC.reactiveSFESimBackPost`,
  `Cslib.Crypto.Protocols.UC.reactiveSFESimBack`,
  `Cslib.Crypto.Protocols.UC.reactiveSFESimHandle`,
  `Cslib.Crypto.Protocols.UC.reactiveSFESim`: simulator components and `Adversary`.

## Main results

* `Cslib.Crypto.Protocols.UC.reactiveSFERoundSpecOp_eq_some_iff`,
  `Cslib.Crypto.Protocols.UC.reactiveSFESyncWire_valid`,
  `Cslib.Crypto.Protocols.UC.allOut_reactiveSFESimHandle`: specification lookup characterization,
  validity preservation, and unconditional post-state / no-outer-output guarantee (all `n`).
* `Cslib.Crypto.Protocols.UC.isQueryBounded_reactiveSFESimHandle`,
  `Cslib.Crypto.Protocols.UC.reactiveSFESim_polyBounded`: constant `n + 2` query budget (all `n`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability
open Cslib.Complexity (CircuitCode)

/-! ### Simulator definition -/

/-- Look up the operation prescribed for wire `w` in round `r`'s specification. -/
@[expose] def reactiveSFERoundSpecOp (n wState wIn : ℕ) (code : CircuitCode) (r w : ℕ) :
    Option (AuthGMWWireOp n) :=
  ((reactiveSFERoundWireSpec n wState wIn code r).find? (·.1 == w)).map Prod.snd

/-- `reactiveSFERoundSpecOp` characterizes membership in `reactiveSFERoundWireSpec` on `C.code`. -/
theorem reactiveSFERoundSpecOp_eq_some_iff {n wState wIn wOut : ℕ}
    {C : Circuit Boolean.signature (wState + n * wIn) (wState + n * wOut)}
    {r w : ℕ} {op : AuthGMWWireOp n} :
    reactiveSFERoundSpecOp n wState wIn C.code r w = some op ↔
      (w, op) ∈ reactiveSFERoundWireSpec n wState wIn C.code r := by
  unfold reactiveSFERoundSpecOp
  constructor
  · intro h
    obtain ⟨⟨w', op'⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    have hw : w' = w := beq_iff_eq.mp (List.find?_some (p := fun q : ℕ × _ => q.1 == w) hf)
    exact hw ▸ List.mem_of_find?_eq_some hf
  · intro hmem
    have hnd : ((reactiveSFERoundWireSpec n wState wIn C.code r).map Prod.fst).Nodup :=
      (reactiveSFERoundWireSpec_sorted C r).imp Nat.ne_of_lt
    cases hf : (reactiveSFERoundWireSpec n wState wIn C.code r).find? (·.1 == w) with
    | none => exact absurd (List.find?_eq_none.mp hf (w, op) hmem) (by simp)
    | some p =>
      have hinj := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst hnd)).mp hnd
      have hw : p.1 = w := beq_iff_eq.mp (List.find?_some (p := fun q : ℕ × _ => q.1 == w) hf)
      rw [hinj p (List.mem_of_find?_eq_some hf) (w, op) hmem hw]
      rfl

/-- Refresh only row `w`'s honest-party (`j ∉ Cset`) slots in `s` from round `r`'s submission vector
`sub`, leaving corrupted-party slots, all other rows, `wires`, `opened`, `aborted`, and `canAbort`
unchanged. Hoists the prior row lookups (as `Option`-valued `·[w]?` bindings so the compiler does
not eta-expand and sink function-typed `List.getD` calls into the row lambdas) and per-recipient
opening-list membership checks once, and materializes the full `openVote` row as a nested
`Vector (Vector Bool n) n` (matching `DenseAuthState`'s strict-matrix invariant so the compiler
cannot eta-expand an inner `Vector.get` across `p` and `j`) before storing via
`DenseAuthState.setRow`, leaving zero stored closures capturing `s` or `code`. -/
@[expose] def reactiveSFESyncWire {n : ℕ} (M wState wIn : ℕ) (code : CircuitCode)
    (Cset : Finset (Fin n)) (sub : Fin n → Bool) (r w : ℕ) (s : DenseAuthState n) :
    DenseAuthState n :=
  let op? := (reactiveSFERoundSpecOp n wState wIn code r w).filter (·.inBounds M)
  let oldIv? := s.inputVal[w]?
  let oldWc? := s.wireCmd[w]?
  let oldOv? := s.openVote[w]?
  let ivRow : Fin n → Option Bool := fun j =>
    if j ∈ Cset then oldIv?.getD (fun _ => none) j
    else if sub j && (op? == some (.input j)) then some false else none
  let wcRow : Fin n → Option (AuthGMWWireOp n) := fun j =>
    if j ∈ Cset then oldWc?.getD (fun _ => none) j
    else if sub j then op? else none
  let ovMat : Vector (Vector Bool n) n := Vector.ofFn fun p =>
    let openHit := (reactiveSFERoundOpenWires n wState wIn code r p).contains w
    Vector.ofFn fun j =>
      if j ∈ Cset then oldOv?.getD (fun _ _ => false) p j
      else if sub j then openHit else false
  { s with
    inputVal := DenseAuthState.setRow s.inputVal w ivRow
    wireCmd := DenseAuthState.setRow s.wireCmd w wcRow
    openVote := DenseAuthState.setRow s.openVote w fun p j => (ovMat.get p).get j }

/-- Extract party `c`'s `wIn`-bit committed round-`r` input from `s.inputVal` (defaulting missing
bits to `false`). Materializes `s.inputVal.toArray` once to avoid repeated linked-list indexing
(matching `gmwFamilyExtractInput`). -/
@[expose] def reactiveSFEExtractInput {n : ℕ} (wState wIn : ℕ) (code : CircuitCode)
    (s : DenseAuthState n) (r : ℕ) (c : Fin n) : List Bool :=
  let off := r * reactiveSFECodeStride n wState wIn code + wState + c.val * wIn
  let rows := s.inputVal.toArray
  (List.range wIn).map fun k => (rows.getD (off + k) (fun _ => none) c).getD false

/-- Poll `fReactiveSFE`'s non-leaking round-`r` submission flags (1 ideal query). -/
@[expose] def reactiveSFEPollSubmitted (n r : ℕ) :
    ProbOracleComp (netSpec (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)) (Fin n → Bool) := do
  let rep ← queryNet (NetQ := ReactiveSFEIdealQ n) (NetR := ReactiveSFEIdealR n) (.inr (.query r))
  match rep with
  | .inr (.status st) => return st.submitted
  | _ => return fun _ => false

/-- Submit each corrupted party's extracted round-`r` input to `fReactiveSFE` (`≤ n` queries). -/
@[expose] def reactiveSFEFlushCorrupt {n : ℕ} (wState wIn : ℕ) (code : CircuitCode)
    (Cset : Finset (Fin n)) (s : DenseAuthState n) (r : ℕ) :
    ProbOracleComp (netSpec (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)) Unit :=
  (List.finRange n).foldlM (fun _ c =>
    if c ∈ Cset then do
      let _ ← queryNet (NetQ := ReactiveSFEIdealQ n) (NetR := ReactiveSFEIdealR n)
        (.inl (c, .input r (reactiveSFEExtractInput wState wIn code s r c)))
      return ()
    else return ()) ()

/-- Flush corrupted parties' extracted round inputs via `reactiveSFEFlushCorrupt` when
`deliverWire` flips a round's zero barrier from `none` to `some` (`≤ n` ideal queries). -/
@[expose] def reactiveSFEDeliverWireSync {n : ℕ} (wState wIn : ℕ) (code : CircuitCode)
    (Cset : Finset (Fin n)) (s₁ s₂ : DenseAuthState n) (w : ℕ) :
    ProbOracleComp (netSpec (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)) Unit :=
  let stride := gmwCodeCap 1 (wState + n * wIn) code
  if decide (w % stride = gmwZeroBarrier 1 (wState + n * wIn)) &&
      (s₁.wires.getD w none).isNone && (s₂.wires.getD w none).isSome then
    reactiveSFEFlushCorrupt wState wIn code Cset s₁ (w / stride)
  else return ()

/-- Release round `r`'s ideal output to party `p` when `deliverOpen w p` flips `opened` at `(w, p)`
from `false` to `true` and either `p ∈ Cset` or every wire in `reactiveSFERoundOpenWires` for
`(r, p)` is now opened to `p` (`≤ 1` ideal query, mirroring `gmwFamilyDeliverOpenSync`).
Materializes `s₂.opened.toArray` once inside the flip/honest branch to avoid repeated linked-list
indexing. -/
@[expose] def reactiveSFEDeliverOpenSync {n : ℕ} (wState wIn : ℕ) (code : CircuitCode)
    (Cset : Finset (Fin n)) (s₁ s₂ : DenseAuthState n) (r w : ℕ) (p : Fin n) :
    ProbOracleComp (netSpec (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)) Unit :=
  if s₂.opened.getD w (fun _ => false) p && !s₁.opened.getD w (fun _ => false) p then
    let send :=
      if p ∈ Cset then true
      else
        let opened := s₂.opened.toArray
        (reactiveSFERoundOpenWires n wState wIn code r p).all fun u =>
          opened.getD u (fun _ => false) p
    if send then do
      let _ ← queryNet (NetQ := ReactiveSFEIdealQ n) (NetR := ReactiveSFEIdealR n)
        (.inr (.deliver r p))
      return ()
    else return ()
  else return ()

/-- Simulate a corrupted party `i`'s `queryOpen w` reply using `fReactiveSFE` on opened output wires
and `false` on opened zero-barrier wires (`≤ 1` ideal query). -/
@[expose] def reactiveSFECorruptOpenReply {n : ℕ} (M wState wIn : ℕ) (code : CircuitCode)
    (s : DenseAuthState n) (i : Fin n) (w : ℕ) :
    ProbOracleComp (netSpec (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)) (Option AuthGMWOutput) :=
  let mIn := wState + n * wIn
  let stride := gmwCodeCap 1 mIn code
  let outStart := gmwCodeOutBase 1 mIn code + wState
  let wOut := (code.2.length - wState) / n
  let loc := w % stride
  if decide (w < M) && s.opened.getD w (fun _ => false) i then
    if loc = gmwZeroBarrier 1 mIn then return some (.opened false)
    else if outStart ≤ loc then do
      let rep ← queryNet (NetQ := ReactiveSFEIdealQ n) (NetR := ReactiveSFEIdealR n)
        (.inl (i, .query (w / stride)))
      match rep with
      | .inl (some (.output y)) => return some (.opened (y.getD ((loc - outStart) % wOut) false))
      | _ => return (s.wires.getD w none).map .opened
    else return (s.wires.getD w none).map .opened
  else if s.aborted then return some .aborted
  else return none

/-- Target wire ID of a non-abort `AuthGMWBackQ`, or `none` for `.abort`. -/
@[expose] def reactiveSFEBackQWire? {n : ℕ} : AuthGMWBackQ n → Option ℕ
  | .queryWire w _ | .queryOpen w _ | .deliverWire w _ | .deliverOpen w _ => some w
  | .abort => none

/-- Post-poll continuation of `reactiveSFESimBack` on an in-bounds wire `w < M`: refresh row `w`
from `sub`, run `DenseAuthState.stepBackdoor`, and synchronize any zero-barrier or opening flip. -/
@[expose] def reactiveSFESimBackPost {n : ℕ} (M wState wIn : ℕ) (code : CircuitCode)
    (Cset : Finset (Fin n)) (bq : AuthGMWBackQ n) (w : ℕ) (s₀ : DenseAuthState n)
    (sub : Fin n → Bool) :
    ProbOracleComp (netSpec (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n))
      (ReactiveSFERealR n × DenseAuthState n) :=
  let r := w / gmwCodeCap 1 (wState + n * wIn) code
  let s₁ := reactiveSFESyncWire M wState wIn code Cset sub r w s₀
  let res := s₁.stepBackdoor M bq
  match bq with
  | .deliverWire _ _ => do
    reactiveSFEDeliverWireSync wState wIn code Cset s₁ res.2 w
    return (.inr (.inr (.inr res.1)), res.2)
  | .deliverOpen _ p => do
    reactiveSFEDeliverOpenSync wState wIn code Cset s₁ res.2 r w p
    return (.inr (.inr (.inr res.1)), res.2)
  | _ => return (.inr (.inr (.inr res.1)), res.2)

/-- Non-full-corruption backdoor branch of `reactiveSFESimHandle`. -/
@[expose] def reactiveSFESimBack {n : ℕ} (M wState wIn : ℕ) (code : CircuitCode)
    (Cset : Finset (Fin n)) (bq : AuthGMWBackQ n) (s₀ : DenseAuthState n) :
    ProbOracleComp (netSpec (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n))
      (ReactiveSFERealR n × DenseAuthState n) :=
  match reactiveSFEBackQWire? bq with
  | none =>
    if Cset.Nonempty then do
      let _ ← queryNet (NetQ := ReactiveSFEIdealQ n) (NetR := ReactiveSFEIdealR n) (.inr .abort)
      return (.inr (.inr (.inr .ack)), { s₀ with aborted := true })
    else return (.inr (.inr (.inr .ack)), s₀)
  | some w =>
    if w < M then
      reactiveSFEPollSubmitted n (w / gmwCodeCap 1 (wState + n * wIn) code) >>=
        reactiveSFESimBackPost M wState wIn code Cset bq w s₀
    else
      let res := s₀.stepBackdoor M bq
      return (.inr (.inr (.inr res.1)), res.2)

/-- Single-activation handler of `reactiveSFESim`, normalizing `s` to capacity
`reactiveSFECap n cfg C κ` on entry. -/
@[expose] def reactiveSFESimHandle (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n))
    (q : ReactiveSFERealQ n) :
    StateT (DenseAuthState n) (ProbOracleComp (netSpec (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)))
      (ReactiveSFERealR n) := fun s =>
  let wS := cfg.wState κ
  let wI := cfg.wIn κ
  let code := (C κ).code
  let M := reactiveSFECap n cfg C κ
  let s₀ := s.normalizeCap M
  match q with
  | .inl _ => pure (.inl none, s₀)
  | .inr (.inl ()) => pure (.inr (.inl ()), s₀)
  | .inr (.inr (.inl (i, x))) =>
    if Cset = Finset.univ then
      let res := s₀.stepInput M i x
      pure (.inr (.inr (.inl res.1)), res.2)
    else if i ∈ Cset then
      match x with
      | .queryOpen w => do
        let rep ← reactiveSFECorruptOpenReply M wS wI code s₀ i w
        return (.inr (.inr (.inl rep)), s₀)
      | _ =>
        let res := s₀.stepInput M i x
        pure (.inr (.inr (.inl res.1)), res.2)
    else pure (.inr (.inr (.inl none)), s₀)
  | .inr (.inr (.inr bq)) =>
    if Cset = Finset.univ then
      let res := s₀.stepBackdoor M bq
      pure (.inr (.inr (.inr res.1)), res.2)
    else reactiveSFESimBack M wS wI code Cset bq s₀

/-- Straight-line dummy-adversary simulator for `reactiveSFEProtocol n cfg C` against
`fReactiveSFE`, chosen from `(n, cfg, C)` alone before any corruption set, environment, or
auxiliary-input sampler. -/
@[expose] def reactiveSFESim (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) :
    Adversary n (ReactiveSFERealQ n) (ReactiveSFERealR n)
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n) := fun κ Cset => {
  State := DenseAuthState n
  init := pure (DenseAuthState.empty (reactiveSFECap n cfg C κ) (decide Cset.Nonempty))
  handle := reactiveSFESimHandle n cfg C κ Cset
}

/-! ### Validity, output-shape, and query-budget guarantees -/

/-- `reactiveSFESyncWire` preserves `DenseAuthState.Valid M` for every `code`, `sub`, `r`, and `w`.
-/
theorem reactiveSFESyncWire_valid {n M : ℕ} {s : DenseAuthState n} (hs : s.Valid M)
    (wState wIn : ℕ) (code : CircuitCode) (Cset : Finset (Fin n)) (sub : Fin n → Bool)
    (r w : ℕ) : (reactiveSFESyncWire M wState wIn code Cset sub r w s).Valid M where
  wires_length := hs.wires_length
  inputVal_length := by simp [reactiveSFESyncWire, DenseAuthState.setRow, hs.inputVal_length]
  wireCmd_length := by simp [reactiveSFESyncWire, DenseAuthState.setRow, hs.wireCmd_length]
  openVote_length := by simp [reactiveSFESyncWire, DenseAuthState.setRow, hs.openVote_length]
  opened_length := hs.opened_length
  wireCmd_inBounds row hrow j op hop := by
    dsimp only [reactiveSFESyncWire, DenseAuthState.setRow] at hrow
    rcases List.mem_or_eq_of_mem_set hrow with hmem | rfl
    · exact hs.wireCmd_inBounds row hmem j op hop
    · rw [Vector.get_ofFn] at hop
      split_ifs at hop
      · by_cases hw : w < s.wireCmd.length
        · rw [List.getElem?_eq_getElem hw, Option.getD_some] at hop
          exact hs.wireCmd_inBounds _ (List.getElem_mem hw) j op hop
        · simp [List.getElem?_eq_none (Nat.le_of_not_lt hw)] at hop
      · exact (Option.filter_eq_some_iff.mp hop).2

/-- Starting from *any* (possibly unreachable) `s : DenseAuthState n` and against arbitrary oracle
replies, every supported outcome `y` of `reactiveSFESimHandle` has a `Valid M` post-state and never
emits `.inl (some (.output _))` (all `n : ℕ`, including `n = 0`). -/
theorem allOut_reactiveSFESimHandle (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n))
    (q : ReactiveSFERealQ n) (s : DenseAuthState n)
    {y : ReactiveSFERealR n × DenseAuthState n}
    (hy : y ∈ OracleComp.support ((reactiveSFESimHandle n cfg C κ Cset q).run s)) :
    y.2.Valid (reactiveSFECap n cfg C κ) ∧ ∀ v, y.1 ≠ .inl (some (.output v)) := by
  have h0 := DenseAuthState.valid_normalizeCap (reactiveSFECap n cfg C κ) s
  have hpure {r : ReactiveSFERealR n} {t : DenseAuthState n}
      (ht : t.Valid (reactiveSFECap n cfg C κ))
      (h : y ∈ OracleComp.support
        (pure (r, t) : ProbOracleComp (netSpec (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)) _))
      (hr : ∀ v, r ≠ .inl (some (.output v))) :
      y.2.Valid (reactiveSFECap n cfg C κ) ∧ ∀ v, y.1 ≠ .inl (some (.output v)) := by
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure h
    exact ⟨ht, hr⟩
  dsimp only [reactiveSFESimHandle, StateT.run] at hy
  rcases q with _ | (⟨⟩ | (⟨i, x⟩ | bq)) <;> dsimp only at hy
  · exact hpure h0 hy (fun _ h => nomatch h)
  · exact hpure h0 hy (fun _ h => nomatch h)
  · split_ifs at hy
    · exact hpure (h0.stepInput i x) hy (fun _ h => nomatch h)
    · cases x with
      | queryOpen _ =>
        obtain ⟨_, _, h'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
        exact hpure h0 h' (fun _ h => nomatch h)
      | _ => exact hpure (h0.stepInput i _) hy (fun _ h => nomatch h)
    · exact hpure h0 hy (fun _ h => nomatch h)
  · split_ifs at hy
    · exact hpure (h0.stepBackdoor bq) hy (fun _ h => nomatch h)
    · dsimp only [reactiveSFESimBack] at hy
      cases bq <;> dsimp only [reactiveSFEBackQWire?] at hy <;> split_ifs at hy
      all_goals try exact hpure (h0.stepBackdoor _) hy (fun _ h => nomatch h)
      all_goals try exact hpure h0 hy (fun _ h => nomatch h)
      · obtain ⟨sub, _, h'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
        exact hpure ((reactiveSFESyncWire_valid h0 _ _ _ _ sub _ _).stepBackdoor _) h'
          (fun _ h => nomatch h)
      · obtain ⟨sub, _, h'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
        exact hpure ((reactiveSFESyncWire_valid h0 _ _ _ _ sub _ _).stepBackdoor _) h'
          (fun _ h => nomatch h)
      · obtain ⟨sub, _, h'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
        obtain ⟨_, _, h''⟩ := OracleComp.mem_supportWith_bind_iff.mp h'
        exact hpure ((reactiveSFESyncWire_valid h0 _ _ _ _ sub _ _).stepBackdoor _) h''
          (fun _ h => nomatch h)
      · obtain ⟨sub, _, h'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
        obtain ⟨_, _, h''⟩ := OracleComp.mem_supportWith_bind_iff.mp h'
        exact hpure ((reactiveSFESyncWire_valid h0 _ _ _ _ sub _ _).stepBackdoor _) h''
          (fun _ h => nomatch h)
      · obtain ⟨_, _, h'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
        exact hpure (h0.with_aborted true) h' (fun _ h => nomatch h)

/-- Every activation of `reactiveSFESimHandle` issues at most `n + 2` ideal-network queries (and
zero private samples), for every `n : ℕ` (including `n = 0`). -/
theorem isQueryBounded_reactiveSFESimHandle (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n))
    (q : ReactiveSFERealQ n) (s : DenseAuthState n) :
    OracleComp.IsQueryBounded ((reactiveSFESimHandle n cfg C κ Cset q).run s) (n + 2) := by
  have hq (nq : ReactiveSFEIdealQ n) :
      OracleComp.IsQueryBounded (queryNet (NetR := ReactiveSFEIdealR n) nq) 1 :=
    OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr nq)
  have hpoll (r : ℕ) : OracleComp.IsQueryBounded (reactiveSFEPollSubmitted n r) 1 :=
    ((hq _).bind fun rep => by rcases rep with _ | (_ | _) <;> exact .pure _ 0).mono (by omega)
  have hflush (t : DenseAuthState n) (r : ℕ) :
      OracleComp.IsQueryBounded
        (reactiveSFEFlushCorrupt (cfg.wState κ) (cfg.wIn κ) (C κ).code Cset t r) n :=
    OracleComp.IsCostBounded.mono (cost := fun _ => 1)
      (OracleComp.IsCostBounded.foldlM (cost := fun _ => 1) (k := 1) (fun _ _ => by
        split_ifs
        · exact ((hq _).bind fun _ => .pure _ 0).mono (by omega)
        · exact .pure _ 1) () (List.finRange n)) (by simp)
  have hdo (t₁ t₂ : DenseAuthState n) (r w : ℕ) (p : Fin n) :
      OracleComp.IsQueryBounded
        (reactiveSFEDeliverOpenSync (cfg.wState κ) (cfg.wIn κ) (C κ).code Cset t₁ t₂ r w p) 1 := by
    dsimp only [reactiveSFEDeliverOpenSync]
    split_ifs <;> first | exact .pure _ 1 | exact ((hq _).bind fun _ => .pure _ 0).mono (by omega)
  dsimp only [reactiveSFESimHandle, StateT.run]
  rcases q with _ | (⟨⟩ | (⟨i, x⟩ | bq)) <;> dsimp only <;> try exact .pure _ _
  · split_ifs <;> try exact .pure _ _
    cases x with
    | queryOpen _ =>
      refine OracleComp.IsCostBounded.mono (cost := fun _ => 1)
        (OracleComp.IsCostBounded.bind (cost := fun _ => 1) (n := 1) (m := 0) ?_
          fun _ => .pure _ 0) (by omega)
      dsimp only [reactiveSFECorruptOpenReply]
      split_ifs <;> try exact .pure _ 1
      exact ((hq _).bind fun rep => by
        rcases rep with (_ | (_ | _)) | _ <;> exact .pure _ 0).mono (by omega)
    | _ => exact .pure _ _
  · split_ifs <;> try exact .pure _ _
    dsimp only [reactiveSFESimBack]
    cases bq <;> dsimp only [reactiveSFEBackQWire?] <;> split_ifs <;> try exact .pure _ _
    · exact ((hpoll _).bind fun _ => .pure _ 0).mono (by omega)
    · exact ((hpoll _).bind fun _ => .pure _ 0).mono (by omega)
    · refine ((hpoll _).bind (m := n) fun _ => ?_).mono (by omega)
      dsimp only [reactiveSFESimBackPost, reactiveSFEDeliverWireSync]
      refine (OracleComp.IsCostBounded.bind (n := n) (m := 0) ?_ fun _ => .pure _ 0).mono (by omega)
      split_ifs
      · exact hflush _ _
      · exact .pure _ n
    · exact ((hpoll _).bind fun _ => (hdo _ _ _ _ _).bind fun _ => .pure _ 0).mono (by omega)
    · exact ((hq _).bind fun _ => .pure _ 0).mono (by omega)

/-- `reactiveSFESim` has constant polynomial query budget `Polynomial.C (n + 2)` for every `n : ℕ`.
-/
theorem reactiveSFESim_polyBounded (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) :
    (reactiveSFESim n cfg C).PolyBounded (Polynomial.C (n + 2)) := fun κ Cset => by
  rw [Polynomial.eval_C]
  exact ⟨.pure _ _, isQueryBounded_reactiveSFESimHandle n cfg C κ Cset⟩

end Cslib.Crypto.Protocols.UC

end
