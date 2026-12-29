/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Simulator
import Batteries.Data.Vector.Lemmas
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Pure State-Level Coupling Invariant for Multi-Round Reactive SFE

Original library proof infrastructure (no cited external theorem; part of `#1212` and `#5285`)
defining the pure partial-corruption coupling invariant `ReactiveSFEInv` (over the lazy
`AuthGMWState` relation `ReactiveSFESimMatch`) between a real `(st, aR)` state of
`reactiveSFEHybrid` over `fAuthGMW` and an ideal `(sS, sfe)` state of `reactiveSFESim` over
`fReactiveSFE`, together with the closed-form fold formula `foldl_reactiveSFERoundPartyCmds` and
initialization, wire-value soundness, lazy synchronization, and pure party-port preservation
lemmas consumed by `ReactiveSFE.CouplingBackdoor`, `ReactiveSFE.SimStep`, and
`ReactiveSFE.Simulation`.

`ReactiveSFESimMatch` equates `cap`, `opened`, `aborted`, `canAbort`, `wires` definedness, and
corrupted-party slots while leaving simulator honest-party slots stale until `reactiveSFESyncWire`
refreshes the single queried row `w`. All results hold for every `n : ℕ` (including `n = 0`) and
arbitrary (possibly non-uniform) transition-circuit families; no equivalence with ITM UC
[Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ReactiveSFESimMatch`: lazy `AuthGMWState` agreement on public flags,
  wire definedness, and corrupted-party slots.
* `Cslib.Crypto.Protocols.UC.ReactiveSFEInv`: partial-corruption coupling invariant relating
  `(st, aR)` and `(sS, sfe)`.

## Main results

* `Cslib.Crypto.Protocols.UC.foldl_reactiveSFERoundPartyCmds`: closed-form `AuthGMWState` update for
  folding a party's `reactiveSFERoundPartyCmds` into free round-`r` slots.
* `Cslib.Crypto.Protocols.UC.ReactiveSFESimMatch.onBackdoor_at`: backdoor-step preservation once row
  `w` matches.
* `Cslib.Crypto.Protocols.UC.ReactiveSFEInv.init`,
  `Cslib.Crypto.Protocols.UC.ReactiveSFEInv.round_wire_vals`,
  `Cslib.Crypto.Protocols.UC.ReactiveSFEInv.syncWire`,
  `Cslib.Crypto.Protocols.UC.ReactiveSFEInv.onHonestInput`,
  `Cslib.Crypto.Protocols.UC.ReactiveSFEInv.honestQuery_eq`,
  `Cslib.Crypto.Protocols.UC.ReactiveSFEInv.onCorruptInput`: initialization, logical wire-value
  soundness, lazy single-wire refresh, and pure party-port step-preservation lemmas (backdoor
  step-preservation lemmas live in the companion backdoor-coupling module).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits

/-! ### Folding a party's round-submission commands -/

private theorem foldl_wireSpec_cmds {n : ℕ} (i : Fin n) (bit : ℕ → Bool)
    (f : ℕ × AuthGMWWireOp n → AuthGMWInput n)
    (hfi : ∀ w o, f (w, .input o) = .commitInput w o (if o = i then bit w else false))
    (hfg : ∀ w g, f (w, .gate g) = .gate w g)
    (L : List (ℕ × AuthGMWWireOp n)) (a : AuthGMWState n) (hnd : (L.map Prod.fst).Nodup)
    (hok : ∀ p ∈ L, p.1 < a.cap ∧ p.2.inBounds a.cap = true ∧ a.wireCmd p.1 i = none) :
    (L.map f).foldl (fun s cmd => (s.onInput i cmd).2) a = { a with
      wireCmd := fun w j =>
        if j = i then ((L.find? (·.1 == w)).map Prod.snd).or (a.wireCmd w i) else a.wireCmd w j
      inputVal := fun w j => if j = i ∧ (L.find? (·.1 == w)).map Prod.snd = some (.input i) then
        some (bit w) else a.inputVal w j } := by
  induction L generalizing a with
  | nil =>
    cases a
    simp only [List.map_nil, List.foldl_nil, List.find?_nil, Option.map_none, Option.none_or,
      reduceCtorEq, and_false, ↓reduceIte, AuthGMWState.mk.injEq, true_and, and_true]
    exact funext fun _ => funext fun j => by by_cases hj : j = i <;> simp [hj]
  | cons p rest ih =>
    rcases p with ⟨w₀, op₀⟩
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hlt, hinb, hfree⟩ := hok (w₀, op₀) List.mem_cons_self
    have hne : ∀ q ∈ rest, q.1 ≠ w₀ := fun q hq he => hnot (List.mem_map.mpr ⟨q, hq, he⟩)
    have hrf := List.find?_eq_none.mpr fun q hq (he : (q.1 == w₀) = true) =>
      hne q hq (beq_iff_eq.mp he)
    let a₁ : AuthGMWState n := { a with
      wireCmd := fun w j => if w = w₀ ∧ j = i then some op₀ else a.wireCmd w j
      inputVal := fun w j =>
        if w = w₀ ∧ j = i ∧ op₀ = .input i then some (bit w₀) else a.inputVal w j }
    have h1 : (a.onInput i (f (w₀, op₀))).2 = a₁ := by
      cases op₀ with
      | input o =>
        by_cases ho : o = i
        · simp [hfi, AuthGMWState.onInput, hlt, hfree, a₁, ho]
        · simp [hfi, AuthGMWState.onInput, hlt, hfree, a₁, ho, Ne.symm ho]
      | gate g => simp [hfg, AuthGMWState.onInput, hlt, hfree, a₁, show g.inBounds _ = _ from hinb]
    rw [List.map_cons, List.foldl_cons, h1, ih a₁ hnd' fun q hq =>
      let ⟨h1', h2', h3'⟩ := hok q (List.mem_cons_of_mem _ hq)
      ⟨h1', h2', by simp [a₁, hne q hq, h3']⟩]
    have hbeq (x : ℕ) : (w₀ == x) = decide (x = w₀) :=
      Bool.eq_iff_iff.mpr (beq_iff_eq.trans (eq_comm.trans ⟨decide_eq_true, of_decide_eq_true⟩))
    simp only [a₁, AuthGMWState.mk.injEq, true_and, and_true]
    refine ⟨funext fun w => funext fun j => ?_, funext fun w => funext fun j => ?_⟩ <;>
      by_cases hj : j = i <;> by_cases hw : w = w₀ <;>
      simp only [List.find?_cons, hbeq, hj, hw, hrf, decide_true, decide_false, ↓reduceIte,
        true_and, false_and, Option.map_none, Option.map_some, Option.none_or, Option.some_or,
        Option.some.injEq, reduceCtorEq]

/-- Closed-form `AuthGMWState` effect of folding party `i`'s `reactiveSFERoundPartyCmds` for round
`r` when `(r + 1) * stride ≤ a.cap` and party `i`'s round-`r` specification slots are unoccupied
(mirroring `foldl_gmwCodePartyCmds`). -/
theorem foldl_reactiveSFERoundPartyCmds {n wState wIn wOut : ℕ}
    (C : Circuit Boolean.signature (wState + n * wIn) (wState + n * wOut))
    {r : ℕ} (i : Fin n) (val : List Bool) {a : AuthGMWState n}
    (hcap : (r + 1) * reactiveSFECodeStride n wState wIn C.code ≤ a.cap)
    (hfree : ∀ p ∈ reactiveSFERoundWireSpec n wState wIn C.code r, a.wireCmd p.1 i = none) :
    let off := r * reactiveSFECodeStride n wState wIn C.code + wState + i.val * wIn
    (reactiveSFERoundPartyCmds n wState wIn C.code r i val).foldl
        (fun s cmd => (s.onInput i cmd).2) a = { a with
      wireCmd := fun w j => if j = i then
        (reactiveSFERoundSpecOp n wState wIn C.code r w).or (a.wireCmd w i) else a.wireCmd w j
      inputVal := fun w j =>
        if j = i ∧ reactiveSFERoundSpecOp n wState wIn C.code r w = some (.input i) then
          some (if off ≤ w then val.getD (w - off) false else false) else a.inputVal w j
      openVote := fun w p j => if j = i ∧ w ∈
        reactiveSFERoundOpenWires n wState wIn C.code r p then true else a.openVote w p j } := by
  intro off
  let ws := reactiveSFERoundOpenWires n wState wIn C.code r
  simp only [reactiveSFERoundPartyCmds, List.foldl_append]
  rw [foldl_wireSpec_cmds i (fun w => if off ≤ w then val.getD (w - off) false else false) _
    (fun _ o => by by_cases h : o = i <;> simp [h, off]) (fun _ _ => rfl) _ a
    ((reactiveSFERoundWireSpec_sorted C r).imp Nat.ne_of_lt) fun p hp =>
      let ⟨_, hhi, hd⟩ := reactiveSFERoundWireSpec_bounds C r hp
      ⟨hhi.trans_le hcap, (AuthGMWWireOp.inBounds_iff_deps _ _).mpr fun u hu =>
        (hd u hu).trans (hhi.trans_le hcap), hfree p hp⟩]
  rw [show ((List.finRange n).flatMap fun p =>
        (reactiveSFERoundOpenWires n wState wIn C.code r p).map fun w => AuthGMWInput.openTo w p) =
      ((List.finRange n).flatMap fun p => (ws p).map (·, p)).map fun q => .openTo q.1 q.2 from by
        simp [ws, List.map_flatMap, List.map_map, Function.comp_def], List.foldl_map]
  refine (foldl_openTo i _ _ fun q hq => by
    obtain ⟨p, _, hq'⟩ := List.mem_flatMap.mp hq
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq'
    exact (reactiveSFERoundOpenWires_bounds C.code r p hw).2.trans_le hcap).trans ?_
  simp only [reactiveSFERoundSpecOp, AuthGMWState.mk.injEq, true_and, and_true]
  exact ⟨funext fun _ => funext fun _ => if_congr Iff.rfl rfl rfl,
    funext fun _ => funext fun _ => funext fun _ => by simp [ws]⟩

/-! ### Lazy `ReactiveSFESimMatch` relation -/

/-- Lazy agreement between a real `AuthGMWState` `aR` and a simulated `AuthGMWState` `aS` for
corruption set `Cset`: public flags, `opened`, wire definedness, and corrupted-party slots coincide,
while honest-party slots may stay stale until synchronized on the queried wire. -/
structure ReactiveSFESimMatch {n : ℕ} (Cset : Finset (Fin n)) (aR aS : AuthGMWState n) : Prop where
  /-- Capacities agree. -/
  cap_eq : aR.cap = aS.cap
  /-- Opened-wire tables agree. -/
  opened_eq : aR.opened = aS.opened
  /-- Abort flags agree. -/
  aborted_eq : aR.aborted = aS.aborted
  /-- Abort-enable flags agree. -/
  canAbort_eq : aR.canAbort = aS.canAbort
  /-- Wire definedness agrees on every wire ID. -/
  wires_isSome : ∀ w, (aR.wires w).isSome = (aS.wires w).isSome
  /-- Corrupted-party wire-command votes agree. -/
  cmd_corrupt : ∀ w, ∀ c ∈ Cset, aR.wireCmd w c = aS.wireCmd w c
  /-- Corrupted-party committed input bits agree. -/
  in_corrupt : ∀ w, ∀ c ∈ Cset, aR.inputVal w c = aS.inputVal w c
  /-- Corrupted-party opening votes agree. -/
  ov_corrupt : ∀ w p, ∀ c ∈ Cset, aR.openVote w p c = aS.openVote w p c

private theorem ReactiveSFESimMatch.onInput_corrupt {n : ℕ} {Cset : Finset (Fin n)}
    {aR aS : AuthGMWState n} (h : ReactiveSFESimMatch Cset aR aS) {c : Fin n} (hc : c ∈ Cset)
    (x : AuthGMWInput n) (hx : ∀ w, x ≠ .queryOpen w) :
    (aR.onInput c x).1 = (aS.onInput c x).1 ∧
      ReactiveSFESimMatch Cset (aR.onInput c x).2 (aS.onInput c x).2 := by
  have hcmd (w : ℕ) (op : AuthGMWWireOp n) (w' : ℕ) (c' : Fin n) (hc' : c' ∈ Cset) :
      (if w' = w ∧ c' = c then some op else aR.wireCmd w' c') =
        if w' = w ∧ c' = c then some op else aS.wireCmd w' c' := by
    rw [h.cmd_corrupt w' c' hc']
  cases x with
  | commitInput w o b =>
    dsimp only [AuthGMWState.onInput]
    rw [← h.cap_eq, ← h.cmd_corrupt w c hc]
    split_ifs with _ hco <;> dsimp only
    · subst hco
      exact ⟨rfl, { h with
        cap_eq := rfl
        cmd_corrupt := hcmd w (.input c)
        in_corrupt := fun w' c' hc' => by simp only [h.in_corrupt w' c' hc'] }⟩
    · exact ⟨rfl, { h with cap_eq := rfl, cmd_corrupt := hcmd w (.input o) }⟩
    · exact ⟨rfl, h⟩
  | gate w g =>
    dsimp only [AuthGMWState.onInput]
    rw [← h.cap_eq, ← h.cmd_corrupt w c hc]
    split_ifs <;> dsimp only
    · exact ⟨rfl, { h with cap_eq := rfl, cmd_corrupt := hcmd w (.gate g) }⟩
    · exact ⟨rfl, h⟩
  | openTo w p =>
    dsimp only [AuthGMWState.onInput]
    rw [← h.cap_eq]
    split_ifs <;> dsimp only
    · exact ⟨rfl, { h with
        cap_eq := rfl
        ov_corrupt := fun w' p' c' hc' => by simp only [h.ov_corrupt w' p' c' hc'] }⟩
    · exact ⟨rfl, h⟩
  | queryWire w =>
    dsimp only [AuthGMWState.onInput]
    rw [← h.cap_eq, ← h.wires_isSome w, ← h.aborted_eq]
    split_ifs <;> exact ⟨rfl, h⟩
  | queryOpen w => exact absurd rfl (hx w)

/-- Once row `w`'s commands, input-bit definedness, and opening votes agree across all parties, any
non-abort backdoor query targeting `w` yields identical replies and preserves
`ReactiveSFESimMatch`. -/
theorem ReactiveSFESimMatch.onBackdoor_at {n : ℕ} {Cset : Finset (Fin n)} {aR aS : AuthGMWState n}
    (h : ReactiveSFESimMatch Cset aR aS) {w : ℕ} {bq : AuthGMWBackQ n}
    (hbq : reactiveSFEBackQWire? bq = some w)
    (hcmd : ∀ j, aR.wireCmd w j = aS.wireCmd w j)
    (hin : ∀ j, (aR.inputVal w j).isSome = (aS.inputVal w j).isSome)
    (hov : ∀ p j, aR.openVote w p j = aS.openVote w p j) :
    (aR.onBackdoor bq).1 = (aS.onBackdoor bq).1 ∧
      ReactiveSFESimMatch Cset (aR.onBackdoor bq).2 (aS.onBackdoor bq).2 := by
  cases bq with
  | abort => cases hbq
  | queryWire w' op =>
    obtain rfl := Option.some.inj hbq
    dsimp only [AuthGMWState.onBackdoor]
    simp only [← h.cap_eq, ← h.aborted_eq, ← h.wires_isSome w', ← hcmd]
    split_ifs <;> exact ⟨rfl, h⟩
  | queryOpen w' p =>
    obtain rfl := Option.some.inj hbq
    dsimp only [AuthGMWState.onBackdoor]
    simp only [← h.cap_eq, ← h.aborted_eq, ← h.opened_eq, ← hov p]
    split_ifs <;> exact ⟨rfl, h⟩
  | deliverWire w' op =>
    obtain rfl := Option.some.inj hbq
    have hnone : (aR.wires w').isNone = (aS.wires w').isNone := by
      have hw := h.wires_isSome w'
      cases h1 : aR.wires w' <;> cases h2 : aS.wires w' <;> simp_all
    have hev : (aR.evalWireOp w' op).isSome = (aS.evalWireOp w' op).isSome :=
      Bool.eq_iff_iff.mpr (by
        rw [aR.evalWireOp_isSome_iff_deps, aS.evalWireOp_isSome_iff_deps]
        cases op <;> simp [hin, h.wires_isSome])
    dsimp only [AuthGMWState.onBackdoor]
    simp only [← h.cap_eq, ← h.aborted_eq, ← hnone, ← hcmd]
    split_ifs
    · cases h1 : aR.evalWireOp w' op <;> cases h2 : aS.evalWireOp w' op <;>
        simp only [h1, h2, Option.isSome_some, Option.isSome_none, reduceCtorEq] at hev
      · exact ⟨rfl, h⟩
      · exact ⟨rfl, { h with
          cap_eq := rfl
          aborted_eq := rfl
          wires_isSome := fun u => by by_cases hu : u = w' <;> simp [hu, h.wires_isSome u] }⟩
    · exact ⟨rfl, h⟩
  | deliverOpen w' p =>
    obtain rfl := Option.some.inj hbq
    dsimp only [AuthGMWState.onBackdoor]
    simp only [← h.cap_eq, ← h.aborted_eq, ← h.wires_isSome w', ← hov p]
    split_ifs <;> dsimp only
    · exact ⟨rfl, { h with cap_eq := rfl, aborted_eq := rfl, opened_eq := by rw [h.opened_eq] }⟩
    · exact ⟨rfl, h⟩

/-! ### Partial-corruption coupling invariant -/

/-- Partial-corruption coupling invariant between the real state `(st, aR)` of
`reactiveSFEHybrid` over `fAuthGMW` and the ideal state `(sS, sfe)` of `reactiveSFESim` over
`fReactiveSFE` at `(cfg, C, κ, Cset)`. -/
structure ReactiveSFEInv {n : ℕ} (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n))
    (st : List (ℕ × Fin n)) (aR : AuthGMWState n)
    (sS : DenseAuthState n) (sfe : ReactiveSFEState n) : Prop where
  /-- Simulator state is valid at capacity `reactiveSFECap n cfg C κ`. -/
  sS_valid : sS.Valid (reactiveSFECap n cfg C κ)
  /-- Ideal functionality state satisfies `ReactiveSFEState.Valid`. -/
  sfe_valid : sfe.Valid cfg κ Cset
  /-- Real `fAuthGMW` capacity equals `reactiveSFECap n cfg C κ`. -/
  cap_eq : aR.cap = reactiveSFECap n cfg C κ
  /-- Real abort-enable flag equals `decide Cset.Nonempty`. -/
  canAbort_eq : aR.canAbort = decide Cset.Nonempty
  /-- Real and ideal abort flags agree. -/
  aborted_eq : aR.aborted = sfe.aborted
  /-- Real and simulated `AuthGMWState`s match lazily. -/
  sm : ReactiveSFESimMatch Cset aR (sS.toBoundedAuthState (reactiveSFECap n cfg C κ)).toAuthState
  /-- Honest submission tracking agrees with `sfe.inputs`. -/
  honest_sub : ∀ r < cfg.maxRounds κ, ∀ h ∉ Cset,
    st.contains (r, h) = (sfe.inputs.lookup (r, h)).isSome
  /-- Honest wire-command votes equal the round specification iff submitted. -/
  honest_cmd : ∀ w < reactiveSFECap n cfg C κ, ∀ h ∉ Cset,
    let r := w / reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code
    aR.wireCmd w h = if st.contains (r, h) then
      reactiveSFERoundSpecOp n (cfg.wState κ) (cfg.wIn κ) (C κ).code r w else none
  /-- Honest committed input bits match the recorded ideal input word. -/
  honest_in : ∀ w < reactiveSFECap n cfg C κ, ∀ h ∉ Cset,
    let stride := reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code
    let r := w / stride
    aR.inputVal w h =
      match sfe.inputs.lookup (r, h),
          reactiveSFERoundSpecOp n (cfg.wState κ) (cfg.wIn κ) (C κ).code r w with
      | some v, some (.input o) =>
        if o = h then some (v.getD (w - (r * stride + cfg.wState κ + h.val * cfg.wIn κ)) false)
        else none
      | _, _ => none
  /-- Honest opening votes hold iff submitted and in `reactiveSFERoundOpenWires`. -/
  honest_ov : ∀ w < reactiveSFECap n cfg C κ, ∀ p, ∀ h ∉ Cset,
    let r := w / reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code
    aR.openVote w p h = (st.contains (r, h) &&
      (reactiveSFERoundOpenWires n (cfg.wState κ) (cfg.wIn κ) (C κ).code r p).contains w)
  /-- Every flushed corrupted-party ideal input matches its committed real input bits. -/
  corrupt_in : ∀ r < cfg.maxRounds κ, ∀ c ∈ Cset, ∀ v, sfe.inputs.lookup (r, c) = some v →
    ∀ k < cfg.wIn κ,
      aR.inputVal (r * reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code +
        cfg.wState κ + c.val * cfg.wIn κ + k) c = some (v.getD k false)
  /-- Unvoted wire slots carry no committed input bit (matching `AuthGMWState.onInput_frame`). -/
  cmd_none_in_none : ∀ w j, aR.wireCmd w j = none → aR.inputVal w j = none
  /-- Defined real wires satisfy cross-round dependency closure. -/
  wire_deps : ReactiveWireDeps (C κ) aR
  /-- Every defined real wire equals `reactiveSFEExpectedVal` for any extending input schedule. -/
  wires_val : ∀ xs : ℕ → Fin n → List Bool, (∀ t i, (xs t i).length = cfg.wIn κ) →
    (∀ t (i : Fin n) k, k < cfg.wIn κ → ∀ b,
      aR.inputVal (t * reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code +
        cfg.wState κ + i.val * cfg.wIn κ + k) i = some b → (xs t i).getD k false = b) →
    ∀ w b, aR.wires w = some b → b = reactiveSFEExpectedVal (C κ) xs w
  /-- Once round `r`'s zero barrier is defined, all parties' round-`r` ideal inputs are recorded. -/
  zb_flushed : ∀ r < cfg.maxRounds κ,
    (aR.wires (r * reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code +
      gmwZeroBarrier 1 (cfg.wState κ + n * cfg.wIn κ))).isSome = true →
    ∀ j, (sfe.inputs.lookup (r, j)).isSome = true
  /-- Every opened wire is in bounds, defined, and in the recipient's round open-wire list. -/
  opened_spec : ∀ w p, aR.opened w p = true →
    w < reactiveSFECap n cfg C κ ∧ (aR.wires w).isSome = true ∧
      w ∈ reactiveSFERoundOpenWires n (cfg.wState κ) (cfg.wIn κ) (C κ).code
        (w / reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code) p
  /-- Every delivered `(r, i)` has all rounds `t ≤ r` fully submitted in `sfe`. -/
  del_prefix : ∀ r i, sfe.delivered.contains (r, i) = true → sfe.prefixSubmitted r = true
  /-- An honest party's round-`r` output is delivered iff all of its round-`r` open wires opened. -/
  del_honest : ∀ r < cfg.maxRounds κ, ∀ h ∉ Cset,
    sfe.delivered.contains (r, h) = true ↔
      ∀ u ∈ reactiveSFERoundOpenWires n (cfg.wState κ) (cfg.wIn κ) (C κ).code r h,
        aR.opened u h = true
  /-- Any wire opened to a corrupted party implies its round is delivered to that party in `sfe`. -/
  del_corrupt : ∀ w, ∀ c ∈ Cset, aR.opened w c = true →
    sfe.delivered.contains
      (w / reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code, c) = true

/-! ### Shared small helpers -/

private abbrev honestInSpec {n : ℕ} (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (ins : List ((ℕ × Fin n) × List Bool))
    (w : ℕ) (h : Fin n) : Option Bool :=
  let stride := reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code
  match ins.lookup (w / stride, h),
      reactiveSFERoundSpecOp n (cfg.wState κ) (cfg.wIn κ) (C κ).code (w / stride) w with
  | some v, some (.input o) =>
    if o = h then some (v.getD (w - (w / stride * stride + cfg.wState κ + h.val * cfg.wIn κ)) false)
    else none
  | _, _ => none

private theorem div_eq_of_mem_spec {n wState wIn wOut r w : ℕ} {op : AuthGMWWireOp n}
    {C : Circuit Boolean.signature (wState + n * wIn) (wState + n * wOut)}
    (h : (w, op) ∈ reactiveSFERoundWireSpec n wState wIn C.code r) :
    w / reactiveSFECodeStride n wState wIn C.code = r :=
  Nat.div_eq_of_lt_le (reactiveSFERoundWireSpec_bounds C r h).1
    (reactiveSFERoundWireSpec_bounds C r h).2.1

private theorem wireDeps_of_input_mono {n wState wIn wOut : ℕ}
    {C : Circuit Boolean.signature (wState + n * wIn) (wState + n * wOut)}
    {a a' : AuthGMWState n} (hd : ReactiveWireDeps C a) (hw : a'.wires = a.wires)
    (hin : ∀ w j b, a.inputVal w j = some b → a'.inputVal w j = some b) :
    ReactiveWireDeps C a' := ⟨fun w hdef => by
  rw [hw] at hdef
  obtain ⟨op, h2, h3, h4⟩ := hd.spec w hdef
  refine ⟨op, h2, fun u hu => hw.symm ▸ h3 u hu, fun o ho => ?_⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h4 o ho)
  simp [hin w o b hb]⟩

private theorem prefixSub_mono {n : ℕ} {s s' : ReactiveSFEState n}
    (h : ∀ r j, (s.inputs.lookup (r, j)).isSome = true → (s'.inputs.lookup (r, j)).isSome = true)
    {r : ℕ} (hp : s.prefixSubmitted r = true) : s'.prefixSubmitted r = true :=
  (s'.prefixSubmitted_eq_true r).mpr fun t ht j =>
    h t j ((s.prefixSubmitted_eq_true r).mp hp t ht j)

/-! ### Initialization, wire values, and lazy synchronization -/

namespace ReactiveSFEInv

/-- The initial real and ideal states satisfy `ReactiveSFEInv` for every `Cset`. -/
theorem init {n : ℕ} (cfg : ReactiveSFEParams) (C : ReactiveSFECircuitFamily n cfg)
    (κ : ℕ) (Cset : Finset (Fin n)) :
    ReactiveSFEInv cfg C κ Cset []
      { cap := reactiveSFECap n cfg C κ, canAbort := decide Cset.Nonempty }
      (DenseAuthState.empty (reactiveSFECap n cfg C κ) (decide Cset.Nonempty))
      { secParam := κ, canAbort := decide Cset.Nonempty } where
  sS_valid := DenseAuthState.valid_empty _ _
  sfe_valid := ⟨rfl, rfl, fun _ _ _ h => nomatch h⟩
  cap_eq := rfl
  canAbort_eq := rfl
  aborted_eq := rfl
  sm := by
    rw [DenseAuthState.toBoundedAuthState_empty]
    exact ⟨rfl, funext fun _ => funext fun _ => by simp [BoundedAuthState.toAuthState], rfl, rfl,
      fun _ => by simp [BoundedAuthState.toAuthState],
      fun _ _ _ => by simp [BoundedAuthState.toAuthState],
      fun _ _ _ => by simp [BoundedAuthState.toAuthState],
      fun _ _ _ _ => by simp [BoundedAuthState.toAuthState]⟩
  honest_sub _ _ _ _ := rfl
  honest_cmd _ _ _ _ := rfl
  honest_in _ _ _ _ := rfl
  honest_ov _ _ _ _ _ := rfl
  corrupt_in _ _ _ _ _ h := nomatch h
  cmd_none_in_none _ _ _ := rfl
  wire_deps := ⟨fun _ h => nomatch h⟩
  wires_val _ _ _ _ _ h := nomatch h
  zb_flushed _ _ h := nomatch h
  opened_spec _ _ h := nomatch h
  del_prefix _ _ h := nomatch h
  del_honest _ _ _ _ :=
    Iff.intro (fun hd => nomatch hd) (fun ha => nomatch ha _ List.mem_cons_self)
  del_corrupt _ _ _ h := nomatch h

section Steps

variable {n : ℕ} {cfg : ReactiveSFEParams} {C : ReactiveSFECircuitFamily n cfg}
  {F : ℕ × List Bool → List Bool} {κ : ℕ} {Cset : Finset (Fin n)}

/-- Once `sfe.prefixSubmitted r = true`, round `r`'s defined zero barrier holds `false` and every
defined output wire of party `i` holds the corresponding bit of `reactiveSFEEvalAt`. -/
theorem round_wire_vals {st aR sS sfe} (hI : ReactiveSFEInv cfg C κ Cset st aR sS sfe)
    (hC : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {r : ℕ} (hr : r < cfg.maxRounds κ) (hpre : sfe.prefixSubmitted r = true) :
    let stride := reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code
    let mIn := cfg.wState κ + n * cfg.wIn κ
    (∀ b, aR.wires (r * stride + gmwZeroBarrier 1 mIn) = some b → b = false) ∧
    (∀ (i : Fin n) {j : ℕ}, j < cfg.wOut κ → ∀ b,
      aR.wires (r * stride + (gmwCodeOutBase 1 mIn (C κ).code + cfg.wState κ +
        (i.val * cfg.wOut κ + j))) = some b →
      b = (reactiveSFEEvalAt (cfg.wState κ) (cfg.wOut κ)
        (fun u => F (κ, u)) sfe.roundInputs r i).getD j false) := by
  intro stride mIn
  let xs : ℕ → Fin n → List Bool := fun t i =>
    if t ≤ r then sfe.roundInputs t i
    else List.ofFn fun k : Fin (cfg.wIn κ) =>
      (aR.inputVal (t * stride + cfg.wState κ + i.val * cfg.wIn κ + k.val) i).getD false
  have hpre' := (sfe.prefixSubmitted_eq_true r).mp hpre
  have hlen : ∀ t i, (xs t i).length = cfg.wIn κ := fun t i => by
    dsimp only [xs]
    split_ifs with ht
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hpre' t ht i)
      simpa [ReactiveSFEState.roundInputs, hv] using hI.sfe_valid.inputs_length t i v hv
    · exact List.length_ofFn
  have hin : ∀ t (i : Fin n) k, k < cfg.wIn κ → ∀ b,
      aR.inputVal (t * stride + cfg.wState κ + i.val * cfg.wIn κ + k) i = some b →
      (xs t i).getD k false = b := fun t i k hk b hb => by
    dsimp only [xs]
    split_ifs with ht
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hpre' t ht i)
      have htR : t < cfg.maxRounds κ := Nat.lt_of_le_of_lt ht hr
      simp only [ReactiveSFEState.roundInputs, hv, Option.getD_some]
      by_cases hi : i ∈ Cset
      · exact Option.some.inj ((hI.corrupt_in t htR i hi v hv k hk).symm.trans hb)
      · have hmem := (mem_reactiveSFERoundWireSpec_input_iff (wState := cfg.wState κ)
          (code := (C κ).code) (r := t) (owner := i)).mpr ⟨k, hk, rfl⟩
        obtain ⟨hlo, hhi, _⟩ := reactiveSFERoundWireSpec_bounds (C κ) t hmem
        have hwM : t * stride + cfg.wState κ + i.val * cfg.wIn κ + k < reactiveSFECap n cfg C κ :=
          hhi.trans_le (Nat.mul_le_mul_right stride htR)
        have hval := hI.honest_in _ hwM i hi
        dsimp only at hval
        rw [div_eq_of_mem_spec (C := C κ) hmem, hv,
          reactiveSFERoundSpecOp_eq_some_iff.mpr hmem] at hval
        simp only [stride, ↓reduceIte, Nat.add_sub_cancel_left] at hval
        exact Option.some.inj (hval.symm.trans hb)
    · simp [List.getD_eq_getElem?_getD, hk, hb]
  refine ⟨fun b hb => (hI.wires_val xs hlen hin _ b hb).trans
      (reactiveSFEExpectedVal_zeroBarrier (C κ) xs r), fun i j hj b hb => ?_⟩
  rw [hI.wires_val xs hlen hin _ b hb,
    reactiveSFEExpectedVal_outWire (F := fun u => F (κ, u)) hC (fun t _ => hlen t) i hj,
    reactiveSFEEvalAt_congr (xs₂ := sfe.roundInputs) (fun _ _ _ _ => rfl)
      (fun t ht => funext fun _ => by simp [xs, ht]) (fun t _ => hlen t) i]

/-- Refreshing row `w < reactiveSFECap n cfg C κ` via `reactiveSFESyncWire` preserves validity and
`ReactiveSFESimMatch` and aligns row `w`'s commands, input-bit definedness, and opening votes across
all parties. -/
theorem syncWire {st aR sS sfe} (hI : ReactiveSFEInv cfg C κ Cset st aR sS sfe)
    {w : ℕ} (hw : w < reactiveSFECap n cfg C κ) :
    let M := reactiveSFECap n cfg C κ
    let r := w / reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code
    let s₁ := reactiveSFESyncWire M (cfg.wState κ) (cfg.wIn κ) (C κ).code Cset
      (fun j => (sfe.inputs.lookup (r, j)).isSome) r w sS
    let a₁ := (s₁.toBoundedAuthState M).toAuthState
    s₁.Valid M ∧ ReactiveSFESimMatch Cset aR a₁ ∧
      (∀ j, aR.wireCmd w j = a₁.wireCmd w j) ∧
      (∀ j, (aR.inputVal w j).isSome = (a₁.inputVal w j).isSome) ∧
      (∀ p j, aR.openVote w p j = a₁.openVote w p j) := by
  intro M r s₁ a₁
  have hgetD {α : Type} {l : List (Fin n → α)} (hl : w < l.length) (row d : Fin n → α) (u : ℕ) :
      (DenseAuthState.setRow l w row).getD u d = if u = w then row else l.getD u d := by
    simp only [DenseAuthState.setRow, show (Vector.ofFn row).get = row from
      funext (Vector.get_ofFn row), List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases h : u = w <;> simp [h, Ne.symm, hl]
  have hr : r < cfg.maxRounds κ :=
    (Nat.div_lt_iff_lt_mul (reactiveSFECodeStride_pos _ _ _ _)).mpr hw
  have hv₁ : s₁.Valid M := reactiveSFESyncWire_valid hI.sS_valid _ _ _ _ _ _ _
  have ha₁ : a₁ = _ := DenseAuthState.toAuthState_toBoundedAuthState_of_valid hv₁
  have hfilt : (reactiveSFERoundSpecOp n (cfg.wState κ) (cfg.wIn κ) (C κ).code r w).filter
      (·.inBounds M) = reactiveSFERoundSpecOp n (cfg.wState κ) (cfg.wIn κ) (C κ).code r w := by
    cases hop : reactiveSFERoundSpecOp n (cfg.wState κ) (cfg.wIn κ) (C κ).code r w with
    | none => rfl
    | some op =>
      obtain ⟨_, hhi, hdeps⟩ := reactiveSFERoundWireSpec_bounds (C κ) r
        (reactiveSFERoundSpecOp_eq_some_iff.mp hop)
      have hinb : op.inBounds M = true := (AuthGMWWireOp.inBounds_iff_deps _ _).mpr fun u hu =>
        (hdeps u hu).trans (hhi.trans_le (Nat.mul_le_mul_right _ hr))
      simp [Option.filter, hinb]
  have hsm0 := hI.sm
  rw [DenseAuthState.toAuthState_toBoundedAuthState_of_valid hI.sS_valid] at hsm0
  have hsm : ReactiveSFESimMatch Cset aR a₁ := by
    rw [ha₁]
    refine ⟨hI.cap_eq, hsm0.opened_eq, hsm0.aborted_eq, hsm0.canAbort_eq, hsm0.wires_isSome,
      fun u c hc => ?_, fun u c hc => ?_, fun u p c hc => ?_⟩
    all_goals simp only [s₁, reactiveSFESyncWire, ← List.getD_eq_getElem?_getD, Vector.get_ofFn,
      hgetD (hI.sS_valid.wireCmd_length ▸ hw), hgetD (hI.sS_valid.inputVal_length ▸ hw),
      hgetD (hI.sS_valid.openVote_length ▸ hw)]
    · by_cases hu : u = w <;> simp only [hu, ↓reduceIte, hc] <;> exact hsm0.cmd_corrupt _ c hc
    · by_cases hu : u = w <;> simp only [hu, ↓reduceIte, hc] <;> exact hsm0.in_corrupt _ c hc
    · by_cases hu : u = w <;> simp only [hu, ↓reduceIte, hc] <;> exact hsm0.ov_corrupt _ p c hc
  refine ⟨hv₁, hsm, fun j => ?_, fun j => ?_, fun p j => ?_⟩
  · by_cases hj : j ∈ Cset
    · exact hsm.cmd_corrupt w j hj
    · rw [ha₁, hI.honest_cmd w hw j hj, hI.honest_sub r hr j hj]
      simp only [s₁, reactiveSFESyncWire, hgetD (hI.sS_valid.wireCmd_length ▸ hw), ↓reduceIte, hj,
        hfilt, r]
  · by_cases hj : j ∈ Cset
    · rw [hsm.in_corrupt w j hj]
    · rw [ha₁, show aR.inputVal w j = honestInSpec cfg C κ sfe.inputs w j from
        hI.honest_in w hw j hj]
      simp only [s₁, reactiveSFESyncWire, hgetD (hI.sS_valid.inputVal_length ▸ hw), ↓reduceIte, hj,
        hfilt]
      change (match sfe.inputs.lookup (r, j),
          reactiveSFERoundSpecOp n (cfg.wState κ) (cfg.wIn κ) (C κ).code r w with
        | some v, some (.input o) => if o = j then some (v.getD _ false) else none
        | _, _ => none).isSome = _
      cases sfe.inputs.lookup (r, j) <;>
        cases reactiveSFERoundSpecOp n (cfg.wState κ) (cfg.wIn κ) (C κ).code r w with
      | none => simp
      | some op => cases op with | input o => by_cases ho : o = j <;> simp [ho] | gate _ => simp
  · by_cases hj : j ∈ Cset
    · exact hsm.ov_corrupt w p j hj
    · rw [ha₁, hI.honest_ov w hw p j hj, hI.honest_sub r hr j hj]
      simp only [s₁, reactiveSFESyncWire, hgetD (hI.sS_valid.openVote_length ▸ hw), ↓reduceIte,
        Vector.get_ofFn, hj]
      cases (sfe.inputs.lookup (r, j)).isSome <;> rfl

/-! ### Party-port step preservation -/

private theorem of_input_step {st st' aR aR' sS sS' sfe sfe'}
    (hI : ReactiveSFEInv cfg C κ Cset st aR sS sfe)
    (hvS : sS'.Valid (reactiveSFECap n cfg C κ)) (hvF : sfe'.Valid cfg κ Cset)
    (hcap : aR'.cap = aR.cap) (hca : aR'.canAbort = aR.canAbort)
    (hw : aR'.wires = aR.wires) (hop : aR'.opened = aR.opened)
    (hab : aR'.aborted = aR.aborted) (habF : sfe'.aborted = sfe.aborted)
    (hdel : sfe'.delivered = sfe.delivered)
    (hsm : ReactiveSFESimMatch Cset aR'
      (sS'.toBoundedAuthState (reactiveSFECap n cfg C κ)).toAuthState)
    (hinM : ∀ w j b, aR.inputVal w j = some b → aR'.inputVal w j = some b)
    (hlkM : ∀ r j, (sfe.inputs.lookup (r, j)).isSome = true →
      (sfe'.inputs.lookup (r, j)).isSome = true)
    (hsub : ∀ r < cfg.maxRounds κ, ∀ h ∉ Cset,
      st'.contains (r, h) = (sfe'.inputs.lookup (r, h)).isSome)
    (hcmd : ∀ w < reactiveSFECap n cfg C κ, ∀ h ∉ Cset,
      let r := w / reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code
      aR'.wireCmd w h = if st'.contains (r, h) then
        reactiveSFERoundSpecOp n (cfg.wState κ) (cfg.wIn κ) (C κ).code r w else none)
    (hin : ∀ w < reactiveSFECap n cfg C κ, ∀ h ∉ Cset,
      aR'.inputVal w h = honestInSpec cfg C κ sfe'.inputs w h)
    (hov : ∀ w < reactiveSFECap n cfg C κ, ∀ p, ∀ h ∉ Cset,
      let r := w / reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code
      aR'.openVote w p h = (st'.contains (r, h) &&
        (reactiveSFERoundOpenWires n (cfg.wState κ) (cfg.wIn κ) (C κ).code r p).contains w))
    (hcin : ∀ r < cfg.maxRounds κ, ∀ c ∈ Cset, ∀ v, sfe'.inputs.lookup (r, c) = some v →
      ∀ k < cfg.wIn κ, aR'.inputVal (r * reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ)
        (C κ).code + cfg.wState κ + c.val * cfg.wIn κ + k) c = some (v.getD k false))
    (hcn : ∀ w j, aR'.wireCmd w j = none → aR'.inputVal w j = none) :
    ReactiveSFEInv cfg C κ Cset st' aR' sS' sfe' where
  sS_valid := hvS
  sfe_valid := hvF
  cap_eq := hcap.trans hI.cap_eq
  canAbort_eq := hca.trans hI.canAbort_eq
  aborted_eq := hab.trans (hI.aborted_eq.trans habF.symm)
  sm := hsm
  honest_sub := hsub
  honest_cmd := hcmd
  honest_in := hin
  honest_ov := hov
  corrupt_in := hcin
  cmd_none_in_none := hcn
  wire_deps := wireDeps_of_input_mono hI.wire_deps hw hinM
  wires_val xs hxl hxi w b hb :=
    hI.wires_val xs hxl (fun t j k hk b' hb' => hxi t j k hk b' (hinM _ j b' hb')) w b (hw ▸ hb)
  zb_flushed r hr hzb j := hlkM r j (hI.zb_flushed r hr (hw ▸ hzb) j)
  opened_spec w p h := hw.symm ▸ hI.opened_spec w p (hop ▸ h)
  del_prefix r j h := prefixSub_mono hlkM (hI.del_prefix r j (hdel ▸ h))
  del_honest r hr h hh := by simpa only [hop, hdel] using hI.del_honest r hr h hh
  del_corrupt w c hc h := hdel.symm ▸ hI.del_corrupt w c hc (hop ▸ h)

private theorem onHonestInput_in {st aR sS sfe} (hI : ReactiveSFEInv cfg C κ Cset st aR sS sfe)
    {i : Fin n} {r w off : ℕ} {val : List Bool} (hlook0 : sfe.inputs.lookup (r, i) = none)
    (hoff : off = r * reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code +
      cfg.wState κ + i.val * cfg.wIn κ)
    (hwM : w < reactiveSFECap n cfg C κ) (h : Fin n) (hh : h ∉ Cset) :
    (if h = i ∧ reactiveSFERoundSpecOp n (cfg.wState κ) (cfg.wIn κ) (C κ).code r w = some (.input i)
      then some (if off ≤ w then val.getD (w - off) false else false) else aR.inputVal w h) =
      honestInSpec cfg C κ (((r, i), val) :: sfe.inputs) w h := by
  dsimp only [honestInSpec]
  rw [List.lookup_cons_eq_ite]
  by_cases he : w / reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code = r ∧ h = i
  · rcases he with ⟨hwr, rfl⟩
    have h0 := hI.honest_in w hwM h hh
    dsimp only at h0
    rw [hwr, hlook0] at h0
    simp only [true_and, hwr, ↓reduceIte, h0]
    rcases hf : reactiveSFERoundSpecOp n (cfg.wState κ) (cfg.wIn κ) (C κ).code r w with _ | o | _
    · rfl
    · by_cases ho : o = h
      · subst ho
        obtain ⟨_, _, rfl⟩ := mem_reactiveSFERoundWireSpec_input_iff.mp
          (reactiveSFERoundSpecOp_eq_some_iff.mp hf)
        simp [hoff]
      · simp [ho]
    · rfl
  · rw [ite_eq_right fun ⟨hhi, hf⟩ => he ⟨div_eq_of_mem_spec (C := C κ)
        (reactiveSFERoundSpecOp_eq_some_iff.mp hf), hhi⟩,
      ite_eq_right fun hp => he (Prod.mk.inj hp)]
    exact hI.honest_in w hwM h hh

/-- Accepting a fresh valid round-`r` input from an honest party `i ∉ Cset` preserves
`ReactiveSFEInv`. -/
theorem onHonestInput {st aR sS sfe} (hI : ReactiveSFEInv cfg C κ Cset st aR sS sfe)
    {i : Fin n} (hi : i ∉ Cset) {r : ℕ} {val : List Bool}
    (hr : r < cfg.maxRounds κ) (hlen : val.length = cfg.wIn κ) (hnew : st.contains (r, i) = false) :
    ReactiveSFEInv cfg C κ Cset ((r, i) :: st)
      ((reactiveSFERoundPartyCmds n (cfg.wState κ) (cfg.wIn κ) (C κ).code r i val).foldl
        (fun s cmd => (s.onInput i cmd).2) aR)
      sS { sfe with inputs := ((r, i), val) :: sfe.inputs } := by
  let stride := reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code
  have hRle : (r + 1) * stride ≤ aR.cap := hI.cap_eq.symm ▸ Nat.mul_le_mul_right stride hr
  have hneC {c : Fin n} (hc : c ∈ Cset) : c ≠ i := fun e => hi (e ▸ hc)
  have hnc {r' h} (he : ¬ (r' = r ∧ h = i)) : ((r, i) :: st).contains (r', h) = st.contains (r', h)
    := (List.contains_cons ..).trans (by rw [beq_false_of_ne (mt Prod.mk.inj he), Bool.false_or])
  have hlook0 : sfe.inputs.lookup (r, i) = none := Option.not_isSome_iff_eq_none.mp (by
    simp only [← hI.honest_sub r hr i hi, hnew, Bool.false_eq_true, not_false_eq_true])
  have hfree : ∀ p ∈ reactiveSFERoundWireSpec n (cfg.wState κ) (cfg.wIn κ) (C κ).code r,
      aR.wireCmd p.1 i = none := fun p hp => by
    have hc := hI.honest_cmd p.1 (hI.cap_eq ▸
      (reactiveSFERoundWireSpec_bounds (C κ) r hp).2.1.trans_le hRle) i hi
    dsimp only at hc
    rwa [div_eq_of_mem_spec (C := C κ) hp, hnew, ite_eq_right Bool.false_ne_true] at hc
  rw [foldl_reactiveSFERoundPartyCmds (C κ) i val hRle hfree]
  refine hI.of_input_step hI.sS_valid (by
      simpa [ReactiveSFEState.onInput, hI.sfe_valid.secParam_eq, hr, hlen, hlook0] using
        hI.sfe_valid.onInput (fun _ => []) i (.input r val)) rfl rfl rfl rfl rfl rfl rfl
    { hI.sm with
      cmd_corrupt := fun w c hc => by simp [hneC hc, hI.sm.cmd_corrupt w c hc]
      in_corrupt := fun w c hc => by simp [hneC hc, hI.sm.in_corrupt w c hc]
      ov_corrupt := fun w p c hc => by simp [hneC hc, hI.sm.ov_corrupt w p c hc] }
    (fun w j b hb => (ite_eq_right fun ⟨e, h⟩ => by
      cases (hI.cmd_none_in_none w i (hfree _ (reactiveSFERoundSpecOp_eq_some_iff.mp h))).symm.trans
        (e ▸ hb)).trans hb)
    (fun r' j hj => by by_cases he : (r', j) = (r, i) <;> simp [List.lookup_cons_eq_ite, he, hj])
    (fun r' hr' h hh => by
      by_cases he : r' = r ∧ h = i
      · simp [he.1, he.2]
      · rw [hnc he, List.lookup_cons_eq_ite, ite_eq_right (mt Prod.mk.inj he),
          hI.honest_sub r' hr' h hh])
    (fun w hwM h hh => by
      have h0 := hI.honest_cmd w hwM h hh
      dsimp only at h0 ⊢
      by_cases he : w / stride = r ∧ h = i
      · rw [show w / reactiveSFECodeStride _ _ _ _ = r from he.1, he.2, hnew] at h0
        simp [show w / reactiveSFECodeStride _ _ _ _ = r from he.1, he.2, h0]
      · rw [hnc he, ← h0]
        by_cases hhi : h = i
        · rw [ite_eq_left hhi, Option.eq_none_iff_forall_ne_some.mpr fun _ hf =>
            he ⟨div_eq_of_mem_spec (C := C κ) (reactiveSFERoundSpecOp_eq_some_iff.mp hf), hhi⟩,
            Option.none_or, hhi]
        · exact ite_eq_right hhi)
    (fun _ hwM h hh => hI.onHonestInput_in hlook0 rfl hwM h hh)
    (fun w hwM p h hh => by
      have h0 := hI.honest_ov w hwM p h hh
      dsimp only at h0 ⊢
      by_cases he : w / stride = r ∧ h = i
      · rw [show w / reactiveSFECodeStride _ _ _ _ = r from he.1, he.2, hnew] at h0
        simp [show w / reactiveSFECodeStride _ _ _ _ = r from he.1, he.2, h0]
      · rw [hnc he, ← h0, ite_eq_right fun ⟨hhi, hm⟩ =>
          let ⟨a, b⟩ := reactiveSFERoundOpenWires_bounds _ r p hm
          he ⟨Nat.div_eq_of_lt_le a b, hhi⟩])
    (fun r' hr' c hc v hv k hk => (ite_eq_right (hneC hc ·.1)).trans (hI.corrupt_in r' hr' c hc v
      (by simpa [List.lookup_cons_eq_ite, hneC hc] using hv) k hk))
    (fun w j hj => by
      by_cases hji : j = i
      · simp only [hji, ↓reduceIte, Option.or_eq_none_iff] at hj
        simp [hji, hj.1, hI.cmd_none_in_none w i hj.2]
      · exact (ite_eq_right (hji ·.1)).trans (hI.cmd_none_in_none w j (by simpa [hji] using hj)))

/-- Decoding an honest party's `queryOpen` replies on `reactiveSFERoundOpenWires` equals
`fReactiveSFE`'s pure `query` reply for every in-range round `r`. -/
theorem honestQuery_eq {st aR sS sfe} (hI : ReactiveSFEInv cfg C κ Cset st aR sS sfe)
    (hC : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {i : Fin n} (hi : i ∉ Cset) {r : ℕ} (hr : r < cfg.maxRounds κ) :
    gmwDecodeOpenReplies
        ((reactiveSFERoundOpenWires n (cfg.wState κ) (cfg.wIn κ) (C κ).code r i).map fun w =>
          (aR.onInput i (.queryOpen w)).1) =
      (sfe.onInput cfg F i (.query r)).1 := by
  set ws := reactiveSFERoundOpenWires n (cfg.wState κ) (cfg.wIn κ) (C κ).code r i
  have hopen_rep {w : ℕ} (hop : aR.opened w i = true) :
      ∃ b, aR.wires w = some b ∧ (aR.onInput i (.queryOpen w)).1 = some (.opened b) :=
    let ⟨hwM, hdef, _⟩ := hI.opened_spec w i hop
    let ⟨b, hb⟩ := Option.isSome_iff_exists.mp hdef
    ⟨b, hb, by simp [AuthGMWState.onInput, hI.cap_eq, hwM, hop, hb]⟩
  dsimp only [ReactiveSFEState.onInput]
  rw [hI.sfe_valid.secParam_eq, decide_eq_true hr, ite_eq_left rfl]
  by_cases hdel : sfe.delivered.contains (r, i) = true
  · have hpre := hI.del_prefix r i hdel
    have hallO := (hI.del_honest r hr i hi).mp hdel
    obtain ⟨_, hout⟩ := hI.round_wire_vals hC hr hpre
    have hall : (ws.map fun w => (aR.onInput i (.queryOpen w)).1).all
        (fun o => o == some (.opened false) || o == some (.opened true)) = true :=
      List.all_eq_true.mpr fun _ ho => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ho
        obtain ⟨b, _, hrw⟩ := hopen_rep (hallO w hw)
        cases b <;> simp [hrw]
    simp only [hdel, hpre, ↓reduceIte, gmwDecodeOpenReplies, hall, Bool.and_true, List.isEmpty_map,
      show ws.isEmpty = false from rfl, Bool.not_false]
    congr 2
    have hdiv : ((C κ).code.2.length - cfg.wState κ) / n = cfg.wOut κ := by
      simp [Circuit.code, Nat.mul_div_right _ i.pos]
    refine List.ext_getElem (by simp [ws, hdiv]) fun j _ hj2 => ?_
    have hj : j < cfg.wOut κ := by simpa using hj2
    obtain ⟨b, hb, hrw⟩ := hopen_rep (hallO _ (mem_reactiveSFERoundOpenWires_iff.mpr
      (.inr ⟨j, hj, rfl⟩)))
    have hbv := (hout i hj b hb).trans (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some])
    simp only [ws, reactiveSFERoundOpenWires, hdiv, List.map_cons, List.tail_cons, List.map_map,
      Function.comp_def, List.getElem_map, List.getElem_range]
    change ((aR.onInput i (.queryOpen (r * reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ)
      (C κ).code + _))).1 == some (.opened true)) = _
    rw [hrw, ← hbv]
    cases b <;> rfl
  · obtain ⟨u₀, hu₀⟩ := not_forall.mp fun h => hdel ((hI.del_honest r hr i hi).mpr h)
    obtain ⟨hu₀, hno₀⟩ := Classical.not_imp.mp hu₀
    have hr₀ : (aR.onInput i (.queryOpen u₀)).1 = if aR.aborted then some .aborted else none := by
      cases hab : aR.aborted <;> simp [AuthGMWState.onInput, hno₀, hab]
    have hnotAll : (ws.map fun w => (aR.onInput i (.queryOpen w)).1).all
        (fun o => o == some (.opened false) || o == some (.opened true)) = false :=
      Bool.eq_false_iff.mpr fun h => by
        have h0 := List.all_eq_true.mp h _ (List.mem_map_of_mem hu₀)
        cases hab : aR.aborted <;> simp [hr₀, hab] at h0
    simp only [hdel, ↓reduceIte, gmwDecodeOpenReplies, hnotAll, Bool.and_false, Bool.false_eq_true,
      ← hI.aborted_eq]
    cases hab : aR.aborted
    · have hnoAb : (ws.map fun w => (aR.onInput i (.queryOpen w)).1).any
          (· == some .aborted) = false := Bool.eq_false_iff.mpr fun h => by
        obtain ⟨_, ho, heq⟩ := List.any_eq_true.mp h
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp ho
        dsimp only [AuthGMWState.onInput] at heq
        split_ifs at heq <;> cases aR.wires w <;> simp_all
      simp [hnoAb]
    · simp only [↓reduceIte, List.any_map, Function.comp_def, List.any_eq_true]
      exact ite_eq_left ⟨u₀, hu₀, by simp [hr₀, hab]⟩

/-- Any non-`queryOpen` command from a corrupted party `c ∈ Cset` produces the same reply in `aR`
and `sS.stepInput` and preserves `ReactiveSFEInv`. -/
theorem onCorruptInput {st aR sS sfe} (hI : ReactiveSFEInv cfg C κ Cset st aR sS sfe)
    {c : Fin n} (hc : c ∈ Cset) (x : AuthGMWInput n) (hx : ∀ w, x ≠ .queryOpen w) :
    let M := reactiveSFECap n cfg C κ
    (aR.onInput c x).1 = (sS.stepInput M c x).1 ∧
      ReactiveSFEInv cfg C κ Cset st (aR.onInput c x).2 (sS.stepInput M c x).2 sfe := by
  dsimp only
  have hcomm := DenseAuthState.stepInput_toAuthState hI.sS_valid c x
  have hsnd : ((sS.stepInput (reactiveSFECap n cfg C κ) c x).2.toBoundedAuthState
      (reactiveSFECap n cfg C κ)).toAuthState =
      ((sS.toBoundedAuthState (reactiveSFECap n cfg C κ)).toAuthState.onInput c x).2 :=
    congrArg Prod.snd hcomm
  obtain ⟨hrep, hsm⟩ := hI.sm.onInput_corrupt hc x hx
  obtain ⟨hcap, hw, hop, hab, hwc, hiv, hov, hmono, _⟩ := aR.onInput_frame c x
  obtain ⟨hinM, hcn⟩ := hmono hI.cmd_none_in_none
  exact ⟨hrep.trans (congrArg Prod.fst hcomm).symm,
    hI.of_input_step (hI.sS_valid.stepInput c x) hI.sfe_valid hcap (aR.onInput_canAbort c x)
      hw hop hab rfl rfl (hsnd.symm ▸ hsm) hinM (fun _ _ h => h) hI.honest_sub
      (fun w hwM h hh => (hwc w h fun e => hh (e ▸ hc)).trans (hI.honest_cmd w hwM h hh))
      (fun w hwM h hh => (hiv w h fun e => hh (e ▸ hc)).trans (hI.honest_in w hwM h hh))
      (fun w hwM p h hh => (hov w p h fun e => hh (e ▸ hc)).trans (hI.honest_ov w hwM p h hh))
      (fun r hr c' hc' v hv k hk => hinM _ c' _ (hI.corrupt_in r hr c' hc' v hv k hk)) hcn⟩

end Steps

end ReactiveSFEInv

end Cslib.Crypto.Protocols.UC

end
