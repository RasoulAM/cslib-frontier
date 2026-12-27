/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.NondetTuring.Defs
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Computability.WordRAM.NondetTuring.MemoryScan

/-!
# Soundness and completeness of `verifyAdditiveExec` and `verifyAdditiveExecList`

Connects the trace-sort verifiers (`verifyAdditiveExec`, `verifyAdditiveExecList`) to the
operational semantics of `WordRAM.Executes` and `WordRAM.ExecutesList` over `Basis.additive`.

## Main results

* `Cslib.WordRAM.verifyAdditiveExec_sound`, `Cslib.WordRAM.verifyAdditiveExecList_sound`:
  every accepted certificate witnesses a genuine halting run within `q.stepBound` instructions.
* `Cslib.WordRAM.verifyAdditiveExec_complete`, `Cslib.WordRAM.verifyAdditiveExecList_complete`:
  every halting run from a fitting input has a verified padded trace certificate of any length
  `L ≥ additiveCertLen`.
* `Cslib.WordRAM.verifyAdditiveExec_unique`, `Cslib.WordRAM.verifyAdditiveExecList_unique`:
  single-valuedness of accepted outputs.
-/

namespace Cslib.WordRAM

open Turing
open Turing.MultiTapeTM (encBits encList delimit undelimit frames length_encList_le
  undelimit_delimit_append frames_encList length_delimit)

private theorem next_of_checkInstr_and_load {r : ℕ} {w : ℕ} {p : Program .additive r}
    {input : List ℕ} {snaps : List (TraceSnap r)} {k : ℕ} (hk : k + 1 < snaps.length)
    (hchk : checkInstrAt w (snaps[k]'(by omega)) (snaps[k + 1]'hk) 0 p = true)
    (hload : ∀ a < 2 ^ w, LoadMatchesAt p input snaps a k) :
    Next w p ⟨(snaps[k]'(by omega)).pc, ⟨(snaps[k]'(by omega)).regs, snapMem p input snaps k⟩⟩
      ⟨(snaps[k + 1]'hk).pc, ⟨(snaps[k + 1]'hk).regs, snapMem p input snaps (k + 1)⟩⟩ := by
  have hprev_eq : snaps[k]? = some (snaps[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hcur_eq : snaps[k + 1]? = some (snaps[k + 1]'hk) := List.getElem?_eq_getElem hk
  rw [checkInstrAt_eq] at hchk
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hchk
  unfold Next step
  cases hp : p[(snaps[k]'(by omega)).pc]? with
  | none => simp [hp] at hchk
  | some ins =>
    rw [hp] at hchk
    cases ins with
    | op o =>
      cases o with
      | const d v =>
        simp only [checkInstr_const, Bool.and_eq_true, decide_eq_true_eq] at hchk
        simp only [Op.eval_const, Data.put_of_fits hchk.1.1, snapMem, hprev_eq, hp]
        exact congrArg Outcome.next (by ext <;> simp [hchk.1.2, hchk.2])
      | copy d s =>
        simp only [checkInstr_copy, Bool.and_eq_true, decide_eq_true_eq] at hchk
        simp only [Op.eval_copy, snapMem, hprev_eq, hp]
        exact congrArg Outcome.next (by ext <;> simp [hchk.1, hchk.2])
      | alu f d args =>
        simp only [checkInstr_alu, Bool.and_eq_true, decide_eq_true_eq] at hchk
        simp only [Op.eval_alu, additiveOp_interp_eq, Option.bind_some, Data.put_of_fits hchk.1.1,
          snapMem, hprev_eq, hp]
        exact congrArg Outcome.next (by ext <;> simp [hchk.1.2, hchk.2])
      | load d addrReg =>
        simp only [checkInstr_load, Bool.and_eq_true, decide_eq_true_eq] at hchk
        have hlm := hload ((snaps[k]'(by omega)).regs addrReg) hchk.1.1
        unfold LoadMatchesAt at hlm
        rw [hprev_eq, hcur_eq] at hlm
        dsimp only at hlm
        rw [hp] at hlm
        simp only [Op.eval_load, snapMem, hprev_eq, hp]
        exact congrArg Outcome.next (by ext <;> simp [hchk.1.2, hchk.2, hlm rfl])
      | store addrReg srcReg =>
        simp only [checkInstr_store, Bool.and_eq_true, decide_eq_true_eq] at hchk
        simp only [Op.eval_store, snapMem, hprev_eq, hp]
        exact congrArg Outcome.next (by ext <;> simp [hchk.1.2, hchk.2])
    | jump t =>
      simp only [checkInstr_jump, Bool.and_eq_true, decide_eq_true_eq] at hchk
      simp only [snapMem, hprev_eq, hp]
      exact congrArg Outcome.next (by ext <;> simp [hchk.1, hchk.2])
    | branch c t =>
      cases c <;>
        (simp only [checkInstr_branch_eq, checkInstr_branch_lt, Bool.and_eq_true,
           decide_eq_true_eq] at hchk
         simp only [Cond.holds_eq, Cond.holds_lt, snapMem, hprev_eq, hp]
         exact congrArg Outcome.next (by ext <;> simp [hchk.1, hchk.2]))
    | halt _ | rand _ _ => simp at hchk

private theorem runs_of_trace {r : ℕ} {w : ℕ} {p : Program .additive r} {input : List ℕ}
    {snaps : List (TraceSnap r)} (hne : snaps ≠ [])
    (hpc0 : (snaps[0]'(List.length_pos_of_ne_nil hne)).pc = 0)
    (hregs0 : (snaps[0]'(List.length_pos_of_ne_nil hne)).regs = fun _ => 0)
    (hsteps : ∀ k (hk : k + 1 < snaps.length),
      checkInstrAt w (snaps[k]'(by omega)) (snaps[k + 1]'hk) 0 p = true)
    (hloads : ∀ a < 2 ^ w, ∀ k < snaps.length - 1, LoadMatchesAt p input snaps a k) :
    Runs w p (.init input)
      ⟨(snaps.getLast hne).pc, ⟨(snaps.getLast hne).regs,
        snapMem p input snaps (snaps.length - 1)⟩⟩ (snaps.length - 1) := by
  have haux : ∀ k (hk : k < snaps.length),
      Runs w p (.init input) ⟨(snaps[k]'hk).pc, ⟨(snaps[k]'hk).regs, snapMem p input snaps k⟩⟩ k :=
    fun k => by
      induction k with
      | zero =>
        intro hk
        rw [show (⟨(snaps[0]'hk).pc, ⟨(snaps[0]'hk).regs, snapMem p input snaps 0⟩⟩ : State r) =
          .init input by ext <;> simp [State.init, hpc0, hregs0, snapMem]]
        exact .refl _
      | succ k ih =>
        intro hk
        exact (ih (by omega)).tail _ _ _ _
          (next_of_checkInstr_and_load hk (hsteps k hk) fun a ha => hloads a ha k (by omega))
  have hlast := haux (snaps.length - 1) (by have := List.length_pos_of_ne_nil hne; omega)
  rwa [← List.getLast_eq_getElem hne] at hlast

private theorem step_halt_of_haltOutputRegAt {r : ℕ} {w : ℕ} {p : Program .additive r}
    {s : TraceSnap r} {mem : ℕ → ℕ} {v : ℕ} (hh : haltOutputRegAt s 0 p = some v) :
    step w p ⟨s.pc, ⟨s.regs, mem⟩⟩ = .halt v := by
  rw [haltOutputRegAt_eq] at hh
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hh
  unfold step
  cases hp : p[s.pc]? with
  | none => simp [hp] at hh
  | some ins =>
    rw [hp] at hh
    cases ins with
    | halt i =>
      simp only [Option.some.injEq] at hh
      simp [hh]
    | _ => simp at hh

private theorem haltOutputRegAt_of_step_halt {r : ℕ} {w : ℕ} {p : Program .additive r}
    {t : State r} {v : ℕ} (hh : step w p t = .halt v) :
    t.pc < p.length ∧ haltOutputRegAt ⟨t.pc, t.data.regs⟩ 0 p = some v := by
  unfold step at hh
  rw [haltOutputRegAt_eq]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  cases hp : p[t.pc]? with
  | none => simp [hp] at hh
  | some ins =>
    rw [hp] at hh
    refine ⟨(List.getElem?_eq_some_iff.mp hp).1, ?_⟩
    cases ins with
    | halt i =>
      simp only [Outcome.halt.injEq] at hh
      simp [hh]
    | op _ =>
      simp only at hh
      split at hh <;> cases hh
    | _ => cases hh

/-- Shared soundness unpacking for `verifyAdditiveCore` on both scalar and list outputs. -/
private theorem verifyAdditiveCore_sound {r : ℕ} {p : Program .additive r}
    {w stepBound : ℕ} {input : List ℕ} {outSpec : ℕ ⊕ List ℕ} {cert : List Bool}
    (h : verifyAdditiveCore p w input stepBound outSpec cert = true) :
    let snaps := (frames (undelimit cert)).map (decodeTraceSnap r)
    ∃ (hne : snaps ≠ []) (v : ℕ),
      Fits w input.length ∧ snaps.length ≤ stepBound ∧
      (snaps[0]'(List.length_pos_of_ne_nil hne)).pc = 0 ∧
      (snaps[0]'(List.length_pos_of_ne_nil hne)).regs = (fun _ => 0) ∧
      (∀ k (hk : k + 1 < snaps.length),
        checkInstrAt w (snaps[k]'(by omega)) (snaps[k + 1]'hk) 0 p = true) ∧
      haltOutputRegAt (snaps.getLast hne) 0 p = some v ∧
      match outSpec with
      | .inl outVal => v = outVal ∧
          checkMemSorted (sortMemEvents (Nat.size (stepBound + 1)) w
            (initMemEvents input ++ traceMemEvents p snaps)) = true
      | .inr outList => Fits w (v + outList.length) ∧
          checkMemSorted (sortMemEvents (Nat.size (stepBound + 1)) w
            (initMemEvents input ++ traceMemEvents p snaps ++
              listOutEvents v snaps.length outList)) = true := by
  unfold verifyAdditiveCore at h
  dsimp only at h
  split_ifs at h with hpre hfit_in
  · replace hfit_in : Fits w input.length := of_decide_eq_true hfit_in
    set snaps := (frames (undelimit cert)).map (decodeTraceSnap r)
    cases hchk : checkTraceAndHalt p w stepBound snaps with
    | none => simp [hchk] at h
    | some v =>
      rw [hchk] at h
      obtain ⟨hne, hlen, hpc0, hregs0, hsteps, hhalt⟩ :=
        (checkTraceAndHalt_eq_some_iff p w stepBound snaps v).mp hchk
      refine ⟨hne, v, hfit_in, hlen, hpc0, hregs0, hsteps, hhalt, ?_⟩
      cases outSpec with
      | inl outVal =>
        simp only at h
        split_ifs at h with hv
        exact ⟨of_decide_eq_true hv, h⟩
      | inr outList =>
        simp only at h
        split_ifs at h with hfit_out
        exact ⟨of_decide_eq_true hfit_out, h⟩

/-- **Soundness of `verifyAdditiveExec`.** Any accepted certificate witnesses a genuine halting
`WordRAM.Executes` run of at most `q.stepBound` instructions. -/
public theorem verifyAdditiveExec_sound {r : ℕ} {p : Program .additive r}
    {q : AdditiveExecQuery} {cert : List Bool} (h : verifyAdditiveExec p q cert = true) :
    ∃ steps ≤ q.stepBound, Executes q.w p (.init q.input) q.outVal steps := by
  rw [verifyAdditiveExec_eq] at h
  obtain ⟨hne, v, hfit_in, hlen, hpc0, hregs0, hsteps, hhalt, rfl, hmem_chk⟩ :=
    verifyAdditiveCore_sound h
  have hpos := List.length_pos_of_ne_nil hne
  have hmem := (mem_check_with_extra_iff (extra := []) hne hfit_in hlen hsteps
    (by simp)).mp (by simpa using hmem_chk)
  exact ⟨_, hlen, _, _ - 1,
    runs_of_trace hne hpc0 hregs0 hsteps fun a ha => (hmem a ha).1,
    step_halt_of_haltOutputRegAt hhalt, by omega⟩

/-- **Soundness of `verifyAdditiveExecList`.** Any accepted certificate witnesses a genuine halting
`WordRAM.ExecutesList` run of at most `q.stepBound` instructions. -/
public theorem verifyAdditiveExecList_sound {r : ℕ} {p : Program .additive r}
    {q : AdditiveExecListQuery} {cert : List Bool} (h : verifyAdditiveExecList p q cert = true) :
    ∃ steps ≤ q.stepBound, ExecutesList q.w p (.init q.input) q.outList steps := by
  rw [verifyAdditiveExecList_eq] at h
  obtain ⟨hne, v, hfit_in, hlen, hpc0, hregs0, hsteps, hhalt, hfit_out, hmem_chk⟩ :=
    verifyAdditiveCore_sound h
  set snaps := (frames (undelimit cert)).map (decodeTraceSnap r)
  have hpos := List.length_pos_of_ne_nil hne
  have hpair_ok := (mem_check_with_extra_iff hne hfit_in hlen hsteps
    fun _ he => memBlockEvents_bounds hfit_out he).mp hmem_chk
  have houtList : outputList (snapMem p q.input snaps (snaps.length - 1)) v = q.outList := by
    rw [outputList_eq_iff]
    refine ⟨?_, fun j => ?_⟩
    · have hv_ok := (hpair_ok v (lt_of_le_of_lt (Nat.le_add_right _ _) hfit_out)).2
      rw [memBlockEvents_filter_eq] at hv_ok
      simp only [↓reduceIte, List.foldl_cons, List.foldl_nil, addrFoldNext,
        Bool.false_eq_true, Bool.true_and, decide_eq_true_eq] at hv_ok
      exact hv_ok.symm
    · have hj_islt : j.val < q.outList.length := j.isLt
      have hj_ok := (hpair_ok (v + 1 + j.val)
        (lt_of_le_of_lt (by omega : v + 1 + j.val ≤ v + q.outList.length) hfit_out)).2
      rw [memBlockEvents_filter_eq, ite_eq_left rfl,
        ite_eq_right (by omega : v + 1 + j.val ≠ v),
        dite_eq_left ⟨by omega, by omega⟩] at hj_ok
      simp only [List.foldl_cons, List.foldl_nil, addrFoldNext, Bool.false_eq_true,
        ↓reduceIte, Bool.true_and, decide_eq_true_eq, Nat.add_sub_cancel_left] at hj_ok
      exact hj_ok.symm
  exact ⟨snaps.length, hlen, _, snaps.length - 1, v,
    runs_of_trace hne hpc0 hregs0 hsteps fun a ha => (hpair_ok a ha).1,
    step_halt_of_haltOutputRegAt hhalt, houtList, hfit_out, by omega⟩

/-! ### Completeness: building the canonical trace certificate from a halting run -/

/-- Single-step completeness for `checkInstrAt`, load consistency, and memory update. -/
private theorem next_checkInstr_and_mem {r : ℕ} {w : ℕ} {p : Program .additive r}
    {u t : State r} (hub : u.data.Bounded w) (hstep : Next w p u t) :
    let sn : TraceSnap r := ⟨t.pc, t.data.regs⟩
    u.pc < p.length ∧ checkInstrAt w ⟨u.pc, u.data.regs⟩ sn 0 p = true ∧
    (∀ a < 2 ^ w, match p[u.pc]? with
      | some (.op (.load d addrReg)) => u.data.regs addrReg = a → sn.regs d = u.data.mem a
      | _ => True) ∧
    (match p[u.pc]? with
      | some (.op (.store a s)) => Function.update u.data.mem (u.data.regs a) (u.data.regs s)
      | _ => u.data.mem) = t.data.mem := by
  dsimp only
  unfold Next step at hstep
  cases hp : p[u.pc]? with
  | none => simp [hp] at hstep
  | some ins =>
    rw [hp] at hstep
    have hupc := (List.getElem?_eq_some_iff.mp hp).1
    rw [checkInstrAt_eq]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, hp]
    cases ins with
    | op o =>
      cases o with
      | const d v =>
        simp only [Op.eval_const, Data.put] at hstep
        split_ifs at hstep with hfitv
        cases hstep
        exact ⟨hupc, by simp [hfitv], fun _ _ => trivial, rfl⟩
      | copy d s =>
        simp only [Op.eval_copy] at hstep
        cases hstep
        exact ⟨hupc, by simp, fun _ _ => trivial, rfl⟩
      | alu f d args =>
        simp only [Op.eval_alu, additiveOp_interp_eq, Option.bind_some, Data.put] at hstep
        split_ifs at hstep with hfitv
        cases hstep
        exact ⟨hupc, by simp [hfitv], fun _ _ => trivial, rfl⟩
      | load d addrReg =>
        simp only [Op.eval_load] at hstep
        cases hstep
        exact ⟨hupc, by simp [hub.1 addrReg, Data.set_regs],
          fun _ _ ha => by simp [ha], rfl⟩
      | store addrReg srcReg =>
        simp only [Op.eval_store] at hstep
        cases hstep
        exact ⟨hupc, by simp [hub.1 addrReg], fun _ _ => trivial, rfl⟩
    | jump target =>
      cases hstep
      exact ⟨hupc, by simp, fun _ _ => trivial, rfl⟩
    | branch c target =>
      cases c <;>
        (cases hstep
         exact ⟨hupc, by simp [Cond.holds_eq, Cond.holds_lt], fun _ _ => trivial, rfl⟩)
    | halt _ | rand _ _ => cases hstep

/-- Extract the chronological list of `m + 1` snapshots along a `Runs` derivation. -/
private theorem exists_trace_of_runs {r : ℕ} {w : ℕ} {p : Program .additive r} {input : List ℕ}
    {t : State r} {m : ℕ} (hfit : InputFits w input) (hruns : Runs w p (.init input) t m) :
    ∃ snaps : List (TraceSnap r), ∃ (hne : snaps ≠ []),
        snaps.length = m + 1 ∧
        (snaps[0]'(List.length_pos_of_ne_nil hne)).pc = 0 ∧
        (snaps[0]'(List.length_pos_of_ne_nil hne)).regs = (fun _ => 0) ∧
        (snaps.getLast hne) = ⟨t.pc, t.data.regs⟩ ∧
        snapMem p input snaps m = t.data.mem ∧
        (∀ s ∈ snaps, (∀ i, s.regs i < 2 ^ w)) ∧
        (∀ k (hk : k < snaps.length), k < m → (snaps[k]'hk).pc < p.length) ∧
        (∀ k (hk : k + 1 < snaps.length),
          checkInstrAt w (snaps[k]'(by omega)) (snaps[k + 1]'hk) 0 p = true) ∧
        (∀ a < 2 ^ w, ∀ k < m, LoadMatchesAt p input snaps a k) := by
  induction m generalizing t with
  | zero =>
    cases hruns
    refine ⟨[zeroSnap r], List.cons_ne_nil _ _, rfl, rfl, rfl, rfl, rfl,
      fun s hs _ => by
        simp only [List.mem_singleton] at hs
        subst hs
        exact Nat.two_pow_pos w,
      fun _ _ hk => by omega, fun _ hk => by simp at hk, fun _ _ _ hk => by omega⟩
  | succ m ih =>
    obtain ⟨u, hpre, hstep⟩ : ∃ u, Runs w p (.init input) u m ∧ Next w p u t := by
      cases hruns
      exact ⟨_, ‹_›, ‹_›⟩
    obtain ⟨snaps, hne, hlen, hpc0, hregs0, hlast, hmem, hregs_lt, hpc_lt, hchk, hloads⟩ := ih hpre
    have hub := Runs.bounded_init hpre hfit
    have htb := Runs.bounded_init hruns hfit
    let sn : TraceSnap r := ⟨t.pc, t.data.regs⟩
    have hsnap_last : snaps[m]'(by omega) = ⟨u.pc, u.data.regs⟩ := by
      simpa only [show snaps.length - 1 = m by omega] using
        (List.getLast_eq_getElem hne).symm.trans hlast
    have hmem_pres : ∀ j ≤ m, snapMem p input (snaps ++ [sn]) j = snapMem p input snaps j := by
      intro j
      induction j with
      | zero => exact fun _ => rfl
      | succ j ihj =>
        intro hj
        simp only [snapMem, ihj (by omega)]
        rw [List.getElem?_append_left (by omega)]
    have hstep_ok := next_checkInstr_and_mem hub hstep
    refine ⟨snaps ++ [sn], by simp, by simp [hlen],
      by rw [List.getElem_append_left (by omega)]; exact hpc0,
      by rw [List.getElem_append_left (by omega)]; exact hregs0, by simp [sn], ?_,
      fun s hs => (List.mem_append.mp hs).elim (hregs_lt s)
        fun h => (List.mem_singleton.mp h) ▸ fun i => htb.1 i,
      fun k _ hk => (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
        (fun hlt => by
          rw [List.getElem_append_left (by omega)]
          exact hpc_lt k (by omega) hlt)
        (fun heq => by
          subst k
          rw [List.getElem_append_left (by omega), hsnap_last]
          exact hstep_ok.1),
      fun k hk => by
        simp only [List.length_append, List.length_singleton, hlen] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : k < m + 1) with hlt | heq
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          exact hchk k (by omega)
        · subst k
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega), hsnap_last]
          simpa [show m + 1 - snaps.length = 0 by omega] using hstep_ok.2.1,
      fun a ha k hk => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · have hl := hloads a ha k hlt
          unfold LoadMatchesAt at hl ⊢
          rwa [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
            hmem_pres k (by omega)]
        · subst k
          unfold LoadMatchesAt
          rw [List.getElem?_append_left (by omega : m < snaps.length),
            List.getElem?_eq_getElem (by omega : m < snaps.length), hsnap_last,
            List.getElem?_append_right (by omega : snaps.length ≤ m + 1)]
          simp only [show m + 1 - snaps.length = 0 by omega, List.getElem?_cons_zero,
            hmem_pres m le_rfl, hmem]
          exact hstep_ok.2.2.1 a ha⟩
    simp only [snapMem, hmem_pres m le_rfl, hmem,
      List.getElem?_append_left (by omega : m < snaps.length),
      List.getElem?_eq_getElem (by omega : m < snaps.length), hsnap_last]
    exact hstep_ok.2.2.2

/-- Build the canonical padded trace certificate for a halting `Runs` execution. -/
private theorem canonical_trace_cert {r : ℕ} {w stepBound L m v : ℕ} {p : Program .additive r}
    {input : List ℕ} {t : State r} (hfit : InputFits w input) (hm : m + 1 ≤ stepBound)
    (hruns : Runs w p (.init input) t m) (hhalt : step w p t = .halt v)
    (hL : additiveCertLen p.length r w stepBound ≤ L) :
    ∃ (cert : List Bool) (snaps : List (TraceSnap r)),
      cert.length = L ∧
      prefilterFrames (additiveTraceSnapBound p.length r w) stepBound (undelimit cert) = true ∧
      (frames (undelimit cert)).map (decodeTraceSnap r) = snaps ∧
      checkTraceAndHalt p w stepBound snaps = some v ∧ snaps.length = m + 1 ∧
      snapMem p input snaps m = t.data.mem ∧
      (∀ k (hk : k + 1 < snaps.length),
        checkInstrAt w (snaps[k]'(by omega)) (snaps[k + 1]'hk) 0 p = true) ∧
      (∀ a < 2 ^ w, ∀ k < m, LoadMatchesAt p input snaps a k) := by
  obtain ⟨snaps, hne, hlen, hpc0, hregs0, hlast, hmem, hregs_lt, hpc_lt, hchk, hloads⟩ :=
    exists_trace_of_runs hfit hruns
  obtain ⟨ht_pc, hhalt_at0⟩ := haltOutputRegAt_of_step_halt hhalt
  have hsnaps_pc : ∀ s ∈ snaps, s.pc ≤ p.length := fun s hs => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    rcases Nat.lt_or_eq_of_le (by omega : k ≤ m) with hlt | rfl
    · exact (hpc_lt k hk hlt).le
    · have hgl := (List.getLast_eq_getElem hne).symm.trans hlast
      rw [show snaps[k]'hk = ⟨t.pc, t.data.regs⟩ by
        simpa only [show snaps.length - 1 = k by omega] using hgl]
      exact ht_pc.le
  let raw := encList (encTraceSnap r) snaps
  have hraw_len : (delimit raw).length ≤ L := by
    have hraw_bd := length_encList_le (encTraceSnap r) snaps fun s hs =>
      length_encTraceSnap_le s (hsnaps_pc s hs) (hregs_lt s hs)
    rw [hlen] at hraw_bd
    have hfr_len := length_delimit raw
    have hm1 := Nat.mul_le_mul_right (2 * additiveTraceSnapBound p.length r w + 1) hm
    dsimp only [raw, additiveCertLen, additiveCertLenOfSize, additiveTraceSnapBound]
      at hraw_bd hfr_len hL hm1 ⊢
    nlinarith
  let cert := delimit raw ++ List.replicate (L - (delimit raw).length) false
  have hunf : undelimit cert = raw := undelimit_delimit_append raw _
  have hdec : (frames raw).map (decodeTraceSnap r) = snaps := by
    rw [frames_encList, List.map_map]
    conv_rhs => rw [← List.map_id snaps]
    exact List.map_congr_left fun s _ => decodeTraceSnap_encTraceSnap r s
  have hpre : prefilterFrames (additiveTraceSnapBound p.length r w) stepBound raw = true := by
    rw [show raw = encList encBits (snaps.map (encTraceSnap r)) from
      MultiTapeTM.encList_eq_encList_bits_map (encTraceSnap r) snaps]
    refine prefilterFrames_encList _ (by simp [hlen, hm]) fun u hu => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hu
    exact length_encTraceSnap_le s (hsnaps_pc s hs) (hregs_lt s hs)
  exact ⟨cert, snaps, by simp only [cert, List.length_append, List.length_replicate]; omega,
    hunf ▸ hpre, hunf ▸ hdec, (checkTraceAndHalt_eq_some_iff p w stepBound snaps v).mpr
      ⟨hne, by omega, hpc0, hregs0, hchk, hlast ▸ hhalt_at0⟩, hlen, hmem, hchk, hloads⟩

/-- **Completeness of `verifyAdditiveExec`.** Every halting run of at most `q.stepBound`
instructions from a fitting input has a verified certificate of every length `L ≥ additiveCertLen`.
-/
public theorem verifyAdditiveExec_complete {r : ℕ} {p : Program .additive r}
    {q : AdditiveExecQuery} (hfit : InputFits q.w q.input)
    {steps : ℕ} (hsteps_le : steps ≤ q.stepBound)
    (hexec : Executes q.w p (.init q.input) q.outVal steps)
    {L : ℕ} (hL : additiveCertLen p.length r q.w q.stepBound ≤ L) :
    ∃ cert : List Bool, cert.length = L ∧ verifyAdditiveExec p q cert = true := by
  obtain ⟨t, m, hruns, hhalt, rfl⟩ := hexec
  obtain ⟨cert, snaps, hcertL, hpre, hdec, htrace, hlen, -, hchk, hloads⟩ :=
    canonical_trace_cert hfit hsteps_le hruns hhalt hL
  refine ⟨cert, hcertL, ?_⟩
  rw [verifyAdditiveExec_eq]
  unfold verifyAdditiveCore
  dsimp only
  simp only [hpre, hfit.1, decide_true, ↓reduceIte, hdec, htrace]
  have hne : snaps ≠ [] := by
    intro h
    simp [h] at hlen
  simpa using (mem_check_with_extra_iff (extra := []) hne hfit.1 (by omega) hchk (by simp)).mpr
    fun a ha => ⟨fun k hk => hloads a ha k (by omega), rfl⟩

/-- **Completeness of `verifyAdditiveExecList`.** Every halting list-output run of at most
`q.stepBound` instructions from a fitting input has a verified certificate of every length
`L ≥ additiveCertLen`. -/
public theorem verifyAdditiveExecList_complete {r : ℕ} {p : Program .additive r}
    {q : AdditiveExecListQuery} (hfit : InputFits q.w q.input)
    {steps : ℕ} (hsteps_le : steps ≤ q.stepBound)
    (hexec : ExecutesList q.w p (.init q.input) q.outList steps)
    {L : ℕ} (hL : additiveCertLen p.length r q.w q.stepBound ≤ L) :
    ∃ cert : List Bool, cert.length = L ∧ verifyAdditiveExecList p q cert = true := by
  obtain ⟨t, m, v, hruns, hhalt, houtList, hfit_out, rfl⟩ := hexec
  obtain ⟨cert, snaps, hcertL, hpre, hdec, htrace, hlen, hmem, hchk, hloads⟩ :=
    canonical_trace_cert hfit hsteps_le hruns hhalt hL
  refine ⟨cert, hcertL, ?_⟩
  rw [verifyAdditiveExecList_eq]
  unfold verifyAdditiveCore
  dsimp only
  simp only [hpre, hfit.1, hfit_out, decide_true, ↓reduceIte, hdec, htrace]
  have hne : snaps ≠ [] := by
    intro h
    simp [h] at hlen
  refine (mem_check_with_extra_iff hne hfit.1 (by omega) hchk
    fun _ he => memBlockEvents_bounds hfit_out he).mpr fun a ha =>
    ⟨fun k hk => hloads a ha k (by omega), ?_⟩
  rw [show snaps.length - 1 = m by omega, hmem, memBlockEvents_filter_eq]
  obtain ⟨hlen_out, hblock⟩ := outputList_eq_iff.mp houtList
  simp only [↓reduceIte]
  by_cases hav : a = v
  · subst hav
    simp [addrFoldNext, hlen_out]
  · simp only [hav, ↓reduceIte]
    split_ifs with hidx
    · have hget := hblock.get (a - (v + 1)) hidx.2
      rw [show v + 1 + (a - (v + 1)) = a by omega] at hget
      simp [addrFoldNext, hget]
    · rfl

/-- **Single-valuedness of `verifyAdditiveExec`.** Two distinct outputs cannot both have valid
certificates for the same program, word width, and input. -/
public theorem verifyAdditiveExec_unique {r : ℕ} {p : Program .additive r}
    {w stepBound₁ stepBound₂ v₁ v₂ : ℕ} {input : List ℕ} {cert₁ cert₂ : List Bool}
    (h₁ : verifyAdditiveExec p ⟨w, input, v₁, stepBound₁⟩ cert₁ = true)
    (h₂ : verifyAdditiveExec p ⟨w, input, v₂, stepBound₂⟩ cert₂ = true) : v₁ = v₂ := by
  obtain ⟨_, _, hex₁⟩ := verifyAdditiveExec_sound h₁
  obtain ⟨_, _, hex₂⟩ := verifyAdditiveExec_sound h₂
  exact (hex₁.unique hex₂).1

/-- **Single-valuedness of `verifyAdditiveExecList`.** Two distinct output lists cannot both have
valid certificates for the same program, word width, and input. -/
public theorem verifyAdditiveExecList_unique {r : ℕ} {p : Program .additive r}
    {w stepBound₁ stepBound₂ : ℕ} {input out₁ out₂ : List ℕ} {cert₁ cert₂ : List Bool}
    (h₁ : verifyAdditiveExecList p ⟨w, input, out₁, stepBound₁⟩ cert₁ = true)
    (h₂ : verifyAdditiveExecList p ⟨w, input, out₂, stepBound₂⟩ cert₂ = true) : out₁ = out₂ := by
  obtain ⟨_, _, t₁, m₁, v₁, hr₁, hh₁, hl₁, -, rfl⟩ := verifyAdditiveExecList_sound h₁
  obtain ⟨_, _, t₂, m₂, v₂, hr₂, hh₂, hl₂, -, rfl⟩ := verifyAdditiveExecList_sound h₂
  have hv := Executes.unique ⟨t₁, m₁, hr₁, hh₁, rfl⟩ ⟨t₂, m₂, hr₂, hh₂, rfl⟩
  have hm : m₁ = m₂ := by omega
  subst hm
  have hdet : ∀ k {s t₁ t₂ : State r}, Runs w p s t₁ k → Runs w p s t₂ k → t₁ = t₂ := by
    intro k
    induction k with
    | zero =>
      intro _ _ _ r₁ r₂
      cases r₁
      cases r₂
      rfl
    | succ k ih =>
      intro _ _ _ r₁ r₂
      cases r₁ with
      | tail _ _ _ hp₁ hs₁ =>
        cases r₂ with
        | tail _ _ _ hp₂ hs₂ =>
          cases ih hp₁ hp₂
          exact Outcome.next.inj (hs₁.symm.trans hs₂)
  cases hdet m₁ hr₁ hr₂
  exact hl₁.symm.trans (hv.1 ▸ hl₂)

end Cslib.WordRAM
