/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescentTour

/-!
# Forward runs of the descent tour compute positions

A function `val` on rows, cursors, group codes and numbers *solves* a descent
(`PositionDescent.Solves`) if it satisfies the equations of the descent at every row replayed
from the root: the value at a number is that of the routed number one group further, or the
endpoint of the routed term. The endpoint of a term (`PositionDescent.termVal`) moves the cursor
along its line, takes the value of the entered child row at its port, or the moved cursor at a
leaf, and passes the final map and the terminal test.

If entered child rows have a smaller rank, the forward run of the descent from a port of the root
row ends at the sink exactly when the port passes the test of the root and `val` has a value
there, and then it ends at that value. So a position function given by its own recursion, such as
the positions computed from reads that answer every lookup by themselves, is the result of the
descent tour. The run from a number of a row, or from a chosen term, first comes back to the
records of the row right after it reaches the value or the endpoint.

## Main definitions

* `DescentLine.endpoint`, `PositionDescent.termVal`: the endpoint of a line or of a term from the
  values of the child rows.
* `PositionDescent.Solves`: the equations of the descent at the replayed rows.

## Main results

* `PositionDescent.reaches_done_iff`: the run from a start reaches the sink at `y` exactly when
  the start passes its test and the value of the root row at its port is `y`.
* `PositionDescent.stop_walk`, `PositionDescent.stop_chosen`: the run from a number after a group
  code or from a chosen term passes pops onto more records only, up to a pop onto the records of
  the row at the value or the endpoint, if there is one.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram.WithCalls

/-- The endpoint of a line at the cursor `x`: its move, then the value of the entered child row at
its port (or the moved cursor at a leaf), then the final map and the terminal test. -/
def DescentLine.endpoint {ρ σ : Type*} (l : DescentLine ρ σ) (val : ρ → σ → ℕ → ℕ → Option σ)
    (x : σ) : Option σ :=
  (l.move.up l.port x).bind fun tx =>
    ((match l.child with
      | none => some tx.2
      | some (c', q) => val c' tx.2 0 q).bind l.post).filter l.fits

namespace PositionDescent

variable {ρ σ : Type*} (D : PositionDescent ρ σ) (root : ρ)

/-- The endpoint of the term `e` of group code `ℓ` of the row `c` at the cursor `x`: the endpoint
of its line. -/
def termVal (val : ρ → σ → ℕ → ℕ → Option σ) (c : ρ) (ℓ e : ℕ) (x : σ) : Option σ :=
  (D.line c ℓ e).bind fun l => l.endpoint val x

/-- The values `val c x ℓ o` of the number `o` after the group code `ℓ` satisfy the equations of
the descent at every row replayed from the root. -/
structure Solves (val : ρ → σ → ℕ → ℕ → Option σ) : Prop where
  eq {rs : List Record} {c : ρ} (x : σ) (ℓ o : ℕ) : D.row root rs = some c →
    val c x ℓ o = (D.route c x ℓ o).bind fun r =>
      r.elim (val c x (ℓ + 1)) fun e => D.termVal val c ℓ e x

variable {D root}

/-- A node is not a pop onto fewer than `m` records. -/
private def Deep (m : ℕ) (k : Node) : Prop :=
  ∀ rs ℓ n, k = .pop rs ℓ n → m ≤ rs.length

/-- The forward run reaches a state, passing only nodes that are not pops onto fewer than `m`
records. -/
private def Reaches (D : PositionDescent ρ σ) (root : ρ) (m : ℕ) (z z' : σ × Node) : Prop :=
  ∃ n, (D.tour root).stepN n z = some z' ∧
    ∀ i < n, ∀ y, (D.tour root).stepN i z = some y → Deep m y.2

/-- The forward run ends at a state without a successor that is not the sink, passing only nodes
that are not pops onto fewer than `m` records. -/
private def Stuck (D : PositionDescent ρ σ) (root : ρ) (m : ℕ) (z : σ × Node) : Prop :=
  ∃ n S, (D.tour root).stepN n z = some S ∧ (D.tour root).step S = none ∧ S.2 ≠ .done [] ∧
    ∀ i ≤ n, ∀ y, (D.tour root).stepN i z = some y → Deep m y.2

variable {m : ℕ}

private theorem deep_pop {rs : List Record} {ℓ n : ℕ} (hm : m ≤ rs.length) :
    Deep m (.pop rs ℓ n) := fun _ _ _ h => by
  cases h
  exact hm

private theorem Reaches.refl (z : σ × Node) : Reaches D root m z z :=
  ⟨0, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

private theorem Reaches.head {z z' z'' : σ × Node} (h : D.step root z = some z')
    (hz : Deep m z.2) (h' : Reaches D root m z' z'') : Reaches D root m z z'' := by
  obtain ⟨n, hn, hd⟩ := h'
  have e : ∀ k, (D.tour root).stepN (k + 1) z = (D.tour root).stepN k z' := fun k => by
    rw [Tour.stepN_succ']
    change (D.step root z).bind _ = _
    rw [h, Option.bind_some]
  refine ⟨n + 1, by rw [e, hn], fun i hi y hy => ?_⟩
  rcases i with _ | i
  · obtain rfl : z = y := Option.some.inj hy
    exact hz
  · rw [e] at hy
    exact hd i (by omega) y hy

private theorem Reaches.trans {z z' z'' : σ × Node} (h : Reaches D root m z z')
    (h' : Reaches D root m z' z'') : Reaches D root m z z'' := by
  obtain ⟨a, ha, hda⟩ := h
  obtain ⟨b, hb, hdb⟩ := h'
  refine ⟨a + b, by rw [Tour.stepN_add, ha, Option.bind_some, hb], fun i hi y hy => ?_⟩
  by_cases hia : i < a
  · exact hda i hia y hy
  · obtain ⟨j, rfl⟩ : ∃ j, i = a + j := ⟨i - a, by omega⟩
    rw [Tour.stepN_add, ha, Option.bind_some] at hy
    exact hdb j (by omega) y hy

private theorem Reaches.stuck {z z' : σ × Node} (h : Reaches D root m z z')
    (h' : Stuck D root m z') : Stuck D root m z := by
  obtain ⟨a, ha, hda⟩ := h
  obtain ⟨b, S, hb, hS, hS', hdb⟩ := h'
  refine ⟨a + b, S, by rw [Tour.stepN_add, ha, Option.bind_some, hb], hS, hS',
    fun i hi y hy => ?_⟩
  by_cases hia : i < a
  · exact hda i hia y hy
  · obtain ⟨j, rfl⟩ : ∃ j, i = a + j := ⟨i - a, by omega⟩
    rw [Tour.stepN_add, ha, Option.bind_some] at hy
    exact hdb j (by omega) y hy

private theorem stuck_self {z : σ × Node} (h : D.step root z = none) (h' : z.2 ≠ .done [])
    (hz : Deep m z.2) : Stuck D root m z :=
  ⟨0, z, rfl, h, h', fun i hi y hy => by
    obtain rfl : i = 0 := by omega
    obtain rfl : z = y := Option.some.inj hy
    exact hz⟩

/-- A stuck run passes only nodes that are not pops onto fewer than `m` records. -/
private theorem Stuck.deep {z : σ × Node} (h : Stuck D root m z) {i : ℕ} {y : σ × Node}
    (hy : (D.tour root).stepN i z = some y) : Deep m y.2 := by
  obtain ⟨n, S, hn, hS, -, hd⟩ := h
  by_cases hi : i ≤ n
  · exact hd i hi y hy
  · obtain ⟨j, rfl⟩ : ∃ j, i = n + (j + 1) := ⟨i - n - 1, by omega⟩
    rw [Tour.stepN_add, hn, Option.bind_some, Tour.stepN_succ', hS] at hy
    simp at hy

private theorem reaches_pop_one (rs : List Record) (y : σ) (ℓ : ℕ) (hm : m ≤ rs.length) :
    Reaches D root m (y, .pop rs ℓ 1) (y, .done rs) := by
  induction ℓ with
  | zero => exact Reaches.head (by simp [step]) (deep_pop hm) (Reaches.refl _)
  | succ ℓ ih => exact Reaches.head (by simp [step]) (deep_pop hm) ih

/-- A record is forgotten digit by digit, and then the row is done. -/
private theorem reaches_pop (rs : List Record) (y : σ) (ℓ n : ℕ) (hn : 0 < n)
    (hm : m ≤ rs.length) : Reaches D root m (y, .pop rs ℓ n) (y, .done rs) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h2 : 2 ≤ n
    · exact Reaches.head (by simp [step, h2]) (deep_pop hm) (ih (n / 2) (by omega) (by omega))
    · obtain rfl : n = 1 := by omega
      exact reaches_pop_one rs y ℓ hm

/-- A run to a pop onto the records `rs` goes on to the end of the row. -/
private theorem done_of_pop {rs : List Record} (hm : m ≤ rs.length) {z : σ × Node}
    {v : Option σ}
    (h : (∀ y, v = some y → ∃ ℓ' k, 0 < k ∧ Reaches D root m z (y, .pop rs ℓ' k)) ∧
      (v = none → Stuck D root m z)) :
    (∀ y, v = some y → Reaches D root m z (y, .done rs)) ∧ (v = none → Stuck D root m z) := by
  refine ⟨fun y hy => ?_, h.2⟩
  obtain ⟨ℓ', k, hk, hR⟩ := h.1 y hy
  exact hR.trans (reaches_pop rs y ℓ' k hk hm)

/-- A stuck run passes no pop onto at most as many records as `rs`. -/
private theorem Stuck.above {rs : List Record} {z : σ × Node}
    (h : Stuck D root (rs.length + 1) z) (i : ℕ) (y : σ × Node)
    (hy : (D.tour root).stepN i z = some y) (rs' : List Record) (ℓ k : ℕ)
    (hk : y.2 = .pop rs' ℓ k) : rs.length < rs'.length :=
  h.deep hy rs' ℓ k hk

private theorem Stuck.head {z z' : σ × Node} (h : D.step root z = some z') (hz : Deep m z.2)
    (h' : Stuck D root m z') : Stuck D root m z :=
  (Reaches.head h hz (Reaches.refl _)).stuck h'

/-- Closing a record: if the run from `z₀` yields the endpoint `v` of the move or the child row at
a node `k₁` that the record closes, then the run from `z` reaches the pop of the record at the
endpoint of the line, or stops short of the sink if there is none. -/
private theorem close_pop {rs : List Record} {c : ρ} {r : Record} {l : DescentLine ρ σ}
    (hc : D.row root rs = some c) (hl : D.line c r.code r.term = some l) {z z₀ : σ × Node}
    {v : Option σ} {k₁ : Node} (hst : D.step root z = some z₀) (hz : Deep m z.2)
    (hk₁ : k₁ ≠ .done []) (hk₁d : Deep m k₁) (hk : ∀ y, D.step root (y, k₁) = D.close root rs r y)
    (hr : ∀ y, v = some y → Reaches D root m z₀ (y, k₁)) (hn : v = none → Stuck D root m z₀) :
    (∀ y, ((v.bind l.post).filter l.fits) = some y →
      Reaches D root m z (y, .pop rs r.code r.pack)) ∧
    ((v.bind l.post).filter l.fits = none → Stuck D root m z) := by
  have hla : D.lineAt root rs r.code r.term = some l := lineAt_eq_some.mpr ⟨c, hc, hl⟩
  rcases v with _ | y'
  · exact ⟨fun y h => by simp at h, fun _ => Stuck.head hst hz (hn rfl)⟩
  simp only [Option.bind_some]
  refine ⟨fun y h => Reaches.head hst hz ((hr y' rfl).trans (Reaches.head ?_ hk₁d
    (Reaches.refl _))), fun h => Stuck.head hst hz ((hr y' rfl).stuck (stuck_self ?_ hk₁ hk₁d))⟩
    <;> simp [hk, close, hla, h]

variable {val : ρ → σ → ℕ → ℕ → Option σ} (hs : D.Solves root val)
  {rank : ρ → ℕ}
  (hrank : ∀ {c c' : ρ} {ℓ e q : ℕ} {l : DescentLine ρ σ}, D.line c ℓ e = some l →
    l.child = some (c', q) → rank c' < rank c)
  (hroute : ∀ {c : ρ} {x : σ} {ℓ o o' : ℕ}, D.route c x ℓ o = some (.inl o') →
    ℓ + 1 < D.groups c)

include hrank in
/-- **The run from a chosen term reaches the pop of its record** at the endpoint of the term, or
stops short of the sink if there is none, if the entered child rows compute their values. -/
private theorem runs_chosen {c : ρ} {rs : List Record} (hrow : D.row root rs = some c)
    (ih : ∀ {c' : ρ}, rank c' < rank c → ∀ {rs' : List Record}, D.row root rs' = some c' →
      ∀ {m'}, m' ≤ rs'.length → ∀ (x : σ) (ℓ o : ℕ),
        (∀ y, val c' x ℓ o = some y → Reaches D root m' (x, .walk rs' ℓ o) (y, .done rs')) ∧
        (val c' x ℓ o = none → Stuck D root m' (x, .walk rs' ℓ o)))
    (hm : m ≤ rs.length + 1) (x : σ) (ℓ e : ℕ) :
    (∀ y, D.termVal val c ℓ e x = some y →
      ∃ k, 0 < k ∧ Reaches D root m (x, .chosen rs ℓ e) (y, .pop rs ℓ k)) ∧
    (D.termVal val c ℓ e x = none → Stuck D root m (x, .chosen rs ℓ e)) := by
  have hd : ∀ {k : Node}, (∀ rs' ℓ' n', k ≠ .pop rs' ℓ' n') → Deep m k :=
    fun hk rs' ℓ' n' h => (hk rs' ℓ' n' h).elim
  have hla : D.lineAt root rs ℓ e = D.line c ℓ e := by simp [lineAt, hrow]
  rcases hl : D.line c ℓ e with _ | l
  · refine ⟨fun y h => by simp [termVal, DescentLine.endpoint, hl] at h,
      fun _ => stuck_self ?_ (by simp) (hd (by simp))⟩
    simp [step, hla, hl]
  rcases hu : l.move.up l.port x with _ | ⟨t, x'⟩
  · refine ⟨fun y h => by simp [termVal, DescentLine.endpoint, hl, hu] at h,
      fun _ => stuck_self ?_ (by simp) (hd (by simp))⟩
    simp [step, hla, hl, hu]
  have hpk : 0 < (⟨ℓ, e, t⟩ : Record).pack := by simp [Record.pack]
  rcases hch : l.child with _ | ⟨c', q⟩
  · have hst : D.step root (x, .chosen rs ℓ e) = some (x', .arrived rs ⟨ℓ, e, t⟩) := by
      simp [step, hla, hl, hu, hch]
    have hval : D.termVal val c ℓ e x = ((some x').bind l.post).filter l.fits := by
      simp [termVal, DescentLine.endpoint, hl, hu, hch]
    have h := close_pop (r := ⟨ℓ, e, t⟩) (v := some x') (k₁ := .arrived rs _) hrow hl hst
      (hd (by simp)) (by simp)
      (hd (by simp)) (fun _ => rfl) (fun y h => Option.some.inj h ▸ Reaches.refl _) (by simp)
    exact hval ▸ ⟨fun y hy => ⟨_, hpk, h.1 y hy⟩, h.2⟩
  · have hst : D.step root (x, .chosen rs ℓ e) = some (x', .walk (⟨ℓ, e, t⟩ :: rs) 0 q) := by
      simp [step, hla, hl, hu, hch]
    have hrow' : D.row root (⟨ℓ, e, t⟩ :: rs) = some c' :=
      row_cons_eq_some.mpr ⟨l, by simpa [hla] using hl, q, hch⟩
    have ih' := ih (hrank hl hch) hrow' (m' := m) (by simpa using hm) x' 0 q
    have hval : D.termVal val c ℓ e x = ((val c' x' 0 q).bind l.post).filter l.fits := by
      simp [termVal, DescentLine.endpoint, hl, hu, hch]
    have h := close_pop (r := ⟨ℓ, e, t⟩) (k₁ := .done (_ :: rs)) hrow hl hst
      (hd (by simp)) (by simp)
      (hd (by simp)) (fun _ => rfl) ih'.1 ih'.2
    exact hval ▸ ⟨fun y hy => ⟨_, hpk, h.1 y hy⟩, h.2⟩

include hs hrank hroute

/-- **The forward run of a row computes its values**: from the number `o` after the group code
`ℓ`, the run reaches a pop onto the records of the row at the value, or ends without a successor
short of the sink if there is no value, passing no pop onto fewer than `m` records. -/
private theorem runs_walk (c : ρ) :
    ∀ {rs : List Record}, D.row root rs = some c → ∀ {m}, m ≤ rs.length + 1 →
      ∀ (x : σ) (ℓ o : ℕ),
      (∀ y, val c x ℓ o = some y →
        ∃ ℓ' k, 0 < k ∧ Reaches D root m (x, .walk rs ℓ o) (y, .pop rs ℓ' k)) ∧
      (val c x ℓ o = none → Stuck D root m (x, .walk rs ℓ o)) := by
  induction hc : rank c using Nat.strong_induction_on generalizing c with
  | _ k ihk =>
  subst hc
  intro rs hrow m hm x ℓ
  have hd : ∀ {ℓ' o' : ℕ}, Deep m (.walk rs ℓ' o') := fun _ _ _ h => by cases h
  induction hn : D.groups c - ℓ using Nat.strong_induction_on generalizing ℓ with
  | _ n ihm =>
  subst hn
  intro o
  rw [hs.eq x ℓ o hrow]
  rcases hr : D.route c x ℓ o with _ | (o' | e)
  · refine ⟨fun y h => by simp at h, fun _ => stuck_self ?_ (by simp) hd⟩
    simp [step, hrow, hr]
  · have hst : D.step root (x, .walk rs ℓ o) = some (x, .walk rs (ℓ + 1) o') := by
      simp [step, hrow, hr]
    have hlt := hroute hr
    have ih := ihm _ (by omega) (ℓ + 1) rfl o'
    simp only [Option.bind_some, Sum.elim_inl]
    refine ⟨fun y h => ?_, fun h => Stuck.head hst hd (ih.2 h)⟩
    obtain ⟨ℓ', k', hk', hR⟩ := ih.1 y h
    exact ⟨ℓ', k', hk', Reaches.head hst hd hR⟩
  · have hst : D.step root (x, .walk rs ℓ o) = some (x, .chosen rs ℓ e) := by
      simp [step, hrow, hr]
    have hch := runs_chosen (m := m) hrank hrow
      (fun h' _ hrow' _ hm' x' ℓ' o' => done_of_pop hm' (ihk _ h' _ rfl hrow' (by omega) x' ℓ' o'))
      hm x ℓ e
    simp only [Option.bind_some, Sum.elim_inr]
    refine ⟨fun y h => ?_, fun h => Stuck.head hst hd (hch.2 h)⟩
    obtain ⟨k', hk', hR⟩ := hch.1 y h
    exact ⟨ℓ, k', hk', Reaches.head hst hd hR⟩

/-- **The first stop of the run from a chosen term**: if the term has an endpoint `y`, the run
reaches a pop onto the records `rs` at `y` and passes no pop onto at most as many records before;
otherwise it passes no such pop at all. -/
theorem stop_chosen {c : ρ} {rs : List Record} (hrow : D.row root rs = some c) (x : σ) (ℓ e : ℕ) :
    (∀ y, D.termVal val c ℓ e x = some y → ∃ n k, (D.tour root).stepN n (x, .chosen rs ℓ e) =
      some (y, .pop rs ℓ k) ∧ ∀ i < n, ∀ z, (D.tour root).stepN i (x, .chosen rs ℓ e) = some z →
        ∀ rs' ℓ' k', z.2 = .pop rs' ℓ' k' → rs.length < rs'.length) ∧
    (D.termVal val c ℓ e x = none → ∀ i z, (D.tour root).stepN i (x, .chosen rs ℓ e) = some z →
      ∀ rs' ℓ' k', z.2 = .pop rs' ℓ' k' → rs.length < rs'.length) := by
  have h := runs_chosen (m := rs.length + 1) hrank hrow
    (fun h' _ hrow' _ hm' x' ℓ' o' =>
      done_of_pop hm' (runs_walk hs hrank hroute _ hrow' (by omega) x' ℓ' o')) le_rfl x ℓ e
  refine ⟨fun y hy => ?_, fun hn => (h.2 hn).above⟩
  obtain ⟨k, -, n, hn, hd⟩ := h.1 y hy
  exact ⟨n, k, hn, hd⟩

/-- **The first stop of the run from a number after a group code**: if the row has a value `y`
there, the run reaches a pop onto the records `rs` at `y` and passes no pop onto at most as many
records before; otherwise it passes no such pop at all. -/
theorem stop_walk {c : ρ} {rs : List Record} (hrow : D.row root rs = some c) (x : σ) (ℓ o : ℕ) :
    (∀ y, val c x ℓ o = some y → ∃ n ℓ' k, (D.tour root).stepN n (x, .walk rs ℓ o) =
      some (y, .pop rs ℓ' k) ∧ ∀ i < n, ∀ z, (D.tour root).stepN i (x, .walk rs ℓ o) = some z →
        ∀ rs' ℓ'' k', z.2 = .pop rs' ℓ'' k' → rs.length < rs'.length) ∧
    (val c x ℓ o = none → ∀ i z, (D.tour root).stepN i (x, .walk rs ℓ o) = some z →
      ∀ rs' ℓ'' k', z.2 = .pop rs' ℓ'' k' → rs.length < rs'.length) := by
  have h := runs_walk hs hrank hroute c hrow (m := rs.length + 1) le_rfl x ℓ o
  refine ⟨fun y hy => ?_, fun hn => (h.2 hn).above⟩
  obtain ⟨ℓ', k, -, n, hn, hd⟩ := h.1 y hy
  exact ⟨n, ℓ', k, hn, hd⟩

/-- **The run from a port of the root row reaches the sink at `y`** exactly when the port passes
the test of the root at the cursor and the value of the root row at the port is `y`. -/
theorem reaches_done_iff {x y : σ} {i : ℕ} :
    (∃ n, (D.tour root).stepN n (x, .start i) = some (y, .done [])) ↔
      D.admits x i = true ∧ val root x 0 i = some y := by
  have hend : (D.tour root).step (y, .done []) = none := rfl
  have hw := done_of_pop le_rfl
    (runs_walk hs hrank hroute root (rs := []) rfl (m := 0) (Nat.zero_le _) x 0 i)
  constructor
  · rintro ⟨n, hn⟩
    by_cases ha : D.admits x i = true
    · have hst : D.step root (x, .start i) = some (x, .walk [] 0 i) := by simp [step, ha]
      refine ⟨ha, ?_⟩
      rcases hval : val root x 0 i with _ | y'
      · obtain ⟨a, S, ha', hS, hS', -⟩ := Stuck.head hst (fun _ _ _ h => by cases h) (hw.2 hval)
        exact (hS' (by rw [Tour.stepN_end_unique ha' hS hn hend])).elim
      · obtain ⟨a, ha', -⟩ := Reaches.head hst (fun _ _ _ h => by cases h) (hw.1 y' hval)
        have := Tour.stepN_end_unique ha' rfl hn hend
        simp only [Prod.mk.injEq] at this
        rw [this.1]
    · have hst : (D.tour root).step (x, .start i) = none := by simp [tour, step, ha]
      have := Tour.stepN_end_unique (t := D.tour root) (a := 0) rfl hst hn hend
      simp at this
  · rintro ⟨ha, hval⟩
    have hst : D.step root (x, .start i) = some (x, .walk [] 0 i) := by simp [step, ha]
    obtain ⟨n, hn, -⟩ := Reaches.head hst (fun _ _ _ h => by cases h) (hw.1 y hval)
    exact ⟨n, hn⟩

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
