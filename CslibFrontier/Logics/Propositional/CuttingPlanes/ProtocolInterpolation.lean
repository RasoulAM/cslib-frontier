/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Logics.Propositional.CuttingPlanes.MonotoneReal

/-!
# Combining monotone separators along a protocol

For each protocol output there is a small monotone DAG separating pairs
with that output. Taking maxima at Alice nodes and minima at Bob nodes
yields a separator of size linear in the leaf count times the local bound.
The protocol's messages themselves can be arbitrary functions.

* `MonRealDAG.combine` joins two DAGs with a monotone binary gate.
* `separator_of_protocol` counts the gates used in this construction.
-/

namespace Cslib.Logic.PL.CuttingPlanes
open Cslib.Communication

variable {m : ℕ} {V : Type*} [Preorder V]

private theorem append_wires (A : MonRealPrefix m V) (D : MonRealDAG m V) (k : ℕ)
    (bound : k ≤ D.size) :
    ∃ B : MonRealPrefix m V, ∃ h : B.size = A.size + k,
      (∀ i (hi : i < A.size) x, B.evalWire x i (by omega) = A.evalWire x i hi) ∧
      ∀ i (hi : i < k) x, B.evalWire x (A.size + i) (by omega) =
        D.evalWire x ⟨i, by omega⟩ := by
  induction k with
  | zero => exact ⟨A, rfl, fun _ _ _ => rfl, fun _ hi => False.elim (by omega)⟩
  | succ k ih =>
    obtain ⟨P, size, old, prev⟩ := ih (by omega)
    let t : Fin D.size := ⟨k, bound⟩
    let shift : Fin t.val → Fin P.size := fun i =>
      ⟨A.size + i.val, by
        have : i.val < k := i.isLt
        omega⟩
    have read (x) (i : Fin t.val) :
        P.evalWire x (shift i).val (shift i).isLt =
          D.evalWire x ⟨i.val, i.isLt.trans t.isLt⟩ := prev _ i.isLt x
    have step : ∃ g : MonRealGate m V P.size, ∀ x,
        (P.snoc g).evalWire x P.size (Nat.lt_succ_self _) = D.evalWire x t := by
      cases hg : D.gates t with
      | const c =>
        exact ⟨.const c, fun x => (P.evalWire_snoc_last _ x).trans (D.evalWire_const x t c hg).symm⟩
      | var e a b h =>
        refine ⟨.var e a b h, fun x => ?_⟩
        rw [P.evalWire_snoc_last, D.evalWire_var x t _ _ _ _ hg]
      | unary i f h =>
        refine ⟨.unary (shift i) f h, fun x => ?_⟩
        rw [P.evalWire_snoc_last, D.evalWire_unary x t _ _ _ hg]
        exact congrArg f (read x i)
      | bin i j op h =>
        refine ⟨.bin (shift i) (shift j) op h, fun x => ?_⟩
        rw [P.evalWire_snoc_last, D.evalWire_bin x t _ _ _ _ hg]
        exact congrArg₂ op (read x i) (read x j)
    obtain ⟨g, hg⟩ := step
    refine ⟨P.snoc g, by simp [MonRealPrefix.snoc, size, Nat.add_assoc], ?_, ?_⟩
    · exact fun i hi x => (P.evalWire_snoc_lt g x i (by omega)).trans (old i hi x)
    intro i hi x
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · exact (P.evalWire_snoc_lt g x _ (by omega)).trans (prev i lt x)
    · simpa only [size] using hg x

/-- Concatenating the two programs costs just one additional binary gate. -/
public theorem MonRealDAG.combine (D E : MonRealDAG m V) (op : V → V → V)
    (mono : ∀ ⦃a b c d⦄, a ≤ b → c ≤ d → op a c ≤ op b d) :
    ∃ F : MonRealDAG m V, F.size = D.size + E.size + 1 ∧
      ∀ x, F.eval x = op (D.eval x) (E.eval x) := by
  let A : MonRealPrefix m V := ⟨0, fun t => t.elim0⟩
  obtain ⟨B, hb, _, left⟩ := append_wires A D D.size le_rfl
  obtain ⟨P, hp, keep, right⟩ := append_wires B E E.size le_rfl
  have sz : B.size = D.size := by simpa [A] using hb
  have d := D.hPos
  have e := E.hPos
  let i : Fin P.size := ⟨D.size - 1, by omega⟩
  let j : Fin P.size := ⟨B.size + (E.size - 1), by omega⟩
  let g : MonRealGate m V P.size := .bin i j op mono
  have last : P.size < (P.snoc g).size := Nat.lt_succ_self _
  refine ⟨(P.snoc g).toDAG P.size last, ?_, fun x => ?_⟩
  · change P.size + 1 = _
    omega
  rw [MonRealPrefix.eval_toDAG, MonRealPrefix.evalWire_snoc_last]
  change op (P.evalWire x i.val i.isLt) (P.evalWire x j.val j.isLt) = _
  apply congrArg₂ op
  · refine (keep (D.size - 1) (by omega) x).trans ?_
    simpa [A, i, MonRealDAG.eval] using left (D.size - 1) (by omega) x
  · exact right _ (by omega : E.size - 1 < E.size) x

private theorem constant_dag (m : ℕ) (c : ℤ) :
    ∃ D : MonRealDAG m ℤ, D.size = 1 ∧ ∀ x, D.eval x = c := by
  let D : MonRealDAG m ℤ := ⟨1, Nat.one_pos, fun _ => .const c⟩
  exact ⟨D, rfl, fun x => D.evalWire_const x _ _ rfl⟩

/-- Turn protocol-indexed separators into one separator. Only pairs
reaching an output are constrained by that output's DAG. Empty rectangles
can use a single constant gate. -/
public theorem separator_of_protocol {ι : Type*} {s : ℕ}
    (p : Protocol (Fin m → Bool) (Fin m → Bool) ι)
    (X Y : Set (Fin m → Bool))
    (localD : ∀ i, ∃ D : MonRealDAG m ℤ, D.size ≤ s ∧
      ∀ x ∈ X, ∀ y ∈ Y, p.run x y = i → 0 ≤ D.eval x ∧ D.eval y < 0) :
    ∃ D : MonRealDAG m ℤ, D.size + 1 ≤ p.leafCount * (s + 1) ∧
      (∀ x ∈ X, 0 ≤ D.eval x) ∧ ∀ y ∈ Y, D.eval y < 0 := by
  induction p generalizing X Y with
  | output i =>
    obtain ⟨D, small, ok⟩ := localD i
    have pos := D.hPos
    rw [Protocol.leafCount, one_mul]
    rcases X.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · obtain ⟨F, sz, eq⟩ := constant_dag m (-1)
      exact ⟨F, by omega, by simp [h], by simp [eq]⟩
    rcases Y.eq_empty_or_nonempty with h | ⟨y, hy⟩
    · obtain ⟨F, sz, eq⟩ := constant_dag m 0
      exact ⟨F, by omega, by simp [eq], by simp [h]⟩
    exact ⟨D, by omega, fun u hu => (ok u hu y hy rfl).1, fun v hv => (ok x hx v hv rfl).2⟩
  | alice send l r hl hr =>
    obtain ⟨A, sa, ga, ba⟩ := hl {x ∈ X | send x = false} Y (fun i => by
      obtain ⟨D, sz, h⟩ := localD i
      exact ⟨D, sz, fun x hx y hy run => h x hx.1 y hy (by simp [hx.2, run])⟩)
    obtain ⟨B, sb, gb, bb⟩ := hr {x ∈ X | send x = true} Y (fun i => by
      obtain ⟨D, sz, h⟩ := localD i
      exact ⟨D, sz, fun x hx y hy run => h x hx.1 y hy (by simp [hx.2, run])⟩)
    obtain ⟨D, sz, eq⟩ := A.combine B max (fun _ _ _ _ => max_le_max)
    refine ⟨D, ?_, ?_, fun y hy => by
      rw [eq]
      exact max_lt (ba y hy) (bb y hy)⟩
    · rw [Protocol.leafCount, add_mul]
      omega
    intro x hx
    rw [eq]
    cases e : send x
    · exact le_max_of_le_left (ga x ⟨hx, e⟩)
    · exact le_max_of_le_right (gb x ⟨hx, e⟩)
  | bob send l r hl hr =>
    obtain ⟨A, sa, ga, ba⟩ := hl X {y ∈ Y | send y = false} (fun i => by
      obtain ⟨D, sz, h⟩ := localD i
      exact ⟨D, sz, fun x hx y hy run => h x hx y hy.1 (by simp [hy.2, run])⟩)
    obtain ⟨B, sb, gb, bb⟩ := hr X {y ∈ Y | send y = true} (fun i => by
      obtain ⟨D, sz, h⟩ := localD i
      exact ⟨D, sz, fun x hx y hy run => h x hx y hy.1 (by simp [hy.2, run])⟩)
    obtain ⟨D, sz, eq⟩ := A.combine B min (fun _ _ _ _ => min_le_min)
    refine ⟨D, ?_, fun x hx => by
      rw [eq]
      exact le_min (ga x hx) (gb x hx), ?_⟩
    · rw [Protocol.leafCount, add_mul]
      omega
    intro y hy
    rw [eq]
    cases e : send y
    · exact lt_of_le_of_lt (min_le_left _ _) (ba y ⟨hy, e⟩)
    · exact lt_of_le_of_lt (min_le_right _ _) (bb y ⟨hy, e⟩)

end Cslib.Logic.PL.CuttingPlanes
