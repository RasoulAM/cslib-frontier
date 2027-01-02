/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.DFS.Programs
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.Cyclic.Acyclic
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Foundations.Data.List.Fold
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection

/-!
# A word-RAM sweep of an unordered Boolean circuit

The input bits are gates of arity zero. Each row of the dependency graph lists all the
arguments of one gate. Each supplier is evaluated before it is read, so the old contents
of the answer table do not matter. In particular we can reuse the search's visited flags.

The outer loop consumes the finishing order. For each gate the inner loop reads its
suppliers, accumulating one bit. Both loops charge the length of the list they actually
traverse: a gate with many inputs is not a constant-time operation.

## Main definitions

* `Cslib.Algorithms.WordRAM.CircuitValue.graph`: a gate's outgoing arcs name its suppliers.
* `Cslib.Algorithms.WordRAM.CircuitValue.evalCode`: scan each row in DFS finishing order.

## Main results

* `Cslib.Algorithms.WordRAM.CircuitValue.evalCode_spec`: given a supplier-first order, a
  single sweep returns the requested bit within `16 * N + 13 * M + 6` instructions.

## References

The evaluation pass for [Immerman1999, Exercise 2.28, p. 47]. The complete program in
`CslibFrontier.Algorithms.WordRAM.CircuitValue` also pays for setup, search and halt.
-/

public section

namespace Cslib.Algorithms.WordRAM.CircuitValue

open Cslib.WordRAM Cslib.Circuits DFS DFS.Reg
open Cslib.Circuits.Boolean.Unbounded (signature interpretation)
open Cslib.Algorithms.Lean.DFS

private abbrev Gate := Cslib.Circuits.Boolean.Unbounded.Op

/-- A row tag; the row length specifies the arity. With no arguments the OR and AND
tags are exactly the assigned false and true bits. -/
@[expose] def tag : Cslib.Circuits.Boolean.Unbounded.Op → ℕ
  | .or _ => 0
  | .and _ => 1
  | .not => 2

private def seed : Gate → Bool
  | .and _ => true
  | _ => false

private def combine : Gate → Bool → Bool → Bool
  | .or _, a, b => a || b
  | .and _, a, b => a && b
  | .not, _, b => !b

variable (c : CyclicCircuit signature 0 1)

/-- The graph searched by the machine, with one outgoing arc per argument. -/
@[expose] def graph : DFS.Graph := ⟨c.size, c.suppliers⟩

/-- With the inputs represented by constant gates, the sole output selects a gate. -/
@[expose] def root : Fin c.size := Wire.elim Fin.elim0 id (c.outputs 0)

private theorem seed_eq (op : Gate) : tag op &&& 1 = (seed op).toNat := by
  cases op <;> simp [tag, seed]

private theorem fold_suppliers (u : Fin c.size) (t : Fin c.size → Bool) :
    (c.suppliers u).foldl (fun a j => combine (c.lines u).op a (t j)) (seed (c.lines u).op) =
      (c.lines u).eval interpretation Fin.elim0 t := by
  let src := Wire.elim Fin.elim0 (id : Fin c.size → Fin c.size)
  have read {α : Type} (g : Fin c.size → α) (f : Fin 0 → α) : Wire.elim f g = g ∘ src :=
    funext fun
      | .input i => i.elim0
      | .gate _ => rfl
  rw [CyclicCircuit.suppliers, Line.eval, read some, List.filterMap_eq_map, List.map_ofFn, read t]
  rcases c.lines u with ⟨_ | k | k, args⟩
  · rfl
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp [combine, seed, interpretation, List.foldl_or_eq, List.mem_ofFn]

private abbrev tagReg : Fin 28 := ⟨20, by decide⟩
private abbrev acc : Fin 28 := ⟨21, by decide⟩

private def scanBody : Code .standard 28 := ram[
  addr ← edgeB + jReg; vReg ← *addr;
  addr ← visB + vReg; vReg ← *addr; vReg ← vReg &&& cOne;
  if tagReg = cZero then [ acc ← acc ||| vReg ] else [
    if tagReg = cOne then [ acc ← acc &&& vReg ] else [ acc ← vReg ^^^ cOne ] ];
  jReg ← jReg + cOne ]

-- The finishing array and each supplier list have the same cursor invariant.
private def Unread {n : ℕ} (m : ℕ → ℕ) (base stop i : ℕ) (rest : List (Fin n)) : Prop :=
  i + rest.length = stop ∧ Block.HoldsList (base + i) (rest.map Fin.val) m

private theorem Unread.start {n base stop i : ℕ} {l : List (Fin n)} {m : ℕ → ℕ}
    (len : i + l.length = stop) (h : ∀ k (hk : k < l.length), m (base + i + k) = l[k].val) :
    Unread m base stop i l := by
  refine ⟨len, ?_⟩
  intro j
  simpa [Block.read] using h j.val (by simpa using j.isLt)

private theorem Unread.next {n base stop i : ℕ} {j : Fin n} {rest : List (Fin n)} {m : ℕ → ℕ}
    (h : Unread m base stop i (j :: rest)) :
    i < stop ∧ m (base + i) = j.val ∧ Unread m base stop (i + 1) rest := by
  simp only [Unread, List.length_cons, List.map_cons, Block.holdsList_cons_iff] at h
  obtain ⟨len, head, tail⟩ := h
  refine ⟨by omega, head, by omega, ?_⟩
  rwa [← Nat.add_assoc]

private def bitsAt {n : ℕ} (table : ℕ) (m : ℕ → ℕ) (t : Fin n → Bool) : Prop :=
  ∀ j : Fin n, m (table + j.val) &&& 1 = (t j).toNat

private theorem scan_spec {w n : ℕ} (l : List (Fin n)) (op : Gate) (t : Fin n → Bool)
    (base edge table : ℕ) (hseg : edge + base + l.length ≤ table) (hfit : Fits w (table + n))
    {x : Data 28} (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1)
    (he : x.regs edgeB = edge) (hv : x.regs visB = table)
    (ht : x.regs tagReg = tag op) (ha : x.regs acc = (seed op).toNat)
    (hj : x.regs jReg = base) (hend : x.regs jEndReg = base + l.length)
    (hedge : ∀ k (hk : k < l.length), x.mem (edge + base + k) = l[k].val)
    (hval : bitsAt table x.mem t) :
    ∃ y, ExecWithin w (.loop (.lt jReg jEndReg) scanBody) x y (13 * l.length + 2) ∧
      y.regs acc = (l.foldl (fun a j => combine op a (t j)) (seed op)).toNat ∧
      y.mem = x.mem := by
  wram_fold (fun rest y => ∃ a : Bool, y.mem = x.mem ∧ y.regs acc = a.toNat ∧
      Unread x.mem edge (base + l.length) (y.regs jReg) rest ∧
      rest.foldl (fun b j => combine op b (t j)) a =
        l.foldl (fun b j => combine op b (t j)) (seed op))
    over l cost (fun _ => 11)
  case init =>
    exact ⟨seed op, rfl, ha, by simpa only [hj] using Unread.start rfl hedge, rfl⟩
  case exit =>
    rintro v m ⟨_, _, _, h, _⟩
    exact not_lt_of_ge (hend.trans h.1.symm).le
  case step =>
    rintro j rest v m ⟨a, rfl, hacc, h, hf⟩
    obtain ⟨go, hm, hrest⟩ := h.next
    have hbit := hval j
    have hjn := j.isLt
    have hb := Bool.toNat_le (t j)
    have hs := Bool.toNat_le (combine op a (t j))
    refine ⟨lt_of_lt_of_eq go hend.symm, ?_⟩
    cases op <;>
      wram_exec * [scanBody, h0, h1, he, hv, ht, hm, hbit, hacc, tag,
        Bool.toNat_or_toNat, Bool.toNat_and_toNat, Bool.toNat_xor_one] <;>
      refine ⟨_, by wram_simp, ?_, ?_, hf⟩ <;>
      wram_simp [h1, hacc, he, hv, hm, hbit, hrest, combine, Bool.toNat_or_toNat,
        Bool.toNat_and_toNat, Bool.toNat_xor_one]
  case post =>
    rintro v m ⟨a, rfl, hr, _, hf⟩
    exact ⟨by simp; omega, hr.trans (congrArg Bool.toNat hf), rfl⟩

private def gateBody : Code .standard 28 :=
  (ram[ addr ← finB + iReg; uReg ← *addr;
    addr ← revOffB + uReg; tagReg ← *addr; acc ← tagReg &&& cOne;
    addr ← offB + uReg; jReg ← *addr; addr ← addr + cOne; jEndReg ← *addr ]).seq
    (.seq (.loop (.lt jReg jEndReg) scanBody)
      (ram[ addr ← visB + uReg; *addr ← acc; iReg ← iReg + cOne ]))

/-- Evaluate in increasing order of positions in the finishing array, not of gate numbers.
`visB` points to the answer table, `revOffB` to the operation tags. `outReg` initially holds
the root number and finally its Boolean value. -/
def evalCode : Code .standard 28 := ram[
  iReg ← cZero;
  ⟪.loop (.lt iReg nVerts) gateBody⟫;
  addr ← visB + outReg; outReg ← *addr; outReg ← outReg &&& cOne ]

/-- No operation in the sweep reads the word width. -/
theorem not_readsWidth_evalCode : ¬ evalCode.ReadsWidth := by decide +kernel

/-- Every instruction of the sweep is deterministic. -/
theorem isRandFree_evalCode : evalCode.IsRandFree := by decide +kernel

private theorem bitsAt.write {n table : ℕ} {m : ℕ → ℕ} {t : Fin n → Bool}
    (h : bitsAt table m t) (u : Fin n) (b : Bool) :
    bitsAt table (Function.update m (table + u.val) b.toNat) (Function.update t u b) := by
  intro j
  by_cases he : j = u
  · subst j
    rw [Function.update_self, Function.update_self]
    cases b <;> rfl
  · rw [Function.update_of_ne (mt (fun e => Fin.ext (Nat.add_left_cancel e)) he),
      Function.update_of_ne he]
    exact h j

private theorem gateBody_spec {w : ℕ} (u : Fin c.size) (k : ℕ) (t : Fin c.size → Bool)
    (off edge labels table ord : ℕ)
    (hOff : off + c.size < table) (hEdge : edge + (graph c).m ≤ table)
    (hTag : labels + c.size ≤ table) (hOrd : table + c.size ≤ ord)
    (hfit : Fits w (ord + (c.size - 1)))
    (hk : k < c.size) {x : Data 28} (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1)
    (hoff : x.regs offB = off) (he : x.regs edgeB = edge) (hl : x.regs revOffB = labels)
    (hv : x.regs visB = table) (ho : x.regs finB = ord) (hi : x.regs iReg = k)
    (hcsr : CSRAt c.suppliers off edge x.mem)
    (htag : x.mem (labels + u.val) = tag (c.lines u).op)
    (hord : x.mem (ord + k) = u.val) (ht : bitsAt table x.mem t) :
    ∃ y, ExecWithin w gateBody x y (14 + 13 * (c.suppliers u).length) ∧
      y.regs iReg = k + 1 ∧
      bitsAt table y.mem (Function.update t u ((c.lines u).eval interpretation Fin.elim0 t)) ∧
      ∀ a, a ≠ table + u.val → y.mem a = x.mem a := by
  have hu := u.isLt
  have ha := hcsr.1 u.val hu.le
  have hb : x.mem (off + u.val + 1) = csrOffset c.suppliers u.val + (c.suppliers u).length := by
    rw [Nat.add_assoc, hcsr.1 _ hu, csrOffset_succ _ hu]
  have hm : csrOffset c.suppliers u.val + (c.suppliers u).length ≤ (graph c).m := by
    rw [← csrOffset_succ _ hu]
    exact csrOffset_mono _ hu
  have hs := Bool.toNat_le (seed (c.lines u).op)
  have hr := Bool.toNat_le ((c.lines u).eval interpretation Fin.elim0 t)
  wram_exec * [gateBody, h1, hoff, hl, ho, hi, hord, htag, seed_eq, ha, hb]
  wram_call (scan_spec (w := w) (c.suppliers u) (c.lines u).op t (csrOffset c.suppliers u.val)
    edge table (by omega) (by fits) ..) framed
    [h0, h1, he, hv, hoff, hl, ho, hi, hord, htag, seed_eq, ha, hb]
    with v m ⟨hacc, rfl⟩
  · rw [fold_suppliers] at hacc
    wram_exec * [hv, h1, ho, hi, hord, hacc]
    refine ⟨by wram_simp [hi, h1], ?_, fun a h => ?_⟩
    · wram_simp [ho, hi, hord, hv, hacc]
      exact ht.write u _
    · wram_simp [ho, hi, hord, hv, hacc, h]
  · exact hcsr.2 u

/-- **Linear-time evaluation after sorting.** Given a supplier-first order and the incoming
lists, return the root bit of a solution of the gate equations. The table starts with
arbitrary contents. Search, register setup and the final halt are not part of this bound. -/
theorem evalCode_spec {w : ℕ} (order : List (Fin c.size))
    (hs : IsTopologicalOrder c.suppliers order.reverse) {x : Data 28}
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1)
    (hn : x.regs nVerts = c.size) (hr : x.regs outReg = (root c).val)
    (hOff : x.regs offB + c.size < x.regs visB)
    (hEdge : x.regs edgeB + (graph c).m ≤ x.regs visB)
    (hTag : x.regs revOffB + c.size ≤ x.regs visB)
    (hOrd : x.regs visB + c.size ≤ x.regs finB)
    (hfit : Fits w (x.regs finB + (c.size - 1)))
    (hcsr : CSRAt c.suppliers (x.regs offB) (x.regs edgeB) x.mem)
    (htag : ∀ u : Fin c.size, x.mem (x.regs revOffB + u.val) = tag (c.lines u).op)
    (hord : ∀ k (hk : k < order.length), x.mem (x.regs finB + k) = order[k].val) :
    ∃ y, ExecWithin w evalCode x y (16 * c.size + 13 * (graph c).m + 6) ∧
      y.regs outReg ≤ 1 ∧ (y.regs outReg = 1 ↔
        ∃ t : Fin c.size → Bool, (∀ u, (c.lines u).eval interpretation Fin.elim0 t = t u) ∧
          t (root c) = true) := by
  have hp : order.Perm (List.finRange c.size) :=
    (List.perm_ext_iff_of_nodup (List.nodup_reverse.mp hs.nodup) (List.nodup_finRange _)).mpr
      fun i => iff_of_true (List.mem_reverse.mp (hs.mem i)) (List.mem_finRange i)
  have hlen : order.length = c.size := by simpa using hp.length_eq
  let init : Fin c.size → Bool := fun j => (x.mem (x.regs visB + j.val)).testBit 0
  let result := c.sweep interpretation Fin.elim0 order init
  wram_exec * [evalCode, h0]
  wram_fold (fun rest y => ∃ t, Unread x.mem (x.regs finB) c.size (y.regs iReg) rest ∧
      c.sweep interpretation Fin.elim0 rest t = result ∧
      bitsAt (x.regs visB) y.mem t ∧
      ∀ a, ¬(x.regs visB ≤ a ∧ a < x.regs visB + c.size) → y.mem a = x.mem a)
    over order cost (fun u => 14 + 13 * (c.suppliers u).length)
  case init =>
    refine ⟨init, ?_, rfl, fun j => ?_, fun _ _ => rfl⟩
    · wram_simp [h0]
      exact Unread.start (by simpa using hlen) hord
    simpa [init] using Nat.shiftRight_and_one (x.mem (x.regs visB + j.val)) 0
  case exit =>
    rintro v m ⟨_, h, _⟩
    exact not_lt_of_ge (hn.trans h.1.symm).le
  case step =>
    rintro u us v m ⟨t, h, hf, ht, hfr⟩
    obtain ⟨go, hu, hus⟩ := h.next
    have hu' := u.isLt
    have hm : x.regs edgeB + csrOffset c.suppliers c.size ≤ x.regs visB := hEdge
    have hc : CSRAt c.suppliers (x.regs offB) (x.regs edgeB) m :=
      hcsr.of_eqOn (fun _ _ => hfr _ (by omega)) (fun _ _ => hfr _ (by omega))
    have htag' := (hfr (x.regs revOffB + u.val) (by omega)).trans (htag u)
    have hord' := (hfr (x.regs finB + v iReg) (by omega)).trans hu
    refine ⟨lt_of_lt_of_eq go hn.symm, ?_⟩
    wram_call (gateBody_spec c u (v iReg) t _ _ _ _ _ hOff hEdge hTag hOrd hfit go ..)
      framed [h0, h1] with v' m' ⟨hi, hb, hfr'⟩
    refine ⟨le_rfl, _, ?_, hf, hb, fun a ha => ?_⟩
    · rwa [hi]
    exact (hfr' a (by omega)).trans (hfr a ha)
  case post =>
    rintro v m ⟨t, _, hf, ht, _⟩
    have hcost : (order.map fun u => (c.suppliers u).length).sum = (graph c).m := by
      rw [graph, DFS.Graph.m, csrOffset_eq_outDegreeSum]
      exact (hp.map _).sum_eq
    have hroot := (root c).isLt
    have hbit := Bool.toNat_le (t (root c))
    wram_exec * [hr, h1, ht (root c)]
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul,
        List.sum_map_mul_left, hlen, hcost]
      omega
    · wram_simp [hr, h1, ht (root c), hbit]
    · wram_simp [hr, h1, ht (root c)]
      simp [← c.eq_sweep_iff interpretation Fin.elim0 hs init, show t = result from hf, result]

end Cslib.Algorithms.WordRAM.CircuitValue
