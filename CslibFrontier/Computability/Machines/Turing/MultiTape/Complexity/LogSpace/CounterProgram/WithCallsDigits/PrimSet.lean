/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Globals
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.NumStream
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# A digit procedure asked with global registers set by primitives

Some digit procedures read arguments from global registers that a caller computes from two other
global registers, such as the counts of a group from the budget and the group. `withPrimsBody`
saves the registers in its frame, sets each of them to the value of a primitive on the two
registers, asks the digit procedure and restores the registers. Unlike a set and a clear around
the call (`Turing.CounterProgram.WithCalls.Digits.setBody`), the restore needs no known value of
the registers at the request, so the same procedure may be asked again inside the call. The frame
holds the saved values, the two operands and the answer, all below `2 ^ s`.

## Main definitions

* `Turing.CounterProgram.WithCalls.Digits.withPrimsBody`: the call with the registers set.

## Main results

* `Turing.CounterProgram.WithCalls.Digits.withPrimsBody_digitProc`: it answers the digits of the
  procedure at the global registers with the registers set.
-/

public section

namespace Turing.CounterProgram.WithCalls.Digits

open Cslib.SignedDigitStream Cslib.Encoding MultiTapeTM

attribute [-simp] List.getD_eq_getElem?_getD

/-- Compute the primitive `k` of each entry `(r, k)` on the local registers `a` and `b` into the
local register `t`, and store it in the global register `r`, in order. -/
private def primStoresStmt (t a b : ℕ) : List (ℕ × ℕ) → Stmt
  | [] => .skip
  | e :: l => .seq (.prim t e.2 [.reg a, .reg b]) <| .seq (.store e.1 (.reg t)) <|
      primStoresStmt t a b l

/-- **A call with global registers set by primitives**: save the global registers `r` of the
entries `(r, k)` of `l`, set each of them to the value of the primitive `k` on the global
registers `ra` and `rb`, ask the digit of procedure `q` and restore the registers. -/
def withPrimsBody (l : List (ℕ × ℕ)) (ra rb q : ℕ) : Stmt :=
  .seq (loadsStmt 0 (l.map Prod.fst ++ [ra, rb])) <|
  .seq (.assign (l.length + 2) (.const 0)) <|
  .seq (primStoresStmt (l.length + 2) l.length (l.length + 1) l) <|
  .seq (.call (l.length + 2) q []) <|
  .seq (storesStmt (l.mapIdx fun i e => (e.1, .reg i))) (.assign 0 (.reg (l.length + 2)))

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-- **Primitive stores** write the values of the primitives `k` of the entries `(r, k)` on the
values of the local registers `ia`, `ib` to their registers `r`, and leave some value in the local
register `t`. -/
private theorem runs_primStoresStmt {t ia ib c L s n : ℕ} (hW : c * (2 * s + 1) ≤ W)
    (hG : L * (2 * s + 1) ≤ G) (hta : t ≠ ia) (htb : t ≠ ib) :
    ∀ (l : List (ℕ × ℕ)) (g r : List ℕ), Small L s g → Small c s r → t < r.length →
      (∀ e ∈ l, e.1 < L ∧ (P.prim e.2).f ([r.getD ia 0, r.getD ib 0], w) < 2 ^ s) →
      ∃ v < 2 ^ s, P.Runs w W G (primStoresStmt t ia ib l) (g, r) n
        (writes g (l.map fun e => (e.1, (P.prim e.2).f ([r.getD ia 0, r.getD ib 0], w))),
          write r t v)
  | [], g, r, hg, hr, ht, _ => ⟨r.getD t 0, hr.getD_lt t, by
      rw [write_getD_self ht]; exact .skip (fits_of_small hW (hg.width_le.trans hG) hr)⟩
  | e :: l, g, r, hg, hr, ht, he => by
    obtain ⟨heL, hev⟩ := he e List.mem_cons_self
    set v := (P.prim e.2).f ([r.getD ia 0, r.getD ib 0], w)
    have hr₁ : Small c s (write r t v) := hr.write (ht.trans_le hr.1) hev
    have hg₁ : Small L s (write g e.1 v) := hg.write heL hev
    have ha : (write r t v).getD ia 0 = r.getD ia 0 := getD_write_ne (Ne.symm hta)
    have hb : (write r t v).getD ib 0 = r.getD ib 0 := getD_write_ne (Ne.symm htb)
    obtain ⟨v', hv', hrun⟩ := runs_primStoresStmt hW hG hta htb l _ _ hg₁ hr₁
      (by rw [length_write]; omega) fun e' he' => by
        simpa [ha, hb] using he e' (List.mem_cons_of_mem e he')
    rw [ha, hb, write_write] at hrun
    have hpv : (P.prim e.2).f ([Expr.reg ia, .reg ib].map (·.eval r), w) = v := by
      simp [v, Expr.eval_reg]
    refine ⟨v', hv', .seq (hpv ▸ .prim (fits_of_small hW (hg.width_le.trans hG) hr)
      (by rw [hpv]; exact fits_of_small hW (hg.width_le.trans hG) hr₁)) <|
      .seq (.store (fits_of_small hW (hg.width_le.trans hG) hr₁) ?_) ?_⟩
    · simpa [getD_write_self] using fits_of_small hW (hg₁.width_le.trans hG) hr₁
    · simpa [getD_write_self, writes] using hrun

/-- **Saving loads**: the loads of `withPrimsBody` copy the registers `ks`, `ra` and `rb` of small
global registers into the local registers. -/
private theorem runs_saveLoads {g ks : List ℕ} {ra rb pl t L s n : ℕ} (hgs : Small L s g)
    (hpl : pl < L) (ht : t < 2 ^ s) (hks : pl ∉ ks) (hra : ra ≠ pl) (hrb : rb ≠ pl)
    (hW : (ks.length + 3) * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G) :
    Small (ks.length + 3) s (ks.map (g.getD · 0) ++ [g.getD ra 0, g.getD rb 0]) ∧
      P.Runs w W G (loadsStmt 0 (ks ++ [ra, rb])) (write g pl t, []) n
        (write g pl t, ks.map (g.getD · 0) ++ [g.getD ra 0, g.getD rb 0]) := by
  have s0 : Small L s (write g pl t) := hgs.write hpl ht
  have hV : (encNat (2 ^ s - 1)).length ≤ s := length_encNat_le_of_lt_two_pow (by omega)
  refine ⟨⟨by simp, ?_⟩, ?_⟩
  · simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    rintro v (⟨j, -, rfl⟩ | rfl | rfl)
    exacts [hgs.getD_lt _, hgs.getD_lt _, hgs.getD_lt _]
  have := runs_loadsStmt (P := P) (w := w) (W := W) (n := n) (V := 2 ^ s - 1)
    (s0.width_le.trans hG) (ks ++ [ra, rb]) [] (by simp)
    (fun j _ => by have := s0.getD_lt j; omega) ((Nat.mul_le_mul (by simp) (by omega)).trans hW)
  have e : ([] : List ℕ) ++ (ks ++ [ra, rb]).map ((write g pl t).getD · 0) =
      ks.map (g.getD · 0) ++ [g.getD ra 0, g.getD rb 0] := by
    simp only [List.nil_append, List.map_append, List.map_cons, List.map_nil,
      getD_write_ne hra, getD_write_ne hrb]
    exact congrArg (· ++ _) (List.map_congr_left fun j hj => getD_write_ne fun h => hks (h ▸ hj))
  rwa [e, List.length_nil] at this

/-- **Restoring stores**: the stores of `withPrimsBody` put back the values of `g` that the local
registers `r` saved into the registers of the entries of `l`, which writes of the values `v e`
changed. -/
private theorem runs_restoreStores {g r : List ℕ} {l : List (ℕ × ℕ)} {v : ℕ × ℕ → ℕ}
    {pl t L s n : ℕ} (hgs : Small L s g) (hpl : pl < L)
    (ht : t < 2 ^ s) (hr : Small (l.length + 3) s r)
    (hrg : ∀ i (h : i < l.length), r.getD i 0 = g.getD l[i].1 0)
    (hl : ∀ e ∈ l, e.1 < g.length ∧ v e < 2 ^ s) (hrpl : ∀ e ∈ l, e.1 ≠ pl)
    (hW : (l.length + 3) * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G) :
    P.Runs w W G (storesStmt (l.mapIdx fun i e => (e.1, Expr.reg i)))
      (write (writes g (l.map fun e => (e.1, v e))) pl t, r) n (write g pl t, r) := by
  have hX : (l.mapIdx fun i e => (e.1, Expr.reg i)).map
      (fun p => (p.1, p.2.eval r)) = l.map fun e => (e.1, g.getD e.1 0) := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp only [List.length_map] at h₂
    simp [hrg i h₂]
  have hsF : Small L s (write (writes g (l.map fun e => (e.1, v e))) pl t) := by
    refine ⟨?_, forall_mem_write (forall_mem_writes (Nat.two_pow_pos s) hgs.2 ?_)
      (Nat.two_pow_pos s) ht⟩
    · rw [length_write, length_writes (by simpa using fun e he => (hl e he).1)]
      exact max_le hgs.1 hpl
    · simpa using fun e he => (hl e he).2
  have r₅ := runs_storesStmt (P := P) (w := w) (n := n) (Base := Small L s) (hr.width_le.trans hW)
    (fun _ h => h.width_le.trans hG) (l.mapIdx fun i e => (e.1, Expr.reg i)) _ hsF
      fun g' hg' q hq => by
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hq
      simp only [Expr.eval_reg]
      exact hg'.write ((hl _ (List.getElem_mem hi)).1.trans_le hgs.1) (hr.getD_lt _)
  rwa [hX, writes_write_comm (by simpa using fun k he => hrpl (pl, k) he rfl), writes_restore
    (by simpa using fun e he => (hl e he).1) (by simp) (by simp)] at r₅

/-- **A call with global registers set by primitives** answers the digits `x` of `q` at the
global registers with each register `r` of an entry `(r, k)` of `l` set to the value of the
primitive `k` on the values of the global registers `ra`, `rb`. The registers `r` are among the
global registers, which have at most `L` entries below `2 ^ s`, and so are the set values. -/
theorem withPrimsBody_digitProc {p ra rb q pl J D b L s : ℕ} {Ok Ok' : List ℕ → Prop}
    {x : List ℕ → ℕ → Dig} {l : List (ℕ × ℕ)} (hp : P.body p = withPrimsBody l ra rb q)
    (hq : DigitProc P w W G pl q Ok' (fun g t => (x g t).val) J D b)
    (hOk : ∀ g, Ok g → Ok' (writes g
      (l.map fun e => (e.1, (P.prim e.2).f ([g.getD ra 0, g.getD rb 0], w)))))
    (hg : ∀ g, Ok g → Small L s g ∧
      ∀ e ∈ l, e.1 < g.length ∧ (P.prim e.2).f ([g.getD ra 0, g.getD rb 0], w) < 2 ^ s)
    (hrpl : ∀ e ∈ l, e.1 ≠ pl) (hra : ra ≠ pl) (hrb : rb ≠ pl) (hpl : pl < L) (hJ : J < 2 ^ s)
    (hs : 16 ≤ 2 ^ s) (hW : (l.length + 3) * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G) :
    DigitProc P w W G pl p Ok (fun g t => (x (writes g
      (l.map fun e => (e.1, (P.prim e.2).f ([g.getD ra 0, g.getD rb 0], w)))) t).val)
      J D (b + (l.length + 3) * (2 * s + 1) + 1) := by
  intro g hOkg t ht _ rfl
  rw [hp, withPrimsBody]
  obtain ⟨hgs, hl⟩ := hg g hOkg
  set k := l.length
  set a := g.getD ra 0
  set c := g.getD rb 0
  set F := writes g (l.map fun e => (e.1, (P.prim e.2).f ([a, c], w)))
  have htJ : t < 2 ^ s := by omega
  have hG0 := (hgs.write hpl htJ).width_le.trans hG
  set n := D * t + (b + (k + 3) * (2 * s + 1) + 1)
  obtain ⟨hr₀, r₁⟩ := runs_saveLoads (P := P) (w := w) (n := n) (ks := l.map Prod.fst)
    (ra := ra) (rb := rb) hgs hpl htJ (by simpa using fun k he => hrpl (pl, k) he rfl)
    hra hrb (by simpa using hW) hG
  set r₀ := (l.map Prod.fst).map (g.getD · 0) ++ [a, c]
  have hlen₀ : r₀.length = k + 2 := by simp [r₀, k]
  simp only [List.length_map] at hr₀
  have hr₁ : Small (k + 3) s (write r₀ (k + 2) 0) := hr₀.write (by omega) (by omega)
  have hab : (write r₀ (k + 2) 0).getD k 0 = a ∧ (write r₀ (k + 2) 0).getD (k + 1) 0 = c := by
    rw [getD_write_ne (show k ≠ k + 2 by omega), getD_write_ne (show k + 1 ≠ k + 2 by omega)]
    simp [r₀, List.getD_eq_getElem?_getD, k]
  obtain ⟨v, hv, r₂⟩ := runs_primStoresStmt (P := P) (w := w) (n := n) hW hG (t := k + 2)
    (ia := k) (ib := k + 1) (by omega) (by omega) l _ _ (hgs.write hpl htJ) hr₁
    (by rw [length_write]; omega) fun e he => by
      rw [hab.1, hab.2]
      exact ⟨(hl e he).1.trans_le hgs.1, (hl e he).2⟩
  rw [hab.1, hab.2, writes_write_comm (by
    simpa using fun k he => hrpl (pl, k) he rfl), write_write] at r₂
  have hcd : code (x F t).val < 2 ^ s := code_lt_two_pow (abs_le.2 (x F t).property) hs
  have hr₂ : Small (k + 3) s (write r₀ (k + 2) v) := hr₀.write (by omega) hv
  have hr₃ : Small (k + 3) s (write r₀ (k + 2) (code (x F t).val)) := hr₀.write (by omega) hcd
  have r₃ := hq.runs_call (n := n) (hOk g hOkg) ht (i := k + 2) (hr₂.width_le.trans hW)
    (by rw [write_write]; exact hr₃.width_le.trans hW) (by have := hr₂.width_le; omega)
  rw [write_write] at r₃
  have r₅ := runs_restoreStores (P := P) (w := w) (n := n)
    (v := fun e => (P.prim e.2).f ([a, c], w)) hgs hpl htJ hr₃ (fun i h => by
      rw [getD_write_ne (show i ≠ k + 2 by omega)]
      simp [r₀, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
        List.getElem?_append_left (show i < (l.map _).length by simpa using h)]) hl hrpl hW hG
  refine ⟨_, .seq r₁ <| .seq (.assign (fits_of_small hW hG0 hr₀) (fits_of_small hW hG0 hr₁)) <|
    .seq r₂ <| .seq r₃ <| .seq r₅ <| .assign (fits_of_small hW hG0 hr₃)
      (fits_of_small hW hG0 (hr₃.write (by omega) (hr₃.getD_lt _))), rfl, ?_⟩
  simp [getD_write_self, F, a, c]

end Turing.CounterProgram.WithCalls.Digits
