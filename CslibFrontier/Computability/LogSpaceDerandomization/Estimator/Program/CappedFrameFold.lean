/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentStep
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Globals

/-!
# The frame of the row of a node

The frame procedure of the capped descent writes the frame of the row of the held node to the
frame registers: the frame of the root row of the context (`rootFrameBody`), then one record step
per record of the node, from the outermost one (`frameStepBody`). This file does the fold over
the records. It reads the code and the term of each record from the packing of the node
(`nth_pk_records`), writes the term and `2 ^ code` to two global registers, and calls the record
step. The frame is an abstract predicate `Fr` on the global registers, and the root frame and the
record step are procedures with contracts.

## Main definitions

* `recOff`: the position of the first record among the numbers of a node.
* `RecordStepCall`: the contract of the record step procedure.
* `recordBody`: one record of the fold.
* `foldBody`: the fold over the records.
* `frameBody`: the frame procedure: the root frame, then the fold.

## Main results

* `nth_pk_records`: the code and the term of each record in the packing of a node.
* `recordBody_triple`: one record leads from the frame of a row to the frame of its child row.
* `foldBody_triple`: the fold leads from the frame of the root row to the frame of the row of the
  records.
* `frameBody_triple`: the frame procedure leads to the frame of the row of the held node.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits
open PositionDescent

attribute [-simp] List.getD_eq_getElem?_getD

/-! ### The records in the packing of a node -/

/-- The position of the first record among the numbers of a node with the tag `t`: `4` for an
arrival, `1` for a done node, `3` otherwise. -/
def recOff (t : ℕ) : ℕ := 3 + (1 - ((t - 3) + (3 - t))) - 2 * (1 - ((t - 4) + (4 - t)))

/-- `recOff` of the value of the expression `t`, as an expression. -/
def recOffExpr (t : Expr) : Expr :=
  .sub (.add (.const 3) (.sub (.const 1) (.add (.sub t (.const 3)) (.sub (.const 3) t))))
    (.mul (.const 2) (.sub (.const 1) (.add (.sub t (.const 4)) (.sub (.const 4) t))))

/-- The number `j` of an encoded list, `0` past its end. -/
private theorem nth_enc_getD (j : ℕ) (l : List ℕ) : Nums.nth j (Nums.enc l) = l.getD j 0 := by
  by_cases h : j < l.length
  · simp [Nums.nth_enc j l h, List.getD_eq_getElem?_getD, h]
  · rw [Nums.nth, Nums.drop_enc, List.drop_eq_nil_of_le (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show l.length ≤ j by omega),
      Option.getD_none, Nums.enc_eq_zero.mpr rfl]
    rw [Nums.hd]
    simp

/-- The code and the term of record `j` are the numbers `3 * j` and `3 * j + 1` of the records. -/
private theorem recNums_getD : ∀ {rs : List Record} {j : ℕ} (h : j < rs.length),
    (recNums rs).getD (3 * j) 0 = rs[j].code ∧ (recNums rs).getD (3 * j + 1) 0 = rs[j].term
  | r :: rs, 0, _ => ⟨rfl, rfl⟩
  | r :: rs, j + 1, h => by
    have := recNums_getD (rs := rs) (j := j) (Nat.lt_of_succ_lt_succ (by simpa using h))
    simpa [recNums, show 3 * (j + 1) = 3 * j + 3 by ring, List.getD_cons_succ] using this

variable {ρ σ : Type} {D : PositionDescent ρ σ} {root : ρ}

/-- **The records in the packing of a node**: in the numbers of a node (the packing divided by
`2 * B * B * B`), the code and the term of record `j` follow the offset of the tag. -/
theorem nth_pk_records {B : ℕ} (hB : 7 ≤ B) {k : Node} {j : ℕ} (hj : j < k.records.length) :
    let E := D.pk root B k / (2 * B * B * B)
    Nums.nth (recOff (Nums.nth 0 E) + 3 * j) E = k.records[j].code ∧
      Nums.nth (recOff (Nums.nth 0 E) + 3 * j + 1) E = k.records[j].term := by
  intro E
  have hk : ∀ i, k ≠ .start i := by
    rintro i rfl
    simp [Node.records] at hj
  have hE : E = Nums.enc k.nums := (pk_mod_div hB hk).2
  rw [hE, nth_enc_getD, nth_enc_getD, nth_enc_getD]
  obtain ⟨h₁, h₂⟩ := recNums_getD hj
  cases k with
  | start i => exact absurd rfl (hk i)
  | arrived rs r =>
    simp only [Node.nums, Node.records] at h₁ h₂ ⊢
    simp only [List.getD_cons_zero, show recOff 3 = 4 from rfl,
      show 4 + 3 * j = 3 * j + 4 by ring, show 3 * j + 4 + 1 = 3 * j + 1 + 4 by ring,
      List.getD_cons_succ]
    exact ⟨h₁, h₂⟩
  | done rs =>
    simp only [Node.nums, Node.records] at h₁ h₂ ⊢
    simp only [List.getD_cons_zero, show recOff 4 = 1 from rfl,
      show 1 + 3 * j = 3 * j + 1 by ring,
      List.getD_cons_succ]
    exact ⟨h₁, h₂⟩
  | _ =>
    simp only [Node.nums, Node.records] at h₁ h₂ ⊢
    simp only [List.getD_cons_zero, show recOff 1 = 3 from rfl, show recOff 2 = 3 from rfl,
      show recOff 5 = 3 from rfl, show 3 + 3 * j = 3 * j + 3 by ring,
      show 3 * j + 3 + 1 = 3 * j + 1 + 3 by ring, List.getD_cons_succ]
    exact ⟨h₁, h₂⟩

/-! ### The arguments of one record -/

/-- Read the record before the counter in the local register `0` (the numbers of the node in `2`,
the offset of its records in `3`), and write its term to the global register `idxR` and
`2 ^ code` to `slR`. The local registers `4`–`6` are scratch. -/
def recordArgsBody (nth idxR slR : ℕ) : Stmt :=
  .seq (.assign 0 (.sub (.reg 0) (.const 1)))
  (.seq (.prim 4 nth [.add (.reg 3) (.mul (.const 3) (.reg 0)), .reg 2])
  (.seq (.prim 5 nth [.add (.add (.reg 3) (.mul (.const 3) (.reg 0))) (.const 1), .reg 2])
  (.seq (.store idxR (.reg 5))
  (.seq (.assign 5 (.const 1))
  (.seq (iterStmt 5 6 (.reg 4) (.mul (.reg 5) (.const 2)))
  (.store slR (.reg 5)))))))

variable {Q : WithCalls} {w : List Bool} {W G n L s : ℕ}

/-- **The arguments of one record** are written: the term to `idxR` and `2 ^ code` to `slR`. -/
private theorem recordArgsBody_triple {nth idxR slR j E off code term : ℕ}
    (hnth : PrimComputes Q nth Nums.nth) (hW : 8 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G)
    {g r : List ℕ} (hg : Small L s g) (hr : Small 8 s r) (hidx : idxR < L) (hsl : slR < L)
    (h0 : r.getD 0 0 = j + 1) (h2 : r.getD 2 0 = E) (h3 : r.getD 3 0 = off)
    (hc : Nums.nth (off + 3 * j) E = code) (ht : Nums.nth (off + 3 * j + 1) E = term)
    (hcs : code < s) :
    Q.Triple w W G n (· = (g, r)) (recordArgsBody nth idxR slR) fun y =>
      y.1 = write (write g idxR term) slR (2 ^ code) ∧ y.2.getD 0 0 = j ∧ y.2.getD 2 0 = E ∧
        y.2.getD 3 0 = off ∧ Small 8 s y.2 := by
  have hE : E < 2 ^ s := h2 ▸ hr.getD_lt 2
  have hcE : code < 2 ^ s := hc ▸ (Nums.nth_le _ _).trans_lt hE
  have htE : term < 2 ^ s := ht ▸ (Nums.nth_le _ _).trans_lt hE
  have hp : 2 ^ code < 2 ^ s := Nat.pow_lt_pow_right (by norm_num) hcs
  have hw := hg.width_le.trans hG
  have hj : j + 1 < 2 ^ s := h0 ▸ hr.getD_lt 0
  have hg₁ : Small L s (write g idxR term) := hg.write hidx htE
  have hg₂ : Small L s (write (write g idxR term) slR (2 ^ code)) := hg₁.write hsl hp
  refine Triple.assign_seq_of_small hW hw hr (i := 0) (by omega)
    (by simpa only [Expr.eval_sub, Expr.eval_reg, Expr.eval_const, h0] using
      (Nat.sub_le _ 1).trans_lt hj) fun hr₁ => ?_
  simp only [Expr.eval_sub, Expr.eval_reg, Expr.eval_const, h0, Nat.add_sub_cancel] at hr₁ ⊢
  have e₂ : (Q.prim nth).f ([Expr.add (.reg 3) (.mul (.const 3) (.reg 0)), .reg 2].map
      (·.eval (write r 0 j)), w) = code := by
    simp [hnth, getD_write_ne, getD_write_self, h2, h3, hc, List.getD_cons_zero,
      List.getD_cons_succ]
  refine Triple.prim_seq_of_small hW hw hr₁ (i := 4) (by omega) (e₂ ▸ hcE) fun hr₂ => ?_
  rw [e₂] at hr₂ ⊢
  have e₃ : (Q.prim nth).f ([Expr.add (.add (.reg 3) (.mul (.const 3) (.reg 0))) (.const 1),
      .reg 2].map (·.eval (write (write r 0 j) 4 code)), w) = term := by
    simp [hnth, getD_write_ne, getD_write_self, h2, h3, ht, List.getD_cons_zero,
      List.getD_cons_succ]
  refine Triple.prim_seq_of_small hW hw hr₂ (i := 5) (by omega) (e₃ ▸ htE) fun hr₃ => ?_
  rw [e₃] at hr₃ ⊢
  refine Triple.store_seq_of_small hW hw (by simpa [getD_write_self] using hg₁.width_le.trans hG)
    hr₃ ?_
  simp only [Expr.eval_reg, getD_write_self]
  set r₃ := write (write (write r 0 j) 4 code) 5 term
  have hw₁ := hg₁.width_le.trans hG
  refine Triple.assign_seq_of_small hW hw₁ hr₃ (i := 5) (by omega)
    (by simpa using Nat.one_lt_two_pow (n := s) (by omega)) fun hr₄ => ?_
  simp only [Expr.eval_const] at hr₄ ⊢
  have hφ : ∀ k, (fun x => x * 2)^[k] 1 = 2 ^ k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ]
  have hsm : ∀ k ≤ code, ∀ k' ≤ code, Small 8 s (write (write (write r₃ 5 1) 6 k) 5 (2 ^ k')) :=
    fun k hk k' hk' => (hr₄.write (by omega) (by omega)).write (by omega)
      ((Nat.pow_le_pow_right (by norm_num) hk').trans_lt hp)
  have hit := runs_iterStmt (P := Q) (w := w) (W := W) (G := G) (n := n) (g := write g idxR term)
    (i := 5) (c := 6) (b := .reg 4) (f := .mul (.reg 5) (.const 2)) (φ := fun x => x * 2)
    (m := code) (r := write r₃ 5 1) (by omega) ((length_write _ 5 1).symm ▸ by omega)
    (fun k x => by simp [getD_write_ne, getD_write_self, r₃])
    (fun k x => by simp [getD_write_self]) (fits_of_small hW hw₁ hr₄)
    fun k hk k' hk' => fits_of_small hW hw₁ (by simpa [getD_write_self, hφ] using hsm k hk k' hk')
  rw [getD_write_self, hφ] at hit
  refine Triple.seq (fun x h => ⟨_, h ▸ hit, rfl⟩) (Triple.store fun g' r' h => ?_)
  cases h
  have hs := hsm code le_rfl code le_rfl
  refine ⟨fits_of_small hW hw₁ hs, ?_, ?_, ?_, ?_, ?_, hs⟩
  · simpa [getD_write_self] using fits_of_small hW (hg₂.width_le.trans hG) hs
  · simp [getD_write_self]
  all_goals simp [getD_write_ne, getD_write_self, r₃, h2, h3]

/-! ### One record of the fold -/

variable (Q w W G D) in
/-- **The contract of the record step** `sp` (met by `frameStepBody`): from registers that hold
the frame `Fr c` of a row `c`, with the term `e` of a record in `idxR` and `2 ^ ℓ` for its code `ℓ`
in `slR`, it leads to registers that hold the frame of the child row once `idxR` and `slR` are
cleared, within the budget `msp`. -/
def RecordStepCall (S : Spec) (Fr : ρ → List ℕ → Prop) (L s idxR slR sp msp : ℕ) : Prop :=
  ∀ c c' ℓ e q l g, D.line c ℓ e = some l → l.child = some (c', q) → Fr c g → Small L s g →
    Small L s (write (write g idxR e) slR (2 ^ ℓ)) →
    S.Call Q w W G sp (write (write g idxR e) slR (2 ^ ℓ)) [] msp fun g' v =>
      Fr c' (write (write g' idxR 0) slR 0) ∧ Small L s g' ∧ v < 2 ^ s

/-- **One record of the fold**: write its arguments (`recordArgsBody`), call the record step `sp`
into the local register `7`, and clear `idxR` and `slR`. -/
def recordBody (nth idxR slR sp : ℕ) : Stmt :=
  .seq (recordArgsBody nth idxR slR) (.seq (.call 7 sp [])
    (.seq (.store idxR (.const 0)) (.store slR (.const 0))))

/-- **One record of the fold** leads from the frame of the row `c` to the frame of the child row
`c'` of the line of the record, and counts the local register `0` down. -/
theorem recordBody_triple {S : Spec} {Fr : ρ → List ℕ → Prop} {nth idxR slR sp msp j E off : ℕ}
    (hnth : PrimComputes Q nth Nums.nth) (hW : 8 * (2 * s + 1) ≤ W)
    (hn : 8 * (2 * s + 1) + 1 + msp ≤ n) (hG : L * (2 * s + 1) ≤ G) (hidx : idxR < L)
    (hsl : slR < L) (hsp : RecordStepCall D Q w W G S Fr L s idxR slR sp msp)
    {c c' : ρ} {ℓ e q : ℕ} {l : DescentLine ρ σ} (hl : D.line c ℓ e = some l)
    (hq : l.child = some (c', q)) {g r : List ℕ} (hf : Fr c g) (hg : Small L s g)
    (hr : Small 8 s r) (h0 : r.getD 0 0 = j + 1) (h2 : r.getD 2 0 = E) (h3 : r.getD 3 0 = off)
    (hc : Nums.nth (off + 3 * j) E = ℓ) (ht : Nums.nth (off + 3 * j + 1) E = e) (hcs : ℓ < s) :
    Q.Triple w W G n (· = (g, r)) (recordBody nth idxR slR sp) fun y =>
      Fr c' y.1 ∧ Small L s y.1 ∧ y.2.getD 0 0 = j ∧ y.2.getD 2 0 = E ∧ y.2.getD 3 0 = off ∧
        Small 8 s y.2 := by
  have hg₂ : Small L s (write (write g idxR e) slR (2 ^ ℓ)) :=
    (hg.write hidx (ht ▸ (Nums.nth_le _ _).trans_lt (h2 ▸ hr.getD_lt 2))).write hsl
      (Nat.pow_lt_pow_right (by norm_num) hcs)
  refine Triple.seq (recordArgsBody_triple hnth hW hG hg hr hidx hsl h0 h2 h3 hc ht hcs)
    (fun x hx => ?_)
  obtain ⟨g₁, r₁⟩ := x
  obtain ⟨rfl, h0', h2', h3', hr₁⟩ := hx
  obtain ⟨hS, hpre, hneed, hQ⟩ := hsp c c' ℓ e q l g hl hq hf hg hg₂
  refine Triple.call_seq_of_small (i := 7) hW hS hpre (hg₂.width_le.trans hG) hr₁
    (List.map_nil (f := fun e : Expr => e.eval r₁) ▸ by omega) (by omega) (fun g' v hp => ?_) _ rfl
  obtain ⟨hf', hg', hv⟩ := hQ g' v hp
  refine ⟨hg'.width_le.trans hG, hv, fun hr₂ => ?_⟩
  have hg₃ := hg'.write hidx (Nat.two_pow_pos s)
  refine Triple.store_seq_of_small hW (hg'.width_le.trans hG) (hg₃.width_le.trans hG) hr₂
    (Triple.store fun g'' r'' h => ?_)
  cases h
  have hg₄ := hg₃.write hsl (Nat.two_pow_pos s)
  refine ⟨fits_of_small hW (hg₃.width_le.trans hG) hr₂, fits_of_small hW (hg₄.width_le.trans hG)
    hr₂, hf', hg₄, ?_, ?_, ?_, hr₂⟩ <;> simp [getD_write_ne, h0', h2', h3']

/-- The rows of the suffixes of a list of records with a row exist. -/
private theorem row_drop_some {rs : List Record} {c₀ : ρ} (h : D.row root rs = some c₀) :
    ∀ j, ∃ c, D.row root (rs.drop j) = some c
  | 0 => ⟨c₀, h⟩
  | j + 1 => by
    obtain ⟨c, hc⟩ := row_drop_some h j
    by_cases hj : j < rs.length
    · rw [List.drop_eq_getElem_cons hj, row_cons_eq_some] at hc
      obtain ⟨l, hl, -⟩ := hc
      simp only [lineAt, Option.bind_eq_some_iff] at hl
      obtain ⟨c'', hc'', -⟩ := hl
      exact ⟨c'', hc''⟩
    · rw [List.drop_eq_nil_of_le (by omega)] at hc ⊢
      exact ⟨c, hc⟩

/-! ### The fold over the records -/

/-- **The fold over the records**: one record step (`recordBody`) per record, counting the local
register `0` down to `0`. -/
def foldBody (nth idxR slR sp : ℕ) : Stmt :=
  .loop (.const 0) (.reg 0) (recordBody nth idxR slR sp)

/-- **The fold over the records** of a list `rs` with a row `c₀`, which the local registers `2`
and `3` give by `nth` (`hrec`), leads from the frame of the root row to the frame of `c₀`. -/
theorem foldBody_triple {S : Spec} {Fr : ρ → List ℕ → Prop} {nth idxR slR sp msp E off : ℕ}
    (hnth : PrimComputes Q nth Nums.nth) (hW : 8 * (2 * s + 1) ≤ W)
    (hn : 8 * (2 * s + 1) + 1 + msp ≤ n) (hG : L * (2 * s + 1) ≤ G) (hidx : idxR < L)
    (hsl : slR < L) (hsp : RecordStepCall D Q w W G S Fr L s idxR slR sp msp)
    {rs : List Record} {c₀ : ρ} (hrow : D.row root rs = some c₀)
    (hrec : ∀ j (hj : j < rs.length),
      Nums.nth (off + 3 * j) E = rs[j].code ∧ Nums.nth (off + 3 * j + 1) E = rs[j].term)
    (hcode : ∀ r ∈ rs, r.code < s) {g r : List ℕ} (hf : Fr root g) (hg : Small L s g)
    (hr : Small 8 s r) (h0 : r.getD 0 0 = rs.length) (h2 : r.getD 2 0 = E)
    (h3 : r.getD 3 0 = off) :
    Q.Triple w W G n (· = (g, r)) (foldBody nth idxR slR sp) fun y =>
      Fr c₀ y.1 ∧ Small L s y.1 ∧ Small 8 s y.2 := by
  let I : List ℕ × List ℕ → Prop := fun x => ∃ j ≤ rs.length, ∃ c,
    D.row root (rs.drop j) = some c ∧ Fr c x.1 ∧ Small L s x.1 ∧ x.2.getD 0 0 = j ∧
      x.2.getD 2 0 = E ∧ x.2.getD 3 0 = off ∧ Small 8 s x.2
  refine (Triple.loop (I := I) (fun x => x.2.getD 0 0)
    (fun x ⟨_, _, _, _, _, hg, _, _, _, hr⟩ _ => fits_of_small hW (hg.width_le.trans hG) hr)
    fun k x ⟨⟨j, hj, c, hc, hf, hg, h0, h2, h3, hr⟩, hlt, hk⟩ => ?_).conseq
    (fun x hx => ⟨rs.length, le_rfl, root, by simp [row], hx ▸ ⟨hf, hg, h0, h2, h3, hr⟩⟩)
    fun x ⟨⟨j, _, c, hc, hf, hg, h0, _, _, hr⟩, hge⟩ => ?_
  · simp only [Expr.eval_const, Expr.eval_reg] at hlt
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.mpr (h0 ▸ hlt)
    have hj' : j < rs.length := by omega
    obtain ⟨c', hc'⟩ := row_drop_some hrow j
    rw [List.drop_eq_getElem_cons hj', row_cons_eq_some] at hc'
    obtain ⟨l, hl, q, hq⟩ := hc'
    simp only [lineAt, hc, Option.bind_some] at hl
    obtain ⟨g, r⟩ := x
    obtain ⟨y, hy, hf', hg', h0', h2', h3', hr'⟩ := recordBody_triple hnth hW hn hG hidx hsl hsp
      hl hq hf hg hr h0 h2 h3 (hrec j hj').1 (hrec j hj').2 (hcode _ (List.getElem_mem hj'))
      _ rfl
    refine ⟨y, hy, ⟨j, by omega, c', ?_, hf', hg', h0', h2', h3', hr'⟩, h0' ▸ by omega⟩
    rw [List.drop_eq_getElem_cons hj', row_cons_eq_some]
    exact ⟨l, by simp [lineAt, hc, hl], q, hq⟩
  · obtain rfl : j = 0 := by
      simp only [Expr.eval_const, Expr.eval_reg] at hge
      omega
    rw [List.drop_zero, hrow, Option.some_inj] at hc
    exact ⟨hc ▸ hf, hg, hr⟩

/-! ### The frame procedure -/

/-- **The frame of the row of the held node**, on the argument `[m]` (the number of records):
write the frame of the root row (procedure `fr`), read the numbers `E` of the packing in the node
register `nd` and the offset of the records into the local registers `2` and `3`, and fold over
the records (`foldBody`). -/
def frameBody (fr nd nth idxR slR sp B : ℕ) : Stmt :=
  .seq (.call 7 fr []) (.seq (.load 1 nd) (.seq (.assign 2 (.div (.reg 1) (.const (2 * B * B * B))))
    (.seq (.prim 3 nth [.const 0, .reg 2]) (.seq (.assign 3 (recOffExpr (.reg 3)))
      (foldBody nth idxR slR sp)))))

/-- **The frame procedure** leads to the frame of the row `c₀` of the records of the node `k` in
the node register, if the root frame procedure `fr` leads to the frame of the root row and keeps
the node register. -/
theorem frameBody_triple {S : Spec} {Fr : ρ → List ℕ → Prop}
    {fr nd nth idxR slR sp mfr msp B : ℕ} (hB : 7 ≤ B) (hs : 3 ≤ s)
    (hnth : PrimComputes Q nth Nums.nth) (hW : 8 * (2 * s + 1) ≤ W)
    (hn : 8 * (2 * s + 1) + 1 + max mfr msp ≤ n) (hG : L * (2 * s + 1) ≤ G) (hidx : idxR < L)
    (hsl : slR < L) (hsp : RecordStepCall D Q w W G S Fr L s idxR slR sp msp) {g : List ℕ}
    (hfr : S.Call Q w W G fr g [] mfr fun g' v =>
      Fr root g' ∧ Small L s g' ∧ g'.getD nd 0 = g.getD nd 0 ∧ v < 2 ^ s)
    {k : Node} (hk : g.getD nd 0 = D.pk root B k) {c₀ : ρ} (hrow : D.row root k.records = some c₀)
    (hcode : ∀ r ∈ k.records, r.code < s) :
    Q.Triple w W G n (· = (g, [k.records.length])) (frameBody fr nd nth idxR slR sp B) fun y =>
      Fr c₀ y.1 ∧ Small L s y.1 ∧ Small 8 s y.2 := by
  obtain ⟨hS, hpre, hneed, hQ⟩ := hfr
  obtain ⟨⟨g₀, r₀⟩, hrun, hp⟩ := hS hpre _ rfl
  obtain ⟨-, hg₀, hnd₀, -⟩ := hQ g₀ _ hp
  have hpk : D.pk root B k < 2 ^ s := hk ▸ hnd₀ ▸ hg₀.getD_lt nd
  have hm : k.records.length < 2 ^ s := by
    by_cases hst : ∃ j, k = .start j
    · obtain ⟨j, rfl⟩ := hst
      exact Nat.two_pow_pos s
    · push Not at hst
      refine lt_of_le_of_lt ((?_ : _ ≤ k.nums.length).trans (Nums.length_le_enc _))
        ((enc_le_pk hB hst).trans_lt hpk)
      cases k <;> simp [Node.records, Node.nums, length_recNums] <;> omega
  have hr : Small 8 s [k.records.length] := ⟨by simp, by simpa using hm⟩
  refine Triple.call_seq_of_small (i := 7) hW hS hpre hrun.fits_start.1 hr
    (by
      rw [List.map_nil]
      omega) (by omega) fun g' v hp => ?_
  obtain ⟨hf, hg', hnd, hv⟩ := hQ g' v hp
  have hw := hg'.width_le.trans hG
  refine ⟨hw, hv, fun hr₁ => ?_⟩
  refine Triple.load_seq_of_small (i := 1) hW hw hr₁ (by omega) (hg'.getD_lt nd) fun hr₂ => ?_
  rw [hnd, hk] at hr₂ ⊢
  set E := D.pk root B k / (2 * B * B * B)
  have hE : E < 2 ^ s := (Nat.div_le_self _ _).trans_lt (hk ▸ hnd ▸ hg'.getD_lt nd)
  refine Triple.assign_seq_of_small (i := 2) hW hw hr₂ (by omega)
    (by simpa [getD_write_self] using hE) fun hr₃ => ?_
  simp only [Expr.eval_div, Expr.eval_reg, Expr.eval_const, getD_write_self] at hr₃ ⊢
  have e₃ : (Q.prim nth).f ([Expr.const 0, .reg 2].map
      (·.eval (write (write (write [k.records.length] 7 v) 1 (D.pk root B k)) 2 E)), w) =
      Nums.nth 0 E := by
    simp [hnth, getD_write_self, List.getD_cons_zero, List.getD_cons_succ]
  refine Triple.prim_seq_of_small (i := 3) hW hw hr₃ (by omega)
    (e₃ ▸ (Nums.nth_le _ _).trans_lt hE) fun hr₄ => ?_
  rw [e₃] at hr₄ ⊢
  have e₄ : (recOffExpr (.reg 3)).eval (write (write (write (write [k.records.length] 7 v) 1
      (D.pk root B k)) 2 E) 3 (Nums.nth 0 E)) = recOff (Nums.nth 0 E) := by
    simp [recOffExpr, recOff, getD_write_self]
  have hoff : recOff (Nums.nth 0 E) < 2 ^ s :=
    (show recOff (Nums.nth 0 E) < 2 ^ 3 by
      unfold recOff
      omega).trans_le
      (Nat.pow_le_pow_right (by norm_num) hs)
  refine Triple.assign_seq_of_small (i := 3) hW hw hr₄ (by omega) (e₄ ▸ hoff) fun hr₅ => ?_
  rw [e₄]
  refine foldBody_triple (E := E) (off := recOff (Nums.nth 0 E)) hnth hW (by omega) hG hidx hsl
    hsp hrow (fun j hj => nth_pk_records (D := D) (root := root) hB hj) hcode hf hg' hr₅ ?_ ?_
    ?_ <;>
    simp [E, getD_write_ne, getD_write_self, List.getD_cons_zero]

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
