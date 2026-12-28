/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.EditDistance.Basic
public import CslibFrontier.Algorithms.Lean.EditDistance.Unit
import CslibFrontier.Foundations.Data.List.Factors
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.MinMax

/-!
# Metric properties of Levenshtein edit distance and pattern matching distance

Establishes the metric properties and structural monotonicity laws of unit-cost Levenshtein edit
distance (`Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit`), its characterization via
deletion-substitution scripts to a common target word, and the exact guard-padding reduction from
substring pattern matching distance to global edit distance:

* **Symbol-count and filter bounds**: symbol-count lower bounds (`count_sub_le_editDist_unit`)
  and 1-Lipschitz stability under `List.filter` (`editDist_unit_filter_le`), building on the
  shared metric and concatenation laws in `EditDistance.Basic` and `EditDistance.Unit`.
* **Common-target deletion-substitution characterization** (`IsDelSubScript`,
  `isLeast_delSub_common_target`): `editDist Costs.unit x y` equals the least total cost over all
  common target words `z` of transforming `x` to `z` and `y` to `z` using only deletions and
  substitutions (no insertions).
* **Pattern matching distance and fresh-guard reduction** (`patternDist`, `isLeast_patternDist`,
  `editDist_unit_guard_pad_eq_patternDist`): defines the minimum edit distance from a pattern `p`
  to all contiguous substrings (`List.IsInfix`) of a text `t`, and proves that flanking `p` on both
  sides with `|t|` copies of a fresh symbol `g ∉ t` satisfies
  `editDist Costs.unit (g^{|t|} ++ p ++ g^{|t|}) t = 2 * |t| + patternDist p t`.

## Main definitions

* `Cslib.Algorithms.Lean.EditDistance.IsDelSubScript`: predicate on `EditScript α`
  forbidding insertions.
* `Cslib.Algorithms.Lean.EditDistance.patternDist`: minimum unit-cost edit distance from a
  pattern word to all contiguous substrings of a text word.

## Main results

* `Cslib.Algorithms.Lean.EditDistance.count_sub_le_editDist_unit`
* `Cslib.Algorithms.Lean.EditDistance.editDist_unit_filter_le`
* `Cslib.Algorithms.Lean.EditDistance.isLeast_delSub_common_target`
* `Cslib.Algorithms.Lean.EditDistance.isLeast_patternDist`
* `Cslib.Algorithms.Lean.EditDistance.patternDist_eq_zero_iff`
* `Cslib.Algorithms.Lean.EditDistance.editDist_unit_guard_pad_eq_patternDist`
-/

public section

namespace Cslib.Algorithms.Lean.EditDistance

/-! ### 1. Metric and Lipschitz properties of unit-cost edit distance -/

private theorem count_src_sub_tgt_le_cost {α : Type*} [DecidableEq α] (c : α) (s : EditScript α) :
    (EditScript.src s).count c - (EditScript.tgt s).count c ≤ EditScript.cost Costs.unit s := by
  induction s with
  | nil => simp
  | cons op s ih =>
    rcases op with a | b | ⟨a, b⟩ <;>
      simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons,
        EditOp.src, EditOp.tgt, EditOp.cost, Costs.unit_del, Costs.unit_ins, Costs.unit_sub,
        List.singleton_append, List.nil_append, List.count_cons, beq_iff_eq]
    · split_ifs <;> omega
    · split_ifs <;> omega
    · by_cases hac : a = c <;> by_cases hbc : b = c <;> by_cases hab : a = b <;>
        subst_vars <;> simp_all <;> omega

/-- Difference in letter multiplicity is bounded by unit-cost edit distance. -/
theorem count_sub_le_editDist_unit {α : Type*} [DecidableEq α] (c : α) (x y : List α) :
    x.count c - y.count c ≤ editDist Costs.unit x y := by
  have h := count_src_sub_tgt_le_cost c (optScript Costs.unit x y)
  rwa [src_optScript, tgt_optScript, cost_optScript] at h

private def filterOp {α : Type*} (p : α → Bool) : EditOp α → EditScript α
  | .del a => if p a then [.del a] else []
  | .ins b => if p b then [.ins b] else []
  | .sub a b =>
    match p a, p b with
    | true, true => [.sub a b]
    | true, false => [.del a]
    | false, true => [.ins b]
    | false, false => []

private theorem filterOp_single {α : Type*} [DecidableEq α] (p : α → Bool) (op : EditOp α) :
    EditScript.src (filterOp p op) = op.src.filter p ∧
    EditScript.tgt (filterOp p op) = op.tgt.filter p ∧
    EditScript.cost Costs.unit (filterOp p op) ≤ op.cost Costs.unit := by
  rcases op with a | b | ⟨a, b⟩
  · cases hp : p a <;> simp [filterOp, hp, EditOp.src, EditOp.tgt, EditOp.cost]
  · cases hp : p b <;> simp [filterOp, hp, EditOp.src, EditOp.tgt, EditOp.cost]
  · cases hpa : p a <;> cases hpb : p b
    · simp [filterOp, hpa, hpb, EditOp.src, EditOp.tgt, EditOp.cost]
    · have hab : a ≠ b := by
        rintro rfl
        rw [hpa] at hpb
        cases hpb
      simp [filterOp, hpa, hpb, hab, EditOp.src, EditOp.tgt, EditOp.cost]
    · have hab : a ≠ b := by
        rintro rfl
        rw [hpa] at hpb
        cases hpb
      simp [filterOp, hpa, hpb, hab, EditOp.src, EditOp.tgt, EditOp.cost]
    · simp [filterOp, hpa, hpb, EditOp.src, EditOp.tgt, EditOp.cost]

private theorem filterOp_spec {α : Type*} [DecidableEq α] (p : α → Bool) :
    ∀ t : EditScript α,
      EditScript.src (t.flatMap (filterOp p)) = (EditScript.src t).filter p ∧
      EditScript.tgt (t.flatMap (filterOp p)) = (EditScript.tgt t).filter p ∧
      EditScript.cost Costs.unit (t.flatMap (filterOp p)) ≤ EditScript.cost Costs.unit t
  | [] => by simp
  | op :: t => by
    obtain ⟨s1, s2, s3⟩ := filterOp_single p op
    obtain ⟨ih1, ih2, ih3⟩ := filterOp_spec p t
    rw [List.flatMap_cons, EditScript.src_append, EditScript.tgt_append, EditScript.cost_append,
      EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons,
      List.filter_append, List.filter_append, s1, s2, ih1, ih2]
    exact ⟨rfl, rfl, Nat.add_le_add s3 ih3⟩

/-- Filtering by any Boolean predicate `p` does not increase unit-cost edit distance. -/
theorem editDist_unit_filter_le {α : Type*} [DecidableEq α] (p : α → Bool) (x y : List α) :
    editDist Costs.unit (x.filter p) (y.filter p) ≤ editDist Costs.unit x y := by
  obtain ⟨hsrc, htgt, hcost⟩ := filterOp_spec p (optScript Costs.unit x y)
  rw [src_optScript] at hsrc
  rw [tgt_optScript] at htgt
  rw [cost_optScript] at hcost
  let sf := (optScript Costs.unit x y).flatMap (filterOp p)
  calc editDist Costs.unit (x.filter p) (y.filter p)
      = editDist Costs.unit (EditScript.src sf) (EditScript.tgt sf) := by rw [hsrc, htgt]
    _ ≤ EditScript.cost Costs.unit sf := editDist_le_cost Costs.unit sf
    _ ≤ editDist Costs.unit x y := hcost

/-! ### 2. Common-target deletion-substitution characterization -/

/-- An edit script uses only deletions and substitutions (no insertions). -/
def IsDelSubScript {α : Type*} (s : EditScript α) : Prop :=
  ∀ op ∈ s, ∀ b : α, op ≠ .ins b

@[simp] private theorem isDelSubScript_nil {α : Type*} :
    IsDelSubScript ([] : EditScript α) :=
  fun _ h => nomatch h

private theorem isDelSubScript_cons {α : Type*} {op : EditOp α} {s : EditScript α} :
    IsDelSubScript (op :: s) ↔ (∀ b : α, op ≠ .ins b) ∧ IsDelSubScript s :=
  List.forall_mem_cons

private def midWord {α : Type*} : EditScript α → List α
  | [] => []
  | .del _ :: s => midWord s
  | .ins _ :: s => midWord s
  | .sub _ b :: s => b :: midWord s

private def leftDelSub {α : Type*} : EditScript α → EditScript α
  | [] => []
  | .del a :: s => .del a :: leftDelSub s
  | .ins _ :: s => leftDelSub s
  | .sub a b :: s => .sub a b :: leftDelSub s

private def rightDelSub {α : Type*} : EditScript α → EditScript α
  | [] => []
  | .del _ :: s => rightDelSub s
  | .ins b :: s => .del b :: rightDelSub s
  | .sub _ b :: s => .sub b b :: rightDelSub s

private theorem leftRightDelSub_spec {α : Type*} [DecidableEq α] :
    ∀ s : EditScript α,
      IsDelSubScript (leftDelSub s) ∧ IsDelSubScript (rightDelSub s) ∧
      EditScript.src (leftDelSub s) = EditScript.src s ∧
      EditScript.tgt (leftDelSub s) = midWord s ∧
      EditScript.src (rightDelSub s) = EditScript.tgt s ∧
      EditScript.tgt (rightDelSub s) = midWord s ∧
      EditScript.cost Costs.unit (leftDelSub s) + EditScript.cost Costs.unit (rightDelSub s) =
        EditScript.cost Costs.unit s
  | [] => by simp [leftDelSub, rightDelSub, midWord]
  | .del a :: s => by
    obtain ⟨hl, hr, hsl, htl, hsr, htr, hc⟩ := leftRightDelSub_spec s
    refine ⟨?_, hr, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [leftDelSub, isDelSubScript_cons]
      exact ⟨(fun _ h => nomatch h), hl⟩
    · simp [leftDelSub, EditOp.src, hsl]
    · simp [leftDelSub, midWord, EditOp.tgt, htl]
    · simp [rightDelSub, EditOp.tgt, hsr]
    · simp [rightDelSub, midWord, htr]
    · simp only [leftDelSub, rightDelSub, EditScript.cost_cons, EditOp.cost, Costs.unit_del]
      omega
  | .ins b :: s => by
    obtain ⟨hl, hr, hsl, htl, hsr, htr, hc⟩ := leftRightDelSub_spec s
    refine ⟨hl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [rightDelSub, isDelSubScript_cons]
      exact ⟨(fun _ h => nomatch h), hr⟩
    · simp [leftDelSub, EditOp.src, hsl]
    · simp [leftDelSub, midWord, htl]
    · simp [rightDelSub, EditOp.src, EditOp.tgt, hsr]
    · simp [rightDelSub, midWord, EditOp.tgt, htr]
    · simp only [leftDelSub, rightDelSub, EditScript.cost_cons, EditOp.cost,
        Costs.unit_del, Costs.unit_ins]
      omega
  | .sub a b :: s => by
    obtain ⟨hl, hr, hsl, htl, hsr, htr, hc⟩ := leftRightDelSub_spec s
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [leftDelSub, isDelSubScript_cons]
      exact ⟨(fun _ h => nomatch h), hl⟩
    · simp only [rightDelSub, isDelSubScript_cons]
      exact ⟨(fun _ h => nomatch h), hr⟩
    · simp [leftDelSub, EditOp.src, hsl]
    · simp [leftDelSub, midWord, EditOp.tgt, htl]
    · simp [rightDelSub, EditOp.src, EditOp.tgt, hsr]
    · simp [rightDelSub, midWord, EditOp.tgt, htr]
    · simp only [leftDelSub, rightDelSub, EditScript.cost_cons, EditOp.cost,
        Costs.unit_sub, ↓reduceIte, zero_add]
      omega

/-- Unit-cost edit distance equals the minimum over all common target words `z` of the combined cost
of deletion-substitution scripts transforming `x` to `z` and `y` to `z`. -/
theorem isLeast_delSub_common_target {α : Type*} [DecidableEq α] (x y : List α) :
    IsLeast
      {c : ℕ | ∃ (z : List α) (s₁ s₂ : EditScript α),
        IsDelSubScript s₁ ∧ IsDelSubScript s₂ ∧
        EditScript.src s₁ = x ∧ EditScript.tgt s₁ = z ∧
        EditScript.src s₂ = y ∧ EditScript.tgt s₂ = z ∧
        EditScript.cost Costs.unit s₁ + EditScript.cost Costs.unit s₂ = c}
      (editDist Costs.unit x y) := by
  refine ⟨?_, ?_⟩
  · set s := optScript Costs.unit x y
    obtain ⟨hl, hr, hsl, htl, hsr, htr, hc⟩ := leftRightDelSub_spec s
    exact ⟨midWord s, leftDelSub s, rightDelSub s, hl, hr,
      hsl.trans (src_optScript _ _ _), htl,
      hsr.trans (tgt_optScript _ _ _), htr,
      hc.trans (cost_optScript _ _ _)⟩
  · rintro c ⟨z, s₁, s₂, -, -, rfl, rfl, rfl, htz, rfl⟩
    have h₁ := editDist_le_cost (Costs.unit (α := α)) s₁
    have h₂ : editDist Costs.unit (EditScript.src s₂) (EditScript.tgt s₁) ≤
        EditScript.cost Costs.unit s₂ := htz ▸ editDist_le_cost Costs.unit s₂
    calc editDist Costs.unit (EditScript.src s₁) (EditScript.src s₂)
        ≤ editDist Costs.unit (EditScript.src s₁) (EditScript.tgt s₁) +
            editDist Costs.unit (EditScript.tgt s₁) (EditScript.src s₂) :=
          editDist_unit_triangle _ _ _
      _ = editDist Costs.unit (EditScript.src s₁) (EditScript.tgt s₁) +
            editDist Costs.unit (EditScript.src s₂) (EditScript.tgt s₁) := by
          rw [editDist_unit_comm (EditScript.tgt s₁) (EditScript.src s₂)]
      _ ≤ EditScript.cost Costs.unit s₁ + EditScript.cost Costs.unit s₂ := Nat.add_le_add h₁ h₂

/-! ### 3. Pattern matching distance and fresh-guard reduction to edit distance -/

/-- Pattern matching distance from a pattern `p` to a text `t`: the minimum unit-cost edit distance
`editDist Costs.unit p x` over all contiguous substrings `x <:+: t`. Compiled code lowers via
`@[csimp]` to `patternDistImpl`, Sellers' `O(|p| * |t|)` dynamic program. -/
@[nospecialize, noinline] def patternDist {α : Type*} [DecidableEq α] (p t : List α) : ℕ :=
  (t.factorList.map (editDist Costs.unit p)).min?.getD p.length

private theorem patternDist_le_of_infix {α : Type*} [DecidableEq α] {p t x : List α}
    (hx : x <:+: t) : patternDist p t ≤ editDist Costs.unit p x := by
  have hmem : editDist Costs.unit p x ∈ t.factorList.map (editDist Costs.unit p) :=
    List.mem_map.mpr ⟨x, List.mem_factorList.mpr hx, rfl⟩
  have hne : t.factorList.map (editDist Costs.unit p) ≠ [] :=
    List.ne_nil_of_mem hmem
  rcases hmin : (t.factorList.map (editDist Costs.unit p)).min? with _ | v
  · exact absurd (List.min?_eq_none_iff.mp hmin) hne
  · simp only [patternDist, hmin, Option.getD_some]
    exact (List.min?_eq_some_iff.mp hmin).2 _ hmem

private theorem exists_infix_editDist_eq_patternDist {α : Type*} [DecidableEq α]
    (p t : List α) : ∃ x, x <:+: t ∧ editDist Costs.unit p x = patternDist p t := by
  have hnil : editDist Costs.unit p [] ∈ t.factorList.map (editDist Costs.unit p) :=
    List.mem_map.mpr ⟨[], List.nil_mem_factorList t, rfl⟩
  have hne : t.factorList.map (editDist Costs.unit p) ≠ [] := List.ne_nil_of_mem hnil
  rcases hmin : (t.factorList.map (editDist Costs.unit p)).min? with _ | v
  · exact absurd (List.min?_eq_none_iff.mp hmin) hne
  · simp only [patternDist, hmin, Option.getD_some]
    obtain ⟨hmem, _⟩ := List.min?_eq_some_iff.mp hmin
    obtain ⟨x, hx, hdist⟩ := List.mem_map.mp hmem
    exact ⟨x, List.mem_factorList.mp hx, hdist⟩

/-- `patternDist p t` is the least value of `editDist Costs.unit p x` over `x <:+: t`. -/
theorem isLeast_patternDist {α : Type*} [DecidableEq α] (p t : List α) :
    IsLeast {c : ℕ | ∃ x : List α, x <:+: t ∧ editDist Costs.unit p x = c} (patternDist p t) := by
  refine ⟨exists_infix_editDist_eq_patternDist p t, ?_⟩
  rintro c ⟨x, hx, rfl⟩
  exact patternDist_le_of_infix hx

private def prefixEditDist {α : Type*} [DecidableEq α] : List α → List α → ℕ
  | [], _ => 0
  | _ :: u, [] => u.length + 1
  | a :: u, b :: v =>
    min ((if a = b then 0 else 1) + prefixEditDist u v)
      (min (prefixEditDist u (b :: v) + 1) (prefixEditDist (a :: u) v + 1))
termination_by u v => u.length + v.length

private theorem prefixEditDist_le_of_prefix {α : Type*} [DecidableEq α] :
    ∀ (u v y : List α), y <+: v → prefixEditDist u v ≤ editDist Costs.unit u y
  | [], _, _, _ => by simp [prefixEditDist]
  | a :: u, [], y, hy => by
    obtain rfl := List.prefix_nil.mp hy
    simp [prefixEditDist, editDist_nil_right, Costs.unit]
  | a :: u, b :: v, [], _ => by
    have ih := prefixEditDist_le_of_prefix u (b :: v) [] List.nil_prefix
    rw [prefixEditDist, editDist_cons_nil]
    simp only [Costs.unit_del]
    omega
  | a :: u, b :: v, c :: y, hy => by
    obtain ⟨hcb, hy'⟩ := List.cons_prefix_cons.mp hy
    subst hcb
    have h1 := prefixEditDist_le_of_prefix u v y hy'
    have h2 := prefixEditDist_le_of_prefix u (c :: v) (c :: y) hy
    have h3 := prefixEditDist_le_of_prefix (a :: u) v y hy'
    rw [prefixEditDist, editDist_cons_cons]
    simp only [Costs.unit_del, Costs.unit_ins, Costs.unit_sub]
    split_ifs <;> omega
termination_by u v => u.length + v.length

private theorem exists_prefix_editDist_le {α : Type*} [DecidableEq α] :
    ∀ (u v : List α), ∃ y, y <+: v ∧ editDist Costs.unit u y ≤ prefixEditDist u v
  | [], _ => ⟨[], List.nil_prefix, by simp [prefixEditDist]⟩
  | a :: u, [] => ⟨[], List.nil_prefix, by
      simp [prefixEditDist, editDist_nil_right, Costs.unit]
      omega⟩
  | a :: u, b :: v => by
    obtain ⟨y₁, hy₁, h₁⟩ := exists_prefix_editDist_le u v
    obtain ⟨y₂, hy₂, h₂⟩ := exists_prefix_editDist_le u (b :: v)
    obtain ⟨y₃, hy₃, h₃⟩ := exists_prefix_editDist_le (a :: u) v
    rw [prefixEditDist]
    by_cases h12 : (if a = b then 0 else 1) + prefixEditDist u v ≤
        min (prefixEditDist u (b :: v) + 1) (prefixEditDist (a :: u) v + 1)
    · refine ⟨b :: y₁, List.cons_prefix_cons.mpr ⟨rfl, hy₁⟩, ?_⟩
      have hle := editDist_cons_cons_le (Costs.unit (α := α)) a b u y₁
      simp only [Costs.unit_sub] at hle
      split_ifs at hle h12 ⊢ <;> omega
    · by_cases h23 : prefixEditDist u (b :: v) + 1 ≤ prefixEditDist (a :: u) v + 1
      · refine ⟨y₂, hy₂, ?_⟩
        have hle := editDist_cons_left_le (Costs.unit (α := α)) a u y₂
        simp only [Costs.unit_del] at hle
        omega
      · refine ⟨b :: y₃, List.cons_prefix_cons.mpr ⟨rfl, hy₃⟩, ?_⟩
        have hle := editDist_cons_right_le (Costs.unit (α := α)) b (a :: u) y₃
        simp only [Costs.unit_ins] at hle
        omega
termination_by u v => u.length + v.length

private def sellersStepLoop {α : Type*} [DecidableEq α] (pArr : Array α) (b : α) :
    (rem : ℕ) → rem ≤ pArr.size → ℕ → ℕ → (dp : Array ℕ) → dp.size = pArr.size + 1 → Array ℕ
  | 0, _, _, _, dp, _ => dp
  | rem + 1, hrem, diag, prev, dp, hdp =>
    let idx := pArr.size - rem
    have hidx : idx < dp.size := hdp ▸ Nat.lt_succ_of_le (Nat.sub_le pArr.size rem)
    let cur := dp[idx]'hidx
    let cost := if pArr[rem]'(Nat.lt_of_succ_le hrem) = b then diag else diag + 1
    let val := min cost (min (prev + 1) (cur + 1))
    let dp' := dp.set idx val hidx
    sellersStepLoop pArr b rem (Nat.le_of_succ_le hrem) cur val dp'
      ((Array.size_set hidx).trans hdp)

private theorem size_sellersStepLoop {α : Type*} [DecidableEq α] (pArr : Array α) (b : α) :
    ∀ (rem : ℕ) (hrem : rem ≤ pArr.size) (diag prev : ℕ) (dp : Array ℕ)
      (hdp : dp.size = pArr.size + 1),
      (sellersStepLoop pArr b rem hrem diag prev dp hdp).size = pArr.size + 1
  | 0, _, _, _, _, hdp => hdp
  | rem + 1, _, _, _, _, _ => size_sellersStepLoop pArr b rem _ _ _ _ _

private theorem sellersStepLoop_getElem {α : Type*} [DecidableEq α] (p v : List α) (b : α) :
    ∀ (rem : ℕ) (hrem : rem ≤ p.toArray.size) (diag prev : ℕ) (dp : Array ℕ)
      (hdp : dp.size = p.toArray.size + 1),
      diag = prefixEditDist (p.drop rem) v →
      prev = prefixEditDist (p.drop rem) (b :: v) →
      (∀ k (hk : k ≤ p.length - rem),
        dp[k]'(by simp [hdp]; omega) = prefixEditDist (p.drop (p.length - k)) (b :: v)) →
      (∀ k (hk : k ≤ p.length), p.length - rem < k →
        dp[k]'(by simp [hdp]; omega) = prefixEditDist (p.drop (p.length - k)) v) →
      ∀ k (hk : k ≤ p.length),
        (sellersStepLoop p.toArray b rem hrem diag prev dp hdp)[k]'(by
          rw [size_sellersStepLoop]; simp; omega) =
          prefixEditDist (p.drop (p.length - k)) (b :: v)
  | 0, _, _, _, _, _, _, _, hlo, _, k, hk => hlo k (by omega)
  | rem + 1, hrem, diag, prev, dp, hdp, hdiag, hprev, hlo, hhi, k, hk => by
    have hrm : rem < p.length := by simpa using hrem
    have hidx : p.length - (p.length - rem) = rem := by omega
    have hcur : dp[p.toArray.size - rem]'(by omega) = prefixEditDist (p.drop rem) v := by
      simpa [hidx] using hhi (p.length - rem) (by omega) (by omega)
    have hdrop : p.drop rem = p[rem]'hrm :: p.drop (rem + 1) := List.drop_eq_getElem_cons hrm
    have hpa : p.toArray[rem]'(by omega) = p[rem]'hrm := by simp [List.getElem_toArray]
    have hval :
        min (if p.toArray[rem]'(by omega) = b then diag else diag + 1)
          (min (prev + 1) (dp[p.toArray.size - rem]'(by omega) + 1)) =
          prefixEditDist (p.drop rem) (b :: v) := by
      rw [hdrop, prefixEditDist, ← hdiag, ← hprev, hcur, hdrop, hpa]
      split_ifs <;> omega
    refine sellersStepLoop_getElem p v b rem (by omega) _ _ _ _ hcur hval ?_ ?_ k hk
    · intro k' hle
      by_cases hkeq : k' = p.length - rem
      · subst hkeq
        simpa [Array.getElem_set_self, hidx] using hval
      · have hne : p.toArray.size - rem ≠ k' := by
          rw [List.size_toArray]
          omega
        rw [Array.getElem_set_ne _ _ hne]
        exact hlo k' (by omega)
    · intro k' hk' hgt
      have hne : p.toArray.size - rem ≠ k' := by
        rw [List.size_toArray]
        omega
      rw [Array.getElem_set_ne _ _ hne]
      exact hhi k' hk' (by omega)

private def sellersOuter {α : Type*} [DecidableEq α] (pArr tArr : Array α) :
    (j : ℕ) → j ≤ tArr.size → (dp : Array ℕ) → dp.size = pArr.size + 1 → ℕ → ℕ
  | 0, _, _, _, best => best
  | j + 1, hj, dp, hdp, best =>
    if best = 0 then 0
    else
      let dp' :=
        sellersStepLoop pArr (tArr[j]'(Nat.lt_of_succ_le hj)) pArr.size (Nat.le_refl _) 0 0 dp hdp
      have hdp' : dp'.size = pArr.size + 1 :=
        size_sellersStepLoop pArr _ pArr.size (Nat.le_refl _) 0 0 dp hdp
      sellersOuter pArr tArr j (Nat.le_of_succ_le hj) dp' hdp'
        (min best (dp'[pArr.size]'(hdp' ▸ Nat.lt_succ_self pArr.size)))

private theorem sellersOuter_spec {α : Type*} [DecidableEq α] (p t : List α) :
    ∀ (j : ℕ) (hj : j ≤ t.toArray.size) (dp : Array ℕ) (hdp : dp.size = p.toArray.size + 1)
      (best : ℕ),
      (∀ k (hk : k ≤ p.length),
        dp[k]'(by simp [hdp]; omega) = prefixEditDist (p.drop (p.length - k)) (t.drop j)) →
      let out := sellersOuter p.toArray t.toArray j hj dp hdp best
      out ≤ best ∧
      (∀ r < j, out ≤ prefixEditDist p (t.drop r)) ∧
      (out = best ∨ ∃ r < j, out = prefixEditDist p (t.drop r))
  | 0, _, _, _, best, _ => ⟨le_rfl, (fun _ h => nomatch h), Or.inl rfl⟩
  | j + 1, hj, dp, hdp, best, hcol => by
    unfold sellersOuter
    split_ifs with hbest
    · exact ⟨by omega, fun _ _ => Nat.zero_le _, Or.inl hbest.symm⟩
    · have hjt : j < t.length := by simpa using hj
      have hdrop : t.drop j = t[j]'hjt :: t.drop (j + 1) := List.drop_eq_getElem_cons hjt
      have hta : t.toArray[j]'(by omega) = t[j]'hjt := by simp [List.getElem_toArray]
      set dp' := sellersStepLoop p.toArray (t.toArray[j]'(Nat.lt_of_succ_le hj))
        p.toArray.size (Nat.le_refl _) 0 0 dp hdp
      have hcol' : ∀ k (hk : k ≤ p.length),
          dp'[k]'(by rw [size_sellersStepLoop]; simp; omega) =
            prefixEditDist (p.drop (p.length - k)) (t.drop j) := by
        intro k hk
        rw [hdrop]
        simpa only [dp', hta] using
          sellersStepLoop_getElem p (t.drop (j + 1)) (t[j]'hjt) p.toArray.size (Nat.le_refl _)
            0 0 dp hdp (by simp [prefixEditDist]) (by simp [prefixEditDist])
            (fun k' hk0 => by
              simp only [List.size_toArray] at hk0
              obtain rfl : k' = 0 := by omega
              simpa [prefixEditDist] using hcol 0 (Nat.zero_le _))
            (fun k' hk' _ => hcol k' hk') k hk
      have hval : dp'[p.toArray.size]'(by rw [size_sellersStepLoop]; omega) =
          prefixEditDist p (t.drop j) := by
        simpa using hcol' p.length le_rfl
      obtain ⟨hle_min, hle_lt, hor⟩ := sellersOuter_spec p t j (by omega) dp' _ _ hcol'
      refine ⟨hle_min.trans (Nat.min_le_left _ _), ?_, ?_⟩
      · intro r hr
        by_cases hrj : r < j
        · exact hle_lt r hrj
        · obtain rfl : r = j := by omega
          exact hle_min.trans ((Nat.min_le_right _ _).trans_eq hval)
      · rcases hor with heq | ⟨r, hr, hreq⟩
        · rcases min_choice best (dp'[p.toArray.size]'(by rw [size_sellersStepLoop]; omega)) with
              hm | hm
          · exact Or.inl (heq.trans hm)
          · exact Or.inr ⟨j, Nat.lt_succ_self j, heq.trans (hm.trans hval)⟩
        · exact Or.inr ⟨r, Nat.lt_succ_of_lt hr, hreq⟩

/-- Sellers' `O(|p| * |t|)` dynamic program computing `patternDist p t` in `O(|p|)` working DP
space using a single in-place column array. -/
def patternDistImpl {α : Type*} [DecidableEq α] (p t : List α) : ℕ :=
  if p.isEmpty then
    0
  else if t.isEmpty then
    p.length
  else
    let pArr := p.toArray
    let tArr := t.toArray
    let dp := Array.ofFn fun i : Fin (pArr.size + 1) => i.val
    sellersOuter pArr tArr tArr.size (Nat.le_refl _) dp Array.size_ofFn pArr.size

/-- Compiled code lowers `patternDist` directly to `patternDistImpl`. -/
@[csimp] theorem patternDist_eq_patternDistImpl : @patternDist = @patternDistImpl := by
  funext α _ p t
  unfold patternDistImpl
  split_ifs with hp ht
  · obtain rfl := List.isEmpty_iff.mp hp
    have h0 := patternDist_le_of_infix (p := []) (t := t) List.nil_infix
    exact Nat.eq_zero_of_le_zero (h0.trans_eq (editDist_nil_nil _))
  · obtain rfl := List.isEmpty_iff.mp ht
    obtain ⟨x, hx, hdist⟩ := exists_infix_editDist_eq_patternDist p []
    obtain rfl := List.infix_nil.mp hx
    simpa [editDist_nil_right, Costs.unit] using hdist.symm
  · have hcol0 : ∀ k (hk : k ≤ p.length),
        (Array.ofFn fun i : Fin (p.toArray.size + 1) => i.val)[k]'(by simp; omega) =
          prefixEditDist (p.drop (p.length - k)) (t.drop t.toArray.size) := by
      intro k hk
      rw [Array.getElem_ofFn]
      have htd : t.drop t.toArray.size = [] := by simp
      have hlen : (p.drop (p.length - k)).length = k := by
        rw [List.length_drop]
        omega
      rw [htd]
      cases hpd : p.drop (p.length - k) <;> simp_all [prefixEditDist]
    obtain ⟨hle_len, hle_lt, hor⟩ :=
      sellersOuter_spec p t t.toArray.size (Nat.le_refl _)
        (Array.ofFn fun i : Fin (p.toArray.size + 1) => i.val) Array.size_ofFn
        p.toArray.size hcol0
    apply Nat.le_antisymm
    · rcases hor with heq | ⟨r, _, hreq⟩
      · rw [heq]
        have hnil : patternDist p t ≤ editDist Costs.unit p [] :=
          patternDist_le_of_infix List.nil_infix
        simpa [editDist_nil_right, Costs.unit] using hnil
      · obtain ⟨y, hy, hyle⟩ := exists_prefix_editDist_le p (t.drop r)
        have hinf : y <:+: t :=
          List.infix_iff_prefix_suffix.mpr ⟨t.drop r, hy, List.drop_suffix r t⟩
        exact (patternDist_le_of_infix hinf).trans (hyle.trans hreq.symm.le)
    · obtain ⟨x, hx, hdist⟩ := exists_infix_editDist_eq_patternDist p t
      obtain ⟨v, hxv, hvt⟩ := List.infix_iff_prefix_suffix.mp hx
      have hv_eq : v = t.drop (t.length - v.length) := List.suffix_iff_eq_drop.mp hvt
      rw [← hdist]
      by_cases hlt : t.length - v.length < t.toArray.size
      · exact (hle_lt _ hlt).trans (prefixEditDist_le_of_prefix p (t.drop _) x (hv_eq ▸ hxv))
      · have hv_nil : v = [] := List.eq_nil_of_length_eq_zero (by
          have := hvt.length_le
          simp only [List.size_toArray] at hlt
          omega)
        subst hv_nil
        obtain rfl := List.prefix_nil.mp hxv
        simpa [editDist_nil_right, Costs.unit] using hle_len

private example : patternDistImpl ([] : List ℕ) ([] : List ℕ) = 0 := by decide +kernel
private example : patternDistImpl ([] : List ℕ) [1, 2, 3] = 0 := by decide +kernel
private example : patternDistImpl [1, 2, 3] ([] : List ℕ) = 3 := by decide +kernel
private example : patternDistImpl [1, 2] [0, 1, 2, 0] = 0 := by decide +kernel
private example : patternDistImpl [1, 2, 3] [0, 1, 9, 3, 4] = 1 := by decide +kernel
private example : patternDistImpl [0, 0, 0] [1, 1, 1, 1] = 3 := by decide +kernel
private example : patternDistImpl [1, 2, 3, 4, 5] [2, 4] = 3 := by decide +kernel
private example : patternDistImpl [1, 1, 2, 1] [2, 1, 1, 1, 2, 2] = 1 := by decide +kernel
private example : patternDist [1, 2, 3] [0, 1, 9, 3, 4] = 1 := by decide +kernel
private example : patternDist [1, 2, 3, 4, 5] [2, 4] = 3 := by decide +kernel

/-- Pattern matching distance is zero iff `p` occurs as a contiguous factor of `t`. -/
@[simp] theorem patternDist_eq_zero_iff {α : Type*} [DecidableEq α] {p t : List α} :
    patternDist p t = 0 ↔ p <:+: t := by
  constructor
  · intro h
    obtain ⟨x, hx, hdist⟩ := exists_infix_editDist_eq_patternDist p t
    exact (editDist_unit_eq_zero_iff.mp (hdist.trans h)) ▸ hx
  · intro hp
    exact Nat.eq_zero_of_le_zero ((patternDist_le_of_infix hp).trans_eq (editDist_unit_self p))

private theorem exists_split_src_three {α : Type*} [DecidableEq α]
    (s : EditScript α) (u₁ u₂ u₃ : List α)
    (hsrc : EditScript.src s = u₁ ++ u₂ ++ u₃) :
    ∃ s₁ s₂ s₃ : EditScript α,
      EditScript.src s₁ = u₁ ∧
      EditScript.src s₂ = u₂ ∧
      EditScript.src s₃ = u₃ ∧
      EditScript.tgt s₁ ++ EditScript.tgt s₂ ++ EditScript.tgt s₃ = EditScript.tgt s ∧
      EditScript.cost Costs.unit s₁ + EditScript.cost Costs.unit s₂ +
        EditScript.cost Costs.unit s₃ = EditScript.cost Costs.unit s := by
  rw [List.append_assoc] at hsrc
  obtain ⟨s₁, s₂₃, _, h1, h23, ht1, hc1⟩ := EditScript.exists_split_src Costs.unit s hsrc
  obtain ⟨s₂, s₃, _, h2, h3, ht2, hc2⟩ := EditScript.exists_split_src Costs.unit s₂₃ h23
  refine ⟨s₁, s₂, s₃, h1, h2, h3, ?_, by omega⟩
  rw [List.append_assoc, ht2, ht1]

private theorem editDist_unit_replicate_le {α : Type*} [DecidableEq α] (g : α) :
    ∀ k : List α, editDist Costs.unit (List.replicate k.length g) k ≤ k.length
  | [] => by simp
  | c :: k => by
    rw [List.length_cons, List.replicate_succ]
    have h1 := editDist_cons_cons_le (Costs.unit (α := α)) g c (List.replicate k.length g) k
    have ih := editDist_unit_replicate_le g k
    simp only [Costs.unit_sub] at h1
    split_ifs at h1 <;> omega

private theorem editDist_unit_replicate_le_of_length_le {α : Type*} [DecidableEq α]
    (g : α) (M : ℕ) (u : List α) (hu : u.length ≤ M) :
    editDist Costs.unit (List.replicate M g) u ≤ M := by
  have hsplit : List.replicate M g =
      List.replicate (M - u.length) g ++ List.replicate u.length g := by
    rw [← List.replicate_add]
    congr 1
    omega
  rw [hsplit]
  have h1 : editDist Costs.unit
      (List.replicate (M - u.length) g ++ List.replicate u.length g) ([] ++ u) ≤
      editDist Costs.unit (List.replicate (M - u.length) g) [] +
        editDist Costs.unit (List.replicate u.length g) u :=
    editDist_append_le Costs.unit _ _ _ _
  have hdel : editDist Costs.unit (List.replicate (M - u.length) g) [] = M - u.length := by
    simp [editDist_nil_right]
  have hrep := editDist_unit_replicate_le g u
  simp only [List.nil_append, hdel] at h1
  omega

private theorem replicate_cost_le_of_fresh {α : Type*} [DecidableEq α] {g : α} {M : ℕ}
    {s : EditScript α} (hsrc : EditScript.src s = List.replicate M g)
    (hfresh : g ∉ EditScript.tgt s) : M ≤ EditScript.cost Costs.unit s := by
  have hcnt : (EditScript.tgt s).count g = 0 := List.count_eq_zero.mpr hfresh
  have hb := count_src_sub_tgt_le_cost g s
  rw [hsrc, List.count_replicate_self, hcnt, Nat.sub_zero] at hb
  exact hb

/-- **Fresh-guard reduction from pattern matching distance to edit distance**: if a guard symbol `g`
does not occur in `t`, then flanking `p` on both sides with `|t|` copies of `g` shifts unit-cost
edit distance by `2 * |t|` above `patternDist p t`:
`editDist Costs.unit (g^{|t|} ++ p ++ g^{|t|}) t = 2 * |t| + patternDist p t`. -/
theorem editDist_unit_guard_pad_eq_patternDist {α : Type*} [DecidableEq α]
    (g : α) (p t : List α) (hg : ∀ c ∈ t, c ≠ g) :
    editDist Costs.unit (List.replicate t.length g ++ p ++ List.replicate t.length g) t =
      2 * t.length + patternDist p t := by
  set M := t.length
  apply le_antisymm
  · obtain ⟨x, ⟨u, w, ht⟩, hdist⟩ := exists_infix_editDist_eq_patternDist p t
    have hM_eq : u.length + x.length + w.length = M := by
      have := congrArg List.length ht
      simp only [List.length_append] at this
      omega
    have hleft_ub := editDist_unit_replicate_le_of_length_le g M u (by omega)
    have hright_ub := editDist_unit_replicate_le_of_length_le g M w (by omega)
    have hrhs_eq : editDist Costs.unit (List.replicate M g ++ p ++ List.replicate M g) t =
        editDist Costs.unit (List.replicate M g ++ p ++ List.replicate M g) (u ++ x ++ w) :=
      congrArg _ ht.symm
    have happ1 := editDist_append_le Costs.unit
      (List.replicate M g ++ p) (List.replicate M g) (u ++ x) w
    have happ2 := editDist_append_le Costs.unit (List.replicate M g) p u x
    rw [hrhs_eq]
    omega
  · let s := optScript Costs.unit (List.replicate M g ++ p ++ List.replicate M g) t
    obtain ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, ht_all, hc_all⟩ :=
      exists_split_src_three s (List.replicate M g) p (List.replicate M g) (src_optScript _ _ _)
    rw [tgt_optScript] at ht_all
    rw [cost_optScript] at hc_all
    have hb1 := replicate_cost_le_of_fresh hs₁ fun hmem =>
      hg g (ht_all ▸ List.mem_append_left _ (List.mem_append_left _ hmem)) rfl
    have hb3 := replicate_cost_le_of_fresh hs₃ fun hmem =>
      hg g (ht_all ▸ List.mem_append_right _ hmem) rfl
    have hb2_pat : patternDist p t ≤ editDist Costs.unit p (EditScript.tgt s₂) :=
      patternDist_le_of_infix ⟨EditScript.tgt s₁, EditScript.tgt s₃, ht_all⟩
    have hb2_cost : editDist Costs.unit p (EditScript.tgt s₂) ≤ EditScript.cost Costs.unit s₂ := by
      simpa [hs₂] using editDist_le_cost (Costs.unit (α := α)) s₂
    omega

end Cslib.Algorithms.Lean.EditDistance
