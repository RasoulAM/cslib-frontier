/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.SetCircuit.Basic
public import CslibFrontier.Computability.Reduction.Computable
public import CslibFrontier.Foundations.Computability.KleenePostJump
import CslibFrontier.Computability.SetCircuit.Builder

/-!
# Truth-table hardness of membership from one witness circuit

Following the proof of Theorem 3.1 of [Anonymous][Anonymous2026SetCircuits], we turn a witness
circuit `B` and a computable map `h` with `c ∈ halting ↔ ∃ x ∈ B.eval, h c ∣ x` (Lemma 3.5 of the
source, taken here as hypotheses) into a computable many-one reduction of every set truth-table
reducible to the halting problem to the membership problem `MCRestricted k ℓ`, where `k` and `ℓ`
bound the complex multiplications and additions of `B`.

The circuit for an input `a` copies `B`, then for each query `c_i` adds the gates of
`T_i = {0} * ((h c_i * ℕ) ∩ I(B))`, which is `{0}` when the answer is positive and `∅` otherwise,
and its complement. Every new multiplication has an input-gate predecessor, so it is not complex,
and no addition is added. The combiner `d (a, ·)` is compiled as the disjunction, over the
accepted bit vectors `v` of length `r a`, of the conjunctions of the literals given by `v`. The
output contains `0` exactly when `a ∈ A`.

The construction (`OfWitness.build`) and its correctness proof are private: they are only used
through the two theorems below.

## Main results

* `Cslib.SetCircuit.exists_reduction_of_witness_spec`: Theorem 3.1's reduction, from Lemma 3.5's
  witness circuit as a hypothesis, by well-formed circuits with no more complex gates than the
  witness circuit and whose output contains `0` exactly on the reduced set.
* `Cslib.SetCircuit.exists_reduction_of_witness`: the same reduction into `MCRestricted k ℓ`.

## References

* [Anonymous, *Between Fortnow's undecidability theorem and the Goldbach circuit*
  (AI-generated, unrefereed)][Anonymous2026SetCircuits]
-/

public section

namespace Cslib.SetCircuit

namespace OfWitness

/-! ### The construction -/

/-- The position of the literal of query `i` in the circuit of the reduction, whose first `n` gates
are the witness circuit: the gate `T_i` when `b`, its complement otherwise. -/
private def litIdx (n i : ℕ) (b : Bool) : ℕ := n + 7 + 5 * i + (bif b then 0 else 1)

/-- The gates `{0}`, `{1}`, `∅ = {0} ∩ {1}` and `ℕ = ∅ᶜ`, at positions `n` to `n + 3`. -/
private def setupGates (n : ℕ) : List Gate :=
  [.const 0, .const 1, .inter n (n + 1), .compl (n + 2)]

/-- Appends the gates of `T = {0} * ((x * ℕ) ∩ I(B))` and of its complement, where gate `n - 1` is
the output of the witness circuit `B`. -/
private def queryStep (n : ℕ) (gs : List Gate) (x : ℕ) : List Gate :=
  gs ++ [.const x, .mul gs.length (n + 3), .inter (gs.length + 1) (n - 1),
    .mul n (gs.length + 2), .compl (gs.length + 3)]

/-- One step of a conjunction: intersect the current gate `c` with the literal of query `i`
with sign `b`. -/
private def conjStep (n : ℕ) : List Gate × ℕ × ℕ → Bool → List Gate × ℕ × ℕ
  | (gs, c, i), b => (gs ++ [.inter c (litIdx n i b)], gs.length, i + 1)

/-- The conjunction of the literals given by the bit vector `v`, starting from `ℕ`: the gates and
the position of the conjunction. -/
private def conj (n : ℕ) (gs : List Gate) (v : List Bool) : List Gate × ℕ × ℕ :=
  v.foldl (conjStep n) (gs, n + 3, 0)

/-- One step of the disjunction: if the combiner accepts `x.1`, add its conjunction to the
current disjunction `s.2`. -/
private def disjStep (n : ℕ) (s : List Gate × ℕ) (x : List Bool × Bool) : List Gate × ℕ :=
  bif x.2 then
    match conj n s.1 x.1 with
    | (gs, c, _) => (gs ++ [.union s.2 c], gs.length)
  else s

/-- The witness circuit followed by the setup gates and the gates of all queries `hs`. -/
private def queries (B : Circuit) (hs : List ℕ) : List Gate :=
  hs.foldl (queryStep B.gates.length) (B.gates ++ setupGates B.gates.length)

/-- The gates after compiling the disjunction over `items`, and the position of the
disjunction, which starts from `∅`. -/
private def disj (B : Circuit) (hs : List ℕ) (items : List (List Bool × Bool)) :
    List Gate × ℕ :=
  items.foldl (disjStep B.gates.length) (queries B hs, B.gates.length + 2)

/-- The circuit of the reduction: the witness circuit `B`, the queries with numbers `hs`, and the
disjunction over the bit vectors `v` with `(v, true) ∈ items`; the output gate copies the
disjunction. -/
private def build (B : Circuit) (hs : List ℕ) (items : List (List Bool × Bool)) : Circuit :=
  ⟨(disj B hs items).1 ++ [.union (disj B hs items).2 (disj B hs items).2]⟩

/-- All bit vectors of length `m`. -/
private def allVecs : ℕ → List (List Bool)
  | 0 => [[]]
  | m + 1 => (allVecs m).flatMap fun v => [v ++ [false], v ++ [true]]

/-! ### Shape of the new gates -/

/-- Appending a multiplication whose first predecessor is an input gate adds no complex gates. -/
private theorem extends_snoc_mul {C : Circuit} (hC : C.WellFormed) {i j c : ℕ}
    (hi : C.gates[i]? = some (.const c)) (hj : j < C.gates.length) :
    C.Extends (C.snoc (.mul i j)) 0 0 := by
  have hi' : i < C.gates.length := (List.getElem?_eq_some_iff.1 hi).1
  have hin : (C.snoc (.mul i j)).IsInputAt i = true := by
    rw [Circuit.isInputAt_snoc_of_lt _ hi']
    simp [Circuit.IsInputAt, hi]
  exact Circuit.extends_snoc_free hC (by simp [Gate.preds, hi', hj])
    (by simp [Circuit.isComplexMul, hin]) rfl

/-! ### Values of the new gates -/

open scoped Pointwise

/-- The value of gate `k` of the circuit with gates `gs`. -/
private def val (gs : List Gate) (k : ℕ) : Set ℕ := (Circuit.mk gs).values.getD k ∅

private theorem eval_union (gs : List Gate) (i j : ℕ) :
    (Gate.union i j).eval (Circuit.mk gs).values = val gs i ∪ val gs j := rfl

private theorem eval_inter (gs : List Gate) (i j : ℕ) :
    (Gate.inter i j).eval (Circuit.mk gs).values = val gs i ∩ val gs j := rfl

private theorem eval_compl (gs : List Gate) (i : ℕ) :
    (Gate.compl i).eval (Circuit.mk gs).values = (val gs i)ᶜ := rfl

private theorem eval_mul (gs : List Gate) (i j : ℕ) :
    (Gate.mul i j).eval (Circuit.mk gs).values = val gs i * val gs j := rfl

private theorem eval_const (gs : List Gate) (x : ℕ) :
    (Gate.const x).eval (Circuit.mk gs).values = {x} := rfl

/-- `Cslib.SetCircuit.Circuit.getD_values_append` along a prefix. -/
private theorem val_of_prefix {gs gs' : List Gate} (h : gs <+: gs') {k : ℕ} (hk : k < gs.length) :
    val gs' k = val gs k := by
  obtain ⟨t, rfl⟩ := h
  exact Circuit.getD_values_append gs t hk

private theorem val_append_add {gs l : List Gate} {m : ℕ} (hm : m < l.length) :
    val (gs ++ l) (gs.length + m) = l[m].eval (Circuit.mk (gs ++ l.take m)).values := by
  have hl : gs ++ l = gs ++ l.take m ++ [l[m]] ++ l.drop (m + 1) := by
    simp only [List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ,
      List.take_append_drop]
  have hlen : gs.length + m = (gs ++ l.take m).length := by
    rw [List.length_append, List.length_take]
    omega
  have hlt : gs.length + m < (gs ++ l.take m ++ [l[m]]).length := by
    simp only [List.length_append, List.length_singleton, List.length_take]
    omega
  rw [hl, val_of_prefix (List.prefix_append _ _) hlt, hlen]
  exact Circuit.getD_values_snoc_length ⟨gs ++ l.take m⟩ l[m]

private theorem val_append_length {gs l : List Gate} (hl : 0 < l.length) :
    val (gs ++ l) gs.length = l[0].eval (Circuit.mk gs).values := by
  simpa using val_append_add (gs := gs) hl

private theorem eval_eq_val {B : Circuit} (hB : B.gates ≠ []) :
    B.eval = val B.gates (B.gates.length - 1) := by
  obtain ⟨gs⟩ := B
  simp [Circuit.eval, List.getLast?_eq_getElem?, val, List.getD_eq_getElem?_getD]

private theorem litIdx_lt {n i m : ℕ} (hi : i < m) (b : Bool) : litIdx n i b < n + 4 + 5 * m := by
  cases b <;> simp only [litIdx, Bool.cond_true, Bool.cond_false] <;> omega

private theorem setup_spec {B : Circuit} (hB : B.WellFormed) :
    B.Extends ⟨B.gates ++ setupGates B.gates.length⟩ 0 0 ∧
    val (B.gates ++ setupGates B.gates.length) (B.gates.length - 1) = B.eval ∧
    val (B.gates ++ setupGates B.gates.length) B.gates.length = {0} ∧
    val (B.gates ++ setupGates B.gates.length) (B.gates.length + 2) = ∅ ∧
    val (B.gates ++ setupGates B.gates.length) (B.gates.length + 3) = Set.univ := by
  have hn : 0 < B.gates.length := List.length_pos_iff.2 hB.1
  refine ⟨?_, by rw [val_of_prefix (List.prefix_append _ _) (by omega), eval_eq_val hB.1], ?_⟩
  · have hs : B.gates ++ setupGates B.gates.length = B.gates ++ [.const 0] ++ [.const 1] ++
        [.inter B.gates.length (B.gates.length + 1)] ++ [.compl (B.gates.length + 2)] := by
      simp [setupGates]
    rw [hs]
    have e₁ := Circuit.extends_snoc_free (g := .const 0) hB (by simp [Gate.preds]) rfl rfl
    have e₂ := Circuit.extends_snoc_free (g := .const 1) e₁.wellFormed (by simp [Gate.preds])
      rfl rfl
    have e₃ := Circuit.extends_snoc_free (g := .inter B.gates.length (B.gates.length + 1))
      e₂.wellFormed (by simp [Gate.preds]) rfl rfl
    have e₄ := Circuit.extends_snoc_free (g := .compl (B.gates.length + 2)) e₃.wellFormed
      (by simp [Gate.preds]) rfl rfl
    exact e₁.trans_free (e₂.trans_free (e₃.trans_free e₄))
  · simp (disch := simp [setupGates]) only [val_append_add, val_append_length, setupGates,
      List.getElem_cons_zero, List.getElem_cons_succ, List.take_succ_cons, List.take_zero,
      eval_inter, eval_compl, eval_const]
    simp

private theorem zero_mem_query_iff (x : ℕ) (E : Set ℕ) :
    (0 : ℕ) ∈ ({0} : Set ℕ) * ({x} * Set.univ ∩ E) ↔ ∃ y ∈ E, x ∣ y := by
  simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_univ, true_and,
    exists_eq_left, zero_mul, and_true]
  constructor
  · rintro ⟨y, ⟨m, rfl⟩, hy⟩
    exact ⟨_, hy, dvd_mul_right x m⟩
  · rintro ⟨y, hy, m, rfl⟩
    exact ⟨_, ⟨m, rfl⟩, hy⟩

/-- The gates of one query extend the circuit without complex gates. -/
private theorem extends_queryStep {n : ℕ} {gs : List Gate} (hwf : (Circuit.mk gs).WellFormed)
    (hn : n + 3 < gs.length) (hgs0 : gs[n]? = some (.const 0)) (x : ℕ) :
    (Circuit.mk gs).Extends ⟨queryStep n gs x⟩ 0 0 := by
  have hst : queryStep n gs x = gs ++ [.const x] ++ [.mul gs.length (n + 3)] ++
      [.inter (gs.length + 1) (n - 1)] ++ [.mul n (gs.length + 2)] ++
      [.compl (gs.length + 3)] := by
    simp [queryStep]
  rw [hst]
  have e₁ := Circuit.extends_snoc_free (g := .const x) hwf (by simp [Gate.preds]) rfl rfl
  have e₂ := extends_snoc_mul (j := n + 3) e₁.wellFormed (i := gs.length) (c := x) (by simp)
    (hn.trans_le (by simp))
  have e₃ := Circuit.extends_snoc_free (g := .inter (gs.length + 1) (n - 1)) e₂.wellFormed
    (by
      simp only [Gate.preds, Circuit.gates_snoc, List.length_append, List.length_singleton,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      omega) rfl rfl
  have e₄ := extends_snoc_mul (i := n) (j := gs.length + 2) e₃.wellFormed (c := 0)
    (by
      change (gs ++ [.const x] ++ [.mul gs.length (n + 3)] ++
        [.inter (gs.length + 1) (n - 1)])[n]? = _
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (by omega), hgs0])
    (by simp)
  have e₅ := Circuit.extends_snoc_free (g := .compl (gs.length + 3)) e₄.wellFormed
    (by simp [Gate.preds]) rfl rfl
  exact e₁.trans_free (e₂.trans_free (e₃.trans_free (e₄.trans_free e₅)))

private theorem queries_spec {B : Circuit} (hB : B.WellFormed) (hs : List ℕ) :
    (Circuit.mk (B.gates ++ setupGates B.gates.length)).Extends ⟨queries B hs⟩ 0 0 ∧
    (queries B hs).length = B.gates.length + 4 + 5 * hs.length ∧
    ∀ i < hs.length, ∀ b, (0 ∈ val (queries B hs) (litIdx B.gates.length i b) ↔
      (b = true ↔ ∃ y ∈ B.eval, hs.getD i 0 ∣ y)) := by
  have hn : 0 < B.gates.length := List.length_pos_iff.2 hB.1
  obtain ⟨hsetup, hout, h0, -, hU⟩ := setup_spec hB
  set n := B.gates.length
  have hlen0 : (B.gates ++ setupGates n).length = n + 4 := by simp [setupGates, n]
  induction hs using List.reverseRecOn with
  | nil => exact ⟨.refl hsetup.wellFormed, by simp [queries, setupGates, n], by simp⟩
  | append_singleton hs x ih =>
    obtain ⟨hext, hlen, hlit⟩ := ih
    have hq : queries B (hs ++ [x]) = queryStep n (queries B hs) x := by
      simp [queries, List.foldl_append, n]
    set gs := queries B hs
    have hpre : B.gates ++ setupGates n <+: gs := hext.prefix
    have hgs0 : gs[n]? = some (.const 0) := by
      obtain ⟨t, ht⟩ := hpre
      rw [← ht, List.getElem?_append_left (by omega)]
      simp [setupGates, n]
    have hv : ∀ k < n + 4, ∀ l, val (gs ++ l) k = val (B.gates ++ setupGates n) k :=
      fun k hk l => by
        rw [val_of_prefix (List.prefix_append _ _) (by omega), val_of_prefix hpre (by omega)]
    rw [hq]
    refine ⟨hext.trans_free (extends_queryStep hext.wellFormed (by omega) hgs0 x), by
      simp only [queryStep, List.length_append, List.length_cons, List.length_nil]
      omega, fun i hi b => ?_⟩
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hi' : i < hs.length
    · have hlt : litIdx n i b < gs.length := hlen ▸ litIdx_lt hi' b
      rw [show queryStep n gs x = gs ++ _ from rfl, val_of_prefix (List.prefix_append _ _) hlt,
        hlit i hi' b, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hi']
    · obtain rfl : i = hs.length := by omega
      have hgD : (hs ++ [x]).getD hs.length 0 = x := by simp
      rw [hgD, show queryStep n gs x = gs ++ _ from rfl]
      have hk : litIdx n hs.length b = gs.length + (bif b then 3 else 4) := by
        rw [hlen]
        cases b <;> simp only [litIdx, Bool.cond_true, Bool.cond_false] <;> omega
      rw [hk]
      cases b <;>
      simp (disch := first | simp | omega) only [val_append_add, val_append_length,
        List.getElem_cons_zero, List.getElem_cons_succ, List.take_succ_cons, List.take_zero,
        eval_inter, eval_compl, eval_mul, eval_const, Bool.cond_true,
        Bool.cond_false, hv, h0, hU, hout] <;>
      simp only [Set.mem_compl_iff, zero_mem_query_iff] <;> simp

private theorem conj_spec {n r : ℕ} {P : List Gate} {A : ℕ → Prop}
    (hlit : ∀ j < r, ∀ b, litIdx n j b < P.length ∧
      (0 ∈ val P (litIdx n j b) ↔ (b = true ↔ A j)))
    (v : List Bool) : ∀ gs c i, (Circuit.mk gs).WellFormed → P <+: gs → c < gs.length →
    i + v.length ≤ r →
    (Circuit.mk gs).Extends ⟨(v.foldl (conjStep n) (gs, c, i)).1⟩ 0 0 ∧
    (v.foldl (conjStep n) (gs, c, i)).2.1 < (v.foldl (conjStep n) (gs, c, i)).1.length ∧
    (0 ∈ val (v.foldl (conjStep n) (gs, c, i)).1 (v.foldl (conjStep n) (gs, c, i)).2.1 ↔
      0 ∈ val gs c ∧ ∀ j < v.length, (v.getD j false = true ↔ A (i + j))) := by
  induction v with
  | nil =>
    intro gs c i hwf _ hc _
    exact ⟨.refl hwf, hc, by simp⟩
  | cons b v ih =>
    intro gs c i hwf hP hc hi
    simp only [List.length_cons] at hi
    have hl := hlit i (by omega) b
    have hlt : litIdx n i b < gs.length := hl.1.trans_le hP.length_le
    have e := Circuit.extends_snoc_free (g := .inter c (litIdx n i b)) hwf
      (by simp [Gate.preds, hc, hlt]) rfl rfl
    obtain ⟨h1, h2, h3⟩ := ih (gs ++ [.inter c (litIdx n i b)]) gs.length (i + 1) e.wellFormed
      (hP.trans (List.prefix_append _ _)) (by simp) (by omega)
    simp only [List.foldl_cons, conjStep]
    refine ⟨e.trans_free h1, h2, ?_⟩
    rw [h3, val_append_length (by simp), List.getElem_cons_zero]
    simp only [eval_inter, Set.mem_inter_iff]
    rw [val_of_prefix hP hl.1, hl.2]
    constructor
    · rintro ⟨⟨h0, hb⟩, hv⟩
      refine ⟨h0, fun j hj => ?_⟩
      cases j with
      | zero => simpa using hb
      | succ j =>
        rw [List.getD_cons_succ, show i + (j + 1) = i + 1 + j by omega]
        exact hv j (by simpa using hj)
    · rintro ⟨h0, hv⟩
      refine ⟨⟨h0, by simpa using hv 0 (by simp)⟩, fun j hj => ?_⟩
      have := hv (j + 1) (by simpa using hj)
      rwa [List.getD_cons_succ, show i + (j + 1) = i + 1 + j by omega] at this

private theorem disj_spec {n r : ℕ} {P : List Gate} {A : ℕ → Prop}
    (hlit : ∀ j < r, ∀ b, litIdx n j b < P.length ∧
      (0 ∈ val P (litIdx n j b) ↔ (b = true ↔ A j)))
    (hU : n + 3 < P.length ∧ 0 ∈ val P (n + 3))
    (items : List (List Bool × Bool)) : ∀ gs o, (Circuit.mk gs).WellFormed → P <+: gs →
    o < gs.length → (∀ x ∈ items, x.1.length = r) →
    (Circuit.mk gs).Extends ⟨(items.foldl (disjStep n) (gs, o)).1⟩ 0 0 ∧
    (items.foldl (disjStep n) (gs, o)).2 < (items.foldl (disjStep n) (gs, o)).1.length ∧
    (0 ∈ val (items.foldl (disjStep n) (gs, o)).1 (items.foldl (disjStep n) (gs, o)).2 ↔
      0 ∈ val gs o ∨
        ∃ x ∈ items, x.2 = true ∧ ∀ j < r, (x.1.getD j false = true ↔ A j)) := by
  induction items with
  | nil =>
    intro gs o hwf _ ho _
    exact ⟨.refl hwf, ho, by simp⟩
  | cons x items ih =>
    intro gs o hwf hP ho hlen
    have hlen' : ∀ y ∈ items, y.1.length = r := fun y hy => hlen y (by simp [hy])
    simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp]
    cases hx : x.2
    · simp only [disjStep, hx, Bool.cond_false]
      obtain ⟨h1, h2, h3⟩ := ih gs o hwf hP ho hlen'
      exact ⟨h1, h2, h3.trans (by simp)⟩
    · simp only [disjStep, hx, Bool.cond_true]
      have hPl := hP.length_le
      obtain ⟨c1, c2, c3⟩ := conj_spec hlit x.1 gs (n + 3) 0 hwf hP (by omega)
        (by simp [hlen x (by simp)])
      have hc : conj n gs x.1 = x.1.foldl (conjStep n) (gs, n + 3, 0) := rfl
      rw [hc]
      set t := x.1.foldl (conjStep n) (gs, n + 3, 0)
      have ho' : o < t.1.length := ho.trans_le c1.prefix.length_le
      have e := Circuit.extends_snoc_free (g := .union o t.2.1) c1.wellFormed
        (by simp [Gate.preds, ho', c2]) rfl rfl
      obtain ⟨h1, h2, h3⟩ := ih (t.1 ++ [.union o t.2.1]) t.1.length e.wellFormed
        (hP.trans (c1.prefix.trans (List.prefix_append _ _))) (by simp) hlen'
      refine ⟨c1.trans_free (e.trans_free h1), h2, ?_⟩
      rw [h3, val_append_length (by simp), List.getElem_cons_zero]
      simp only [eval_union, Set.mem_union]
      rw [val_of_prefix c1.prefix ho, c3, val_of_prefix hP hU.1, hlen x (by simp)]
      simp only [hU.2, true_and, zero_add, or_assoc]

/-- The circuit of the reduction is well formed, has no more complex gates than `B`, and its
output contains `0` exactly when some accepted bit vector agrees with the answers
`∃ y ∈ I(B), x ∣ y` for the numbers `x` in `hs`. -/
private theorem build_spec {B : Circuit} (hB : B.WellFormed) (hs : List ℕ)
    (items : List (List Bool × Bool)) (hlen : ∀ x ∈ items, x.1.length = hs.length) :
    (build B hs items).WellFormed ∧
    (build B hs items).complexMulCount ≤ B.complexMulCount ∧
    (build B hs items).complexAddCount ≤ B.complexAddCount ∧
    (0 ∈ (build B hs items).eval ↔ ∃ x ∈ items, x.2 = true ∧
      ∀ j < hs.length, (x.1.getD j false = true ↔ ∃ y ∈ B.eval, hs.getD j 0 ∣ y)) := by
  have hn : 0 < B.gates.length := List.length_pos_iff.2 hB.1
  obtain ⟨hsetup, -, -, hE, hU⟩ := setup_spec hB
  obtain ⟨hext, hlenQ, hlitQ⟩ := queries_spec hB hs
  have hpre : B.gates ++ setupGates B.gates.length <+: queries B hs := hext.prefix
  have hP0len : (B.gates ++ setupGates B.gates.length).length = B.gates.length + 4 := by
    simp [setupGates]
  have hlit : ∀ j < hs.length, ∀ b, litIdx B.gates.length j b < (queries B hs).length ∧
      (0 ∈ val (queries B hs) (litIdx B.gates.length j b) ↔
        (b = true ↔ ∃ y ∈ B.eval, hs.getD j 0 ∣ y)) :=
    fun j hj b => ⟨hlenQ ▸ litIdx_lt hj b, hlitQ j hj b⟩
  have hUP : B.gates.length + 3 < (queries B hs).length ∧
      0 ∈ val (queries B hs) (B.gates.length + 3) := by
    refine ⟨by omega, ?_⟩
    rw [val_of_prefix hpre (by omega), hU]
    trivial
  obtain ⟨d1, d2, d3⟩ := disj_spec hlit hUP items (queries B hs) (B.gates.length + 2)
    hext.wellFormed (List.prefix_refl _) (by omega) hlen
  have hEP : val (queries B hs) (B.gates.length + 2) = ∅ := by
    rw [val_of_prefix hpre (by omega), hE]
  obtain ⟨-, hwf, hmul, hadd⟩ : B.Extends (build B hs items) 0 0 :=
    hsetup.trans_free <| hext.trans_free <| d1.trans_free <|
      Circuit.extends_snoc_free d1.wellFormed (by simpa [Gate.preds, disj] using d2) rfl rfl
  refine ⟨hwf, by simpa using hmul, by simpa using hadd, ?_⟩
  rw [build, Circuit.eval_snoc, eval_union, Set.mem_union, or_self]
  change 0 ∈ val (items.foldl (disjStep B.gates.length) (queries B hs, B.gates.length + 2)).1
    (items.foldl (disjStep B.gates.length) (queries B hs, B.gates.length + 2)).2 ↔ _
  rw [d3, hEP]
  simp

private theorem mem_allVecs {m : ℕ} {v : List Bool} : v ∈ allVecs m ↔ v.length = m := by
  induction m generalizing v with
  | zero => simp [allVecs]
  | succ m ih =>
    simp only [allVecs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, ih]
    constructor
    · rintro ⟨a, ha, rfl | rfl⟩ <;> simp [ha]
    · intro hv
      rcases List.eq_nil_or_concat v with rfl | ⟨a, b, rfl⟩
      · simp at hv
      · simp only [List.concat_eq_append, List.length_append, List.length_singleton,
          Nat.add_right_cancel_iff] at hv
        cases b
        · exact ⟨a, hv, .inl (List.concat_eq_append ..)⟩
        · exact ⟨a, hv, .inr (List.concat_eq_append ..)⟩

/-! ### Computability of the construction -/

private theorem primrec_const : Primrec Gate.const :=
  ((Primrec.of_equiv_symm (e := Gate.equivSum)).comp Primrec.sumInl).of_eq fun _ => rfl

private theorem primrec_union : Primrec₂ Gate.union :=
  ((Primrec.of_equiv_symm (e := Gate.equivSum)).comp
    (Primrec.sumInr.comp (Primrec.sumInl.comp Primrec.id))).of_eq fun ⟨_, _⟩ => rfl

private theorem primrec_inter : Primrec₂ Gate.inter :=
  ((Primrec.of_equiv_symm (e := Gate.equivSum)).comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInl.comp Primrec.id)))).of_eq
    fun ⟨_, _⟩ => rfl

private theorem primrec_compl : Primrec Gate.compl :=
  ((Primrec.of_equiv_symm (e := Gate.equivSum)).comp (Primrec.sumInr.comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInl)))).of_eq fun _ => rfl

private theorem primrec_mul : Primrec₂ Gate.mul :=
  ((Primrec.of_equiv_symm (e := Gate.equivSum)).comp (Primrec.sumInr.comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
      (Primrec.sumInr.comp Primrec.id)))))).of_eq fun ⟨_, _⟩ => rfl

private theorem primrec_circuit_mk : Primrec Circuit.mk :=
  (Primrec.of_equiv_symm (e := Circuit.equivList)).of_eq fun _ => rfl

private theorem primrec_addc {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) (c : ℕ) :
    Primrec fun a => f a + c :=
  Primrec.nat_add.comp hf (Primrec.const c)

private theorem primrec_litIdx : Primrec fun ((n, i, b) : ℕ × ℕ × Bool) => litIdx n i b :=
  (Primrec.nat_add.comp (Primrec.nat_add.comp (primrec_addc Primrec.fst 7)
    (Primrec.nat_mul.comp (Primrec.const 5) (Primrec.fst.comp Primrec.snd)))
    (Primrec.cond (Primrec.snd.comp Primrec.snd) (Primrec.const 0) (Primrec.const 1))).of_eq
    fun _ => rfl

private theorem primrec_queryStep :
    Primrec fun ((n, gs, x) : ℕ × List Gate × ℕ) => queryStep n gs x := by
  have hN : Primrec fun t : ℕ × List Gate × ℕ => t.1 := Primrec.fst
  have hL : Primrec fun t : ℕ × List Gate × ℕ => t.2.1.length :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd) <|
    Primrec.list_cons.comp (primrec_const.comp (Primrec.snd.comp Primrec.snd)) <|
    Primrec.list_cons.comp (primrec_mul.comp hL (primrec_addc hN 3)) <|
    Primrec.list_cons.comp (primrec_inter.comp (primrec_addc hL 1)
      (Primrec.nat_sub.comp hN (Primrec.const 1))) <|
    Primrec.list_cons.comp (primrec_mul.comp hN (primrec_addc hL 2)) <|
    Primrec.list_cons.comp (primrec_compl.comp (primrec_addc hL 3)) <|
    Primrec.const []).of_eq fun _ => rfl

private theorem primrec_conjStep :
    Primrec fun ((n, s, b) : ℕ × (List Gate × ℕ × ℕ) × Bool) => conjStep n s b := by
  have hS : Primrec fun t : ℕ × (List Gate × ℕ × ℕ) × Bool => t.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hG := Primrec.fst.comp hS
  have hI := Primrec.snd.comp (Primrec.snd.comp hS)
  exact (Primrec.pair (Primrec.list_concat.comp hG (primrec_inter.comp
      (Primrec.fst.comp (Primrec.snd.comp hS)) (primrec_litIdx.comp (Primrec.pair Primrec.fst
        (Primrec.pair hI (Primrec.snd.comp Primrec.snd))))))
    (Primrec.pair (Primrec.list_length.comp hG) (primrec_addc hI 1))).of_eq fun _ => rfl

private theorem primrec_conj :
    Primrec fun ((n, gs, v) : ℕ × List Gate × List Bool) => conj n gs v :=
  (Primrec.list_foldl (Primrec.snd.comp Primrec.snd)
    (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.pair (primrec_addc Primrec.fst 3) (Primrec.const 0)))
    (primrec_conjStep.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))).to₂).of_eq
    fun _ => rfl

private theorem primrec_disjStep :
    Primrec fun ((n, s, x) : ℕ × (List Gate × ℕ) × (List Bool × Bool)) => disjStep n s x := by
  have hS : Primrec fun t : ℕ × (List Gate × ℕ) × (List Bool × Bool) => t.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hX : Primrec fun t : ℕ × (List Gate × ℕ) × (List Bool × Bool) => t.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hC := primrec_conj.comp (Primrec.pair Primrec.fst
    (Primrec.pair (Primrec.fst.comp hS) (Primrec.fst.comp hX)))
  exact (Primrec.cond (Primrec.snd.comp hX)
    (Primrec.pair (Primrec.list_concat.comp (Primrec.fst.comp hC)
      (primrec_union.comp (Primrec.snd.comp hS) (Primrec.fst.comp (Primrec.snd.comp hC))))
      (Primrec.list_length.comp (Primrec.fst.comp hC))) hS).of_eq fun _ => rfl

private theorem primrec_build (B : Circuit) :
    Primrec fun p : List ℕ × List (List Bool × Bool) => build B p.1 p.2 := by
  have hQ : Primrec fun hs : List ℕ => queries B hs :=
    (Primrec.list_foldl Primrec.id (Primrec.const (B.gates ++ setupGates B.gates.length))
      (primrec_queryStep.comp (Primrec.pair (Primrec.const B.gates.length)
        (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))).to₂).of_eq
      fun _ => rfl
  have hD : Primrec fun p : List ℕ × List (List Bool × Bool) => disj B p.1 p.2 :=
    (Primrec.list_foldl Primrec.snd
      (Primrec.pair (hQ.comp Primrec.fst) (Primrec.const (B.gates.length + 2)))
      (primrec_disjStep.comp (Primrec.pair (Primrec.const B.gates.length)
        (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))).to₂).of_eq
      fun _ => rfl
  exact (primrec_circuit_mk.comp (Primrec.list_concat.comp (Primrec.fst.comp hD)
    (primrec_union.comp (Primrec.snd.comp hD) (Primrec.snd.comp hD)))).of_eq fun _ => rfl

private theorem primrec_allVecs : Primrec allVecs := by
  have hstep : Primrec₂ fun (_ : ℕ) (L : List (List Bool)) =>
      L.flatMap fun v => [v ++ [false], v ++ [true]] :=
    Primrec.list_flatMap Primrec.snd
      (Primrec.list_cons.comp (Primrec.list_concat.comp Primrec.snd (Primrec.const false))
        (Primrec.list_cons.comp (Primrec.list_concat.comp Primrec.snd (Primrec.const true))
          (Primrec.const []))).to₂
  refine (Primrec.nat_rec₁ [[]] hstep).of_eq fun m => ?_
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (fun L => L.flatMap fun v => [v ++ [false], v ++ [true]]) ih

end OfWitness

open Nat.RecursiveIn.KleenePost (halting)
open Cslib.Complexity (TTReducible)

/-- **Theorem 3.1's reduction, with all properties of the circuits**, from Lemma 3.5's witness
circuit `B` as a hypothesis: every set truth-table reducible to the halting problem many-one
reduces to membership of `0`, by well-formed circuits with no more complex gates than `B`. -/
theorem exists_reduction_of_witness_spec (B : Circuit) (hB : B.WellFormed) (h : ℕ → ℕ)
    (hh : Computable h) (hred : ∀ c, c ∈ halting ↔ ∃ x ∈ B.eval, h c ∣ x)
    {α : Type*} [Primcodable α] {A : Set α} (hA : TTReducible A halting) :
    ∃ f : α → Circuit, Computable f ∧ ∀ a, (f a).WellFormed ∧
      (f a).complexMulCount ≤ B.complexMulCount ∧ (f a).complexAddCount ≤ B.complexAddCount ∧
      (a ∈ A ↔ 0 ∈ (f a).eval) := by
  obtain ⟨r, q, d, ⟨hr, hq, hd⟩, hAd⟩ := hA
  let hs : α → List ℕ := fun a => (List.range (r a)).map fun i => h (q (a, i))
  let items : α → List (List Bool × Bool) := fun a =>
    (OfWitness.allVecs (r a)).map fun v => (v, d (a, v))
  have hhs : Computable hs :=
    Cslib.ForMathlib.Computable.list_map (Primrec.list_range.to_comp.comp hr) (hh.comp hq)
  have hitems : Computable items :=
    Cslib.ForMathlib.Computable.list_map (OfWitness.primrec_allVecs.to_comp.comp hr)
      (Computable.snd.pair hd)
  refine ⟨fun a => OfWitness.build B (hs a) (items a),
    (OfWitness.primrec_build B).to_comp.comp (hhs.pair hitems), fun a => ?_⟩
  have hlen : ∀ x ∈ items a, x.1.length = (hs a).length := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    simpa [hs] using OfWitness.mem_allVecs.1 hv
  obtain ⟨hwf, hmul, hadd, h0⟩ := OfWitness.build_spec hB (hs a) (items a) hlen
  refine ⟨hwf, hmul, hadd, ?_⟩
  rw [h0, hAd a]
  have hsj : ∀ j < r a, ((List.range (r a)).map fun i => h (q (a, i))).getD j 0 =
      h (q (a, j)) := fun j hj => by
    simp [List.getD_eq_getElem?_getD, hj]
  set ans := Cslib.Complexity.truthTableAnswers (q ⁻¹' halting) r a
  have hans : ans.length = r a := Cslib.Complexity.length_truthTableAnswers _ _ _
  have hansj : ∀ j < r a, (ans.getD j false = true ↔ q (a, j) ∈ halting) := fun j hj => by
    simp [ans, Cslib.Complexity.truthTableAnswers, List.getD_eq_getElem?_getD, hj]
  have heq : ∀ v : List Bool, v.length = r a →
      ((∀ j < r a, (v.getD j false = true ↔ q (a, j) ∈ halting)) ↔ v = ans) := by
    intro v hv
    constructor
    · intro H
      refine List.ext_getElem (by omega) fun j h1 h2 => ?_
      have := (H j (by omega)).trans (hansj j (by omega)).symm
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at this
      exact Bool.eq_iff_iff.2 this
    · rintro rfl
      exact hansj
  simp only [items, List.mem_map, hs, List.length_map, List.length_range]
  constructor
  · intro hdans
    refine ⟨_, ⟨ans, OfWitness.mem_allVecs.2 hans, rfl⟩, hdans, fun j hj => ?_⟩
    rw [hsj j hj, ← hred]
    exact hansj j hj
  · rintro ⟨_, ⟨v, hv, rfl⟩, hdv, H⟩
    have hv' := OfWitness.mem_allVecs.1 hv
    have : v = ans := (heq v hv').1 fun j hj => by
      rw [hred, ← hsj j hj]
      exact H j hj
    rwa [← this]

/-- **Theorem 3.1's reduction**, from Lemma 3.5's witness circuit as a hypothesis: if a
well-formed circuit `B` with at most `k` complex multiplications and `ℓ` complex additions and a
computable `h` satisfy `c ∈ halting ↔ ∃ x ∈ I(B), h c ∣ x`, then every set truth-table reducible to
the halting problem many-one reduces to `MCRestricted k ℓ`, with queried number `0`. -/
theorem exists_reduction_of_witness {k ℓ : ℕ} (B : Circuit) (hB : B.WellFormed)
    (hmul : B.complexMulCount ≤ k) (hadd : B.complexAddCount ≤ ℓ) (h : ℕ → ℕ)
    (hh : Computable h) (hred : ∀ c, c ∈ halting ↔ ∃ x ∈ B.eval, h c ∣ x)
    {α : Type*} [Primcodable α] {A : Set α} (hA : TTReducible A halting) :
    ∃ f : α → Circuit, Computable f ∧ ∀ a, a ∈ A ↔ (⟨f a, 0⟩ : Instance) ∈ MCRestricted k ℓ := by
  obtain ⟨f, hf, H⟩ := exists_reduction_of_witness_spec B hB h hh hred hA
  refine ⟨f, hf, fun a => ?_⟩
  obtain ⟨hw, hm, ha, hA⟩ := H a
  rw [hA]
  exact ⟨fun h0 => ⟨⟨hw, h0⟩, hm.trans hmul, ha.trans hadd⟩, fun hx => hx.1.2⟩

end Cslib.SetCircuit

