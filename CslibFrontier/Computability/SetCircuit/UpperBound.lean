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
import CslibFrontier.Foundations.Data.BitString.Primrec

/-!
# Membership for circuits over sets of natural numbers is truth-table reducible to halting

The membership problem `MC(∪, ∩, ‾, +, ×)` for circuits over sets of natural numbers is
truth-table reducible to the halting problem
[Barth et al., Corollary 16(3)][Barth2017EmptinessIntegerCircuits].
This is Lemma 3.4 of [Anonymous][Anonymous2026SetCircuits], which gives the upper bounds of its
Theorem 3.1 and Corollary 3.3. Barth et al.
derive it from a many-one equivalence of `MC` with an emptiness problem (Corollary 16(1)) and the
membership of the latter in `R_tt(Σ₁)` (Theorem 14(1)); the proof here is a direct one.

Whether `x` belongs to the value of a gate depends only on the membership of the numbers up to `x`
in the values of earlier gates, except for `0 ∈ X * Y`, which holds exactly when `0 ∈ X` and
`Y ≠ ∅` or `0 ∈ Y` and `X ≠ ∅`. So, given a guess `σ` of which gates compute nonempty sets, the
membership of `0, …, m` in the values of all gates is computable (`UpperBound.table`), and it is
correct at a gate whenever the guess is correct at the earlier gates. For each gate `k` and each
guess `σ` of length `k`, whether the computed value of gate `k` is nonempty is a `Σ⁰₁` question,
which many-one reduces to the halting problem. The reduction asks all these questions at once;
the combiner recovers the true nonemptiness bits gate by gate, each time reading the answer to
the question for the bits found so far, and then evaluates the output gate at the queried number.

The construction and its correctness proof are private.

## Main results

* `Cslib.SetCircuit.ttReducible_MC_halting`: `MC` is truth-table reducible to the halting problem.
* `Cslib.SetCircuit.ttReducible_MCRestricted_halting`: so is every restriction `MCRestricted k ℓ`.

## References

* [D. Barth, M. Beck, T. Dose, C. Glaßer, L. Michler, M. Technau, *Emptiness problems for integer
  circuits*][Barth2017EmptinessIntegerCircuits]
* [Anonymous, *Between Fortnow's undecidability theorem and the Goldbach circuit*
  (AI-generated, unrefereed)][Anonymous2026SetCircuits]
-/

public section

namespace Cslib.SetCircuit

namespace UpperBound

open scoped Pointwise

/-! ### Finite evaluation under a guess of the nonempty gates -/

/-- The bit of `x` in row `i`; rows and entries that are missing read `false`. -/
private def memAt (rows : List (List Bool)) (i x : ℕ) : Bool := (rows.getD i []).getD x false

/-- The guessed nonemptiness of gate `j`, among the gates with rows `rows`. -/
private def nonemptyAt (σ : List Bool) (rows : List (List Bool)) (j : ℕ) : Bool :=
  σ.getD j false && decide (j < rows.length)

/-- The bit of `x` in the row of a gate, from the rows of the earlier gates and the guess `σ`. -/
private def entry (σ : List Bool) (rows : List (List Bool)) (x : ℕ) : Gate → Bool
  | .const n => decide (x = n)
  | .union i j => memAt rows i x || memAt rows j x
  | .inter i j => memAt rows i x && memAt rows j x
  | .compl i => !memAt rows i x
  | .add i j => (List.range (x + 1)).any fun a => memAt rows i a && memAt rows j (x - a)
  | .mul i j => bif x == 0 then
      memAt rows i 0 && nonemptyAt σ rows j || memAt rows j 0 && nonemptyAt σ rows i
    else (List.range (x + 1)).any fun a =>
      decide (x % a = 0) && memAt rows i a && memAt rows j (x / a)

/-- The row of a gate: the bits of `0, …, m`. -/
private def row (σ : List Bool) (m : ℕ) (rows : List (List Bool)) (g : Gate) : List Bool :=
  (List.range (m + 1)).map fun x => entry σ rows x g

/-- The rows of all gates of `gs` under the guess `σ`. -/
private def table (gs : List Gate) (σ : List Bool) (m : ℕ) : List (List Bool) :=
  gs.foldl (fun rows g => rows ++ [row σ m rows g]) []

/- Boundary of the zero-product branch: at cutoff `0`, the circuit for `{0} * {7}` gets `0` in the
row of the product from the guessed nonemptiness bit of `{7}`, although the row `[false]` of `{7}`
has no true bit; with that bit guessed `false`, the product row reads `false`. -/
private example :
    table [.const 0, .const 7, .mul 0 1] [true, true] 0 = [[true], [false], [true]] ∧
      table [.const 0, .const 7, .mul 0 1] [true, false] 0 = [[true], [false], [false]] := by
  decide

/-! ### Correctness of the finite evaluation -/

private theorem entry_iff {σ : List Bool} {rows : List (List Bool)} {vals : List (Set ℕ)}
    {m x : ℕ} (hx : x ≤ m) (H : ∀ i y, y ≤ m → (memAt rows i y = true ↔ y ∈ vals.getD i ∅))
    (Hσ : ∀ j, nonemptyAt σ rows j = true ↔ (vals.getD j ∅).Nonempty) (g : Gate) :
    entry σ rows x g = true ↔ x ∈ g.eval vals := by
  cases g with
  | const n => simp [entry, Gate.eval]
  | union i j => simp [entry, Gate.eval, H _ _ hx]
  | inter i j => simp [entry, Gate.eval, H _ _ hx]
  | compl i =>
    simp only [entry, Gate.eval, Set.mem_compl_iff, ← H _ _ hx]
    simp
  | add i j =>
    simp only [entry, Gate.eval, List.any_eq_true, List.mem_range, Bool.and_eq_true, Set.mem_add]
    constructor
    · rintro ⟨a, ha, h₁, h₂⟩
      exact ⟨a, (H _ _ (by omega)).1 h₁, x - a, (H _ _ (by omega)).1 h₂, by omega⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, by omega, (H _ _ (by omega)).2 ha, (H _ _ (by omega)).2 (by simpa using hb)⟩
  | mul i j =>
    simp only [entry, Gate.eval, Set.mem_mul]
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp only [beq_self_eq_true, Bool.cond_true, Bool.or_eq_true, Bool.and_eq_true, H _ _ hx, Hσ,
        mul_eq_zero]
      constructor
      · rintro (⟨h0, b, hb⟩ | ⟨h0, a, ha⟩)
        · exact ⟨0, h0, b, hb, .inl rfl⟩
        · exact ⟨a, ha, 0, h0, .inr rfl⟩
      · rintro ⟨a, ha, b, hb, rfl | rfl⟩
        · exact .inl ⟨ha, b, hb⟩
        · exact .inr ⟨hb, a, ha⟩
    · simp only [beq_eq_false_iff_ne.2 hx0.ne', Bool.cond_false, List.any_eq_true, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨a, ha, ⟨hd, h₁⟩, h₂⟩
        exact ⟨a, (H _ _ (by omega)).1 h₁, x / a, (H _ _ ((Nat.div_le_self _ _).trans hx)).1 h₂,
          Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)⟩
      · rintro ⟨a, ha, b, hb, rfl⟩
        have ha0 : 0 < a := Nat.pos_of_mul_pos_right hx0
        have hb0 : 0 < b := Nat.pos_of_mul_pos_left hx0
        refine ⟨a, by nlinarith, ⟨Nat.mul_mod_right _ _, (H _ _ (by nlinarith)).2 ha⟩, ?_⟩
        rw [Nat.mul_div_cancel_left _ ha0]
        exact (H _ _ (by nlinarith)).2 hb

private theorem table_append (gs : List Gate) (g : Gate) (σ : List Bool) (m : ℕ) :
    table (gs ++ [g]) σ m = table gs σ m ++ [row σ m (table gs σ m) g] := by
  simp only [table, List.foldl_append, List.foldl_cons, List.foldl_nil]

@[simp] private theorem length_table (gs : List Gate) (σ : List Bool) (m : ℕ) :
    (table gs σ m).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => simp [table_append, ih]

private theorem memAt_of_le {rows : List (List Bool)} {i : ℕ} (hi : rows.length ≤ i) (x : ℕ) :
    memAt rows i x = false := by
  simp [memAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private theorem getD_values_of_le {gs : List Gate} {i : ℕ} (hi : gs.length ≤ i) :
    (Circuit.mk gs).values.getD i ∅ = ∅ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hi)]
  rfl

/-- **Correctness of the finite evaluation**: the row of gate `k` lists the members up to `m` of
its value, when the guess is correct at all earlier gates. -/
private theorem table_spec (σ : List Bool) (m : ℕ) (gs : List Gate) {k : ℕ} (hk : k < gs.length)
    (hσ : ∀ j < k, (σ.getD j false = true ↔ ((Circuit.mk gs).values.getD j ∅).Nonempty))
    {x : ℕ} (hx : x ≤ m) :
    memAt (table gs σ m) k x = true ↔ x ∈ (Circuit.mk gs).values.getD k ∅ := by
  induction gs using List.reverseRecOn generalizing k x with
  | nil => simp at hk
  | append_singleton gs g ih =>
    have hval : ∀ j < gs.length,
        (Circuit.mk (gs ++ [g])).values.getD j ∅ = (Circuit.mk gs).values.getD j ∅ :=
      fun j hj => Circuit.getD_values_append gs [g] hj
    have hlen : (table gs σ m).length = gs.length := length_table ..
    have hσ' : ∀ k' ≤ k, k' ≤ gs.length →
        ∀ j < k', (σ.getD j false = true ↔ ((Circuit.mk gs).values.getD j ∅).Nonempty) :=
      fun _ h₁ h₂ j hj => (hσ j (by omega)).trans (by rw [hval j (by omega)])
    rw [table_append]
    rcases Nat.lt_or_ge k gs.length with hk' | hk'
    · have : memAt (table gs σ m ++ [row σ m (table gs σ m) g]) k x =
          memAt (table gs σ m) k x := by
        simp only [memAt, List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hk')]
      rw [this, hval k hk']
      exact ih hk' (hσ' k le_rfl hk'.le) hx
    · have hk'' : k = gs.length := by
        simp only [List.length_append, List.length_singleton] at hk
        omega
      subst hk''
      have hrow : memAt (table gs σ m ++ [row σ m (table gs σ m) g]) gs.length x =
          entry σ (table gs σ m) x g := by
        simp [memAt, List.getD_eq_getElem?_getD, hlen, row, Nat.lt_succ_of_le hx]
      have hv : (Circuit.mk (gs ++ [g])).values.getD gs.length ∅ = g.eval (Circuit.mk gs).values :=
        Circuit.getD_values_snoc_length ⟨gs⟩ g
      rw [hrow, hv]
      refine entry_iff hx (fun i y hy => ?_) (fun j => ?_) g
      · rcases Nat.lt_or_ge i gs.length with hi | hi
        · exact ih hi (hσ' i (by omega) hi.le) hy
        · rw [memAt_of_le (hlen.symm ▸ hi)]
          rw [getD_values_of_le hi]
          simp
      · rcases Nat.lt_or_ge j gs.length with hj | hj
        · simp only [nonemptyAt, hlen, hj, decide_true, Bool.and_true]
          exact hσ' _ le_rfl le_rfl j hj
        · simp only [nonemptyAt, hlen, not_lt.2 hj, decide_false, Bool.and_false,
            Bool.false_eq_true, false_iff]
          rw [getD_values_of_le hj]
          simp

/-! ### The queries and the recovery of the nonempty gates -/

/-- Whether `m` is in the computed row of gate `k` under the guess `σ`. -/
private def probe (gs : List Gate) (k : ℕ) (σ : List Bool) (m : ℕ) : Bool :=
  memAt (table gs σ m) k m

/-- Under a guess that is correct below gate `k`, some `m` is in the computed row of gate `k`
exactly when gate `k` computes a nonempty set. -/
private theorem exists_probe_iff {gs : List Gate} {k : ℕ} {σ : List Bool} (hk : k < gs.length)
    (hσ : ∀ j < k, (σ.getD j false = true ↔ ((Circuit.mk gs).values.getD j ∅).Nonempty)) :
    (∃ m, probe gs k σ m = true) ↔ ((Circuit.mk gs).values.getD k ∅).Nonempty :=
  ⟨fun ⟨m, h⟩ => ⟨m, (table_spec σ m gs hk hσ le_rfl).1 h⟩,
    fun ⟨m, h⟩ => ⟨m, (table_spec σ m gs hk hσ le_rfl).2 h⟩⟩

/-- The search for a member of the computed row of gate `p.2.1` under the guess `p.2.2`. -/
private def search (p : List Gate × ℕ × List Bool) : Part ℕ :=
  Nat.rfind ((fun m => probe p.1 p.2.1 p.2.2 m : ℕ → Bool) : ℕ →. Bool)

private theorem search_dom (p : List Gate × ℕ × List Bool) :
    (search p).Dom ↔ ∃ m, probe p.1 p.2.1 p.2.2 m = true :=
  Nat.rfind_dom.trans ⟨fun ⟨n, h, _⟩ => ⟨n, (Part.mem_some_iff.1 h).symm⟩,
    fun ⟨n, h⟩ => ⟨n, h ▸ Part.mem_some _, fun _ => trivial⟩⟩

/-- The pairs of a gate `k < n` and a guess of length `k`, the questions of the reduction. -/
private def pairs (n : ℕ) : List (ℕ × List Bool) :=
  (List.range n).flatMap fun k => (BitString.enumList k).map fun v => (k, v)

private theorem mem_pairs {n : ℕ} {v : List Bool} (hv : v.length < n) :
    (v.length, v) ∈ pairs n :=
  List.mem_flatMap.2 ⟨v.length, List.mem_range.2 hv,
    List.mem_map.2 ⟨v, BitString.mem_enumList.2 rfl, rfl⟩⟩

/-- The first `k` nonemptiness bits recovered from the answers `w` to the questions `pairs n`. -/
private def recoverUpTo (n : ℕ) (w : List Bool) (k : ℕ) : List Bool :=
  (List.range k).foldl (fun σ k => σ ++ [w.getD ((pairs n).idxOf (k, σ)) false]) []

/-- **Recovery of the nonempty gates**: reading the answers to the questions `pairs n`, the
recovered bits are the nonemptiness bits of the gates. -/
private theorem recoverUpTo_spec {gs : List Gate} {w : List Bool}
    (hw : ∀ i < (pairs gs.length).length, (w.getD i false = true ↔
      ∃ m, probe gs ((pairs gs.length).getD i (0, [])).1 ((pairs gs.length).getD i (0, [])).2 m
        = true))
    {k : ℕ} (hk : k ≤ gs.length) : (recoverUpTo gs.length w k).length = k ∧
      ∀ j < k, ((recoverUpTo gs.length w k).getD j false = true ↔
        ((Circuit.mk gs).values.getD j ∅).Nonempty) := by
  induction k with
  | zero => simp [recoverUpTo]
  | succ k ih =>
    obtain ⟨hlen, hσ⟩ := ih (by omega)
    set σ := recoverUpTo gs.length w k
    have hstep : recoverUpTo gs.length w (k + 1) =
        σ ++ [w.getD ((pairs gs.length).idxOf (k, σ)) false] := by
      simp only [recoverUpTo, List.range_succ, List.foldl_append, List.foldl_cons,
        List.foldl_nil, σ]
    have hmem : (k, σ) ∈ pairs gs.length := hlen ▸ mem_pairs (by omega)
    have hidx := List.idxOf_lt_length_of_mem hmem
    have hget : (pairs gs.length).getD ((pairs gs.length).idxOf (k, σ)) (0, []) = (k, σ) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
        List.getElem_idxOf hidx]
    have hbit : w.getD ((pairs gs.length).idxOf (k, σ)) false = true ↔
        ((Circuit.mk gs).values.getD k ∅).Nonempty :=
      (hw _ hidx).trans (by
        rw [hget]
        exact exists_probe_iff (by omega) hσ)
    rw [hstep]
    refine ⟨by simp [hlen], fun j hj => ?_⟩
    rcases Nat.lt_or_ge j k with hj' | hj'
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
      exact hσ j hj'
    · obtain rfl : j = k := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simpa [hlen] using hbit

/-! ### Well-formedness and the combiner -/

/-- The well-formedness check of a list of gates. -/
private def wfCheck (gs : List Gate) : Bool :=
  decide (0 < gs.length) &&
    (List.range gs.length).all fun k => (gs.getD k (.const 0)).preds.all (· < k)

private theorem wfCheck_iff (C : Circuit) : wfCheck C.gates = true ↔ C.WellFormed := by
  simp only [wfCheck, Bool.and_eq_true, decide_eq_true_eq, List.length_pos_iff,
    List.all_eq_true, List.mem_range, decide_eq_true_eq, Circuit.WellFormed]
  refine and_congr_right fun _ => forall_congr' fun k => ⟨fun h hk => ?_, fun h hk => ?_⟩
  · simpa [List.getD_eq_getElem?_getD, hk] using h hk
  · simpa [List.getD_eq_getElem?_getD, hk] using h hk

/-- The combiner: check well-formedness, recover the nonempty gates from the answers, and read
the queried number off the row of the output gate. -/
private def combiner (x : Instance × List Bool) : Bool :=
  wfCheck x.1.circuit.gates && memAt (table x.1.circuit.gates
    (recoverUpTo x.1.circuit.gates.length x.2 x.1.circuit.gates.length) x.1.query)
      (x.1.circuit.gates.length - 1) x.1.query

private theorem mem_MC_iff_combiner {x : Instance} {w : List Bool}
    (hw : ∀ i < (pairs x.circuit.gates.length).length, (w.getD i false = true ↔
      ∃ m, probe x.circuit.gates ((pairs x.circuit.gates.length).getD i (0, [])).1
        ((pairs x.circuit.gates.length).getD i (0, [])).2 m = true)) :
    x ∈ MC ↔ combiner (x, w) = true := by
  obtain ⟨⟨gs⟩, q⟩ := x
  dsimp only at hw ⊢
  simp only [MC, Set.mem_ofPred_eq, combiner, Bool.and_eq_true, ← wfCheck_iff]
  refine and_congr_right fun hwf => ?_
  have hn : 0 < gs.length :=
    List.length_pos_iff.2 ((wfCheck_iff ⟨gs⟩).1 hwf).1
  have hσ := (recoverUpTo_spec hw le_rfl).2
  rw [table_spec _ _ _ (by omega) (fun j hj => hσ j (by omega)) le_rfl,
    Circuit.eval_eq_getD_values]

/-! ### Primitive recursiveness -/

open Primrec

/-- Case analysis on a gate with primitive recursive branches is primitive recursive. -/
private theorem primrec_gate_cases {α β : Type*} [Primcodable α] [Primcodable β] {f : α → Gate}
    {c co : α → ℕ → β} {u n ad mu : α → ℕ × ℕ → β} (hf : Primrec f) (hc : Primrec₂ c)
    (hu : Primrec₂ u) (hn : Primrec₂ n) (hco : Primrec₂ co) (had : Primrec₂ ad)
    (hmu : Primrec₂ mu) :
    Primrec fun a => match f a with
      | .const k => c a k
      | .union i j => u a (i, j)
      | .inter i j => n a (i, j)
      | .compl i => co a i
      | .add i j => ad a (i, j)
      | .mul i j => mu a (i, j) :=
  (sumCasesOn ((Primrec.of_equiv (e := Gate.equivSum)).comp hf) hc <| to₂ <|
    sumCasesOn snd (hu.comp (fst.comp fst) snd).to₂ <| to₂ <|
    sumCasesOn snd (hn.comp (fst.comp (fst.comp fst)) snd).to₂ <| to₂ <|
    sumCasesOn snd (hco.comp (fst.comp (fst.comp (fst.comp fst))) snd).to₂ <| to₂ <|
    sumCasesOn snd (had.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))) snd).to₂
      (hmu.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))) snd).to₂).of_eq fun a => by
    cases f a <;> rfl

private theorem primrec_memAt {α : Type*} [Primcodable α] {r : α → List (List Bool)}
    {i x : α → ℕ} (hr : Primrec r) (hi : Primrec i) (hx : Primrec x) :
    Primrec fun a => memAt (r a) (i a) (x a) :=
  (list_getD false).comp ((list_getD []).comp hr hi) hx

private theorem primrec_nonemptyAt {α : Type*} [Primcodable α] {s : α → List Bool}
    {r : α → List (List Bool)} {j : α → ℕ} (hs : Primrec s) (hr : Primrec r) (hj : Primrec j) :
    Primrec fun a => nonemptyAt (s a) (r a) (j a) :=
  Primrec.and.comp ((list_getD false).comp hs hj) (nat_lt.decide.comp hj (list_length.comp hr))

private theorem primrec_entry {α : Type*} [Primcodable α] {s : α → List Bool}
    {r : α → List (List Bool)} {x : α → ℕ} {g : α → Gate} (hs : Primrec s) (hr : Primrec r)
    (hx : Primrec x) (hg : Primrec g) : Primrec fun a => entry (s a) (r a) (x a) (g a) := by
  have hi : Primrec fun q : α × (ℕ × ℕ) => q.2.1 := fst.comp snd
  have hj : Primrec fun q : α × (ℕ × ℕ) => q.2.2 := snd.comp snd
  have hs' := hs.comp (fst (α := α) (β := ℕ × ℕ))
  have hr' := hr.comp (fst (α := α) (β := ℕ × ℕ))
  have hx' := hx.comp (fst (α := α) (β := ℕ × ℕ))
  have hm := fun {f h : α × (ℕ × ℕ) → ℕ} (hf : Primrec f) (hh : Primrec h) =>
    primrec_memAt hr' hf hh
  have hadd := list_any (list_range.comp (succ.comp hx')) (Primrec.and.comp
    (primrec_memAt (hr'.comp fst) (hi.comp fst) snd)
    (primrec_memAt (hr'.comp fst) (hj.comp fst) (nat_sub.comp (hx'.comp fst) snd))).to₂
  have hmul := list_any (list_range.comp (succ.comp hx')) (Primrec.and.comp (Primrec.and.comp
    (Primrec.eq.decide.comp (nat_mod.comp (hx'.comp fst) snd) (const 0))
    (primrec_memAt (hr'.comp fst) (hi.comp fst) snd))
    (primrec_memAt (hr'.comp fst) (hj.comp fst) (nat_div.comp (hx'.comp fst) snd))).to₂
  have hmul0 := Primrec.or.comp
    (Primrec.and.comp (hm hi (const 0)) (primrec_nonemptyAt hs' hr' hj))
    (Primrec.and.comp (hm hj (const 0)) (primrec_nonemptyAt hs' hr' hi))
  refine (primrec_gate_cases hg (Primrec.eq.decide.comp (hx.comp fst) snd).to₂
    (Primrec.or.comp (hm hi hx') (hm hj hx')).to₂ (Primrec.and.comp (hm hi hx') (hm hj hx')).to₂
    (Primrec.not.comp (primrec_memAt (hr.comp fst) snd (hx.comp fst))).to₂ hadd.to₂
    (Primrec.cond (Primrec.beq.comp hx' (const 0)) hmul0 hmul).to₂).of_eq fun a => ?_
  cases g a <;> rfl

private theorem primrec_table :
    Primrec fun p : List Gate × List Bool × ℕ => table p.1 p.2.1 p.2.2 := by
  have hrow : Primrec fun q : (List Gate × List Bool × ℕ) × List (List Bool) × Gate =>
      row q.1.2.1 q.1.2.2 q.2.1 q.2.2 :=
    list_map (list_range.comp (succ.comp (snd.comp (snd.comp fst))))
      (primrec_entry (fst.comp (snd.comp (fst.comp fst))) (fst.comp (snd.comp fst)) snd
        (snd.comp (snd.comp fst))).to₂
  exact (list_foldl fst (const []) (list_concat.comp (fst.comp snd) hrow).to₂).of_eq fun _ => rfl

private theorem primrec_probe :
    Primrec fun p : (List Gate × ℕ × List Bool) × ℕ => probe p.1.1 p.1.2.1 p.1.2.2 p.2 :=
  primrec_memAt (primrec_table.comp (pair (fst.comp fst) (pair (snd.comp (snd.comp fst)) snd)))
    (fst.comp (snd.comp fst)) snd

private theorem partrec_search : Partrec search := by
  have h : Computable₂ fun (p : List Gate × ℕ × List Bool) m => probe p.1 p.2.1 p.2.2 m :=
    primrec_probe.to_comp
  exact Partrec.rfind h.partrec₂

private theorem primrec_pairs : Primrec pairs :=
  list_flatMap (list_range.comp Primrec.id) (list_map (BitString.primrec_enumList.comp snd)
    (pair (snd.comp fst) snd).to₂).to₂

private theorem primrec_recover :
    Primrec fun p : ℕ × List Bool => recoverUpTo p.1 p.2 p.1 :=
  list_foldl (list_range.comp fst) (const [])
    (list_concat.comp (fst.comp snd) ((list_getD false).comp (snd.comp fst)
      (list_idxOf.comp (pair (snd.comp snd) (fst.comp snd)) (primrec_pairs.comp
        (fst.comp fst))))).to₂ |>.of_eq fun _ => by
    rw [lawful_beq_subsingleton instBEqOfDecidableEq instBEqProd]
    rfl

private theorem primrec_preds : Primrec Gate.preds := by
  have h₂ : Primrec₂ fun (_ : Gate) (ij : ℕ × ℕ) => [ij.1, ij.2] :=
    list_cons.comp (fst.comp snd) (list_cons.comp (snd.comp snd) (const []))
  have h₁ : Primrec₂ fun (_ : Gate) (i : ℕ) => [i] := list_cons.comp snd (const [])
  have h₀ : Primrec₂ fun (_ : Gate) (_ : ℕ) => ([] : List ℕ) := const []
  exact (primrec_gate_cases Primrec.id h₀ h₂ h₂ h₁ h₂ h₂).of_eq fun g => by cases g <;> rfl

private theorem primrec_wfCheck : Primrec wfCheck :=
  Primrec.and.comp (nat_lt.decide.comp (const 0) list_length) (list_all
    (list_range.comp list_length) (list_all (primrec_preds.comp ((list_getD (Gate.const 0)).comp
      fst snd)) (nat_lt.decide.comp snd (snd.comp fst)).to₂).to₂)

private theorem primrec_gates : Primrec fun x : Instance => x.circuit.gates :=
  ((Primrec.of_equiv (e := Circuit.equivList)).comp
    (fst.comp (Primrec.of_equiv (e := Instance.equivProd)))).of_eq fun _ => rfl

private theorem primrec_query : Primrec fun x : Instance => x.query :=
  snd.comp (Primrec.of_equiv (e := Instance.equivProd))

private theorem primrec_combiner : Primrec combiner := by
  have hg := primrec_gates.comp (fst (α := Instance) (β := List Bool))
  have hq := primrec_query.comp (fst (α := Instance) (β := List Bool))
  have hn := list_length.comp hg
  refine (Primrec.and.comp (primrec_wfCheck.comp hg) (primrec_memAt
    (primrec_table.comp (pair hg (pair (primrec_recover.comp (pair hn snd)) hq)))
    (nat_sub.comp hn (const 1)) hq)).of_eq fun _ => ?_
  rfl

private theorem primrec_gates' : Primrec Circuit.gates :=
  (Primrec.of_equiv (e := Circuit.equivList)).of_eq fun _ => rfl

private theorem primrec_isInputAt : Primrec fun p : Circuit × ℕ => p.1.IsInputAt p.2 := by
  have hc : Primrec₂ fun (_ : (Circuit × ℕ) × Gate) (_ : ℕ) => true := const true
  have h₁ : Primrec₂ fun (_ : (Circuit × ℕ) × Gate) (_ : ℕ) => false := const false
  have h₂ : Primrec₂ fun (_ : (Circuit × ℕ) × Gate) (_ : ℕ × ℕ) => false := const false
  refine (option_casesOn (list_getElem?.comp (primrec_gates'.comp fst) snd) (const false)
    (primrec_gate_cases snd hc h₂ h₂ h₁ h₂ h₂).to₂).of_eq fun p => ?_
  simp only [Circuit.IsInputAt]
  rcases p.1.gates[p.2]? with _ | g
  · rfl
  · cases g <;> rfl

private theorem primrec_isComplex {isAdd : Bool} :
    Primrec₂ fun (C : Circuit) (g : Gate) =>
      bif isAdd then C.isComplexAdd g else C.isComplexMul g := by
  have h₁ : Primrec₂ fun (_ : Circuit × Gate) (_ : ℕ) => false := const false
  have h₂ : Primrec₂ fun (_ : Circuit × Gate) (_ : ℕ × ℕ) => false := const false
  have h : Primrec₂ fun (q : Circuit × Gate) (ij : ℕ × ℕ) =>
      !q.1.IsInputAt ij.1 && !q.1.IsInputAt ij.2 :=
    Primrec.and.comp (Primrec.not.comp (primrec_isInputAt.comp (pair (fst.comp fst)
      (fst.comp snd)))) (Primrec.not.comp (primrec_isInputAt.comp (pair (fst.comp fst)
      (snd.comp snd))))
  cases isAdd
  · exact (primrec_gate_cases snd h₁ h₂ h₂ h₁ h₂ h).of_eq fun q => by cases q.2 <;> rfl
  · exact (primrec_gate_cases snd h₁ h₂ h₂ h₁ h h₂).of_eq fun q => by cases q.2 <;> rfl

private theorem primrec_complexMulCount : Primrec Circuit.complexMulCount :=
  Cslib.ForMathlib.Primrec.list_countP primrec_gates' (primrec_isComplex (isAdd := false))

private theorem primrec_complexAddCount : Primrec Circuit.complexAddCount :=
  Cslib.ForMathlib.Primrec.list_countP primrec_gates' (primrec_isComplex (isAdd := true))

end UpperBound

open Nat.RecursiveIn.KleenePost (halting)
open Cslib.Complexity (TTReducible)

/-- **Lemma 3.4** of [Anonymous][Anonymous2026SetCircuits]
[Barth et al., Corollary 16(3)][Barth2017EmptinessIntegerCircuits]: the membership problem
`MC(∪, ∩, ‾, +, ×)` for circuits over sets of natural numbers is truth-table reducible to the
halting problem. -/
theorem ttReducible_MC_halting : TTReducible MC halting := by
  obtain ⟨K, hK, hKdom⟩ := Nat.RecursiveIn.KleenePost.exists_primrec_dom_iff_mem_halting
    UpperBound.partrec_search
  let P : Instance → List (ℕ × List Bool) := fun x => UpperBound.pairs x.circuit.gates.length
  have hP : Primrec P := UpperBound.primrec_pairs.comp (Primrec.list_length.comp
    UpperBound.primrec_gates)
  refine ⟨fun x => (P x).length, fun p => K (p.1.circuit.gates, (P p.1).getD p.2 (0, [])),
    UpperBound.combiner, ⟨(Primrec.list_length.comp hP).to_comp, (hK.comp (Primrec.pair
      (UpperBound.primrec_gates.comp Primrec.fst) ((Primrec.list_getD (0, [])).comp
        (hP.comp Primrec.fst) Primrec.snd))).to_comp, UpperBound.primrec_combiner.to_comp⟩,
    fun x => UpperBound.mem_MC_iff_combiner fun i hi => ?_⟩
  refine Iff.trans ?_ ((UpperBound.search_dom (x.circuit.gates, (P x).getD i (0, []))).symm.trans
    (hKdom _)).symm
  simp [Cslib.Complexity.truthTableAnswers, List.getD_eq_getElem?_getD, hi, P]


/-- **Lemma 3.4** (upper bound) for the restricted problems: membership for circuits with at most
`k` complex multiplications and `ℓ` complex additions is truth-table reducible to the halting
problem. -/
theorem ttReducible_MCRestricted_halting (k ℓ : ℕ) : TTReducible (MCRestricted k ℓ) halting := by
  let f : Instance → Instance := fun x =>
    if x.circuit.complexMulCount ≤ k ∧ x.circuit.complexAddCount ≤ ℓ then x else ⟨⟨[]⟩, 0⟩
  have hc : Primrec Instance.circuit :=
    Primrec.fst.comp (Primrec.of_equiv (e := Instance.equivProd))
  have hf : Computable f := (Primrec.ite (PrimrecPred.and
    (Primrec.nat_le.comp (UpperBound.primrec_complexMulCount.comp hc) (Primrec.const k))
    (Primrec.nat_le.comp (UpperBound.primrec_complexAddCount.comp hc) (Primrec.const ℓ)))
    Primrec.id (Primrec.const _)).to_comp
  refine Complexity.TTReducible.of_manyOneReducible_left ⟨f, hf, fun x => ?_⟩
    ttReducible_MC_halting
  simp only [f]
  split_ifs with h
  · exact ⟨And.left, fun hx => ⟨hx, h⟩⟩
  · exact ⟨fun hx => absurd hx.2 h, fun hx => (hx.1.1 rfl).elim⟩

end Cslib.SetCircuit
