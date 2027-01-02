/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.Sort.Segmented.Routes
import CslibFrontier.Algorithms.PRAM.Sort.Segmented.Join
import CslibFrontier.Algorithms.PRAM.Sort.Segmented.Refresh
import CslibFrontier.Algorithms.PRAM.Sort.Segmented.Sampling

/-!
# The segmented Cole pipeline

Four barriers initialize all lists. Each stage takes five barriers,
independent of height and of the number or lengths of segments. Forming
new samples and finding starting cuts read the same post-merge snapshot.
The same barrier clears the cross column for the next exchange. At stage
`3 * R` every root holds the sorted list of precisely its segment.
-/

public section

namespace Cslib.PRAM.Segmented

open Algorithms.Cole Algorithms.Cole.Segmented Algorithms.Cole.Links

variable {D R w : ℕ}

/-- Only the leaves have nonempty working lists at stage zero. -/
private def initialTerm (p : Part) : ℕ → ℕ → TableTerm (Column R)
  | 0, i => leafTerm p i
  | _ + 1, _ => .lit 0

private theorem empty_part (p : Part) (x : ℕ) : part p ∅ x = 0 := by
  cases p <;> simp [part, count, next_eq_zero_iff]

private inductive Output
  | sample (p : Part)
  | cut (b : Bool)
  | clear
  deriving DecidableEq

private def target : Output → Field
  | .sample p => .sent p
  | .cut b => .cut b
  | .clear => .cross

private def update (D R : ℕ) (f : Part → ℕ → ℕ → TableTerm (Column R))
    (k : Bool → ℕ → ℕ → TableTerm (Column R)) : List (Batch (Column R)) :=
  parallel D R [.sample .head, .sample .rank, .sample .back, .sample .link,
    .cut false, .cut true, .clear] target fun
    | .sample p => f p
    | .cut b => k b
    | .clear => fun _ _ => .lit 0

private theorem update_spec (W : Width D w) {A : Layout D R} {U F F' : Bank}
    {C C' : Bool → Matrix} {old : Matrix} {f : Part → ℕ → ℕ → TableTerm (Column R)}
    {k : Bool → ℕ → ℕ → TableTerm (Column R)}
    (samples : ∀ p, ∀ h ≤ R, ∀ i < D,
      Produces D R w (image A U F C old) (f p h i) (F' p h i))
    (cuts : ∀ b, ∀ h ≤ R, ∀ i < D,
      Produces D R w (image A U F C old) (k b h i) (C' b h i)) :
    Stage D R w (image A U F C old) (update D R f k) (image A U F' C' 0) ((R + 1) * (D * 7)) := by
  unfold update
  refine parallel_spec (width := 7) W ?_ (by decide) (by decide) ?_ ?_ ?_
  · intro x y
    cases x <;> cases y <;> simp [target]
  · intro a
    cases a with
    | sample p => cases p <;> decide
    | cut b => cases b <;> decide
    | clear => decide
  · intro a ha
    cases a with
    | sent p => exact (ha (.sample p) rfl).elim
    | cut b => exact (ha (.cut b) rfl).elim
    | cross => exact (ha .clear rfl).elim
    | _ => rfl
  · rintro (p | b | _)
    · exact samples p
    · exact cuts b
    · exact fun _ _ _ _ => produces_zero rfl

/-- Four passes over at most three fields each. Heads share the scratch-clearing pass. -/
private def init (D R : ℕ) (fs : List Field) : List (Batch (Column R)) :=
  Batch.many D (fs ×ˢ List.finRange (R + 1)) fun a i =>
    match a.1 with
    | .work p => initialTerm p a.2 i
    | _ => .lit 0

private def initLists (D R : ℕ) : List (List (Batch (Column R))) :=
  [init D R [.work .rank, .work .back, .work .link],
    init D R [.sent .rank, .sent .back, .sent .link],
    init D R [.cut false, .cut true], init D R [.work .head, .sent .head, .cross]]

/-- The arrays at a boundary between stages. -/
@[expose] def state (A : Layout D R) (s : ℕ) : Image :=
  image A (working A s) (samples A s) (cuts A s) 0

private def initialized (A : Layout D R) (fs : List Field) (S : Image) : Image :=
  fun a => if a ∈ fs then state A 0 a else S a

private theorem init_fixed {A : Layout D R} {S : Image} (G : Fixed S A) (fs : List Field) :
    Fixed (initialized A fs S) A := by
  constructor <;> simp [initialized, state, image, G.key, G.anchor, G.right, G.side]

private theorem init_spec (W : Width D w) {A : Layout D R} {S : Image} (G : Fixed S A)
    (fs : List Field) (nd : fs.Nodup) (size : fs.length ≤ 3)
    (scratch : ∀ a ∈ fs, a ≠ .key ∧ a ≠ .anchor ∧ a ≠ .side ∧ a ≠ .right) :
    Stage D R w S (init D R fs) (initialized A fs S) := by
  refine Batch.many_spec (nd.product (List.nodup_finRange _)) (fun _ _ => rfl)
    W.size.le ?_ ?_ ?_
  · rw [List.length_product, List.length_finRange, Nat.mul_comm fs.length,
      Nat.mul_assoc, Nat.mul_comm fs.length]
    exact lanes_cover D R size
  · rintro ⟨a, h⟩ ha
    have : a ∉ fs := fun e => ha (List.mem_product.mpr ⟨e, List.mem_finRange _⟩)
    simp [view, initialized, this]
  · rintro ⟨a, h⟩ ha i hi
    have mem := (List.mem_product.mp ha).1
    obtain ⟨key, anchor, side, right⟩ := scratch a mem
    simp only [view, initialized, ite_eq_left mem]
    cases a <;> try contradiction
    · rename_i p
      cases h using Fin.cases with
      | zero =>
        refine ⟨leafTerm_eval W G hi p 0, ?_, ?_⟩ <;> cases p <;>
          simp [initialTerm, leafTerm, mergeSteps, mergeRegs, TableTerm.steps,
            TableTerm.registers, val]
      | succ h =>
        exact produces_zero (by simp [state, image, working, bank, A.work_start, empty_part])
    · exact produces_zero (by simp [state, image, samples, bank, A.sent_start, empty_part])
    · exact produces_zero (by cases h using Fin.cases <;> simp [state, image, cuts, A.work_start])
    · exact produces_zero rfl

private theorem initLists_spec (W : Width D w) (A : Layout D R) (U F : Bank) (C : Bool → Matrix)
    (old : Matrix) :
    Trace D R w (image A U F C old) (initLists D R) (state A 0) := by
  have done {S T : Image} (e : S = T) : Trace D R w S [] T := by rw [e]; exact .nil _
  have g := fixed_image A U F C old
  refine .cons (init_spec W g _ (by simp) (by decide) (by simp))
    (.cons (init_spec W (init_fixed g _) _ (by simp) (by decide) (by simp))
      (.cons (init_spec W (init_fixed (init_fixed g _) _) _ (by simp) (by decide) (by simp))
        (.cons (init_spec W (init_fixed (init_fixed (init_fixed g _) _) _) _
          (by simp) (by decide) (by simp)) ?_)))
  apply done
  funext a
  cases a <;> first
    | rename_i p; cases p <;> simp [initialized]
    | simp [initialized, state, image]

/-! ### Skip levels with no changes

Working sets first become nonempty after stage `2*h` and are final by
`3*h`. Sending the last two samples takes two more stages. An exchange
is useful only with old pivots and new keys. All tests below are static.
-/

private def growing (s h : ℕ) : Bool := decide (2 * h ≤ s ∧ s < 3 * h)

private def routing (s h : ℕ) : Bool := decide (2 * h < s ∧ s < 3 * h)

private def needed (s : ℕ) (a : Column R) : Bool :=
  let h := a.2.val
  match a.1 with
  | .sent _ => decide (2 * h < s ∧ s < 3 * h + 2)
  | _ => growing s h

variable {h s : ℕ} (A : Layout D R)

private theorem work_fixed (off : growing s h = false) (p : Part) :
    working A (s + 1) p h = working A s p h := by
  simp only [growing, decide_eq_false_iff_not] at off
  funext i
  dsimp only [working, bank]
  by_cases done : 3 * h ≤ s
  · rw [A.work_done _ _ done, A.work_done _ _ (by omega)]
  rw [A.work_early _ (by omega) (by omega), A.work_early _ (by omega) (by omega)]

private theorem sample_fixed (off : ¬(2 * h < s ∧ s < 3 * h + 2)) (p : Part) :
    samples A (s + 1) p h = samples A s p h := by
  funext i
  dsimp only [samples, bank]
  by_cases done : 3 * h + 2 ≤ s
  · rw [A.sent_done _ done, A.sent_done _ (by omega)]
  rw [A.sent_early _ (by omega), A.sent_early _ (by omega)]

private theorem no_route (off : routing s h = false) : Route.received A s h = 0 := by
  simp only [routing, decide_eq_false_iff_not] at off
  cases h with
  | zero => rfl
  | succ h =>
    funext i
    rw [Route.received]
    split
    · rename_i hx
      have before : s ≤ 2 * (h + 1) := by
        by_contra! late
        have eq : A.work (h + 1) s (A.node (h + 1) i) =
            A.work (h + 1) (s + 1) (A.node (h + 1) i) := by
          rw [A.work_done _ _ (by omega), A.work_done _ _ (by omega)]
        apply hx.2
        rw [eq, A.work_step _ _ _ (A.side h i), A.node_eq]
        exact Finset.mem_union_left _ hx.1
      have empty : cut ∅ (A.key i) = 0 := by
        by_contra ne
        exact Finset.notMem_empty _ (cut_mem ne)
      simp [Sender.seed, A.work_early _ (Nat.succ_pos _) before, empty, cut_zero]
    · rfl

private theorem cuts_fixed (off : growing s h = false) (b : Bool) :
    starts A s b h = cuts A s b h ∧ cuts A (s + 1) b h = starts A s b h := by
  simp only [growing, decide_eq_false_iff_not] at off
  cases h with
  | zero => exact ⟨rfl, rfl⟩
  | succ h =>
    by_cases done : 3 * (h + 1) ≤ s
    · have twice (B : Finset ℕ) (x : ℕ) : cut B (cut B x) = cut B x := by
        by_cases hx : cut B x = 0
        · rw [hx, cut_zero]
        exact cut_self (cut_mem hx)
      constructor <;> funext i <;>
        simp only [starts, cuts, child, A.work_done _ _ done,
          A.work_done _ _ (show 3 * (h + 1) ≤ s + 1 by omega),
          A.sent_done _ (show 3 * h + 2 ≤ s by omega),
          A.sent_done _ (show 3 * h + 2 ≤ s + 1 by omega), twice]
    constructor <;> funext i <;>
      simp [starts, cuts, A.work_early _ (Nat.succ_pos h) (show s ≤ 2 * (h + 1) by omega),
        A.work_early _ (Nat.succ_pos h) (show s + 1 ≤ 2 * (h + 1) by omega)]

/-- Only the levels being merged need a cross cut. -/
private def scratch (A : Layout D R) (s : ℕ) : Matrix :=
  fun h => if growing s h then crosses A s h else 0

/-- Outside the merge window, copy the old cell. The static filter then drops this job. -/
private def during (s : ℕ) (a : Field) (f : ℕ → ℕ → TableTerm (Column R))
    (h i : ℕ) : TableTerm (Column R) :=
  if growing s h then f h i else val a h i

private theorem during_eval {S : Image} {a : Field} {f : ℕ → ℕ → TableTerm (Column R)}
    {i x : ℕ} (W : Width D w) (hh : h ≤ R) (hi : i < D)
    (on : growing s h = true → Produces D R w S (f h i) x)
    (off : growing s h = false → x = S a h i) : Produces D R w S (during s a f h i) x := by
  rw [during]
  split
  · exact on ‹_›
  · rename_i idle
    rw [off (Bool.eq_false_iff.mpr idle)]
    exact ⟨val_eval W S a hh hi, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

private theorem idle_cross (off : growing s h = false) :
    scratch A s h = Route.received A s h := by
  rw [scratch, ite_eq_right (by simp [off]), no_route A]
  simp only [routing, growing, decide_eq_false_iff_not] at off ⊢
  omega

private theorem cross_spec (W : Width D w) (A : Layout D R) (s : ℕ) :
    Stage D R w (image A (working A s) (samples A s) (cuts A s) (Route.received A s))
      (assign D R .cross (during s .cross (crossTerm D)))
      (image A (working A s) (samples A s) (cuts A s) (scratch A s)) := by
  refine assign_spec W ?_ ?_
  · intro a ha
    cases a <;> first | rfl | exact (ha rfl).elim
  · intro h hh i hi
    apply during_eval W hh hi
    · intro on
      simp only [image, scratch, on, ↓reduceIte]
      exact crossTerm_eval (A := A) (s := s) W
        ⟨fixed_image .., fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ rfl hh hi
    · exact fun off => congrFun (idle_cross A off) i

private theorem join_spec (W : Width D w) (A : Layout D R) (s : ℕ) :
    Stage D R w (image A (working A s) (samples A s) (cuts A s) (scratch A s))
      (listStage D R .work (fun p => during s (.work p) (joinTerm D p)))
      (image A (working A (s + 1)) (samples A s) (cuts A s) (scratch A s))
      ((R + 1) * (D * 4)) := by
  refine listStage_spec W (fun _ _ he => Field.work.inj he) ?_ ?_
  · intro a ha
    cases a <;> first | rfl | exact (ha _ rfl).elim
  · intro p h hh i hi
    apply during_eval W hh hi
    · intro on
      exact joinTerm_eval W (fixed_image ..) (s := s) (fun _ => rfl)
        (by simp [image, scratch, on]) hh hi p
    · exact fun off => congrFun (work_fixed A off p) i

private theorem sampling_spec (W : Width D w) (A : Layout D R) (s : ℕ) :
    Stage D R w (image A (working A (s + 1)) (samples A s) (cuts A s) (scratch A s))
      (update D R (sampleTerm D (s + 1)) (fun b => during s (.cut b) (startTerm D s b)))
      (image A (working A (s + 1)) (samples A (s + 1)) (starts A s) 0) ((R + 1) * (D * 7)) := by
  refine update_spec W ?_ ?_
  · exact fun p _ hh _ hi =>
      sampleTerm_eval W (A := A) (s := s + 1) (fun _ => rfl) hh hi p
  · intro b h hh i hi
    apply during_eval W hh hi
    · intro on
      exact startTerm_eval W (fixed_image ..) (s := s)
        (fun _ => rfl) (fun _ => rfl) (by simp [image, scratch, on]) hh hi b
    · exact fun off => congrFun (cuts_fixed A off b).1 i

private theorem level_count {n lo len : ℕ} {p : Fin n → Bool}
    (bounds : ∀ i, p i = true → lo ≤ i.val ∧ i.val < lo + len) :
    ((List.finRange n).filter p).length ≤ len := by
  let l := (List.finRange n).filter p
  have inside (i : Fin n) (hi : i ∈ l.toFinset) :=
    bounds i (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]
  refine le_trans ?_ (Finset.card_range len).le
  apply Finset.card_le_card_of_injOn (fun i => i.val - lo)
  · exact fun i hi => Finset.mem_range.mpr (by dsimp only; have := inside i hi; omega)
  · intro i hi j hj eq
    have := inside i hi
    have := inside j hj
    exact Fin.ext (by dsimp only at eq; omega)

/-- At most a third (rounded up) of the heights have both old pivots and possible new arrivals. -/
private theorem exchange_count (D R s : ℕ) :
    (((Route.exchange D R).filter (fun b => routing s b.table.2)).map Batch.count).sum ≤
      lanes D R := by
  rw [Route.exchange, List.filter_map, List.map_map]
  simp only [Function.comp_def, Route.batch, col, show ∀ i : Fin R,
    min (i.val + 1) R = i.val + 1 from fun i => min_eq_left i.isLt,
    List.map_const', List.sum_replicate_nat, lanes]
  rw [← Nat.mul_assoc, Nat.mul_right_comm _ D]
  apply Nat.mul_le_mul_right
  suffices ((List.finRange R).filter (fun i => routing s (i.val + 1))).length ≤
      (R + 1) / 3 by omega
  exact level_count (lo := s / 3) fun i hi => by simp only [routing, decide_eq_true_eq] at hi; omega

private theorem growing_count (R s : ℕ) :
    ((List.finRange (R + 1)).filter (fun i => growing s i.val)).length ≤ (R + 2) / 3 :=
  level_count (lo := s / 3 + 1) fun i hi => by simp only [growing, decide_eq_true_eq] at hi; omega

private theorem join_count (D R s : ℕ) :
    (((listStage D R .work (fun p => during s (.work p) (joinTerm D p))).filter
      (fun b => needed s b.table)).map Batch.count).sum ≤ lanes D R := by
  have := growing_count R s
  simp only [listStage, parallel, List.product_cons, List.nil_product, List.map_append,
    List.map_map, List.map_nil, List.filter_append, List.filter_map, Function.comp_def,
    Batch.fill, needed, List.filter_nil, List.map_const', List.sum_append,
    List.sum_replicate_nat, List.sum_nil, Nat.add_zero, ← Nat.add_mul, lanes]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem update_count (D R s : ℕ) :
    (((update D R (sampleTerm D (s + 1)) (fun b => during s (.cut b) (startTerm D s b))).filter
      (fun b => needed s b.table)).map Batch.count).sum ≤ lanes D R := by
  have f : ((List.finRange (R + 1)).filter (fun i =>
      decide (2 * i.val < s ∧ s < 3 * i.val + 2))).length ≤ (R + 3) / 3 :=
    level_count (lo := (s + 1) / 3) fun i hi => by simp only [decide_eq_true_eq] at hi; omega
  have := growing_count R s
  simp only [update, parallel, List.product_cons, List.nil_product, List.map_append, List.map_map,
    List.map_nil, List.filter_append, List.filter_map, Function.comp_def, Batch.fill, target,
    needed, List.filter_nil, List.map_const', List.sum_append, List.sum_replicate_nat,
    List.sum_nil, Nat.add_zero, ← Nat.add_mul, lanes]
  exact Nat.mul_le_mul_right _ (by omega)

/-- One Cole stage. Omit every assignment outside its useful range of heights. -/
private def merge (D R s : ℕ) : List (List (Batch (Column R))) :=
  [(Route.exchange D R).filter (fun b => routing s b.table.2),
    (assign D R .cross (during s .cross (crossTerm D))).filter (fun b => needed s b.table),
    (listStage D R .work (fun p => during s (.work p) (joinTerm D p))).filter
      (fun b => needed s b.table),
    (update D R (sampleTerm D (s + 1)) (fun b => during s (.cut b) (startTerm D s b))).filter
      (fun b => needed s b.table),
    (both D R .cut (refreshTerm D)).filter (fun b => needed s b.table)]

private theorem merge_spec (W : Width D w) (A : Layout D R) (s : ℕ) :
    Trace D R w (state A s) (merge D R s) (state A (s + 1)) := by
  refine .cons (((Route.exchange_spec W A s).filter (fun a => routing s a.2) ?_).recount
    (exchange_count D R s))
    (.cons ((cross_spec W A s).filter (needed s) ?_)
      (.cons (((join_spec W A s).filter (needed s) ?_).recount (join_count D R s))
        (.cons (((sampling_spec W A s).filter (needed s) ?_).recount
          (update_count D R s))
          (.cons ((refresh_spec W A s).filter (needed s) ?_) (.nil _)))))
  all_goals
    rintro ⟨⟨a, h⟩, _, _⟩ _ off
    cases a <;> simp only [view, image]
  · exact no_route A off
  · exact idle_cross A off
  · exact work_fixed A off _
  · simp only [needed, decide_eq_false_iff_not] at off
    exact sample_fixed A off _
  · exact (cuts_fixed A off _).1
  · simp only [needed] at off
    simp [scratch, off]
  · exact (cuts_fixed A off _).2

/-- The program on the prescribed geometry. -/
def pipeline (D R : ℕ) : List (List (Batch (Column R))) :=
  initLists D R ++ (List.range (3 * R)).flatMap (merge D R)

theorem pipeline_length (D R : ℕ) : (pipeline D R).length = 4 + 15 * R := by
  simp [pipeline, initLists, List.length_flatMap, merge, List.map_const']
  omega

theorem pipeline_spec (W : Width D w) (A : Layout D R) (U F : Bank) (C : Bool → Matrix)
    (old : Matrix) :
    Trace D R w (image A U F C old) (pipeline D R) (state A (3 * R)) :=
  (initLists_spec W A U F C old).append
    (Batch.Run.flatMap_range (view := fun k => view (state A k)) fun k _ => merge_spec W A k)

/-- The words returned for each slot at the root. -/
theorem root (A : Layout D R) (p : Part) (i : ℕ) :
    state A (3 * R) (.work p) R i = part p (A.all R (A.node R i)) (A.key i) := by
  rw [state, image, working, bank, A.work_done _ _ le_rfl]

end Cslib.PRAM.Segmented
