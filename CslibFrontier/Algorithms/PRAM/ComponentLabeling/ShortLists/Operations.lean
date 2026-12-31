/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.Workspace
public import CslibFrontier.Computability.PRAM.TableDoubling
import CslibFrontier.Computability.PRAM.BatchDoubling

/-!
# Assignment and window operations of a phase

Each operation preserves all the established columns. A fold initializes
one accumulator and the common jump column, then doubles in place.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.ListPhase.Machine

open Function FunctionalGraph.Doubling
open PRAM.Segmented (mergeSteps mergeRegs rows lanes)

variable {m R K w k : ℕ} {a : Input} {c : Cell} {e p : ℕ → Term K}

/-- Safe computation of a scalar within the phase budget. -/
@[expose] def Row (m w : ℕ) (ρ : View R) (e : Term R) (x : ℕ) : Prop :=
  e.Produces (rows (2 * m)) w mergeSteps mergeRegs ρ x

/-- Only the target column needs to be added to the snapshot. -/
@[expose] def Single (k : ℕ) (c : Cell) : Prop :=
  ∀ d : Cell, d.level = k + 1 → d = c

/-- A scalar assignment at every entry. -/
def assign (m : ℕ) (c : Cell) (e : ℕ → Term R) : Code R :=
  [[Batch.fill (.inl c) (2 * m) e]]

theorem assign_run (W : PRAM.Segmented.Width (2 * m) w) {ρ : View K} {v : ℕ → ℕ}
    (eval : ∀ i < 2 * m, Row m w ρ (e i) (v i)) :
    Runs m w ρ (assign m c e) (update ρ (.inl c) v) := by
  have eff : Batch.Effect (rows (2 * m)) w mergeSteps mergeRegs ρ (Batch.fill (.inl c) (2 * m) e)
      v := Batch.effect_fill rfl W.size.le eval
  have le : 2 * m ≤ lanes (2 * m) (K - 1) := by
    have := capacity (2 * m) (K - 1)
    omega
  exact (eff.step le).run

/-- A scalar write leaves all columns of the sorter available for reuse. -/
theorem assign_at (W : PRAM.Segmented.Width (2 * m) w) (unique : Single k c) {ρ : View K}
    (G : Good m a k ρ) (eval : ∀ i < 2 * m, Row m w ρ (e i) (value m a c i)) :
    ∃ σ, Runs m w ρ (assign m c e) σ ∧ Good m a (k + 1) σ ∧ σ ∘ Sum.inr = ρ ∘ Sum.inr := by
  refine ⟨_, assign_run (c := c) W eval, fun b hb i hi => ?_,
    funext fun _ => update_of_ne (by simp) _ _⟩
  change update ρ (.inl c) (value m a c) (.inl b) i = _
  by_cases eq : b = c
  · rw [eq, update_self]
  · rw [update_of_ne (mt Sum.inl.inj eq)]
    exact G _ (Nat.le_of_lt_succ (hb.lt_of_ne (mt (unique b) eq))) i hi

theorem assign_spec (W : PRAM.Segmented.Width (2 * m) w) (unique : Single k c)
    (eval : ∀ ρ, Good m a k ρ → ∀ i < 2 * m, Row m w ρ (e i) (value m a c i)) :
    Advances m w a k (k + 1) (assign m c e) := by
  intro ρ G
  obtain ⟨σ, run, post, _⟩ := assign_at W unique G (eval ρ G)
  exact ⟨σ, run, post⟩

/-- An in-place fold with independent initial accumulator and link expressions. -/
def fold (m R : ℕ) (c : Cell) (op : Term K → Term K → Term K) (p e : ℕ → Term K) : Code K :=
  [Batch.fill (.inl c) (2 * m) e, Batch.fill (.inl .jump) (2 * m) p] ::
    Batch.reduce (2 * m) R op (.inl c) (.inl .jump)

theorem length_assign (m : ℕ) (c : Cell) (f : ℕ → Term R) :
    (assign m c f).length = 1 := by simp [assign]

theorem length_fold (m R : ℕ) (c : Cell) (op : Term K → Term K → Term K) (p e : ℕ → Term K) :
    (fold m R c op p e).length = R + 1 := by simp [fold, Batch.reduce]

/-- Each barrier uses at most twice as many lanes as there are slots. -/
@[expose] def Narrow (m : ℕ) (code : Code K) : Prop :=
  ∀ bs ∈ code, (bs.map Batch.count).sum ≤ 2 * (2 * m)

theorem Narrow.append {x y : Code K} (h : Narrow m x) (k : Narrow m y) : Narrow m (x ++ y) :=
  fun _ hb => (List.mem_append.1 hb).elim (h _) (k _)

theorem assign_narrow (m : ℕ) (c : Cell) (f : ℕ → Term K) : Narrow m (assign m c f) := by
  simp [Narrow, assign, Batch.fill]
  omega

theorem fold_narrow (m R : ℕ) (c : Cell) (op : Term K → Term K → Term K) (p e : ℕ → Term K) :
    Narrow m (fold m R c op p e) := by
  simp [Narrow, fold, Batch.reduce, Batch.double, List.mem_replicate, Batch.fill, two_mul]

private theorem fold_at {v f : ℕ → ℕ} {op : Term K → Term K → Term K}
    {combine : ℕ → ℕ → ℕ} {cost : ℕ} (W : PRAM.Segmented.Width (2 * m) w)
    (fresh : k < c.level ∧ c.level < Cell.jump.level)
    (initial : ∀ ρ, Good m a k ρ → ∀ i < 2 * m,
      Row m w ρ (p i) (f i) ∧ Row m w ρ (e i) (v i))
    (steps : cost ≤ Segmented.mergeSteps) (run : (Sum.inl c : Name K) ≠ .inl .jump →
      ∀ σ : View K, σ (.inl c) = v → σ (.inl .jump) = f →
      Batch.Run (rows (2 * m)) w (2 * m + 2 * m) cost 3 σ
        (Batch.reduce (2 * m) a.R op (.inl c) (.inl .jump))
        (Batch.reduced σ (.inl c) (.inl .jump) combine a.R)) :
    ∀ ρ, Good m a k ρ → ∃ σ, Runs m w ρ (fold m a.R c op p e) σ ∧
      Good m a k σ ∧ σ (.inl c) = window combine f v a.R := by
  intro ρ G
  have ne : (Sum.inl c : Name K) ≠ .inl .jump :=
    fun he => fresh.2.ne (congrArg Cell.level (Sum.inl.inj he))
  let σ := update (update ρ (.inl c) v) (.inl .jump) f
  have val : σ (.inl c) = v := by simp only [σ, update_of_ne ne, update_self]
  have ptr : σ (.inl .jump) = f := update_self ..
  have le := capacity (2 * m) (K - 1)
  refine ⟨_, .cons (σ := σ) ?_
    ((run ne σ val ptr).mono (by omega) steps (by decide)), (fun b hb => ?_), ?_⟩
  · refine Batch.pair ne rfl rfl W.size.le (by omega) ?_ ?_ ?_
    · intro d hd hj
      simp only [σ, update_of_ne hd, update_of_ne hj]
    · rw [val]
      exact fun i hi => (initial _ G i hi).2
    · rw [ptr]
      exact fun i hi => (initial _ G i hi).1
  · have nb : b ≠ .jump := fun he => (hb.trans_lt (fresh.1.trans fresh.2)).ne
      (congrArg Cell.level he)
    have nc : b ≠ c := fun he => (hb.trans_lt fresh.1).ne (congrArg Cell.level he)
    simp only [Batch.reduced, σ, update_of_ne (mt Sum.inl.inj nb),
      update_of_ne (mt Sum.inl.inj nc)]
    exact G _ hb
  · rw [Batch.reduced, update_of_ne ne, update_self, ptr, val]

private theorem advance_fold (unique : Single k c) {code : Code K} {u : ℕ → ℕ}
    (result : value m a c = u) (run : ∀ ρ, Good m a k ρ → ∃ σ,
      Runs m w ρ code σ ∧ Good m a k σ ∧ σ (.inl c) = u) : Advances m w a k (k + 1) code := by
  intro ρ G
  obtain ⟨σ, runs, good, done⟩ := run ρ G
  refine ⟨σ, runs, fun b hb => ?_⟩
  by_cases eq : b = c
  · rw [eq, result, done]
    exact fun _ _ => rfl
  · exact good _ (Nat.le_of_lt_succ (hb.lt_of_ne (mt (unique b) eq)))

variable {v f : ℕ → ℕ} (W : PRAM.Segmented.Width (2 * m) w) (unique : Single k c)
  (fresh : k < c.level ∧ c.level < Cell.jump.level)
  (closed : ∀ i < 2 * m, f i < 2 * m)
  (initial : ∀ ρ, Good m a k ρ → ∀ i < 2 * m,
    Row m w ρ (p i) (f i) ∧ Row m w ρ (e i) (v i))

include W unique fresh closed initial

omit unique in
theorem minimum_at :
    ∀ ρ, Good m a k ρ → ∃ σ, Runs m w ρ (fold m a.R c TableTerm.min p e) σ ∧
      Good m a k σ ∧ σ (.inl c) = window min f v a.R := by
  apply fold_at W fresh initial (cost := 14) (by decide)
  intro ne σ _ ptr
  refine Batch.reduce_min (len := rows (2 * m)) (ρ := σ) (a := .inl c) (b := .inl .jump)
    ne rfl rfl W.size.le ?_ _
  · rwa [ptr]

theorem minimum_spec (result : value m a c = window min f v a.R) :
    Advances m w a k (k + 1) (fold m a.R c TableTerm.min p e) :=
  advance_fold unique result (minimum_at W fresh closed initial)

theorem sum_spec (fits : ∀ i < 2 * m, WordRAM.Fits w (window (· + ·) f v a.R i))
    (result : value m a c = window (· + ·) f v a.R) :
    Advances m w a k (k + 1) (fold m a.R c (.bin .add) p e) := by
  apply advance_fold unique result
  apply fold_at W fresh initial (cost := 8) (by decide)
  intro ne σ val ptr
  refine Batch.reduce_sum (len := rows (2 * m)) (ρ := σ) (a := .inl c) (b := .inl .jump)
    ne rfl rfl W.size.le ?_ ?_
  · rwa [ptr]
  · rwa [ptr, val]

end Cslib.PRAM.ComponentLabeling.ListPhase.Machine
