/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Retry
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.PlanDepth
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.InferenceCost
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.ExpansionSize
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.InstanceSize
import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.PrincipalCost

/-!
# A family separating expansion from the shared algorithm

Each successive let applies the preceding identity to itself. Full
expansion checks three copies of the preceding term. In the shared
program, each approximating signature describes either all types or
all identity types. Two descriptors per use therefore suffice from
the first round, independently of the length of the chain. The fixed
reserve counts all three uses of the previous term, so its table grows
exponentially on the same family.

## Main results

* `IdentityTower.parameters` compares the two table sizes on the same plan.
* `IdentityTower.first_attempt` proves acceptance on the first attempt
  with only `15 * n + 2` rows for a chain of `n` bindings.
* `IdentityTower.cost` instantiates the PRAM bounds using a depth-three
  typing of every job.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

namespace IdentityTower

open PRAM RoundTable

universe u v

private def job : ℕ → Region
  | 0 => .abs (.bvar 0)
  | i + 1 => .check (.fvar i) (.app (.fvar i) (.fvar i))

private def compiled (n : ℕ) : Plan :=
  ⟨(List.range n).map job, job n⟩

private theorem compilation (n : ℕ) : plan 0 (tower n) = some (compiled n) := by
  change compile [] 0 0 (tower n) = _
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tower, compile, ih]
    simp [compiled, List.range_succ, compile, Binding.read, job, Region.abstract, Region.call]

private theorem jobs (n : ℕ) : (compiled n).jobs 0 = (List.range (n + 1)).map job := by
  simp [compiled, Plan.jobs, List.range_succ, Region.abstract]

-- Each let adds nine syntax rows and three slots of b + 1 rows apiece.
private theorem rows (n b : ℕ) :
    (compiled n).rowCount 0 b = (3 * (b + 4)) * n + 2 := by
  induction n with
  | zero =>
    rw [Plan.rowCount_eq, show (compiled 0).references = 0 from rfl, Nat.zero_mul, Nat.mul_zero]
    rfl
  | succ n ih =>
    rw [Plan.rowCount_eq] at *
    simp only [compiled, Plan.references, Plan.nodes, List.range_succ, List.map_append,
      List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil] at *
    have reads : (job (n + 1)).reads.length = 3 := rfl
    have nodes : (job (n + 1)).nodeCount = 9 := rfl
    simp only [reads, nodes, Nat.add_zero, Nat.add_mul, Nat.mul_succ] at ih ⊢
    omega

private theorem get_job (n i : ℕ) (le : i ≤ n) :
    ((compiled n).jobs 0)[i]? = some (job i) := by
  rw [jobs, List.getElem?_map]
  simp [show i < n + 1 by omega]

-- Every successor job contributes five arrows and reads its predecessor
-- three times, including the mandatory check. The last supplier has the
-- largest budget among the jobs that are actually read.
private theorem reserve_succ (n : ℕ) :
    reserve ((compiled (n + 1)).jobs 0) + 5 = 7 * 3 ^ n := by
  let rs := (compiled (n + 1)).jobs 0
  have size (i : ℕ) (le : i ≤ n) : 2 * budget rs i + 5 = 7 * 3 ^ i := by
    induction i with
    | zero =>
      rw [budget_eq (get_job _ 0 (Nat.zero_le _)) (by simp [job, Region.reads])]
      rfl
    | succ i ih =>
      rw [budget_eq (get_job _ (i + 1) (le.trans (Nat.le_succ _)))
        (by simp [job, Region.check, Region.reads]), pow_succ]
      have cost : arrowCost (budget rs) (job (i + 1)) = 5 + 3 * budget rs i := by
        rw [Nat.succ_mul, Nat.two_mul, Nat.add_assoc (budget rs i)]
        rfl
      rw [cost]
      have prev := ih (Nat.le_of_succ_le le)
      omega
  change reserve rs + 5 = _
  suffices reserve rs = 2 * budget rs n by rw [this, size n le_rfl]
  apply congrArg (2 * ·)
  apply le_antisymm
  · refine (List.foldr_map_max_le_iff (budget rs)).mpr fun i hi => ?_
    obtain ⟨r, hr, read⟩ := List.mem_flatMap.mp hi
    obtain ⟨j, rfl⟩ := List.get_of_mem hr
    have lt := Demanded.lt_defs (plan_ordered (compilation (n + 1))) (i := i) ⟨j, read⟩
    have le : i ≤ n := by simpa [compiled] using lt
    have h := Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by decide : 0 < 3) le)
    rw [← size i le, ← size n le_rfl] at h
    omega
  · refine (List.foldr_map_max_le_iff (budget rs)).mp le_rfl n ?_
    exact List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? (get_job _ (n + 1) le_rfl),
      by simp [job, Region.check, Region.reads]⟩

private theorem levels (n : ℕ) : (compiled n).levels 0 = n + 1 := by
  have times (i : ℕ) (le : i ≤ n) : Schedule.time ((compiled n).jobs 0) i = i + 1 := by
    refine le_antisymm Schedule.bounded ?_
    induction i with
    | zero => exact Schedule.positive (get_job _ _ le)
    | succ i ih =>
      have lt := Schedule.before (j := i) (get_job _ _ le)
        (by simp [job, Region.check, Region.reads]) (Nat.lt_succ_self _)
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt lt)
  unfold Plan.levels
  rw [show (compiled n).defs.length = n by simp [compiled]]
  exact times n le_rfl

private abbrev MonoTy := Mono Empty Unit

private def Identity (a : MonoTy) := ∃ b, a = .arrow b b

private def Shape (P : MonoTy → Prop) : Prop :=
  (∀ a, P a) ∨ ∀ a, P a ↔ Identity a

private theorem Shape.of_iff {P Q : MonoTy → Prop}
    (h : Shape Q) (eq : ∀ a, P a ↔ Q a) : Shape P := by
  rwa [show P = Q from funext fun a => propext (eq a)]

private def atom : MonoTy := unknown ()

-- Two distinct leaves would permit instantiation by two different types.
private theorem Shape.small {s : Signature} {τ : Fin s.size → Mono Empty (Fin s.size)}
    (h : Shape s.Admits) (gen : s.edges.Generic τ) : s.trim.size ≤ 2 := by
  rcases h with any | exactTypes
  · exact (any atom).size_le.trans (show 1 ≤ 2 by decide)
  obtain ⟨v, ok, root⟩ := (exactTypes (.arrow atom atom)).mpr ⟨_, rfl⟩
  cases e : s.edges s.root with
  | none =>
    have admits : s.Admits atom := (Signature.admits_iff gen).mpr
      ⟨fun _ => atom, by rw [gen.2 _ e]; rfl⟩
    obtain ⟨_, eq⟩ := (exactTypes _).mp admits
    contradiction
  | some pair =>
    obtain ⟨l, r⟩ := pair
    rw [ok _ .root _ _ e] at root
    obtain ⟨left, right⟩ := Ty.arrow.inj root
    have leaf (i) (hi : s.Reachable i) (eq : v i = atom) : s.edges i = none := by
      cases edge : s.edges i with
      | none => rfl
      | some pair =>
        rw [ok _ hi _ _ edge] at eq
        contradiction
    have hl := leaf _ (.child .root e (.inl rfl)) left
    have hr := leaf _ (.child .root e (.inr rfl)) right
    have eq : l = r := by
      by_contra ne
      let σ : Fin s.size → MonoTy := fun i => if i = r then .arrow atom atom else atom
      have adm : s.Admits (.arrow atom (.arrow atom atom)) := by
        refine (Signature.admits_iff gen).mpr ⟨σ, ?_⟩
        rw [gen.1 _ _ _ e, gen.2 _ hl, gen.2 _ hr]
        change Ty.arrow (σ l) (σ r) = _
        simp [σ, ne]
      obtain ⟨_, eq⟩ := (exactTypes _).mp adm
      have := (Ty.arrow.inj eq).1.trans (Ty.arrow.inj eq).2.symm
      contradiction
    subst r
    rw [Signature.trim_size_eq]
    apply s.visible_nodup.length_le_of_subset (l₂ := [s.root, l])
    intro i hit
    rw [s.visible_iff] at hit
    induction hit with
    | root => simp
    | child _ edge choice ih =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ih ⊢
      rcases ih with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans edge))
        exact .inr (choice.elim id id)
      · simp [hl] at edge

private def generic : Mono Empty ℕ := .arrow (unknown 0) (unknown 0)

private theorem id_inst (a : MonoTy) :
    Region.Instance (some generic) a ↔ Identity a := by
  constructor
  · rintro ⟨_, h, σ, rfl⟩
    cases h
    exact ⟨σ 0, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, rfl, fun _ => t, rfl⟩

private theorem id_apply (a : MonoTy) :
    ((∃ b, Identity (.arrow b a) ∧ Identity b) ∧ ∃ x, Identity x) ↔ Identity a := by
  constructor
  · rintro ⟨⟨b, ⟨t, h⟩, idb⟩, _⟩
    obtain ⟨rfl, rfl⟩ := Ty.arrow.inj h
    exact idb
  · exact fun ha => ⟨⟨a, ⟨a, rfl⟩, ha⟩, a, ha⟩

private theorem Shape.next {i : ℕ} {table : ℕ → Slot 1}
    (h : Shape (table i).signature.Admits) :
    Shape (Possible table (job (i + 1))) := by
  let v : Mono Empty ℕ := unknown 0
  have eq (t : Mono Empty ℕ)
      (exactTypes : ∀ a : MonoTy, (table i).signature.Admits a ↔ Region.Instance (some t) a)
      (a : MonoTy) :
      Possible table (job (i + 1)) a ↔
      (∃ b, Region.Instance (some t) (.arrow b a) ∧ Region.Instance (some t) b) ∧
        ∃ x : MonoTy, Region.Instance (some t) x := by
    have ok : (job (i + 1)).Scoped 0 (i + 1) := by
      simp [job, Region.check, Region.Scoped]
    rw [possible_iff (db := fun _ => some t) ok (by simpa [job, Region.check, Region.reads]),
      job, Region.check_iff]
    simp only [Region.Types]
  rcases h with any | exactTypes
  · have allInst (a : MonoTy) : Region.Instance (some v) a := ⟨_, rfl, fun _ => a, rfl⟩
    exact .inl fun a => (eq v (fun t => iff_of_true (any t) (allInst t)) a).mpr
      ⟨⟨a, allInst _, allInst _⟩, a, allInst _⟩
  · refine .inr fun a => ?_
    rw [eq generic (fun t => (exactTypes t).trans (id_inst t).symm)]
    simp only [id_inst, id_apply]

private theorem job_at {n : ℕ} (j : Fin ((compiled n).jobs 0).length) :
    ((compiled n).jobs 0).get j = job j := by
  refine Option.some.inj ((List.getElem?_eq_getElem j.isLt).symm.trans (get_job n j ?_))
  simpa [jobs] using j.isLt

private theorem shape_of_job {n : ℕ} {table : ℕ → Slot 1}
    (h : ∀ i, Demanded ((compiled n).jobs 0) i → Shape (table i).signature.Admits)
    (j : Fin ((compiled n).jobs 0).length) :
    Shape (Possible table (((compiled n).jobs 0).get j)) := by
  rw [job_at j]
  cases eq : j.val with
  | zero =>
    refine .inr fun a => ?_
    have ok : (job 0).Scoped 0 0 := by simp [job, Region.Scoped]
    rw [possible_iff (db := fun _ => (none : Option (Mono Empty ℕ))) ok
      (by simp [job, Region.reads])]
    simp [job, Region.Types, Identity]
  | succ i =>
    exact (h i ⟨j, by rw [job_at, eq]; simp [job, Region.check, Region.reads]⟩).next

private theorem shape_of_snapshot {n t : ℕ} {table : ℕ → Slot 1}
    (snap : Snapshot ((compiled n).jobs 0) Empty t table) :
    ∀ i, Demanded ((compiled n).jobs 0) i → Shape (table i).signature.Admits := by
  induction snap with
  | initial => exact fun _ _ => .inl (Slot.blank_admits _)
  | update _ v res read fits ih =>
    intro i used
    have lt := used.lt_defs (plan_ordered (compilation n))
    let j : Fin ((compiled n).jobs 0).length := ⟨i, by simp [Plan.jobs]; omega⟩
    exact (shape_of_job ih j).of_iff (v.saved_iff res read fits j used)

private theorem fits {n : ℕ}
    (h : Concludes ((compiled n).jobs 0) Empty Unit 1 ((compiled n).lastIndex 0)
      .exhausted) : False := by
  cases h with
  | exhausted snap _ j _ rep large =>
    obtain ⟨_, gen⟩ := rep.generic
    have shape := (shape_of_job (shape_of_snapshot snap) j).of_iff rep.types
    exact Nat.not_lt.mpr (shape.small gen) large

private theorem no_retry {rule : WriteRule} {machine : ∀ m, Kernel rule m} {n : ℕ}
    {res : Batch.Retry} (hist : Batch.History machine 0 (compiled n) 0 res) : res.last = 0 := by
  by_contra! ne
  obtain ⟨_, run, full⟩ := hist.before le_rfl (Nat.pos_of_ne_zero ne)
  have stop := Batch.concludes (plan_ordered (compilation n)) (Batch.Inspection.ran run)
    Empty Unit
  rw [full] at stop
  exact fits stop

/-- The same source family that expands exponentially uses one invocation
of the shared algorithm with a linear row count. The result has precisely
the instances `a → a`. -/
theorem first_attempt {rule : WriteRule} (machine : ∀ m, Kernel rule m) (n : ℕ) :
    ∃ p res s, plan 0 (tower n) = some p ∧ Batch.retry machine 0 (tower n) = some res ∧
      res.last = 0 ∧ p.rowCount 0 (Batch.capacity res.last) = 15 * n + 2 ∧
      res.result.answer.verdict = .complete s ∧
      ∀ {Base : Type u} {X : Type v} (a : Mono Base X), s.Admits a ↔ ∃ b, a = .arrow b b := by
  obtain ⟨res, ran, hist⟩ := Batch.retry_spec machine (compilation n)
  have first := no_retry hist
  have ans := (Batch.retry_iff (Δ := []) (a := .arrow atom atom) ran).mpr (typing n atom)
  cases eq : res.result.answer.verdict with
  | rejected | exhausted => rw [eq] at ans; contradiction
  | complete s =>
    refine ⟨_, res, s, compilation n, ran, first, by rw [first]; exact rows n 1, eq, ?_⟩
    intro Base X a
    have exactTypes := Batch.retry_iff (Δ := []) (a := a) ran
    rw [eq] at exactTypes
    exact exactTypes.trans (typing_iff _)

private def db : Results Empty := fun _ => some generic

private theorem solves (i k : ℕ) : Region.Solved db Unit i (job k) := by
  intro a
  cases k with
  | zero => simp [db, job, id_inst, Identity, Region.Types]
  | succ k =>
    rw [job, Region.check_iff]
    simp only [Region.Types, db, id_inst]
    exact (id_apply _).symm

-- In the check `K (x x) x`, use the first occurrence at `a → a` and the
-- remaining two at `a`, where `a = α → α`. The type of `K` has depth three.
private theorem small (k : ℕ) : Region.HasDepth db (job k) 3 := by
  apply Region.hasDepth_iff.mpr
  let a : MonoTy := .arrow atom atom
  let f : MonoTy := .arrow a a
  have ha : Region.Instance (some generic) a := (id_inst _).mpr ⟨atom, rfl⟩
  have hf : Region.Instance (some generic) f := (id_inst _).mpr ⟨a, rfl⟩
  cases k with
  | zero =>
    refine ⟨[], .nil, by simp, .abs a atom (.bvar atom), ⟨rfl, rfl⟩, ?_⟩
    intro s
    cases s with
    | result | binder => decide
    | body i => cases i; decide
  | succ k =>
    refine ⟨[f, a, a], .cons hf (.cons ha (.cons ha .nil)), ?_,
      .app a (.app f (.abs (.arrow a f) a (.abs f a (.bvar a)))
        (.app a (.bvar f) (.bvar a))) (.bvar a), ?_, ?_⟩
    · intro t h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> decide
    · exact ⟨rfl, ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩
    · intro s
      repeat' cases ‹TypeSlot _›
      all_goals exact of_decide_eq_true rfl

private theorem depth (n : ℕ) : (compiled n).principalDepth 0 ≤ ↑(3 : ℕ) := by
  refine Plan.principalDepth_le_iff.mpr ⟨db, ?_, ?_⟩
  · intro i r get
    have hit := List.mem_of_getElem? get
    rw [jobs] at hit
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hit
    exact solves _ _
  · intro j
    rw [job_at]
    exact small _

/-- Both row counts are exact. The first uses two descriptors per call,
as on the first attempt. The second uses the reserve of `Batch.execute`. -/
theorem parameters {p : Plan} {n : ℕ} (planEq : plan 0 (tower n) = some p) :
    p.levels 0 = n + 1 ∧ p.principalDepth 0 ≤ 3 ∧ p.rowCount 0 1 = 15 * n + 2 ∧
      p.rowCount 0 (reserve (p.jobs 0)) = (7 * 3 ^ n - 3) * n + 2 := by
  obtain rfl := Option.some.inj (planEq.symm.trans (compilation n))
  refine ⟨levels n, depth n, rows n 1, ?_⟩
  rw [rows]
  cases n with
  | zero => simp
  | succ n =>
    have h := reserve_succ n
    rw [pow_succ]
    congr 2
    omega

/-- Depth at most three, linear memory and `n + 1` levels of dependencies.
Instantiating with `Batch.minCrcw_estimate` or `Batch.crew_estimate` bounds
the span by a constant times `(n + 1) * log²(n + 2)`. -/
theorem cost {rule : WriteRule} {machine : ∀ m, Kernel rule m}
    {time lanes words : ℕ} {bits : ℕ → ℕ} (est : Batch.Estimate machine time lanes words bits)
    {n : ℕ} {res : Batch.Retry} (ran : Batch.retry machine 0 (tower n) = some res) :
    (machine (15 * n + 2)).BatchCost 3 (n + 1) time lanes words (bits (15 * n + 2)) res.used := by
  have hist := Batch.history_of_retry (compilation n) ran
  have first := no_retry hist
  cases hist with
  | stop inspected _ =>
    have bound := est.principal_cost (plan_ordered (compilation n))
      (Batch.Inspection.ran inspected) (depth n)
    change (machine ((compiled n).rowCount 0 1)).BatchCost 3 ((compiled n).levels 0)
      time lanes words (bits ((compiled n).rowCount 0 1)) _ at bound
    rw [rows, levels] at bound
    exact bound
  | grow _ _ more =>
    have le := more.start_le
    dsimp only at first
    omega

end IdentityTower

end Cslib.LambdaCalculus.HindleyMilner
