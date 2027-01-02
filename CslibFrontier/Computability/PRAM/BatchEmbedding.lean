/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PRAM.TableScatter

/-!
# Placing a table trace inside a larger program

Rename the tables by an injection. Each step reads exactly the same snapshot on
the named tables and preserves every other table, even when the code includes
indirect, conditional writes.
-/

public section

namespace Cslib.PRAM

variable {ι κ : Type*} {w L t r : ℕ} {len : κ → ℕ}
  {ρ σ : κ → ℕ → ℕ} {α β : ι → ℕ → ℕ}

namespace TableTerm

/-- Translate each table read through the map of names. -/
@[expose] def rename (f : ι → κ) : TableTerm ι → TableTerm κ
  | .lit i => .lit i
  | .get a e => .get (f a) (rename f e)
  | .bin op e d => .bin op (rename f e) (rename f d)
  | .eq e d => .eq (rename f e) (rename f d)
  | .lt e d => .lt (rename f e) (rename f d)
  | .ite c e d => .ite (rename f c) (rename f e) (rename f d)

theorem den_rename (f : ι → κ) (ρ : κ → ℕ → ℕ) (e : TableTerm ι) :
    (e.rename f).den ρ = e.den (ρ ∘ f) := by
  induction e <;> simp_all only [rename, den, Function.comp_apply]

theorem safe_rename (f : ι → κ) (e : TableTerm ι) :
    (e.rename f).Safe len w ρ ↔ e.Safe (len ∘ f) w (ρ ∘ f) := by
  induction e <;> simp_all only [rename, Safe, den_rename, Function.comp_apply]

theorem steps_rename (f : ι → κ) (e : TableTerm ι) : (e.rename f).steps = e.steps := by
  induction e <;> simp_all only [rename, steps]
  case get i j ih => cases j <;> simp_all only [rename]

theorem registers_rename (f : ι → κ) (e : TableTerm ι) :
    (e.rename f).registers = e.registers := by
  induction e <;> simp_all only [rename, registers]

private theorem unconditional_rename (f : ι → κ) (e : TableTerm ι) :
    (e.rename f).unconditional = e.unconditional := by
  cases e with
  | lit x => cases x <;> rfl
  | _ => rfl

private theorem offsetSteps_rename (f : ι → κ) (e : TableTerm ι) :
    (e.rename f).offsetSteps = e.offsetSteps := by
  unfold offsetSteps
  rw [steps_rename]
  cases e <;> rfl

end TableTerm

namespace Batch

/-- Renaming applies to the destination and to all three expressions. -/
@[expose] def rename (f : ι → κ) (b : Batch ι) : Batch κ :=
  ⟨f b.table, b.count, fun i =>
    let job := b.job i
    ⟨job.test.rename f, job.index.rename f, job.data.rename f⟩⟩

/-- Rename an entire trace. -/
def embed (f : ι → κ) (l : List (List (Batch ι))) : List (List (Batch κ)) :=
  l.map (List.map (rename f))

theorem length_embed (f : ι → κ) (l : List (List (Batch ι))) :
    (embed f l).length = l.length := List.length_map _

variable {f : ι → κ} {b : Batch ι} {out : ℕ → ℕ} {bs : List (Batch ι)}
  {l : List (List (Batch ι))}

theorem Effect.rename (h : Effect (len ∘ f) w t r (ρ ∘ f) b out) :
    Effect len w t r ρ (b.rename f) out := by
  constructor
  · simp only [Batch.rename, TableTerm.unconditional_rename, TableTerm.safe_rename]
    exact h.test
  · intro i hi
    simp only [Active, Batch.rename, TableTerm.den_rename] at hi
    obtain ⟨idx, bound, data⟩ := h.store i hi
    simp only [Batch.rename, TableTerm.den_rename, TableTerm.safe_rename]
    exact ⟨idx, bound, data⟩
  · intro i
    simp only [TableStore.Bounded, Batch.rename, TableTerm.steps_rename,
      TableTerm.registers_rename, TableTerm.unconditional_rename, TableTerm.offsetSteps_rename]
    exact h.bound i
  · simp only [Active, Batch.rename, TableTerm.den_rename]
    exact h.exclusive
  · simp only [Active, Batch.rename, TableTerm.den_rename]
    exact h.hit
  · simp only [Active, Batch.rename, TableTerm.den_rename]
    exact h.miss

/-- A step can be placed in any two snapshots matching its inputs and outputs,
as long as the rest of the memory is unchanged. -/
theorem Step.embed (hf : Function.Injective f)
    (h : Step (len ∘ f) w L t r (ρ ∘ f) bs (σ ∘ f))
    (rest : ∀ a, a ∉ Set.range f → σ a = ρ a) :
    Step len w L t r ρ (bs.map (rename f)) σ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.map_map]
    change (bs.map (f ∘ Batch.table)).Nodup
    simpa only [List.map_map] using List.Nodup.map hf h.apart
  · rw [List.map_map]
    exact h.count
  · intro c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
    exact (h.writes b hb).rename
  · intro a ha
    by_cases mem : a ∈ Set.range f
    · obtain ⟨i, rfl⟩ := mem
      refine h.frame i ?_
      intro bad
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 bad
      exact ha (List.mem_map.2 ⟨_, List.mem_map_of_mem hb, rfl⟩)
    exact rest a mem

/-- A sequence may use the same private tables for all intermediate views. -/
theorem Run.embed (hf : Function.Injective f)
    (h : Run (len ∘ f) w L t r α l β) (pre : ρ ∘ f = α) (post : σ ∘ f = β)
    (rest : ∀ a, a ∉ Set.range f → σ a = ρ a) :
    Run len w L t r ρ (Batch.embed f l) σ := by
  induction h generalizing ρ with
  | nil =>
    have e : σ = ρ := by
      funext a
      by_cases mem : a ∈ Set.range f
      · obtain ⟨i, rfl⟩ := mem
        exact congrFun (post.trans pre.symm) i
      exact rest a mem
    rw [e]
    exact .nil _
  | @cons a b c bs l step _ ih =>
    refine .cons (σ := Function.extend f b ρ)
      (Step.embed hf ?_ (fun _ he => Function.extend_apply' _ _ _ he)) ?_
    · rwa [pre, Function.extend_comp hf]
    · refine ih (Function.extend_comp hf b ρ) post ?_
      intro x hx
      rw [Function.extend_apply' _ _ _ hx, rest _ hx]

end Batch

end Cslib.PRAM
