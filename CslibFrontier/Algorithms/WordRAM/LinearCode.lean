/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.FieldElimination
public import CslibFrontier.Algorithms.LinearAlgebra.LinearCode
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount

/-!
# Solving systems, recovering messages and decoding erasures on the word RAM

[GuruswamiRudraSudan2025, Exercises 2.7, 2.16 and 2.25]. A single run computes
the feasibility flag and requested linear forms. The input includes the fixed
field table and the desired forms. For recovery these are identity rows.
For erasures they are the columns of the generator, and the received word
occupies two cells per position in the constraint block.
-/

public section

namespace Cslib.WordRAM.FieldElimination

open Cslib.LinearAlgebra.AffineElimination Matrix

variable {F : Type*} [Field F] {q w m n k s : ℕ}

/-- Row-major augmented system with a signed right side, then output forms. -/
@[expose] def system (M : Matrix (Fin m) (Fin n) F) (b : Fin m → F)
    (H : Matrix (Fin s) (Fin n) F) (i : ℕ) : Row F n :=
  if h : i < m then Fin.cons (-b ⟨i, h⟩) (M ⟨i, h⟩)
  else if h' : i - m < s then Fin.cons 0 (H ⟨i - m, h'⟩) else 0

theorem solves_system (M : Matrix (Fin m) (Fin n) F) (b : Fin m → F)
    (H : Matrix (Fin s) (Fin n) F) (z : Fin n → F) :
    Solves (system M b H) m z ↔ M *ᵥ z = b := by
  have he (i : ℕ) (hi : i < m) :
      eval (system M b H i) z = 0 ↔ (M *ᵥ z) ⟨i, hi⟩ = b ⟨i, hi⟩ := by
    rw [eval_split, system, dite_eq_left hi]
    simp [mulVec, neg_add_eq_zero, eq_comm]
  exact ⟨fun h => funext fun i => (he i i.isLt).mp (h i i.isLt),
    fun h i hi => (he i hi).mpr (congrFun h _)⟩

/-- Read the s output rows in the last block. -/
@[expose] def Outputs (e : F ≃ Fin q) (m n : ℕ) (y : Data 22) (z : Fin s → F) :=
  ∀ i : Fin s, y.mem (y.regs base + (m + i.val) * (n + 1)) = (e (z i)).val

variable [DecidableEq F] {e : F ≃ Fin q} {x : Data 22}

private theorem observe {M : Matrix (Fin m) (Fin n) F} {b : Fin m → F}
    {H : Matrix (Fin s) (Fin n) F}
    (hi : Input e (system M b H) m (m + s) x)
    (hw : Fits w (room (q ^ 4) m (m + s) n)) :
    ∃ y, ExecWithin w program x y (cost m (m + s) n) ∧
      (y.regs failed = 0 ↔ ∃ z, M *ᵥ z = b) ∧
      y.regs rankReg = (pivots (system M b H) m).card ∧
      (y.regs failed = 0 → ∃ z, M *ᵥ z = b ∧ Outputs e m n y (H *ᵥ z)) := by
  obtain ⟨y, hy, hf, hr, _, hout⟩ := solve hi (by omega) hw
  simp only [solves_system] at hf hout
  refine ⟨y, hy, hf, hr, fun h => ?_⟩
  obtain ⟨z, hz, ho⟩ := hout h
  refine ⟨z, hz, fun i => ?_⟩
  rw [ho _ (by omega), eval_split]
  simp [system, mulVec, i.isLt]

omit [DecidableEq F] in
/-- For a tall or square matrix the solution is returned explicitly with
free parameters set to zero. The rank register distinguishes the unique case. -/
theorem solve_tall {M : Matrix (Fin m) (Fin n) F} {b : Fin m → F}
    (hn : n ≤ m) (hi : Input e (system (s := n) M b 1) m (m + n) x)
    (hw : Fits w (room (q ^ 4) m (m + n) n)) :
    ∃ y, ExecWithin w program x y (cost m (2 * m) n) ∧
      (y.regs failed = 0 ↔ ∃ z, M *ᵥ z = b) ∧
      (y.regs failed = 0 → ∃ z, M *ᵥ z = b ∧ Outputs e m n y z) ∧
      (y.regs failed = 0 ∧ y.regs rankReg = n ↔ ∃! z, M *ᵥ z = b) := by
  classical
  obtain ⟨y, hy, hf, hr, hout⟩ := observe hi hw
  simp only [one_mulVec] at hout
  refine ⟨y, hy.mono ?_, hf, hout, ?_⟩
  · unfold cost
    gcongr
    omega
  rw [hr, hf]
  constructor
  · rintro ⟨⟨z, hz⟩, hc⟩
    have he (u) (hu : M *ᵥ u = b) (i : Fin n) :
        u i = stage (system (s := n) M b 1) m (m + i.val) 0 := by
      have h := eval_of_all_pivots hc ((solves_system (s := n) M b 1 u).mpr hu) (m + i.val)
      simpa [eval_split, system, i.isLt, dotProduct, Matrix.one_apply] using h
    exact ⟨z, hz, fun u hu => funext fun i => (he u hu i).trans (he z hz i).symm⟩
  · rintro ⟨z, hz, hu⟩
    refine ⟨⟨z, hz⟩, card_pivots_of_unique ((consistent_iff ..).mpr
      ⟨z, (solves_system ..).mpr hz⟩) ?_⟩
    simp only [solves_system]
    exact fun u v h g => (hu u h).trans (hu v g).symm

omit [DecidableEq F] in
/-- Exercise 2.25. The two blocks are the transposed generator with signed
received coordinates and a fixed identity block. -/
theorem recover_message {G : Matrix (Fin k) (Fin n) F} (h : LinearIndependent F G.row)
    (z : Fin k → F) (hi : Input e (system (s := k) Gᵀ (z ᵥ* G) 1) n (n + k) x)
    (hw : Fits w (room (q ^ 4) n (n + k) k)) :
    ∃ y, ExecWithin w program x y (cost n (2 * n) k) ∧
      y.regs failed = 0 ∧ Outputs e n k y z := by
  have hk : k ≤ n := by simpa using h.fintype_card_le_finrank
  obtain ⟨y, hy, hf, hout, _⟩ := solve_tall hk hi hw
  have hs := hf.mpr ⟨z, mulVec_transpose ..⟩
  obtain ⟨u, hu, ho⟩ := hout hs
  rw [mulVec_transpose] at hu
  exact ⟨y, hy, hs, (vecMul_injective_iff.mpr h hu) ▸ ho⟩

/-- Generator columns with one independent slack variable per erased position.
The received symbol changes only the diagonal slack coefficient and the
right side. The generator matrix is fixed. -/
@[expose] def constraints (G : Matrix (Fin k) (Fin n) F) (v : Fin n → Option F) :
    Matrix (Fin n) (Fin (k + n)) F :=
  Matrix.of fun i => Fin.append (Gᵀ i) (Pi.single i (if (v i).isNone then 1 else 0))

/-- Re-encoding ignores the slack variables. -/
@[expose] def probes (G : Matrix (Fin k) (Fin n) F) : Matrix (Fin n) (Fin (k + n)) F :=
  Matrix.of fun i => Fin.append (Gᵀ i) 0

omit [DecidableEq F] in
private theorem eval_constraints (G : Matrix (Fin k) (Fin n) F) (v : Fin n → Option F)
    (u : Fin (k + n) → F) (i : Fin n) :
    (constraints G v *ᵥ u) i = ((u ∘ Fin.castAdd n) ᵥ* G) i +
      (if (v i).isNone then 1 else 0) * u (Fin.natAdd k i) := by
  simp [constraints, mulVec, vecMul, dotProduct, Fin.sum_univ_add, Pi.single_apply,
    mul_comm]

omit [DecidableEq F] in
private theorem eval_probes (G : Matrix (Fin k) (Fin n) F) (u : Fin (k + n) → F) :
    probes G *ᵥ u = (u ∘ Fin.castAdd n) ᵥ* G := by
  funext i
  simp [probes, mulVec, vecMul, dotProduct, Fin.sum_univ_add, mul_comm]

open Cslib.Code

private theorem compatible (G : Matrix (Fin k) (Fin n) F) (v : Fin n → Option F)
    (hd : ((erasedCoordinates v).card : ℕ∞) < minDist (Set.range (fun u => u ᵥ* G)))
    (z : Fin n → F) :
    (∃ u, constraints G v *ᵥ u = (fun i => (v i).getD 0) ∧ probes G *ᵥ u = z) ↔
      decodeErasures G v = some z := by
  rw [decodeErasures_eq_some_iff _ _ hd]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [eval_probes]
    refine ⟨⟨_, rfl⟩, fun i a ha => ?_⟩
    simpa [eval_constraints, ha] using congrFun hu i
  · rintro ⟨⟨z, rfl⟩, hz⟩
    refine ⟨Fin.append z (-(z ᵥ* G)), ?_, ?_⟩
    · funext i
      have he : Fin.append z (-(z ᵥ* G)) ∘ Fin.castAdd n = z := funext fun _ =>
        Fin.append_left ..
      rw [eval_constraints, he, Fin.append_right]
      cases hv : v i with
      | none => simp
      | some a => simp [hz i a hv]
    · rw [eval_probes]
      congr 1
      exact funext fun _ => Fin.append_left ..

/-- Exercise 2.16. At most cubic time for k ≤ n. Failure means no compatible
word. Otherwise every symbol of the unique codeword is in the output block. -/
theorem decode_erasures (G : Matrix (Fin k) (Fin n) F) (v : Fin n → Option F)
    (hk : k ≤ n) (hd : ((erasedCoordinates v).card : ℕ∞) < minDist (Set.range (fun u => u ᵥ* G)))
    (hi : Input e (system (constraints G v) (fun i => (v i).getD 0) (probes G)) n (n + n) x)
    (hw : Fits w (room (q ^ 4) n (n + n) (k + n))) :
    ∃ y, ExecWithin w program x y (cost n (2 * n) (2 * n)) ∧
      (y.regs failed = 0 ↔ ∃ z, decodeErasures G v = some z) ∧
      (∀ z, decodeErasures G v = some z → Outputs e n (k + n) y z) := by
  obtain ⟨y, hy, hf, _, hout⟩ := observe hi hw
  have he : y.regs failed = 0 ↔ ∃ z, decodeErasures G v = some z := by
    rw [hf]
    simp only [← compatible G v hd]
    exact ⟨fun ⟨u, hu⟩ => ⟨_, u, hu, rfl⟩, fun ⟨_, u, hu, _⟩ => ⟨u, hu⟩⟩
  refine ⟨y, hy.mono ?_, he, fun z hz => ?_⟩
  · unfold cost
    rw [two_mul]
    gcongr
  obtain ⟨u, hu, ho⟩ := hout (he.mpr ⟨z, hz⟩)
  have hu' := (compatible G v hd _).mp ⟨u, hu, rfl⟩
  rwa [← Option.some.inj (hu'.symm.trans hz)]

/-- Full row rank binds one variable at every step. Otherwise the first
skipped constraint could not be varied independently of its predecessors. -/
theorem pivots_of_full_rank (M : Matrix (Fin m) (Fin n) F) (b : Fin m → F)
    (H : Matrix (Fin s) (Fin n) F) (h : M.rank = m) :
    (pivots (system M b H) m).card = m := by
  let A := system M b H
  have hs : Function.Surjective M.mulVec :=
    mulVec_surjective_iff_rank_eq_card.mpr (by simpa)
  obtain ⟨x, hx⟩ := hs b
  have hc : Consistent A m := (consistent_iff ..).mpr ⟨x, (solves_system ..).mpr hx⟩
  suffices ∀ k ≤ m, (pivots A k).card = k from this m le_rfl
  intro k hk
  induction k with
  | zero => simp [pivots]
  | succ k ih =>
    have hp : scan (equation A k) n ≠ 0 := by
      intro hp
      let i : Fin m := ⟨k, hk⟩
      obtain ⟨y, hy⟩ := hs (Function.update b i (b i + 1))
      have hev (j : ℕ) (hj : j < m) :
          eval (A j) y = -b ⟨j, hj⟩ + (M *ᵥ y) ⟨j, hj⟩ := by
        rw [eval_split]
        simp [A, system, hj, mulVec]
      have ht : Solves A k y := by
        intro j hj
        have hne : (⟨j, hj.trans hk⟩ : Fin m) ≠ i := fun he =>
          hj.ne (congrArg Fin.val he)
        rw [hev _ (hj.trans hk), hy, Function.update_of_ne hne, neg_add_cancel]
      have he := eval_no_pivot hp y
      rw [hc k hk hp, equation, eval_stage ht, hev k hk, hy] at he
      change -b i + Function.update b i (b i + 1) i = 0 at he
      simp at he
    rw [card_pivots_succ, ih (by omega), ite_eq_right hp]

/-- Exercise 2.7(4–6). The machine writes m triangular rows even for wide
systems. These represent exactly all solutions. Free coordinates can be set
arbitrarily, including in the rank-deficient case. -/
theorem solve_rectangular {M : Matrix (Fin m) (Fin n) F} {b : Fin m → F}
    (hi : Input e (system (s := 0) M b 0) m m x)
    (hw : Fits w (room (q ^ 4) m m n)) :
    let A := system (s := 0) M b 0
    ∃ y, ExecWithin w program x y (cost m m n) ∧
      (y.regs failed = 0 ↔ ∃ z, M *ᵥ z = b) ∧
      (∀ k < m, ∀ j : Fin (n + 1),
        y.mem (address (q ^ 4) m n k + k * (n + 1) + j.val) = (e (equation A k j)).val) ∧
      (∀ z, M *ᵥ z = b ↔ ∀ k < m, eval (equation A k) z = 0) ∧
      (y.regs failed = 0 → ∀ u : Fin n → F,
        ∃ z, M *ᵥ z = b ∧ ∀ j ∉ pivots A m, z j = u j) := by
  intro A
  obtain ⟨y, hy, hf, _, hout, _⟩ := solve hi le_rfl hw
  refine ⟨y, hy, by simpa only [solves_system] using hf, hout, fun z => ?_, fun h u => ?_⟩
  · exact (solves_system ..).symm.trans (solves_iff_equation A m z)
  · obtain ⟨z, hz, he, _⟩ := extend_solution ((consistent_iff ..).mpr (hf.mp h)) u
    exact ⟨z, (solves_system ..).mp hz, he⟩

/-- The m saved equations describe q^(n-m) assignments at full row rank,
without enumerating them. -/
theorem card_saved_solutions [Fintype F] (M : Matrix (Fin m) (Fin n) F)
    (b : Fin m → F) (h : M.rank = m) :
    Nat.card {z // ∀ k < m, eval (equation (system (s := 0) M b 0) k) z = 0} =
      Fintype.card F ^ (n - m) := by
  classical
  have hs : Function.Surjective M.mulVec := mulVec_surjective_iff_rank_eq_card.mpr (by simpa)
  simp only [← solves_iff_equation, solves_system]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (Finset.univ.filter fun z => M.mulVecLin z = b).card = _
  rw [LinearMap.card_filter_eq_card_ker M.mulVecLin (hs b),
    LinearMap.card_ker_eq_pow_sub_finrank, finrank_range_mulVecLin, h,
    Module.finrank_pi, Fintype.card_fin]

end Cslib.WordRAM.FieldElimination
