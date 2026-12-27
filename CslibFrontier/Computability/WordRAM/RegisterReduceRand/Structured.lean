/-
Copyright (c) 2026 Renfei Zhou, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.RegisterReduce
public import CslibFrontier.Computability.WordRAM.Randomized.BoundedDist
import CslibFrontier.Probability.PMF.Expect

/-!
# Structured randomized lifting for the word-RAM three-register reduction

Lifts finite structured randomized runs (`ExecRandBounded`) and compositional distributional bounds
(`ExecCodeDistBounded`, `ExecCodeDist`) along `compileCode` from `RegisterReduce`.

## Main results

* `Cslib.WordRAM.RegisterReduce.compileCode_execRandBounded`: lifts `ExecRandBounded` while
  preserving the `ProbComp` output-state tree, target address frontier `targetBound base slots L`,
  and expected step count up to `dilation = 14`.
* `Cslib.WordRAM.RegisterReduce.compileCode_execCodeDistBounded`: lifts `ExecCodeDistBounded`
  (including unbounded `loop_geometric`) up to `dilation = 14`.
* `Cslib.WordRAM.RegisterReduce.compileCode_execCodeDist_succ_width`: unconditional width `w + 1`
  distributional lifting under `WidthSuccSpec B w` and `x.Bounded w`.
-/

public section

namespace Cslib.WordRAM.RegisterReduce

open Cslib.WordRAM
open Cslib.Probability
open scoped ENNReal

section Structured

variable {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B)

private theorem execRand_seq_pure {w' L' n₁ : ℕ} {c₁ c₂ : Code B 3} {x y : Data 3}
    {m₂ : ProbComp (Data 3 × ℕ)} (h₁ : ExecBoundedExact w' L' c₁ x y n₁)
    (h₂ : ExecRandBounded w' L' c₂ y m₂) :
    ExecRandBounded w' L' (.seq c₁ c₂) x ((fun p => (p.1, n₁ + p.2)) <$> m₂) := by
  have h := Cslib.Program.ExecRand.seq (m₂ := fun _ => m₂)
    (ExecRandBounded.of_execBoundedExact h₁) fun z hz => by
      cases OracleComp.eq_of_mem_supportWith_pure hz
      exact h₂
  simpa [map_eq_bind_pure_comp, bind_assoc] using h

private theorem execRand_support_fst {α β : Type} {m : ProbComp (α × ℕ)} {m' : ProbComp (β × ℕ)}
    {f : α → β} (hf : Prod.fst <$> m' = (f ∘ Prod.fst) <$> m) {z : β × ℕ} (hz : z ∈ m'.support) :
    ∃ u ∈ m.support, z.1 = f u.1 := by
  have hz' : z.1 ∈ (Prod.fst <$> m').support :=
    OracleComp.mem_supportWith_map_iff.mpr ⟨z, hz, rfl⟩
  rw [hf, OracleComp.mem_supportWith_map_iff] at hz'
  obtain ⟨u, hu, heq⟩ := hz'
  exact ⟨u, hu, heq.symm⟩

private theorem execRand_post_det {w' L' base off slots k : ℕ} {A B' : Data r → Data 3}
    (hA : ∀ x, decode base off slots (A x) = x) {c₁ c₂ : Code B 3} {x' : Data 3}
    {m : ProbComp (Data r × ℕ)} {m' : ProbComp (Data 3 × ℕ)}
    (h₁ : ExecRandBounded w' L' c₁ x' m') (hf : Prod.fst <$> m' = (A ∘ Prod.fst) <$> m)
    (h₂ : ∀ y, ExecBoundedExact w' L' c₂ (A y) (B' y) k) :
    ∃ m'', ExecRandBounded w' L' (.seq c₁ c₂) x' m'' ∧
      Prod.fst <$> m'' = (B' ∘ Prod.fst) <$> m ∧
      ProbComp.expect m'' (fun z => (z.2 : ℝ≥0∞)) =
        ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) + k := by
  have hseq := Cslib.Program.ExecRand.seq (m₂ := fun z => pure (B' (decode base off slots z), k))
    h₁ fun z hz => by
      obtain ⟨u, _, hu⟩ := execRand_support_fst hf hz
      rw [hu, hA]
      exact ExecRandBounded.of_execBoundedExact (h₂ u.1)
  refine ⟨_, hseq, ?_, ?_⟩
  · have h1 : Prod.fst <$> (do
        let a ← m'
        let b ← pure (B' (decode base off slots a.1), k)
        pure (b.1, a.2 + b.2)) = (B' ∘ decode base off slots) <$> (Prod.fst <$> m') := by
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    rw [h1, hf]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, hA]
  · simp only [pure_bind, ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_add,
      ProbComp.expect_add, ProbComp.expect_const]

private theorem execRand_bind_lift {w' L' base off slots extra : ℕ} {A B' : Data r → Data 3}
    (hA : ∀ x, decode base off slots (A x) = x) {c₂ : Code B 3}
    {m₁ : ProbComp (Data r × ℕ)} {m₁' : ProbComp (Data 3 × ℕ)}
    {m₂ : Data r → ProbComp (Data r × ℕ)}
    (hf₁ : Prod.fst <$> m₁' = (A ∘ Prod.fst) <$> m₁)
    (ih₂ : ∀ z ∈ m₁.support, ∃ m₂', ExecRandBounded w' L' c₂ (A z.1) m₂' ∧
      Prod.fst <$> m₂' = (B' ∘ Prod.fst) <$> m₂ z.1 ∧
      ProbComp.expect m₂' (fun p => (p.2 : ℝ≥0∞)) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect (m₂ z.1) (fun p => (p.2 : ℝ≥0∞))) :
    ∃ f₂ : Data 3 → ProbComp (Data 3 × ℕ),
      (∀ z ∈ m₁'.support, ExecRandBounded w' L' c₂ z.1 (f₂ z.1)) ∧
      Prod.fst <$> (do
          let a ← m₁'
          let b ← f₂ a.1
          pure (b.1, a.2 + b.2 + extra)) =
        (B' ∘ Prod.fst) <$> (do
          let a ← m₁
          let b ← m₂ a.1
          pure (b.1, a.2 + b.2 + extra)) ∧
      ProbComp.expect (do
          let a ← m₁'
          let b ← f₂ a.1
          pure (b.1, a.2 + b.2 + extra)) (fun p => (p.2 : ℝ≥0∞)) ≤
        ProbComp.expect m₁' (fun p => (p.2 : ℝ≥0∞)) + extra +
          (dilation : ℝ≥0∞) * ProbComp.expect m₁
            (fun a => ProbComp.expect (m₂ a.1) (fun p => (p.2 : ℝ≥0∞))) := by
  classical
  let f₂ (z : Data 3) : ProbComp (Data 3 × ℕ) :=
    if hm : ∃ n0, (decode base off slots z, n0) ∈ m₁.support then
      (ih₂ _ hm.choose_spec).choose
    else pure (z, 0)
  have hspec (u : Data r × ℕ) (hu : u ∈ m₁.support) :
      ExecRandBounded w' L' c₂ (A u.1) (f₂ (A u.1)) ∧
      Prod.fst <$> f₂ (A u.1) = (B' ∘ Prod.fst) <$> m₂ u.1 ∧
      ProbComp.expect (f₂ (A u.1)) (fun p => (p.2 : ℝ≥0∞)) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect (m₂ u.1) (fun p => (p.2 : ℝ≥0∞)) := by
    have hm : ∃ n0, (decode base off slots (A u.1), n0) ∈ m₁.support := ⟨u.2, by rwa [hA]⟩
    simp only [f₂, hm, ↓reduceDIte]
    simpa only [hA] using (ih₂ _ hm.choose_spec).choose_spec
  refine ⟨f₂, fun z hz => ?_, ?_, ?_⟩
  · obtain ⟨u, hu, heq⟩ := execRand_support_fst hf₁ hz
    exact heq ▸ (hspec u hu).1
  · have hl : Prod.fst <$> (do
        let a ← m₁'
        let b ← f₂ a.1
        pure (b.1, a.2 + b.2 + extra)) =
        (Prod.fst <$> m₁') >>= fun z => Prod.fst <$> f₂ z := by
      simp [map_eq_bind_pure_comp, bind_assoc]
    rw [hl, hf₁]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    exact OracleComp.bind_congr_on_support fun u hu => by
      have h := (hspec u hu).2.1
      simp only [map_eq_bind_pure_comp, Function.comp_def] at h ⊢
      exact h
  · simp only [ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_add, ProbComp.expect_add,
      ProbComp.expect_const]
    have hex : ProbComp.expect m₁' (fun a => ProbComp.expect (f₂ a.1) (fun p => (p.2 : ℝ≥0∞))) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect m₁
          (fun a => ProbComp.expect (m₂ a.1) (fun p => (p.2 : ℝ≥0∞))) := by
      rw [(ProbComp.expect_map (m := m₁') Prod.fst
        (fun z => ProbComp.expect (f₂ z) (fun p => (p.2 : ℝ≥0∞)))).symm,
        hf₁, ProbComp.expect_map, ← ProbComp.expect_mul_left]
      exact ProbComp.expect_mono_on_support fun u hu => (hspec u hu).2.2
    calc _ = ProbComp.expect m₁' (fun p => (p.2 : ℝ≥0∞)) + extra +
              ProbComp.expect m₁' (fun a => ProbComp.expect (f₂ a.1) (fun p => (p.2 : ℝ≥0∞))) := by
            ring
      _ ≤ _ := add_le_add_right hex _

private theorem execRand_branch_lift {subWidth : Bool} {w base off slots door L cost : ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) (t : Cond r)
    (p' q' arm' : Code B 3) (a : Data r) (m0 : ProbComp (Data r × ℕ))
    (m0' : ProbComp (Data 3 × ℕ)) (hcost : cost = 1 ∨ cost = 2)
    (hm0' : ExecRandBounded (targetWidth subWidth w) (targetBound base slots L) arm'
      (emb base off slots door a) m0')
    (hf0 : Prod.fst <$> m0' = (emb base off slots door ∘ Prod.fst) <$> m0)
    (he0 : ProbComp.expect m0' (fun z => (z.2 : ℝ≥0∞)) ≤
      (dilation : ℝ≥0∞) * ProbComp.expect m0 (fun z => (z.2 : ℝ≥0∞)))
    (hbr : ∀ {m : ProbComp (Data 3 × ℕ)},
      ExecRandBounded (targetWidth subWidth w) (targetBound base slots L)
        (.seq clearScratch arm') (embCond base off slots door t a) m →
      ExecRandBounded (targetWidth subWidth w) (targetBound base slots L)
        (.branch (condOp t) (.seq clearScratch p') (.seq clearScratch q'))
        (embCond base off slots door t a) ((fun p => (p.1, p.2 + cost)) <$> m)) :
    ∃ m', ExecRandBounded (targetWidth subWidth w) (targetBound base slots L)
      (.seq (loadCond φ off t)
        (.branch (condOp t) (.seq clearScratch p') (.seq clearScratch q')))
      (emb base off slots door a) m' ∧
      Prod.fst <$> m' = (emb base off slots door ∘ Prod.fst) <$>
        ((fun p => (p.1, p.2 + cost)) <$> m0) ∧
      ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect ((fun p => (p.1, p.2 + cost)) <$> m0)
          (fun z => (z.2 : ℝ≥0∞)) := by
  refine ⟨_, execRand_seq_pure (loadCond_execBoundedExact φ hlay t a)
    (hbr (execRand_seq_pure (clearScratch_execBoundedExact a) hm0')), ?_, ?_⟩
  · simp only [map_eq_bind_pure_comp, bind_assoc] at hf0 ⊢
    exact hf0
  · simp only [ProbComp.expect_map, Nat.cast_add, ProbComp.expect_add, ProbComp.expect_const]
    have hc : (6 : ℝ≥0∞) + 2 + cost ≤ (dilation : ℝ≥0∞) * cost := by
      rcases hcost with rfl | rfl <;> norm_num [dilation]
    calc _ = ProbComp.expect m0' (fun z => (z.2 : ℝ≥0∞)) + (6 + 2 + cost) := by ring
      _ ≤ (dilation : ℝ≥0∞) * ProbComp.expect m0 (fun z => (z.2 : ℝ≥0∞)) +
          (dilation : ℝ≥0∞) * cost := add_le_add he0 hc
      _ = _ := by ring

private theorem compileRand_execRandBounded {subWidth : Bool} {w base off slots door L : ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) (x : Data r)
    (dst src : Fin r) (hfit : Fits w (x.regs src)) :
    ExecRandBounded (targetWidth subWidth w) (targetBound base slots L)
      (compileRand φ off dst src) (emb base off slots door x)
      ((fun k => (emb base off slots door (x.set dst k.val), 9)) <$>
        ProbComp.unifFin (x.regs src)) := by
  have h23 := ExecRandBounded.rand_seq_det (dst := r0) (src := r0)
    (x := embWith base off slots door (x.regs src) 0 x) rfl (fits_targetWidth hfit)
    fun k => set_embWith_r0 x ▸ storeAndClear_exec φ hlay x dst (v := k.val) (v1' := 0)
  have h123 := execRand_seq_pure (loadReg_r0_execBoundedExact φ hlay x src (v0 := 0) (v1 := 0)) h23
  simp only [compileRand, map_eq_bind_pure_comp, bind_assoc] at h123 ⊢
  exact h123

private theorem execRand_loopIter {subWidth : Bool} {w base off slots door L : ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {t : Cond r}
    {lc bc : Code B 3} {x : Data r} {mb : ProbComp (Data r × ℕ)} {mb' : ProbComp (Data 3 × ℕ)}
    {ml : Data r → ProbComp (Data r × ℕ)}
    (hbd : ExecRandBounded (targetWidth subWidth w) (targetBound base slots L) bc
      (emb base off slots door x) mb')
    (hfb : Prod.fst <$> mb' = (emb base off slots door ∘ Prod.fst) <$> mb)
    (heb : ProbComp.expect mb' (fun z => (z.2 : ℝ≥0∞)) ≤
      (dilation : ℝ≥0∞) * ProbComp.expect mb (fun z => (z.2 : ℝ≥0∞)))
    (ihl : ∀ z ∈ mb.support, ∃ ml',
      ExecRandBounded (targetWidth subWidth w) (targetBound base slots L) lc
        (embCond base off slots door t z.1) ml' ∧
      Prod.fst <$> ml' = (embCond base off slots door t ∘ Prod.fst) <$> ml z.1 ∧
      ProbComp.expect ml' (fun p => (p.2 : ℝ≥0∞)) + 8 ≤
        (dilation : ℝ≥0∞) * ProbComp.expect (ml z.1) (fun p => (p.2 : ℝ≥0∞)))
    (hmk : ∀ (mB' : ProbComp (Data 3 × ℕ)) (fL : Data 3 → ProbComp (Data 3 × ℕ)),
      ExecRandBounded (targetWidth subWidth w) (targetBound base slots L)
        (compiledLoopBody φ off t bc) (embCond base off slots door t x) mB' →
      (∀ z ∈ mB'.support,
        ExecRandBounded (targetWidth subWidth w) (targetBound base slots L) lc z.1 (fL z.1)) →
      ExecRandBounded (targetWidth subWidth w) (targetBound base slots L) lc
        (embCond base off slots door t x) (do
          let a ← mB'
          let b ← fL a.1
          pure (b.1, a.2 + b.2 + 2))) :
    ∃ m', ExecRandBounded (targetWidth subWidth w) (targetBound base slots L) lc
      (embCond base off slots door t x) m' ∧
      Prod.fst <$> m' = (embCond base off slots door t ∘ Prod.fst) <$> (do
          let a ← mb
          let b ← ml a.1
          pure (b.1, a.2 + b.2 + 2)) ∧
      ProbComp.expect m' (fun p => (p.2 : ℝ≥0∞)) + 8 ≤
        (dilation : ℝ≥0∞) * ProbComp.expect (do
            let a ← mb
            let b ← ml a.1
            pure (b.1, a.2 + b.2 + 2)) (fun p => (p.2 : ℝ≥0∞)) := by
  obtain ⟨m2, hm2, hf2, hx2⟩ := execRand_post_det (decode_emb hlay.off_add_le) hbd hfb
    (fun y => loadCond_execBoundedExact φ hlay t y)
  have hB := execRand_seq_pure (clearScratch_execBoundedExact (B := B)
    (w' := targetWidth subWidth w) (L' := targetBound base slots L) (base := base) (off := off)
    (slots := slots) (door := door) (v0 := x.regs (condRegs t).1) (v1 := x.regs (condRegs t).2) x)
    hm2
  have hfB : Prod.fst <$> ((fun p => (p.1, 2 + p.2)) <$> m2) =
      (embCond base off slots door t ∘ Prod.fst) <$> mb := by
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def] at hf2 ⊢
    exact hf2
  obtain ⟨fL, hfs, hff, hfx⟩ := execRand_bind_lift (extra := 2) (A := embCond base off slots door t)
    (fun y => decode_embWith hlay.off_add_le y) hfB
    (fun z hz => by
      obtain ⟨ml', h1, h2, h3⟩ := ihl z hz
      exact ⟨ml', h1, h2, le_trans le_self_add h3⟩)
  refine ⟨_, hmk _ fL hB hfs, hff, ?_⟩
  simp only [ProbComp.expect_map, Nat.cast_add, Nat.cast_ofNat,
    ProbComp.expect_bind, ProbComp.expect_pure, ProbComp.expect_add, ProbComp.expect_const,
    hx2] at hfx ⊢
  calc _ ≤ ProbComp.expect mb' (fun z => (z.2 : ℝ≥0∞)) +
            (dilation : ℝ≥0∞) * ProbComp.expect mb
              (fun a => ProbComp.expect (ml a.1) (fun p => (p.2 : ℝ≥0∞))) + 18 := by
          have := add_le_add hfx (le_refl (8 : ℝ≥0∞))
          convert this using 1
          ring
    _ ≤ (dilation : ℝ≥0∞) * ProbComp.expect mb (fun z => (z.2 : ℝ≥0∞)) +
        (dilation : ℝ≥0∞) * ProbComp.expect mb
          (fun a => ProbComp.expect (ml a.1) (fun p => (p.2 : ℝ≥0∞))) +
        (dilation : ℝ≥0∞) * 2 := by
          gcongr
          norm_num [dilation]
    _ = _ := by ring

private theorem execRand_wrapLoop {subWidth : Bool} {w base off slots door L : ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {t : Cond r} {lc : Code B 3} {x : Data r} {m : ProbComp (Data r × ℕ)}
    {m' : ProbComp (Data 3 × ℕ)}
    (he : ExecRandBounded (targetWidth subWidth w) (targetBound base slots L) lc
      (embCond base off slots door t x) m')
    (hf : Prod.fst <$> m' = (embCond base off slots door t ∘ Prod.fst) <$> m)
    (hx : ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) + 8 ≤
      (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞))) :
    ∃ m'', ExecRandBounded (targetWidth subWidth w) (targetBound base slots L)
      (.seq (loadCond φ off t) (.seq lc clearScratch)) (emb base off slots door x) m'' ∧
      Prod.fst <$> m'' = (emb base off slots door ∘ Prod.fst) <$> m ∧
      ProbComp.expect m'' (fun z => (z.2 : ℝ≥0∞)) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) := by
  obtain ⟨m2, hm2, hf2, hx2⟩ := execRand_post_det (A := embCond base off slots door t)
    (fun y => decode_embWith hlay.off_add_le y) he hf (fun y => clearScratch_execBoundedExact y)
  refine ⟨_, execRand_seq_pure (loadCond_execBoundedExact φ hlay t x) hm2, ?_, ?_⟩
  · simp only [map_eq_bind_pure_comp, bind_assoc] at hf2 ⊢
    exact hf2
  · simp only [ProbComp.expect_map, Nat.cast_add, ProbComp.expect_add, ProbComp.expect_const, hx2]
    exact le_trans (le_of_eq (by push_cast; ring)) hx

private theorem execRand_loopExit {subWidth : Bool} {w base off slots door L exitCost : ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) (hcost : 1 ≤ exitCost)
    {t : Cond r} {lc : Code B 3} {x : Data r}
    (hi : ExecRandBounded (targetWidth subWidth w) (targetBound base slots L) lc
      (embCond base off slots door t x) (pure (embCond base off slots door t x, exitCost))) :
    (∃ m'', ExecRandBounded (targetWidth subWidth w) (targetBound base slots L)
        (.seq (loadCond φ off t) (.seq lc clearScratch)) (emb base off slots door x) m'' ∧
        Prod.fst <$> m'' = (emb base off slots door ∘ Prod.fst) <$> pure (x, exitCost) ∧
        ProbComp.expect m'' (fun z => (z.2 : ℝ≥0∞)) ≤
          (dilation : ℝ≥0∞) * ProbComp.expect (pure (x, exitCost)) (fun z => (z.2 : ℝ≥0∞))) ∧
      (∃ m', ExecRandBounded (targetWidth subWidth w) (targetBound base slots L) lc
        (embCond base off slots door t x) m' ∧
        Prod.fst <$> m' = (embCond base off slots door t ∘ Prod.fst) <$> pure (x, exitCost) ∧
        ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) + 8 ≤
          (dilation : ℝ≥0∞) *
            ProbComp.expect (pure (x, exitCost)) (fun z => (z.2 : ℝ≥0∞))) := by
  have hloop : Prod.fst <$> (pure (embCond base off slots door t x, exitCost) : ProbComp _) =
      (embCond base off slots door t ∘ Prod.fst) <$> pure (x, exitCost) := by simp
  have hex : ProbComp.expect (pure (embCond base off slots door t x, exitCost))
      (fun z => (z.2 : ℝ≥0∞)) + 8 ≤
      (dilation : ℝ≥0∞) * ProbComp.expect (pure (x, exitCost)) (fun z => (z.2 : ℝ≥0∞)) := by
    simp only [ProbComp.expect_pure, dilation]
    exact_mod_cast (by omega : exitCost + 8 ≤ 14 * exitCost)
  exact ⟨execRand_wrapLoop φ hlay hi hloop hex, _, hi, hloop, hex⟩

private theorem compileCode_execRandBounded_full (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {subWidth : Bool} {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {c : Code B r} {x : Data r} {m : ProbComp (Data r × ℕ)} (h : ExecRandBounded w L c x m) :
    let w' := targetWidth subWidth w
    let L' := targetBound base slots L
    let E := emb (r := r) base off slots door
    let EC (t : Cond r) := embCond (r := r) base off slots door t
    let lb (t : Cond r) (b : Code B r) :=
      compiledLoopBody φ off t (compileCode φ subWidth off slots b)
    (∃ m', ExecRandBounded w' L' (compileCode φ subWidth off slots c) (E x) m' ∧
      Prod.fst <$> m' = (E ∘ Prod.fst) <$> m ∧
      ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞))) ∧
    (∀ t b, c = .loop t b →
      ∃ m', ExecRandBounded w' L' (.loop (condOp t) (lb t b)) (EC t x) m' ∧
        Prod.fst <$> m' = (EC t ∘ Prod.fst) <$> m ∧
        ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) + 8 ≤
          (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞))) ∧
    (∀ t b, c = .loopUntil t b →
      ∃ m', ExecRandBounded w' L' (.loopUntil (condOp t) (lb t b)) (EC t x) m' ∧
        Prod.fst <$> m' = (EC t ∘ Prod.fst) <$> m ∧
        ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) + 8 ≤
          (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞))) := by
  let w' := targetWidth subWidth w
  let L' := targetBound base slots L
  let E := emb (r := r) base off slots door
  let EC (t : Cond r) := embCond (r := r) base off slots door t
  induction h with
  | skip => exact ⟨⟨pure (E _, 0), .skip, by simp [E], by simp⟩, by simp, by simp⟩
  | op hb he =>
    obtain ⟨n', hn', he'⟩ := compileOp_execBoundedExact φ hArity hw hlay (door := door) hb he
    exact ⟨⟨pure (E _, n'), .of_execBoundedExact he', by simp [E],
      by simpa using Nat.cast_le (α := ℝ≥0∞).mpr hn'⟩, by simp, by simp⟩
  | @rand dst src a hfit =>
    refine ⟨⟨_, compileRand_execRandBounded φ hlay a dst src hfit,
      by simp [map_eq_bind_pure_comp, bind_assoc], ?_⟩, by simp, by simp⟩
    simp [ProbComp.expect_map, ProbComp.expect_const]
    norm_num [dilation]
  | seq _ _ ih1 ih2 =>
    obtain ⟨m1', hm1', hf1, he1⟩ := ih1.1
    obtain ⟨f2, hfs, hff, hfx⟩ := execRand_bind_lift (extra := 0) (decode_emb hlay.off_add_le) hf1
      (fun z hz => (ih2 z hz).1)
    refine ⟨⟨_, .seq hm1' hfs, by simpa using hff, ?_⟩, by simp, by simp⟩
    simp only [Nat.cast_zero, add_zero, ProbComp.expect_bind, ProbComp.expect_pure,
      Nat.cast_add, ProbComp.expect_add, ProbComp.expect_const, mul_add] at hfx ⊢
    exact hfx.trans (add_le_add he1 le_rfl)
  | @branch_pos t p q a m0 ht _ ih =>
    obtain ⟨m0', hm0', hf0, he0⟩ := ih.1
    exact ⟨execRand_branch_lift φ hlay t (compileCode φ subWidth off slots p)
      (compileCode φ subWidth off slots q) _ a m0 m0' (Or.inl rfl) hm0' hf0 he0
      (Cslib.Program.ExecRand.branch_pos ((condOp_holds base off slots door t a).mpr ht)),
      by simp, by simp⟩
  | @branch_neg t p q a m0 ht _ ih =>
    obtain ⟨m0', hm0', hf0, he0⟩ := ih.1
    exact ⟨execRand_branch_lift φ hlay t (compileCode φ subWidth off slots p)
      (compileCode φ subWidth off slots q) _ a m0 m0' (Or.inr rfl) hm0' hf0 he0
      (Cslib.Program.ExecRand.branch_neg (mt (condOp_holds base off slots door t a).mp ht)),
      by simp, by simp⟩
  | @loop_exit t b a ht =>
    have ⟨hmain, hexit⟩ := execRand_loopExit φ hlay (by decide : 1 ≤ 2)
      (.loop_exit (mt (condOp_holds base off slots door t a).mp ht) :
        ExecRandBounded w' L'
          (.loop (condOp t) (compiledLoopBody φ off t (compileCode φ subWidth off slots b)))
          (EC t a) (pure (EC t a, 2)))
    exact ⟨hmain, fun _ _ hc => by cases hc; exact hexit, by simp⟩
  | @loop_iter t b a _ _ ht _ _ ihb ihl =>
    obtain ⟨mb', hmb', hfb, heb⟩ := ihb.1
    obtain ⟨m', hm', hf', he'⟩ := execRand_loopIter φ hlay hmb' hfb heb
      (fun z hz => (ihl z hz).2.1 t b rfl)
      (fun _ _ => Cslib.Program.ExecRand.loop_iter ((condOp_holds base off slots door t a).mpr ht))
    exact ⟨execRand_wrapLoop φ hlay hm' hf' he', fun _ _ hc => by
      cases hc
      exact ⟨m', hm', hf', he'⟩, by simp⟩
  | @loopUntil_exit t b a ht =>
    have ⟨hmain, hexit⟩ := execRand_loopExit φ hlay (le_refl 1)
      (.loopUntil_exit ((condOp_holds base off slots door t a).mpr ht) :
        ExecRandBounded w' L'
          (.loopUntil (condOp t) (compiledLoopBody φ off t (compileCode φ subWidth off slots b)))
          (EC t a) (pure (EC t a, 1)))
    exact ⟨hmain, by simp, fun _ _ hc => by cases hc; exact hexit⟩
  | @loopUntil_iter t b a _ _ ht _ _ ihb ihl =>
    obtain ⟨mb', hmb', hfb, heb⟩ := ihb.1
    obtain ⟨m', hm', hf', he'⟩ := execRand_loopIter φ hlay hmb' hfb heb
      (fun z hz => (ihl z hz).2.2 t b rfl)
      (fun _ _ => Cslib.Program.ExecRand.loopUntil_iter
        (mt (condOp_holds base off slots door t a).mp ht))
    exact ⟨execRand_wrapLoop φ hlay hm' hf' he', by simp, fun _ _ hc => by
      cases hc
      exact ⟨m', hm', hf', he'⟩⟩

/-- Lift a finite structured randomized execution `ExecRandBounded` to `Code B 3`. The compiled
oracle computation preserves the exact output-state computation tree (`Prod.fst <$> m' =
(emb ∘ Prod.fst) <$> m`, issuing identical random draws with zero overhead in randomness), stays
within target address bound `targetBound base slots L`, and scales expected execution time by at
most `dilation = 14`. -/
theorem compileCode_execRandBounded (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {c : Code B r} {x : Data r} {m : ProbComp (Data r × ℕ)} (h : ExecRandBounded w L c x m) :
    ∃ m', ExecRandBounded (targetWidth subWidth w) (targetBound base slots L)
      (compileCode φ subWidth off slots c) (emb base off slots door x) m' ∧
      Prod.fst <$> m' = (emb base off slots door ∘ Prod.fst) <$> m ∧
      ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) :=
  (compileCode_execRandBounded_full φ hArity hw hlay h).1

private theorem distBounded_post_det {w' L' base off slots k : ℕ} {A B' : Data r → Data 3}
    (hA : ∀ x, decode base off slots (A x) = x) {c₁ c₂ : Code B 3} {x' : Data 3}
    {μ : PMF (Data r)} {T : ℝ≥0∞} (h₁ : ExecCodeDistBounded w' L' c₁ x' (μ.map A) T)
    (h₂ : ∀ y, ExecBoundedExact w' L' c₂ (A y) (B' y) k) :
    ExecCodeDistBounded w' L' (.seq c₁ c₂) x' (μ.map B') (T + k) :=
  (h₁.seq (μ₂ := fun z => PMF.pure (B' (decode base off slots z))) (T₂ := fun _ => k)
    fun z hz => by
      obtain ⟨y, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      rw [hA]
      exact .of_execBoundedExact (h₂ y)).congr_dist
    (by
      rw [PMF.bind_map]
      exact PMF.bind_congr_on_support _ _ _ fun y _ => by simp [hA])
    (by simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, le_refl])

private theorem distBounded_loopBody {subWidth : Bool} {w base off slots door L : ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) (t : Cond r) (bc : Code B 3)
    {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞}
    (hb : ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L) bc
      (emb base off slots door x) (μ.map (emb base off slots door)) ((dilation : ℝ≥0∞) * T)) :
    ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L)
      (compiledLoopBody φ off t bc)
      (embCond base off slots door t x) (μ.map (embCond base off slots door t))
      ((dilation : ℝ≥0∞) * T + 8) :=
  (ExecCodeDistBounded.seq_pure (.of_execBoundedExact (clearScratch_execBoundedExact x))
    (distBounded_post_det (decode_emb hlay.off_add_le) hb
      (fun y => loadCond_execBoundedExact φ hlay t y))).congr_dist rfl (by
    ring_nf
    rfl)

private theorem distBounded_extend {A : Data r → Data 3} (hA : Function.Injective A)
    (μ₁ : PMF (Data r)) (μ₂ : Data r → PMF (Data r)) (T₂ : Data r → ℝ≥0∞) :
    let μ₂' := Function.extend A (fun y => (μ₂ y).map A) PMF.pure
    let T₂' := Function.extend A (fun y => (dilation : ℝ≥0∞) * T₂ y) (fun _ => 0)
    (μ₁.map A).bind μ₂' = (μ₁.bind μ₂).map A ∧
      ∑' z, (μ₁.map A) z * T₂' z = (dilation : ℝ≥0∞) * ∑' y, μ₁ y * T₂ y := by
  classical
  refine ⟨?_, ?_⟩
  · rw [PMF.map_bind, PMF.bind_map]
    exact PMF.bind_congr_on_support _ _ _ fun y _ => by simp [hA.extend_apply]
  · rw [← ENNReal.tsum_mul_left, PMF.tsum_map_mul]
    refine tsum_congr fun y => ?_
    simp only [hA.extend_apply]
    ring

private theorem distBounded_branch_lift {subWidth : Bool} {w base off slots door L : ℕ}
    {cost : ℝ≥0∞} (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) (t : Cond r)
    (p' q' arm' : Code B 3) (a : Data r) (μ0 : PMF (Data r)) (T0 : ℝ≥0∞)
    (hcost : 6 + 2 + cost ≤ (dilation : ℝ≥0∞) * cost)
    (hd : ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L) arm'
      (emb base off slots door a) (μ0.map (emb base off slots door)) ((dilation : ℝ≥0∞) * T0))
    (hbr : ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L)
        (.seq clearScratch arm') (embCond base off slots door t a)
        (μ0.map (emb base off slots door)) (2 + (dilation : ℝ≥0∞) * T0) →
      ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L)
        (.branch (condOp t) (.seq clearScratch p') (.seq clearScratch q'))
        (embCond base off slots door t a) (μ0.map (emb base off slots door))
        (2 + (dilation : ℝ≥0∞) * T0 + cost)) :
    ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L)
      (.seq (loadCond φ off t)
        (.branch (condOp t) (.seq clearScratch p') (.seq clearScratch q')))
      (emb base off slots door a) (μ0.map (emb base off slots door))
      ((dilation : ℝ≥0∞) * (T0 + cost)) :=
  (ExecCodeDistBounded.seq_pure (.of_execBoundedExact (loadCond_execBoundedExact φ hlay t a))
    (hbr (ExecCodeDistBounded.seq_pure (.of_execBoundedExact (clearScratch_execBoundedExact a))
      hd))).congr_dist rfl (by
    calc _ = (dilation : ℝ≥0∞) * T0 + (6 + 2 + cost) := by ring
      _ ≤ (dilation : ℝ≥0∞) * T0 + (dilation : ℝ≥0∞) * cost := add_le_add_right hcost _
      _ = _ := by ring)

private abbrev mkLoopCode {n : ℕ} (isU : Bool) (t : Cond n) (b : Code B n) : Code B n :=
  if isU then .loopUntil t b else .loop t b

private theorem distBounded_wrapLoop {subWidth : Bool} {w base off slots door L : ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) (isU : Bool)
    {t : Cond r} {b : Code B r} {x : Data r} {μ : PMF (Data r)} {T T' : ℝ≥0∞}
    (he : ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L)
      (mkLoopCode isU (condOp t) (compiledLoopBody φ off t (compileCode φ subWidth off slots b)))
      (embCond base off slots door t x) (μ.map (embCond base off slots door t)) T')
    (hle : T' + 8 ≤ (dilation : ℝ≥0∞) * T) :
    ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L)
      (compileCode φ subWidth off slots (mkLoopCode isU t b)) (emb base off slots door x)
      (μ.map (emb base off slots door)) ((dilation : ℝ≥0∞) * T) ∧
    ∀ u t' b', mkLoopCode isU t b = mkLoopCode u t' b' → ∃ T'', T'' + 8 ≤ (dilation : ℝ≥0∞) * T ∧
      ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L)
        (mkLoopCode u (condOp t') (compiledLoopBody φ off t' (compileCode φ subWidth off slots b')))
        (embCond base off slots door t' x) (μ.map (embCond base off slots door t')) T'' := by
  have hwrap := (ExecCodeDistBounded.seq_pure
    (.of_execBoundedExact (loadCond_execBoundedExact φ hlay t x))
    (distBounded_post_det (A := embCond base off slots door t)
      (fun y => decode_embWith hlay.off_add_le y) he
      (fun y => clearScratch_execBoundedExact y))).congr_dist rfl (by
    calc _ = T' + 8 := by push_cast; ring
      _ ≤ _ := hle)
  exact ⟨by cases isU <;> exact hwrap, fun u _ _ hc => by
    cases isU <;> cases u <;> cases hc <;> exact ⟨_, hle, he⟩⟩

private theorem distBounded_eval_map {α β : Type} {m : ProbComp (α × ℕ)} {q : ProbComp (β × ℕ)}
    {A : α → β} (hf : Prod.fst <$> q = (A ∘ Prod.fst) <$> m) :
    (Prod.fst <$> q).eval = (Prod.fst <$> m).eval.map A := by
  rw [hf, ← ProbComp.eval_map]
  simp [map_eq_bind_pure_comp, bind_assoc]

/-- Lift an access-bounded compositional distributional execution `ExecCodeDistBounded` (including
unbounded geometric loops, non-vacuously at any `L ≤ 2 ^ w`) to `Code B 3`, preserving the target
address frontier `targetBound base slots L` with expected-time dilation at most `dilation = 14`. -/
theorem compileCode_execCodeDistBounded (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {c : Code B r} {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞}
    (h : ExecCodeDistBounded w L c x μ T) :
    ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L)
      (compileCode φ subWidth off slots c)
      (emb base off slots door x) (μ.map (emb base off slots door)) ((dilation : ℝ≥0∞) * T) := by
  classical
  let w' := targetWidth subWidth w
  let L' := targetBound base slots L
  let E := emb (r := r) base off slots door
  let EC (t : Cond r) := embCond (r := r) base off slots door t
  let stepLoop (isU : Bool) (t : Cond r) (b : Code B r) :=
    mkLoopCode isU (condOp t) (compiledLoopBody φ off t (compileCode φ subWidth off slots b))
  suffices H : ∀ {c : Code B r} {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞},
      ExecCodeDistBounded w L c x μ T →
      ExecCodeDistBounded w' L' (compileCode φ subWidth off slots c) (E x) (μ.map E)
        ((dilation : ℝ≥0∞) * T) ∧
      ∀ isU t b, c = mkLoopCode isU t b → ∃ T', T' + 8 ≤ (dilation : ℝ≥0∞) * T ∧
        ExecCodeDistBounded w' L' (stepLoop isU t b) (EC t x) (μ.map (EC t)) T' from (H h).1
  intro c x μ T h
  induction h with
  | @of_execRand _ _ m hmb =>
    obtain ⟨⟨m', hm', hfst, hexp⟩, hmloop, hmuntil⟩ :=
      compileCode_execRandBounded_full φ hArity hw hlay (door := door) hmb
    refine ⟨(ExecCodeDistBounded.of_execRandBounded hm').congr_dist
      (distBounded_eval_map hfst) hexp, fun isU t b hc => by
        cases isU
        · obtain ⟨ml', hml', hfl, hel⟩ := hmloop t b hc
          exact ⟨_, hel, (distBounded_eval_map hfl) ▸ .of_execRandBounded hml'⟩
        · obtain ⟨ml', hml', hfl, hel⟩ := hmuntil t b hc
          exact ⟨_, hel, (distBounded_eval_map hfl) ▸ .of_execRandBounded hml'⟩⟩
  | mono _ hle ih =>
    exact ⟨ih.1.mono (mul_le_mul_right hle _), fun isU t b hc =>
      let ⟨T', hT', hd'⟩ := ih.2 isU t b hc
      ⟨T', hT'.trans (mul_le_mul_right hle _), hd'⟩⟩
  | @seq _ _ _ μ₁ μ₂ _ T₂ _ _ ih1 ih2 =>
    have hE := emb_injective (r := r) (base := base) (off := off) (slots := slots) (door := door)
      hlay.off_add_le
    obtain ⟨hm, ht⟩ := distBounded_extend hE μ₁ μ₂ T₂
    refine ⟨(ih1.1.seq
        (T₂ := Function.extend E (fun y => (dilation : ℝ≥0∞) * T₂ y) (fun _ => 0)) fun z hz => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      dsimp only [E]
      rw [hE.extend_apply, hE.extend_apply]
      exact (ih2 y hy).1).congr_dist hm (by rw [ht, mul_add]),
      fun u _ _ hc => by cases u <;> cases hc⟩
  | @branch_pos t p q a μ0 T0 ht _ ih =>
    exact ⟨distBounded_branch_lift φ hlay t (compileCode φ subWidth off slots p)
      (compileCode φ subWidth off slots q) _ a μ0 T0 (by norm_num [dilation]) ih.1
      (.branch_pos ((condOp_holds base off slots door t a).mpr ht)),
      fun u _ _ hc => by cases u <;> cases hc⟩
  | @branch_neg t p q a μ0 T0 ht _ ih =>
    exact ⟨distBounded_branch_lift φ hlay t (compileCode φ subWidth off slots p)
      (compileCode φ subWidth off slots q) _ a μ0 T0 (by norm_num [dilation]) ih.1
      (.branch_neg (mt (condOp_holds base off slots door t a).mp ht)),
      fun u _ _ hc => by cases u <;> cases hc⟩
  | @loop_iter t b a μb μl Tb Tl ht _ _ ihb ihl
  | @loopUntil_iter t b a μb μl Tb Tl ht _ _ ihb ihl =>
    have hEC : Function.Injective (EC t) := embWith_injective hlay.off_add_le _ _
    let Tl' := Function.extend (EC t) (fun y => (dilation : ℝ≥0∞) * Tl y) (fun _ => 0)
    obtain ⟨hm, ht_sum⟩ := distBounded_extend hEC μb μl Tl
    have hbd : (dilation : ℝ≥0∞) * Tb + 8 + 2 + ∑' z, (PMF.map (EC t) μb) z * Tl' z + 8 ≤
        (dilation : ℝ≥0∞) * (Tb + 2 + ∑' y, μb y * Tl y) := by
      dsimp only [Tl']
      rw [ht_sum, show (dilation : ℝ≥0∞) * Tb + 8 + 2 +
        (dilation : ℝ≥0∞) * ∑' y, μb y * Tl y + 8 =
        (dilation : ℝ≥0∞) * (Tb + ∑' y, μb y * Tl y) + 18 by ring]
      have h18 : (18 : ℝ≥0∞) ≤ (dilation : ℝ≥0∞) * 2 := by norm_num [dilation]
      exact (add_le_add le_rfl h18).trans_eq (by ring)
    have hcont (isU : Bool)
        (hsrc : ∀ y ∈ μb.support, ∃ Ty, Ty + 8 ≤ (dilation : ℝ≥0∞) * Tl y ∧
          ExecCodeDistBounded w' L' (stepLoop isU t b) (EC t y) ((μl y).map (EC t)) Ty) :
        ∀ z ∈ (PMF.map (EC t) μb).support, ExecCodeDistBounded w' L' (stepLoop isU t b)
          z (Function.extend (EC t) (fun y => (μl y).map (EC t)) PMF.pure z) (Tl' z) := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      obtain ⟨Ty, hTy, hdy⟩ := hsrc y hy
      dsimp only [Tl', EC]
      rw [hEC.extend_apply, hEC.extend_apply]
      exact hdy.mono (le_trans le_self_add hTy)
    first
      | exact distBounded_wrapLoop φ hlay false ((ExecCodeDistBounded.loop_iter (Tl := Tl')
          ((condOp_holds base off slots door t a).mpr ht)
          (distBounded_loopBody φ hlay t _ ihb.1)
          (hcont false fun y hy => (ihl y hy).2 false t b rfl)).congr_dist hm le_rfl) hbd
      | exact distBounded_wrapLoop φ hlay true ((ExecCodeDistBounded.loopUntil_iter (Tl := Tl')
          (mt (condOp_holds base off slots door t a).mp ht)
          (distBounded_loopBody φ hlay t _ ihb.1)
          (hcont true fun y hy => (ihl y hy).2 true t b rfl)).congr_dist hm le_rfl) hbd
  | @loop_geometric t b _ _ _ _ B_body p_exit _ hp hpt _ hB hinv hpx ha ihb =>
    have hinner := ExecCodeDist.loop_geometric_map (leaf' := ExecRandBounded w' L')
      (embWith_injective hlay.off_add_le _ _) (condOp_holds base off slots door t)
      (B_body' := (dilation : ℝ≥0∞) * B_body + 8) hp hpt
      (fun z hzI hc => distBounded_loopBody φ hlay t _ (ihb z hzI hc).1)
      (fun z hzI hc => add_le_add (mul_le_mul_right (hB z hzI hc) _) le_rfl) hinv hpx ha
    have hbd : ((dilation : ℝ≥0∞) * B_body + 8 + 2) / p_exit + 2 + 8 ≤
        (dilation : ℝ≥0∞) * ((B_body + 2) / p_exit + 2) := by
      rw [mul_add, ← mul_div_assoc, mul_add, add_assoc _ 8 2, add_assoc _ 2 8]
      gcongr <;> norm_num [dilation]
    exact distBounded_wrapLoop φ hlay false hinner hbd

/-- Unconditional distributional structured lifting at word width `w + 1`, assuming
`WidthSuccSpec B w` and `x.Bounded w`. For same-width bounds with `L < 2 ^ w` or to retain the
target frontier `targetBound base slots L`, use `compileCode_execCodeDistBounded`. -/
theorem compileCode_execCodeDist_succ_width (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w base off slots door : ℕ} (hw : WidthSuccSpec B w)
    (hoff : off + r ≤ slots) (hbase : base ≤ 2 ^ w) (hslots : slots < 2 ^ w)
    {c : Code B r} {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞} (hx : x.Bounded w)
    (h : ExecCodeDist w c x μ T) :
    ExecCodeDist (w + 1) (compileCode φ true off slots c)
      (emb base off slots door x) (μ.map (emb base off slots door)) ((dilation : ℝ≥0∞) * T) :=
  let ⟨hb, _⟩ := ExecCodeDistBounded.of_inv (L := 2 ^ w) (fun d => d.Bounded w)
    (fun _ _ _ hd ho => ⟨Op.BoundedAccess.of_bounded hd, hd.op ho⟩)
    (fun _ _ src _ hd hv => hd.set ((hd.1 src).of_le hv)) hx h
  (compileCode_execCodeDistBounded φ hArity (subWidth := true) (fun _ => hw)
    (FitsLayout.of_succWidth hoff hbase hslots) hb).toExecCodeDist

end Structured

end Cslib.WordRAM.RegisterReduce
