/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.CodeDist
public import CslibFrontier.Computability.WordRAM.AddressSpace.CodeMacro
public import CslibFrontier.Probability.PMF.Coupling
import CslibFrontier.Probability.PMF.Expect

/-!
# Structured execution lifting for direct-condition `CodeMacro`s

This module lifts structured `Cslib.WordRAM.AddressSpace.CodeExecPeak` and
`Cslib.WordRAM.AddressSpace.CodeExecDist` derivations directly through
`Cslib.WordRAM.AddressSpace.CodeMacro.compileCode` whenever the macro translates register
conditions without setup or cleanup gadgets (`M.fCond = .direct test`). Unlike
`CodeMacro.Sound.compileCode_detReach`, the outputs stay structured judgments so callers can
compose macro lowering with structured wrappers and downstream structured compilers without
assembling to flat `Program`s first.

Both step budgets scale by `S.c` (using `S.c_pos : 1 ≤ S.c` to absorb branch and loop control-flow
overhead), and target peak frontiers are bounded pointwise by `S.peakMap`. Deterministic lifting
uses neither `S.randOk` nor `S.rand_sound`, so dead `Atom.rand` nodes in untaken branches are
permitted. Distributional lifting takes a deterministic state decoder `dec` consistent with
`S.dataRel` and a syntactic-occurrence-gated `CodeMacro.Sound.RandDistOk` certificate, coupling
exit distributions via `Cslib.Probability.PMF.RepInv` and lifting geometric loops via
`Cslib.Probability.PMF.loopExit_lift_of_proj`.

All declarations are universe-polymorphic in the address-space index types. This module is original
library infrastructure and stays independent of `CslibFrontier.DataStructure`.

## Main definitions

* `Cslib.WordRAM.AddressSpace.CodeMacro.Sound.RandDistOk`: structured distributional soundness
  predicate for `M.fRand` on `Atom.rand` nodes occurring in a source program.

## Main results

* `Cslib.WordRAM.AddressSpace.CodeExecPeak.exists_eq_post`: extracts a single deterministic exit
  state and peak-frontier vector from a `CodeExecPeak` derivation.
* `Cslib.WordRAM.AddressSpace.codeExecPeak_fixed_eq`: extracts the deterministic exit state and
  peak-frontier vector over a non-resizable signature, pinning both exit and peak frontiers to the
  entry frontiers.
* `Cslib.WordRAM.AddressSpace.codeExecDist_tighten_fixed`: tightens a `CodeExecDist` peak bound
  over a non-resizable signature to the entry frontiers and proves every supported outcome keeps
  exact initial frontiers.
* `Cslib.WordRAM.AddressSpace.CodeMacro.Sound.compileCode_execPeak`: structured deterministic
  lifting of `CodeExecPeak` through `CodeMacro.compileCode` under `CondLowering.direct`.
* `Cslib.WordRAM.AddressSpace.CodeMacro.Sound.compileCode_execDist`: structured distributional
  lifting of `CodeExecDist` through `CodeMacro.compileCode` under `CondLowering.direct`.
-/

public section

open scoped ENNReal
open Cslib (ProbComp)
open Cslib.Probability.PMF
  (LoopStateInv RepInv loopExit_lift_of_proj mem_support_loopExit tsum_map_mul)

namespace Cslib.WordRAM.AddressSpace

universe u₁ u₂

/-- Extract a single deterministic exit state and peak-frontier vector from a `CodeExecPeak`
derivation, strengthening its postcondition to exact equality so it can feed
`CodeExecDist.of_codeExecPeak`. -/
theorem CodeExecPeak.exists_eq_post {ι : Type u₁} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {B : Basis} {r w bound : ℕ} {c : Code σ B r} {x : Data ι r}
    {post : Data ι r → (ι → ℕ) → Prop} (h : CodeExecPeak w c x post bound) :
    ∃ y peak, post y peak ∧ CodeExecPeak w c x (fun z pk => z = y ∧ pk = peak) bound := by
  have hcont {c₂ : Code σ B r} {y z : Data ι r} {p₁ p₂ : ι → ℕ} {n₂ : ℕ}
      (he₂ : CodeExecPeak w c₂ y (fun u q => u = z ∧ q = p₂) n₂) :
      ∀ u q₁, u = y ∧ q₁ = p₁ → CodeExecPeak w c₂ u
        (fun v q₂ => v = z ∧ (fun t => max (q₁ t) (q₂ t)) = fun t => max (p₁ t) (p₂ t)) n₂ := by
    rintro _ _ ⟨rfl, rfl⟩
    exact he₂.mono (fun _ _ ⟨hv, hq₂⟩ => ⟨hv, by rw [hq₂]⟩) le_rfl
  induction h with
  | skip hp => exact ⟨_, _, hp, .skip ⟨rfl, rfl⟩⟩
  | op heval hp => exact ⟨_, _, hp, .op heval ⟨rfl, rfl⟩⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨y, p₁, hy, he₁⟩ := ih₁
    obtain ⟨z, p₂, hz, he₂⟩ := ih₂ y p₁ hy
    exact ⟨z, fun t => max (p₁ t) (p₂ t), hz, he₁.seq (hcont he₂)⟩
  | branch_pos hc _ ih =>
    obtain ⟨y, p, hy, he⟩ := ih
    exact ⟨y, p, hy, .branch_pos hc he⟩
  | branch_neg hc _ ih =>
    obtain ⟨y, p, hy, he⟩ := ih
    exact ⟨y, p, hy, .branch_neg hc he⟩
  | loop_exit hc hp => exact ⟨_, _, hp, .loop_exit hc ⟨rfl, rfl⟩⟩
  | loop_iter hc _ _ ihb ihl =>
    obtain ⟨y, p₁, hy, he₁⟩ := ihb
    obtain ⟨z, p₂, hz, he₂⟩ := ihl y p₁ hy
    exact ⟨z, fun t => max (p₁ t) (p₂ t), hz, .loop_iter hc he₁ (hcont he₂)⟩
  | loopUntil_exit hc hp => exact ⟨_, _, hp, .loopUntil_exit hc ⟨rfl, rfl⟩⟩
  | loopUntil_iter hc _ _ ihb ihl =>
    obtain ⟨y, p₁, hy, he₁⟩ := ihb
    obtain ⟨z, p₂, hz, he₂⟩ := ihl y p₁ hy
    exact ⟨z, fun t => max (p₁ t) (p₂ t), hz, .loopUntil_iter hc he₁ (hcont he₂)⟩
  | mono _ hpost hb ih =>
    obtain ⟨y, p, hy, he⟩ := ih
    exact ⟨y, p, hpost y p hy, he.mono (fun _ _ h => h) hb⟩

/-- Extract a single deterministic exit state and peak-frontier vector from a `CodeExecPeak`
derivation over a non-resizable signature (`canGrow = false` and `canShrink = false` on every
address space), recording that both exit and peak frontiers equal the entry frontiers. -/
theorem codeExecPeak_fixed_eq {ι : Type u₁} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {B : Basis} {r w bound : ℕ} {c : Code σ B r} {x : Data ι r}
    {post : Data ι r → (ι → ℕ) → Prop}
    (hfix : ∀ t, (σ t).canGrow = false ∧ (σ t).canShrink = false)
    (hc : CodeExecPeak w c x post bound) :
    ∃ y pk, post y pk ∧
      (∀ t, (y.addressSpaces t).frontier = (x.addressSpaces t).frontier) ∧
      (∀ t, pk t = (x.addressSpaces t).frontier) ∧
      CodeExecPeak w c x (fun z p => z = y ∧ p = pk) bound := by
  obtain ⟨y, pk, hpost, heq⟩ := hc.exists_eq_post
  obtain ⟨_, _, ⟨_, _, _, hpk⟩, hle⟩ :=
    heq.program_halts.frontier_le_of_not_canGrow.exists_post
  exact ⟨y, pk, hpost, fun t => heq.frontier_eq (fun _ _ h => h.1) (hfix t).1 (hfix t).2,
    fun t => (congrFun hpk.symm t).trans (hle t (hfix t).1).2, heq⟩

/-- Tighten a `CodeExecDist` derivation over a non-resizable signature (`canGrow = false` and
`canShrink = false` on every address space) to the initial frontiers, recording that every
supported exit state keeps all frontiers unchanged. -/
theorem codeExecDist_tighten_fixed {ι : Type u₁} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {B : Basis} {r w : ℕ} {c : Code σ B r} {x : Data ι r} {peakBound : ι → ℕ}
    {T : ℝ≥0∞} {μ : PMF (Data ι r)}
    (hfix : ∀ t, (σ t).canGrow = false ∧ (σ t).canShrink = false)
    (h : CodeExecDist w c x peakBound T μ) :
    CodeExecDist w c x (fun t => (x.addressSpaces t).frontier) T μ ∧
      ∀ y ∈ μ.support, ∀ t, (y.addressSpaces t).frontier = (x.addressSpaces t).frontier := by
  have hbind {u : Data ι r} {μ₁ : PMF (Data ι r)} {μ₂ : Data ι r → PMF (Data ι r)}
      (h₁ : ∀ y ∈ μ₁.support, ∀ t, (y.addressSpaces t).frontier = (u.addressSpaces t).frontier)
      (h₂ : ∀ y ∈ μ₁.support, ∀ z ∈ (μ₂ y).support,
        ∀ t, (z.addressSpaces t).frontier = (y.addressSpaces t).frontier) :
      ∀ z ∈ (μ₁.bind μ₂).support,
        ∀ t, (z.addressSpaces t).frontier = (u.addressSpaces t).frontier := fun _ hz t => by
    obtain ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff ..).mp hz
    exact (h₂ y hy _ hzy t).trans (h₁ y hy t)
  induction h with
  | of_codeExecPeak hd =>
    obtain ⟨_, _, ⟨rfl, _⟩, hyfr, hpk, heq⟩ := codeExecPeak_fixed_eq hfix hd
    exact ⟨.of_codeExecPeak (heq.mono (fun _ _ ⟨hz, hp⟩ =>
        ⟨hz, fun t => ((congrFun hp t).trans (hpk t)).le⟩) le_rfl),
      fun _ hz => (PMF.mem_support_pure_iff _ _).mp hz ▸ hyfr⟩
  | rand _ hfit =>
    refine ⟨.rand (fun _ => le_rfl) hfit, fun _ hz _ => ?_⟩
    obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    rfl
  | mono _ hT ih => exact ⟨ih.1.mono hT, ih.2⟩
  | seq _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.seq fun y hy => (ih₂ y hy).1.mono_peak fun t => (ih₁.2 y hy t).le,
      hbind ih₁.2 fun y hy => (ih₂ y hy).2⟩
  | branch_pos hc _ ih => exact ⟨.branch_pos hc ih.1, ih.2⟩
  | branch_neg hc _ ih => exact ⟨.branch_neg hc ih.1, ih.2⟩
  | loop_iter hc _ _ ih₁ ih₂ =>
    exact ⟨.loop_iter hc ih₁.1 fun y hy => (ih₂ y hy).1.mono_peak fun t => (ih₁.2 y hy t).le,
      hbind ih₁.2 fun y hy => (ih₂ y hy).2⟩
  | loopUntil_iter hc _ _ ih₁ ih₂ =>
    exact ⟨.loopUntil_iter hc ih₁.1
        (fun y hy => (ih₂ y hy).1.mono_peak fun t => (ih₁.2 y hy t).le),
      hbind ih₁.2 fun y hy => (ih₂ y hy).2⟩
  | @loop_geometric cond _ _ I Q μ_body _ _ _ u hp _ hB hinv hpx _ hx ih =>
    let g (v : Data ι r) : Prop := cond.Holds ⟨v.regs, fun _ => 0⟩
    let F (v : Data ι r) : Prop :=
      ∀ t, (v.addressSpaces t).frontier = (u.addressSpaces t).frontier
    have hinv' : ∀ z, I z ∧ F z → g z → ∀ y ∈ (μ_body z).support,
        LoopStateInv g (fun v => I v ∧ F v) (fun v => Q v ∧ F v) y := fun z ⟨hI, hF⟩ hc y hy =>
      have hFy : F y := fun t => ((ih z hI hc).2 y hy t).trans (hF t)
      Or.imp (fun ⟨a, b⟩ => ⟨a, b, hFy⟩) (fun ⟨a, b⟩ => ⟨a, b, hFy⟩) (hinv z hI hc y hy)
    have hx' : LoopStateInv g (fun v => I v ∧ F v) (fun v => Q v ∧ F v) u :=
      Or.imp (fun ⟨a, b⟩ => ⟨a, b, fun _ => rfl⟩) (fun ⟨a, b⟩ => ⟨a, b, fun _ => rfl⟩) hx
    refine ⟨.loop_geometric (fun v => I v ∧ F v) (fun v => Q v ∧ F v) hp
        (fun z ⟨hI, hF⟩ hc => (ih z hI hc).1.mono_peak fun t => (hF t).le)
        (fun z hz => hB z hz.1) hinv' (fun z hz => hpx z hz.1) (fun _ _ => le_rfl) hx',
      fun y hy => ?_⟩
    obtain ⟨⟨_, _, hFy⟩, _⟩ := mem_support_loopExit hp hinv' (fun z hz => hpx z hz.1) hx' hy
    exact hFy

namespace CodeMacro.Sound

variable {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₁] [DecidableEq ι₂]
  {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {B₁ B₂ : Basis} {r₁ r₂ w₁ w₂ : ℕ}
  {M : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂}

private theorem cond_iff_of_direct (S : M.Sound w₁ w₂) {test : Cond r₁ → Cond r₂}
    (hd : M.fCond = .direct test) {cd : Cond r₁} {x₁ : Data ι₁ r₁} {x₂ : Data ι₂ r₂}
    (hrel : S.dataRel x₁ x₂) :
    (test cd).Holds ⟨x₂.regs, fun _ => 0⟩ ↔ cd.Holds ⟨x₁.regs, fun _ => 0⟩ := by
  have hcs : CondLowering.Sound w₂ S.dataRel S.peakOk S.peakMap S.c (.direct test) :=
    Eq.ndrec (motive := CondLowering.Sound w₂ S.dataRel S.peakOk S.peakMap S.c) S.condSound hd
  cases hcs with
  | direct hiff => exact hiff hrel

private theorem join_execPeak (S : M.Sound w₁ w₂) {c₂ : Code σ₁ B₁ r₁}
    {mid post : Data ι₁ r₁ → (ι₁ → ℕ) → Prop} {n₂ : ℕ}
    (h₂ : ∀ y p₁, mid y p₁ →
      CodeExecPeak w₁ c₂ y (fun z p₂ => post z (fun t => max (p₁ t) (p₂ t))) n₂)
    (ih₂ : ∀ y p₁, mid y p₁ → ∀ {y₂}, S.dataRel y y₂ →
      (∀ z p₂, post z (fun t => max (p₁ t) (p₂ t)) → S.peakOk p₂) →
      CodeExecPeak w₂ (M.compileCode c₂) y₂
        (fun z₂ q₂ => ∃ z p₂, post z (fun t => max (p₁ t) (p₂ t)) ∧
          S.dataRel z z₂ ∧ q₂ ≤ S.peakMap p₂) (S.c * n₂))
    (hok : ∀ z p, post z p → S.peakOk p) :
    (∀ y p₁, mid y p₁ → S.peakOk p₁) ∧
      ∀ y₂ q₁, (∃ y p₁, mid y p₁ ∧ S.dataRel y y₂ ∧ q₁ ≤ S.peakMap p₁) →
        CodeExecPeak w₂ (M.compileCode c₂) y₂
          (fun z₂ q₂ => ∃ z p, post z p ∧ S.dataRel z z₂ ∧
            (fun t => max (q₁ t) (q₂ t)) ≤ S.peakMap p) (S.c * n₂) := by
  refine ⟨fun y p₁ hy => ?_, fun _ q₁ ⟨y, p₁, hy, hry, hq₁⟩ => ?_⟩
  · obtain ⟨z, _, hz⟩ := (h₂ y p₁ hy).exists_post
    exact S.peakOk_anti (fun _ => Nat.le_max_left _ _) (hok z _ hz)
  · refine (ih₂ y p₁ hy hry fun z _ hz =>
      S.peakOk_anti (fun _ => Nat.le_max_right _ _) (hok z _ hz)).mono ?_ le_rfl
    rintro _ q₂ ⟨z, p₂, hz, hrz, hq₂⟩
    exact ⟨z, fun t => max (p₁ t) (p₂ t), hz, hrz, fun t => Nat.max_le.mpr
      ⟨(hq₁ t).trans (S.peakMap_mono (fun _ => Nat.le_max_left _ _) t),
       (hq₂ t).trans (S.peakMap_mono (fun _ => Nat.le_max_right _ _) t)⟩⟩

/-- Lift a deterministic `CodeExecPeak` derivation through `M.compileCode` for a macro with direct
condition lowering (`M.fCond = .direct test`), multiplying the step budget by `S.c` (using
`S.c_pos : 1 ≤ S.c`) and bounding target peak frontiers pointwise by `S.peakMap`. Does not require
`S.randOk`, so dead `Atom.rand` nodes in untaken branches are permitted. -/
theorem compileCode_execPeak (S : M.Sound w₁ w₂) {test : Cond r₁ → Cond r₂}
    (hd : M.fCond = .direct test) {code : Code σ₁ B₁ r₁}
    {x₁ : Data ι₁ r₁} {x₂ : Data ι₂ r₂}
    {post : Data ι₁ r₁ → (ι₁ → ℕ) → Prop} {T : ℕ}
    (hops : ∀ o, Atom.op o ∈ code.ops → S.opOk o)
    (hrel : S.dataRel x₁ x₂)
    (h : CodeExecPeak w₁ code x₁ post T)
    (hok : ∀ y pk, post y pk → S.peakOk pk) :
    CodeExecPeak w₂ (M.compileCode code) x₂
      (fun y₂ pk₂ => ∃ y₁ pk₁, post y₁ pk₁ ∧ S.dataRel y₁ y₂ ∧ pk₂ ≤ S.peakMap pk₁)
      (S.c * T) := by
  have hc1 : 1 ≤ S.c := S.c_pos
  have hcond {cd a b} := cond_iff_of_direct S hd (cd := cd) (x₁ := a) (x₂ := b)
  have hadd (n k : ℕ) : S.c * n + k ≤ S.c * (n + k) :=
    (Nat.add_le_add_left ((Nat.one_mul k).symm.trans_le (Nat.mul_le_mul_right k hc1)) _).trans_eq
      (Nat.mul_add ..).symm
  have hadd2 (n₁ n₂ : ℕ) : S.c * n₁ + S.c * n₂ + 2 ≤ S.c * (n₁ + n₂ + 2) :=
    (congrArg (· + 2) (Nat.mul_add ..).symm).trans_le (hadd _ 2)
  have hmb {c' : Code σ₂ B₂ r₂} {u : Data ι₂ r₂} {P : Data ι₂ r₂ → (ι₂ → ℕ) → Prop} {a b : ℕ}
      (he : CodeExecPeak w₂ c' u P a) (hb : a ≤ b) : CodeExecPeak w₂ c' u P b :=
    he.mono (fun _ _ h => h) hb
  induction h generalizing x₂ with
  | skip hp => exact .skip ⟨_, _, hp, hrel, S.frontier_le hrel⟩
  | op heval hp =>
    exact (S.op_sound (hops _ List.mem_cons_self) hrel heval (hok _ _ hp)).mono
      (fun _ _ ⟨hr, hpk⟩ => ⟨_, _, hp, hr, hpk⟩) (Nat.mul_one _).ge
  | seq _ h₂ ih₁ ih₂ =>
    obtain ⟨hok₁, hcont⟩ := join_execPeak S h₂ (fun y p₁ hy {_} hr hk =>
      ih₂ y p₁ hy (fun _ ho => hops _ (List.mem_append_right _ ho)) hr hk) hok
    exact hmb ((ih₁ (fun _ ho => hops _ (List.mem_append_left _ ho)) hrel hok₁).seq hcont)
      (Nat.mul_add ..).ge
  | branch_pos hc _ ih =>
    simp only [compileCode, hd]
    exact hmb ((ih (fun _ ho => hops _ (List.mem_append_left _ ho)) hrel hok).branch_pos
      ((hcond hrel).mpr hc)) (hadd _ 1)
  | branch_neg hc _ ih =>
    simp only [compileCode, hd]
    exact hmb ((ih (fun _ ho => hops _ (List.mem_append_right _ ho)) hrel hok).branch_neg
      (mt (hcond hrel).mp hc)) (hadd _ 2)
  | loop_exit hc hp =>
    simp only [compileCode, hd]
    exact hmb (.loop_exit (mt (hcond hrel).mp hc) ⟨_, _, hp, hrel, S.frontier_le hrel⟩) (by omega)
  | loop_iter hc _ hl ihb ihl =>
    obtain ⟨hok₁, hcont⟩ := join_execPeak S hl (fun y p₁ hy {_} => ihl y p₁ hy hops) hok
    simp only [compileCode, hd] at hcont ⊢
    exact hmb ((ihb hops hrel hok₁).loop_iter ((hcond hrel).mpr hc) hcont) (hadd2 _ _)
  | loopUntil_exit hc hp =>
    simp only [compileCode, hd]
    exact hmb (.loopUntil_exit ((hcond hrel).mpr hc) ⟨_, _, hp, hrel, S.frontier_le hrel⟩)
      (by omega)
  | loopUntil_iter hc _ hl ihb ihl =>
    obtain ⟨hok₁, hcont⟩ := join_execPeak S hl (fun y p₁ hy {_} => ihl y p₁ hy hops) hok
    simp only [compileCode, hd] at hcont ⊢
    exact hmb ((ihb hops hrel hok₁).loopUntil_iter (mt (hcond hrel).mp hc) hcont) (hadd2 _ _)
  | mono _ hpost hb ih =>
    exact (ih hops hrel fun y p hp => hok y p (hpost y p hp)).mono
      (fun _ _ ⟨y, p, hp, hr, hpk⟩ => ⟨y, p, hpost y p hp, hr, hpk⟩) (Nat.mul_le_mul_left S.c hb)

/-- Structured distributional soundness of `M.fRand` for every `Atom.rand` occurring in `code`,
coupled to the source uniform draw along a state decoder `dec` within `S.c` expected steps and the
mapped entry-frontier peak bound. -/
@[expose] def RandDistOk (S : M.Sound w₁ w₂) (dec : Data ι₂ r₂ → Data ι₁ r₁)
    (code : Code σ₁ B₁ r₁) : Prop :=
  ∀ {dst src : Fin r₁} {x₁ : Data ι₁ r₁} {x₂ : Data ι₂ r₂},
    Atom.rand dst src ∈ code.ops →
    S.dataRel x₁ x₂ →
    Fits w₁ (x₁.regs src) →
    S.peakOk (fun t => (x₁.addressSpaces t).frontier) →
    ∃ μ₂, CodeExecDist w₂ (M.fRand dst src) x₂
        (S.peakMap fun t => (x₁.addressSpaces t).frontier) (S.c : ℝ≥0∞) μ₂ ∧
      RepInv μ₂ ((ProbComp.unifFin (x₁.regs src)).eval.map fun k => x₁.set dst k.val)
        dec (fun y₂ => S.dataRel (dec y₂) y₂)

private abbrev CodeDistOk (S : M.Sound w₁ w₂) (dec : Data ι₂ r₂ → Data ι₁ r₁)
    (code : Code σ₁ B₁ r₁) : Prop :=
  (∀ o, Atom.op o ∈ code.ops → S.opOk o) ∧ S.RandDistOk dec code

private theorem codeDistOk_sub {S : M.Sound w₁ w₂} {dec : Data ι₂ r₂ → Data ι₁ r₁}
    {c₁ c₂ : Code σ₁ B₁ r₁} (hsub : ∀ a ∈ c₁.ops, a ∈ c₂.ops) (h : CodeDistOk S dec c₂) :
    CodeDistOk S dec c₁ :=
  ⟨fun o ho => h.1 o (hsub _ ho), fun {_ _ _ _} ho => h.2 (hsub _ ho)⟩

omit [DecidableEq ι₁] in
private theorem lift_bind_repInv {dec : Data ι₂ r₂ → Data ι₁ r₁}
    (rel : Data ι₁ r₁ → Data ι₂ r₂ → Prop) {c₂ : Code σ₂ B₂ r₂} {pk₂ : ι₂ → ℕ} (c : ℝ≥0∞)
    {μ₁ : PMF (Data ι₁ r₁)} {μ₂ : PMF (Data ι₂ r₂)}
    {ν₁ : Data ι₁ r₁ → PMF (Data ι₁ r₁)} {T₂ : Data ι₁ r₁ → ℝ≥0∞}
    (hrep : RepInv μ₂ μ₁ dec (fun y₂ => rel (dec y₂) y₂))
    (hstep : ∀ y₁ ∈ μ₁.support, ∀ y₂, rel y₁ y₂ →
      ∃ ν₂, CodeExecDist w₂ c₂ y₂ pk₂ (c * T₂ y₁) ν₂ ∧
        RepInv ν₂ (ν₁ y₁) dec (fun z₂ => rel (dec z₂) z₂)) :
    ∃ ν₂ : Data ι₂ r₂ → PMF (Data ι₂ r₂),
      (∀ y₂ ∈ μ₂.support, CodeExecDist w₂ c₂ y₂ pk₂ (c * T₂ (dec y₂)) (ν₂ y₂)) ∧
      RepInv (μ₂.bind ν₂) (μ₁.bind ν₁) dec (fun z₂ => rel (dec z₂) z₂) ∧
      (∑' y₂, μ₂ y₂ * (c * T₂ (dec y₂))) = c * ∑' y₁, μ₁ y₁ * T₂ y₁ := by
  classical
  have hex (y₂ : Data ι₂ r₂) (hy : y₂ ∈ μ₂.support) :=
    hstep (dec y₂) (hrep.map_eq ▸ (PMF.mem_support_map_iff ..).mpr ⟨y₂, hy, rfl⟩) y₂
      (hrep.support_inv y₂ hy)
  let ν₂ (y₂ : Data ι₂ r₂) : PMF (Data ι₂ r₂) :=
    if hy : y₂ ∈ μ₂.support then (hex y₂ hy).choose else PMF.pure y₂
  have hν (y₂ : Data ι₂ r₂) (hy : y₂ ∈ μ₂.support) :
      CodeExecDist w₂ c₂ y₂ pk₂ (c * T₂ (dec y₂)) (ν₂ y₂) ∧
        RepInv (ν₂ y₂) (ν₁ (dec y₂)) dec (fun z₂ => rel (dec z₂) z₂) := by
    simpa only [show ν₂ y₂ = (hex y₂ hy).choose from dite_eq_left hy] using (hex y₂ hy).choose_spec
  refine ⟨ν₂, fun y₂ hy => (hν y₂ hy).1, hrep.bind fun y₂ hy _ => (hν y₂ hy).2, ?_⟩
  rw [← hrep.map_eq, tsum_map_mul, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun y₂ => mul_left_comm (μ₂ y₂) c (T₂ (dec y₂))

/-- Lift a distributional `CodeExecDist` derivation through `M.compileCode` for a macro with direct
condition lowering (`M.fCond = .direct test`) and a deterministic state decoder `dec` consistent
with `S.dataRel`. Scales expected running time by `S.c` (using `S.c_pos : 1 ≤ S.c`), maps
`peakBound` through `S.peakMap`, and couples the target and source exit distributions via
`RepInv`. -/
theorem compileCode_execDist (S : M.Sound w₁ w₂) {test : Cond r₁ → Cond r₂}
    (hd : M.fCond = .direct test) {dec : Data ι₂ r₂ → Data ι₁ r₁}
    (hdec : ∀ {a b}, S.dataRel a b → dec b = a)
    {code : Code σ₁ B₁ r₁} {x₁ : Data ι₁ r₁} {x₂ : Data ι₂ r₂}
    {peakBound : ι₁ → ℕ} {T : ℝ≥0∞} {μ₁ : PMF (Data ι₁ r₁)}
    (hops : ∀ o, Atom.op o ∈ code.ops → S.opOk o)
    (hrand : S.RandDistOk dec code)
    (hrel : S.dataRel x₁ x₂)
    (hok : S.peakOk peakBound)
    (h : CodeExecDist w₁ code x₁ peakBound T μ₁) :
    ∃ μ₂, CodeExecDist w₂ (M.compileCode code) x₂ (S.peakMap peakBound) ((S.c : ℝ≥0∞) * T) μ₂ ∧
      RepInv μ₂ μ₁ dec (fun y₂ => S.dataRel (dec y₂) y₂) := by
  let c : ℝ≥0∞ := S.c
  have hc1 : 1 ≤ c := Nat.cast_one.symm.trans_le (Nat.cast_le.mpr S.c_pos)
  have hle (k : ℝ≥0∞) : k ≤ c * k := (one_mul k).symm.trans_le (mul_le_mul_left hc1 k)
  have hadd (a k) := (add_le_add (le_refl (c * a)) (hle k)).trans_eq (mul_add ..).symm
  have hcond {cd a b} := cond_iff_of_direct S hd (cd := cd) (x₁ := a) (x₂ := b)
  have hcd : CodeDistOk S dec code := ⟨hops, hrand⟩
  clear hops hrand
  induction h generalizing x₂ with
  | of_codeExecPeak hp =>
    obtain ⟨y₂, _, ⟨y₁', _, ⟨hy₁', hpk₁⟩, hry, hpk₂⟩, heq⟩ := (S.compileCode_execPeak hd hcd.1 hrel
      hp fun _ _ ⟨_, hk⟩ => S.peakOk_anti hk hok).exists_eq_post
    subst y₁'
    refine ⟨PMF.pure y₂, (CodeExecDist.of_codeExecPeak (heq.mono (fun _ _ ⟨hz, hq⟩ =>
      ⟨hz, fun t => (congrFun hq t).le.trans ((hpk₂ t).trans (S.peakMap_mono hpk₁ t))⟩)
      le_rfl)).mono (Nat.cast_mul ..).le, RepInv.pure (hdec hry) ((hdec hry).symm ▸ hry)⟩
  | rand hfr hfit =>
    obtain ⟨μ₂, hr, hrep⟩ := hcd.2 List.mem_cons_self hrel hfit (S.peakOk_anti hfr hok)
    exact ⟨μ₂, (hr.mono_peak (S.peakMap_mono hfr)).mono (mul_one _).ge, hrep⟩
  | mono _ hT ih =>
    exact (ih hrel hok hcd).imp fun _ ⟨he, hr⟩ => ⟨he.mono (mul_le_mul_right hT _), hr⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨μ₂, he₁, hrep₁⟩ := ih₁ hrel hok (codeDistOk_sub (fun _ => List.mem_append_left _) hcd)
    obtain ⟨ν₂, hcont, hrep, hsum⟩ := lift_bind_repInv S.dataRel c hrep₁ fun y₁ hy _ hry =>
      ih₂ y₁ hy hry hok (codeDistOk_sub (fun _ => List.mem_append_right _) hcd)
    exact ⟨μ₂.bind ν₂, (he₁.seq hcont).mono
      ((add_le_add le_rfl hsum.le).trans_eq (mul_add ..).symm), hrep⟩
  | branch_pos hc _ ih =>
    simp only [compileCode, hd]
    exact (ih hrel hok (codeDistOk_sub (fun _ => List.mem_append_left _) hcd)).imp
      fun _ ⟨he, hr⟩ => ⟨(he.branch_pos ((hcond hrel).mpr hc)).mono (hadd _ 1), hr⟩
  | branch_neg hc _ ih =>
    simp only [compileCode, hd]
    exact (ih hrel hok (codeDistOk_sub (fun _ => List.mem_append_right _) hcd)).imp
      fun _ ⟨he, hr⟩ => ⟨(he.branch_neg (mt (hcond hrel).mp hc)).mono (hadd _ 2), hr⟩
  | loop_iter hc _ _ ihb ihl | loopUntil_iter hc _ _ ihb ihl =>
    obtain ⟨μ₂, heb, hrepb⟩ := ihb hrel hok hcd
    obtain ⟨ν₂, hcont, hrep, hsum⟩ :=
      lift_bind_repInv S.dataRel c hrepb fun y₁ hy _ hry => ihl y₁ hy hry hok hcd
    simp only [compileCode, hd] at hcont ⊢
    have ht (a : ℝ≥0∞) := (add_le_add (hadd a 2) hsum.le).trans_eq (mul_add ..).symm
    first
    | exact ⟨μ₂.bind ν₂, (heb.loop_iter ((hcond hrel).mpr hc) hcont).mono (ht _), hrep⟩
    | exact ⟨μ₂.bind ν₂, (heb.loopUntil_iter (mt (hcond hrel).mp hc) hcont).mono (ht _), hrep⟩
  | @loop_geometric cond body pk I Q _ T_body B_body _ _ hp_pos _ hB hinv hp_exit hfr hx ihb =>
    obtain ⟨I', Q', _, hb', hI', hinv', hp', hxt, hsup, hmap⟩ := loopExit_lift_of_proj
      (cond := fun u : Data ι₁ r₁ => cond.Holds ⟨u.regs, fun _ => 0⟩)
      (cond' := fun u : Data ι₂ r₂ => (test cond).Holds ⟨u.regs, fun _ => 0⟩)
      (Body := fun u μ t => CodeExecDist w₂ (M.compileCode body) u (S.peakMap pk) t μ)
      (I := I) (Q := Q) (T_body' := fun z => c * T_body z) (tgt := x₂)
      dec (fun u => S.dataRel (dec u) u) (fun hu => hcond hu) hp_pos
      (fun u hu hI hc => (ihb (dec u) hI hc hu hok hcd).imp fun _ ⟨he, hm, hs⟩ => ⟨he, hs, hm⟩)
      hinv hp_exit ((hdec hrel).symm ▸ hrel) ((hdec hrel).symm ▸ hx)
    simp only [compileCode, hd]
    refine ⟨_, (CodeExecDist.loop_geometric (B_body := c * B_body) I' Q' hp_pos hb'
      (fun u hI hc => (hI' u hI hc).elim fun a b => mul_le_mul_right (hB _ a b) c)
      hinv' hp' (fun hnc t => (S.frontier_le hrel t).trans
        (S.peakMap_mono (hfr (mt (hcond hrel).mpr hnc)) t)) hxt).mono ?_,
      ⟨hmap.trans (congrArg _ (hdec hrel)), hsup⟩⟩
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_add, ← mul_assoc (S.c : ℝ≥0∞) (B_body + 2)]
    exact add_le_add (mul_le_mul_left (hadd B_body 2) _) (hle 2)

end CodeMacro.Sound

end Cslib.WordRAM.AddressSpace

end
