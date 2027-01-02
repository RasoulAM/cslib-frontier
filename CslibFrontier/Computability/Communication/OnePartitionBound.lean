/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Nondeterministic.PartitionCover
public import CslibFrontier.Computability.Communication.Protocol
import Mathlib.Data.Fintype.Sum
import CslibFrontier.Computability.Communication.Protocol.Depth

/-!
# Protocol depth bounds on the 1-partition number

Every deterministic two-party communication protocol of depth `d ≥ 1` computing a Boolean function
`f : X → Y → Bool` induces a 1-partition of `f⁻¹(true)` into at most `2 ^ (d - 1)` pairwise
disjoint 1-monochromatic rectangles, because any internal node at depth `d - 1` whose two leaves
both output `true` can be collapsed into a single 1-monochromatic rectangle
(`Protocol.partitionCoverNumberFun_le_two_pow_pred`,
`ecomplexityFun_le_succ_imp_partitionCoverNumberFun_le`).

When `f` additionally has an all-zero row `x₀` and an all-zero column `y₀`, the subtree at depth
`d - 1` reached by `(x₀, y₀)` is identically `false`, sharpening the bound by one to
`2 ^ (d - 1) - 1` (`Protocol.partitionCoverNumberFun_le_two_pow_pred_sub_one_of_zeroRowCol`,
`ecomplexityFun_le_succ_imp_partitionCoverNumberFun_le_sub_one`). This sharp one-rectangle gap is
the key bridge from 1-partition hardness to exact deterministic communication complexity hardness
in [HiraharaIlangoLoff2025].

We also establish block-diagonal identity additivity `χ₁(f ⊕ I_d) = χ₁(f) + d`
(`partitionCoverNumberFun_blockDiagId`) and zero-padding invariance
(`partitionCoverNumberFun_zeroPad`).

## Main definitions

* `Cslib.Communication.blockDiagId`: block-diagonal direct sum `f ⊕ I_d` of a Boolean function
  with the `d × d` identity matrix.
* `Cslib.Communication.zeroPad`: zero-padding of a Boolean function by extra rows and columns.

## Main results

* `Cslib.Communication.Protocol.partitionCoverNumberFun_le_two_pow_pred`,
  `Cslib.Communication.ecomplexityFun_le_succ_imp_partitionCoverNumberFun_le`:
  `CC(f) ≤ ℓ + 1 → χ₁(f) ≤ 2 ^ ℓ`.
* `Cslib.Communication.Protocol.partitionCoverNumberFun_le_two_pow_pred_sub_one_of_zeroRowCol`,
  `Cslib.Communication.ecomplexityFun_le_succ_imp_partitionCoverNumberFun_le_sub_one`:
  `CC(f) ≤ ℓ + 1 → χ₁(f) ≤ 2 ^ ℓ - 1` when `f` has an all-zero row and an all-zero column.
* `Cslib.Communication.partitionCoverNumberFun_blockDiagId`: `χ₁(f ⊕ I_d) = χ₁(f) + d`.
* `Cslib.Communication.partitionCoverNumberFun_zeroPad`: zero-padding preserves `χ₁`.

## References

* [S. Hirahara, R. Ilango, and B. Loff, *Communication Complexity is NP-hard* (arXiv:2507.10426,
  ECCC TR25-094, 2025)][HiraharaIlangoLoff2025]
* [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
-/

public section

namespace Cslib.Communication

open Nondeterministic

section PartitionHelpers

variable {X Y : Type*}

private theorem isPartitionCoverFun_empty {f : X → Y → Bool} {A : Set X} {B : Set Y}
    (hf : ∀ x ∈ A, ∀ y ∈ B, f x y = false) :
    IsPartitionCover true (fun x y b => f x y = b) A B (Fin.elim0 : Fin 0 → Set X × Set Y) :=
  ⟨fun w => w.elim0, fun x hx y hy hne => absurd (hf x hx y hy) hne⟩

private theorem isPartitionCoverFun_single {f : X → Y → Bool} {A : Set X} {B : Set Y}
    {P : Set X} {Q : Set Y}
    (h1 : ∀ x ∈ A, x ∈ P → ∀ y ∈ B, y ∈ Q → f x y = true)
    (hcov : ∀ x ∈ A, ∀ y ∈ B, f x y = true → x ∈ P ∧ y ∈ Q) :
    IsPartitionCover true (fun x y b => f x y = b) A B (fun _ : Fin 1 => (P, Q)) := by
  refine ⟨fun _ x hx hxP y hy hyQ => h1 x hx hxP y hy hyQ, fun x hx y hy hne => ?_⟩
  have htrue : f x y = true := by
    cases h : f x y
    · exact absurd h hne
    · rfl
  exact ⟨0, hcov x hx y hy htrue, fun w _ => Subsingleton.elim w 0⟩

private theorem isPartitionCoverFun_congr {f g : X → Y → Bool} {A : Set X} {B : Set Y}
    {κ : Type*} {C : κ → Set X × Set Y}
    (hfg : ∀ x ∈ A, ∀ y ∈ B, f x y = g x y)
    (hC : IsPartitionCover true (fun x y b => f x y = b) A B C) :
    IsPartitionCover true (fun x y b => g x y = b) A B C :=
  ⟨fun w x hx hxC y hy hyC => (hfg x hx y hy).symm.trans (hC.1 w x hx hxC y hy hyC),
    fun x hx y hy hne => hC.2 x hx y hy (fun h => hne ((hfg x hx y hy).symm.trans h))⟩

private theorem partitionCoverNumberFun_alice_step {f : X → Y → Bool} {A : Set X} {B : Set Y}
    {send : X → Bool} {k₀ k₁ : ℕ}
    (h₀ : partitionCoverNumberFun true f (A ∩ {x | send x = false}) B ≤ (k₀ : ℕ∞))
    (h₁ : partitionCoverNumberFun true f (A ∩ {x | send x = true}) B ≤ (k₁ : ℕ∞)) :
    partitionCoverNumberFun true f A B ≤ ((k₀ + k₁ : ℕ) : ℕ∞) := by
  have hfib := partitionCoverNumber_le_sum_fibers (z := true) (R := fun x y b => f x y = b)
    (A := A) (B := B) send (fun _ => ())
  simp only [Fintype.sum_unique, Fintype.sum_bool,
    Set.preimage_const_of_mem (Set.mem_singleton_self ()),
    Set.inter_univ] at hfib
  rw [partitionCoverNumberFun] at h₀ h₁ ⊢
  exact hfib.trans (by rw [Nat.cast_add, add_comm (k₀ : ℕ∞)]; exact add_le_add h₁ h₀)

private theorem partitionCoverNumberFun_congr_on {f g : X → Y → Bool} {A : Set X} {B : Set Y}
    (hfg : ∀ x ∈ A, ∀ y ∈ B, f x y = g x y) :
    partitionCoverNumberFun true f A B = partitionCoverNumberFun true g A B := by
  refine le_antisymm ?_ ?_
  · refine le_partitionCoverNumber_iff.2 fun r C hC => ?_
    have hC' := isPartitionCoverFun_congr (fun x hx y hy => (hfg x hx y hy).symm) hC
    exact hC'.partitionCoverNumber_le.trans_eq (by simp only [Fintype.card_fin])
  · refine le_partitionCoverNumber_iff.2 fun r C hC => ?_
    have hC' := isPartitionCoverFun_congr hfg hC
    exact hC'.partitionCoverNumber_le.trans_eq (by simp only [Fintype.card_fin])

private theorem partitionCoverNumberFun_swap_le {f : X → Y → Bool} {A : Set X} {B : Set Y} :
    partitionCoverNumberFun true (fun y x => f x y) B A ≤
      partitionCoverNumberFun true f A B := by
  refine le_partitionCoverNumber_iff.2 fun r C hC => ?_
  let C' : Fin r → Set Y × Set X := fun w => ((C w).2, (C w).1)
  have hC' : IsPartitionCover true (fun y x b => f x y = b) B A C' :=
    ⟨fun w y hy hyC x hx hxC => hC.1 w x hx hxC y hy hyC,
      fun y hy x hx hne => by
        obtain ⟨w, ⟨hxw, hyw⟩, huniq⟩ := hC.2 x hx y hy hne
        exact ⟨w, ⟨hyw, hxw⟩, fun w' ⟨hy', hx'⟩ => huniq w' ⟨hx', hy'⟩⟩⟩
  exact hC'.partitionCoverNumber_le.trans_eq (by simp only [Fintype.card_fin])

private theorem partitionCoverNumberFun_swap {f : X → Y → Bool} {A : Set X} {B : Set Y} :
    partitionCoverNumberFun true (fun y x => f x y) B A =
      partitionCoverNumberFun true f A B :=
  le_antisymm partitionCoverNumberFun_swap_le partitionCoverNumberFun_swap_le

private theorem partitionCoverNumberFun_run_swap {p : Protocol X Y Bool} {A : Set X} {B : Set Y} :
    partitionCoverNumberFun true p.swap.run B A = partitionCoverNumberFun true p.run A B := by
  rw [partitionCoverNumberFun_congr_on (fun y _ x _ => p.run_swap x y),
    partitionCoverNumberFun_swap]

private theorem partitionCoverNumberFun_alice_one {send : X → Bool} {b₀ b₁ : Bool}
    {A : Set X} {B : Set Y} :
    partitionCoverNumberFun true
      (Protocol.alice send (Protocol.output b₀) (Protocol.output b₁)).run A B ≤ ((1 : ℕ) : ℕ∞) := by
  cases b₀ <;> cases b₁
  · exact (isPartitionCoverFun_empty (A := A) (B := B) (fun x _ _ _ => by
      simp only [Protocol.run_alice, Protocol.run_output]
      cases send x <;> rfl)).partitionCoverNumber_le.trans (by simp)
  · exact (isPartitionCoverFun_single (A := A) (B := B)
      (P := {x | send x = true}) (Q := Set.univ)
      (fun x _ hx _ _ _ => by have hxs : send x = true := hx; simp [Protocol.run_alice, hxs])
      (fun x _ _ _ h => ⟨by change send x = true; cases hs : send x <;> simp [hs] at h ⊢,
        trivial⟩)).partitionCoverNumber_le.trans (by simp)
  · exact (isPartitionCoverFun_single (A := A) (B := B)
      (P := {x | send x = false}) (Q := Set.univ)
      (fun x _ hx _ _ _ => by have hxs : send x = false := hx; simp [Protocol.run_alice, hxs])
      (fun x _ _ _ h => ⟨by change send x = false; cases hs : send x <;> simp [hs] at h ⊢,
        trivial⟩)).partitionCoverNumber_le.trans (by simp)
  · exact (isPartitionCoverFun_single (A := A) (B := B) (P := Set.univ) (Q := Set.univ)
      (fun x _ _ _ _ _ => by
        simp only [Protocol.run_alice, Protocol.run_output]
        cases send x <;> rfl)
      (fun _ _ _ _ _ => ⟨trivial, trivial⟩)).partitionCoverNumber_le.trans (by simp)

private theorem partitionCoverNumberFun_alice_branch_congr {send : X → Bool}
    {p₀ p₁ : Protocol X Y Bool} {A : Set X} {B : Set Y} (b : Bool) :
    ∀ x ∈ A ∩ {x | send x = b}, ∀ y ∈ B,
      (Protocol.alice send p₀ p₁).run x y = (cond b p₁ p₀).run x y := by
  intro x hx _ _
  have hxs : send x = b := hx.2
  cases b <;> simp [Protocol.run_alice, hxs]

private theorem partitionCoverNumberFun_alice_ind_step {send : X → Bool}
    {p₀ p₁ : Protocol X Y Bool} {A : Set X} {B : Set Y} {k₀ k₁ : ℕ}
    (h₀ : partitionCoverNumberFun true p₀.run (A ∩ {x | send x = false}) B ≤ (k₀ : ℕ∞))
    (h₁ : partitionCoverNumberFun true p₁.run (A ∩ {x | send x = true}) B ≤ (k₁ : ℕ∞)) :
    partitionCoverNumberFun true (Protocol.alice send p₀ p₁).run A B ≤ ((k₀ + k₁ : ℕ) : ℕ∞) :=
  partitionCoverNumberFun_alice_step
    ((partitionCoverNumberFun_congr_on (partitionCoverNumberFun_alice_branch_congr false)).trans_le
      h₀)
    ((partitionCoverNumberFun_congr_on (partitionCoverNumberFun_alice_branch_congr true)).trans_le
      h₁)

end PartitionHelpers

/-! ### Protocol depth bounds on `χ₁` -/

section ProtocolBounds

variable {X Y : Type*}

private theorem partitionCoverNumberFun_output_le {b : Bool} {A : Set X} {B : Set Y} {k : ℕ}
    (hk : 1 ≤ k) :
    partitionCoverNumberFun true (Protocol.output b : Protocol X Y Bool).run A B ≤ (k : ℕ∞) := by
  cases b
  · exact (isPartitionCoverFun_empty (A := A) (B := B)
      (fun _ _ _ _ => rfl)).partitionCoverNumber_le.trans (by simp)
  · exact (isPartitionCoverFun_single (A := A) (B := B) (P := Set.univ) (Q := Set.univ)
      (fun _ _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ => ⟨trivial, trivial⟩)).partitionCoverNumber_le.trans
      (by simpa [Fintype.card_fin] using (Nat.cast_le (α := ℕ∞)).2 hk)

private theorem run_eq_false_of_depth_le_one_zeroRowCol {p : Protocol X Y Bool}
    {A : Set X} {B : Set Y} {x₀ : X} {y₀ : Y} (hy₀ : y₀ ∈ B)
    (hrow : ∀ y ∈ B, p.run x₀ y = false) (hcol : ∀ x ∈ A, p.run x y₀ = false)
    (hp : p.depth ≤ 1) : ∀ x ∈ A, ∀ y ∈ B, p.run x y = false := by
  cases p with
  | output b =>
    intro _ _ _ _
    exact hrow y₀ hy₀
  | alice send p₀ p₁ =>
    simp only [Protocol.depth_alice] at hp
    obtain ⟨b₀, rfl⟩ := Protocol.depth_eq_zero_iff_exists_output.mp
      (show p₀.depth = 0 by omega)
    obtain ⟨b₁, rfl⟩ := Protocol.depth_eq_zero_iff_exists_output.mp
      (show p₁.depth = 0 by omega)
    intro x hx _ _
    simpa [Protocol.run_alice, Protocol.run_output] using hcol x hx
  | bob send p₀ p₁ =>
    simp only [Protocol.depth_bob] at hp
    obtain ⟨b₀, rfl⟩ := Protocol.depth_eq_zero_iff_exists_output.mp
      (show p₀.depth = 0 by omega)
    obtain ⟨b₁, rfl⟩ := Protocol.depth_eq_zero_iff_exists_output.mp
      (show p₁.depth = 0 by omega)
    intro _ _ y hy
    simpa [Protocol.run_bob, Protocol.run_output] using hrow y hy

private theorem partitionCoverNumberFun_alice_depth_one {send : X → Bool}
    {p₀ p₁ : Protocol X Y Bool} {A : Set X} {B : Set Y}
    (hp : (Protocol.alice send p₀ p₁).depth ≤ 1) :
    partitionCoverNumberFun true (Protocol.alice send p₀ p₁).run A B ≤ ((1 : ℕ) : ℕ∞) := by
  simp only [Protocol.depth_alice] at hp
  obtain ⟨b₀, rfl⟩ := Protocol.depth_eq_zero_iff_exists_output.mp
    (show p₀.depth = 0 by omega)
  obtain ⟨b₁, rfl⟩ := Protocol.depth_eq_zero_iff_exists_output.mp
    (show p₁.depth = 0 by omega)
  exact partitionCoverNumberFun_alice_one

private theorem partitionCoverNumberFun_alice_step_pow {d : ℕ} {send : X → Bool}
    {p₀ p₁ : Protocol X Y Bool} {A : Set X} {B : Set Y}
    (h₀ : partitionCoverNumberFun true p₀.run (A ∩ {x | send x = false}) B ≤ ((2 ^ d : ℕ) : ℕ∞))
    (h₁ : partitionCoverNumberFun true p₁.run (A ∩ {x | send x = true}) B ≤ ((2 ^ d : ℕ) : ℕ∞)) :
    partitionCoverNumberFun true (Protocol.alice send p₀ p₁).run A B ≤
      ((2 ^ (d + 1) : ℕ) : ℕ∞) := by
  refine (partitionCoverNumberFun_alice_ind_step h₀ h₁).trans_eq ?_
  congr 1
  simp [Nat.pow_succ, Nat.mul_two]

/-- Every deterministic protocol of depth `d ≥ 1` induces a 1-partition of its `true` entries on
any subrectangle `A × B` of size at most `2 ^ (d - 1)`. -/
theorem Protocol.partitionCoverNumberFun_le_two_pow_pred :
    ∀ {d : ℕ}, 1 ≤ d → ∀ (p : Protocol X Y Bool) (A : Set X) (B : Set Y),
      p.depth ≤ d →
      partitionCoverNumberFun true p.run A B ≤ ((2 ^ (d - 1) : ℕ) : ℕ∞)
  | 0, hd, _, _, _, _ => by omega
  | 1, _, p, A, B, hp => by
    cases p with
    | output b => exact partitionCoverNumberFun_output_le le_rfl
    | alice send p₀ p₁ => exact partitionCoverNumberFun_alice_depth_one hp
    | bob send p₀ p₁ =>
      rw [← partitionCoverNumberFun_run_swap]
      exact partitionCoverNumberFun_alice_depth_one (by simpa using hp)
  | d + 2, _, p, A, B, hp => by
    cases p with
    | output b =>
      exact partitionCoverNumberFun_output_le (Nat.one_le_pow _ _ (by omega))
    | alice send p₀ p₁ =>
      simp only [Protocol.depth_alice] at hp
      exact partitionCoverNumberFun_alice_step_pow
        (Protocol.partitionCoverNumberFun_le_two_pow_pred (d := d + 1) (by omega) p₀ _ B (by omega))
        (Protocol.partitionCoverNumberFun_le_two_pow_pred (d := d + 1) (by omega) p₁ _ B (by omega))
    | bob send p₀ p₁ =>
      simp only [Protocol.depth_bob] at hp
      rw [← partitionCoverNumberFun_run_swap]
      exact partitionCoverNumberFun_alice_step_pow
        (partitionCoverNumberFun_run_swap.trans_le <|
          Protocol.partitionCoverNumberFun_le_two_pow_pred
            (d := d + 1) (by omega) p₀ A _ (by omega))
        (partitionCoverNumberFun_run_swap.trans_le <|
          Protocol.partitionCoverNumberFun_le_two_pow_pred
            (d := d + 1) (by omega) p₁ A _ (by omega))

/-- **Deterministic communication complexity upper-bounds `χ₁`**: if `CC(f) ≤ ℓ + 1`, then
`χ₁(f) ≤ 2 ^ ℓ`. -/
theorem ecomplexityFun_le_succ_imp_partitionCoverNumberFun_le {f : X → Y → Bool} {ℓ : ℕ}
    (h : Protocol.ecomplexityFun f ≤ ((ℓ + 1 : ℕ) : ℕ∞)) :
    partitionCoverNumberFun true f Set.univ Set.univ ≤ ((2 ^ ℓ : ℕ) : ℕ∞) := by
  obtain ⟨p, rfl, hp⟩ := Protocol.ecomplexityFun_le_iff.1 h
  simpa using Protocol.partitionCoverNumberFun_le_two_pow_pred (d := ℓ + 1) (by omega)
    p Set.univ Set.univ hp

private theorem partitionCoverNumberFun_alice_step_sub_one {d : ℕ} {send : X → Bool}
    {p₀ p₁ : Protocol X Y Bool} {A : Set X} {B : Set Y} {x₀ : X} {y₀ : Y}
    (hx₀ : x₀ ∈ A) (hy₀ : y₀ ∈ B)
    (hrow : ∀ y ∈ B, (Protocol.alice send p₀ p₁).run x₀ y = false)
    (hcol : ∀ x ∈ A, (Protocol.alice send p₀ p₁).run x y₀ = false)
    (hp : (Protocol.alice send p₀ p₁).depth ≤ d + 2)
    (hih : ∀ b : Bool, send x₀ = b →
      (∀ y ∈ B, (cond b p₁ p₀).run x₀ y = false) →
      (∀ x ∈ A ∩ {x | send x = b}, (cond b p₁ p₀).run x y₀ = false) →
      (cond b p₁ p₀).depth ≤ d + 1 →
      partitionCoverNumberFun true (cond b p₁ p₀).run (A ∩ {x | send x = b}) B ≤
        ((2 ^ d - 1 : ℕ) : ℕ∞)) :
    partitionCoverNumberFun true (Protocol.alice send p₀ p₁).run A B ≤
      ((2 ^ (d + 1) - 1 : ℕ) : ℕ∞) := by
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega)
  simp only [Protocol.depth_alice] at hp
  have hcongr := partitionCoverNumberFun_alice_branch_congr (send := send) (p₀ := p₀)
    (p₁ := p₁) (A := A) (B := B)
  have hsub (b : Bool) (hs : send x₀ = b) :
      partitionCoverNumberFun true (cond b p₁ p₀).run
        (A ∩ {x | send x = b}) B ≤ ((2 ^ d - 1 : ℕ) : ℕ∞) :=
    hih b hs
      (fun y hy => (hcongr b x₀ ⟨hx₀, hs⟩ y hy).symm.trans (hrow y hy))
      (fun x hx => (hcongr b x hx y₀ hy₀).symm.trans (hcol x hx.1))
      (by cases b <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega)
  have hother (b : Bool) :
      partitionCoverNumberFun true (cond b p₁ p₀).run
        (A ∩ {x | send x = b}) B ≤ ((2 ^ d : ℕ) : ℕ∞) :=
    Protocol.partitionCoverNumberFun_le_two_pow_pred (d := d + 1) (by omega)
      (cond b p₁ p₀) _ B
      (by cases b <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega)
  cases hs : send x₀
  · refine (partitionCoverNumberFun_alice_ind_step (hsub false hs) (hother true)).trans_eq ?_
    congr 1
    rw [Nat.pow_succ]
    omega
  · refine (partitionCoverNumberFun_alice_ind_step (hother false) (hsub true hs)).trans_eq ?_
    congr 1
    rw [Nat.pow_succ]
    omega

/-- **Zero-padding +1 lemma** (after [HiraharaIlangoLoff2025]): if a protocol `p` of depth
`d ≥ 1` has an all-zero row `x₀ ∈ A` and an all-zero column `y₀ ∈ B` on `A × B`, then its
1-partition number on `A × B` is at most `2 ^ (d - 1) - 1`. -/
theorem Protocol.partitionCoverNumberFun_le_two_pow_pred_sub_one_of_zeroRowCol :
    ∀ {d : ℕ}, 1 ≤ d → ∀ (p : Protocol X Y Bool) (A : Set X) (B : Set Y)
      {x₀ : X} {y₀ : Y}, x₀ ∈ A → y₀ ∈ B →
      (∀ y ∈ B, p.run x₀ y = false) → (∀ x ∈ A, p.run x y₀ = false) →
      p.depth ≤ d →
      partitionCoverNumberFun true p.run A B ≤ ((2 ^ (d - 1) - 1 : ℕ) : ℕ∞)
  | 0, hd, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, _, p, A, B, _, _, _, hy₀, hrow, hcol, hp =>
    (isPartitionCoverFun_empty
      (run_eq_false_of_depth_le_one_zeroRowCol hy₀ hrow hcol hp)).partitionCoverNumber_le.trans
      (by simp)
  | d + 2, _, p, A, B, x₀, y₀, hx₀, hy₀, hrow, hcol, hp => by
    cases p with
    | output b =>
      exact (isPartitionCoverFun_empty (A := A) (B := B)
        (fun _ _ _ _ => hrow y₀ hy₀)).partitionCoverNumber_le.trans (by simp)
    | alice send p₀ p₁ =>
      exact partitionCoverNumberFun_alice_step_sub_one hx₀ hy₀ hrow hcol hp
        fun b hs hr' hc' hq =>
          Protocol.partitionCoverNumberFun_le_two_pow_pred_sub_one_of_zeroRowCol (d := d + 1)
            (by omega) (cond b p₁ p₀) (A ∩ {x | send x = b}) B ⟨hx₀, hs⟩ hy₀ hr' hc' hq
    | bob send p₀ p₁ =>
      rw [← partitionCoverNumberFun_run_swap]
      refine partitionCoverNumberFun_alice_step_sub_one hy₀ hx₀
        (fun x hx => by simpa using hcol x hx)
        (fun y hy => by simpa using hrow y hy)
        (by simpa using hp)
        fun b hs hr' hc' hq => ?_
      have hcond : cond b p₁.swap p₀.swap = (cond b p₁ p₀).swap := by cases b <;> rfl
      rw [hcond, partitionCoverNumberFun_run_swap]
      rw [hcond, Protocol.depth_swap] at hq
      exact Protocol.partitionCoverNumberFun_le_two_pow_pred_sub_one_of_zeroRowCol (d := d + 1)
        (by omega) (cond b p₁ p₀) A (B ∩ {y | send y = b}) hx₀ ⟨hy₀, hs⟩
        (fun y hy => by simpa only [hcond, Protocol.run_swap] using hc' y hy)
        (fun x hx => by simpa only [hcond, Protocol.run_swap] using hr' x hx)
        hq

/-- **Zero-padding +1 bound for `ecomplexityFun`**: if `f` has an all-zero row `x₀` and an
all-zero column `y₀`, then `CC(f) ≤ ℓ + 1` implies `χ₁(f) ≤ 2 ^ ℓ - 1`. -/
theorem ecomplexityFun_le_succ_imp_partitionCoverNumberFun_le_sub_one {f : X → Y → Bool}
    {x₀ : X} {y₀ : Y} {ℓ : ℕ}
    (hrow : ∀ y, f x₀ y = false) (hcol : ∀ x, f x y₀ = false)
    (h : Protocol.ecomplexityFun f ≤ ((ℓ + 1 : ℕ) : ℕ∞)) :
    partitionCoverNumberFun true f Set.univ Set.univ ≤ ((2 ^ ℓ - 1 : ℕ) : ℕ∞) := by
  obtain ⟨p, rfl, hp⟩ := Protocol.ecomplexityFun_le_iff.1 h
  simpa using Protocol.partitionCoverNumberFun_le_two_pow_pred_sub_one_of_zeroRowCol
    (d := ℓ + 1) (by omega) p Set.univ Set.univ (Set.mem_univ x₀) (Set.mem_univ y₀)
    (fun y _ => hrow y) (fun x _ => hcol x) hp

end ProtocolBounds

/-! ### Block-diagonal identity additivity and zero-padding -/

section MatrixOperations

variable {X Y : Type*}

/-- The block-diagonal direct sum `f ⊕ I_d` of `f : X → Y → Bool` with the `d × d` identity
matrix. -/
@[expose] def blockDiagId (f : X → Y → Bool) (d : ℕ) : (X ⊕ Fin d) → (Y ⊕ Fin d) → Bool
  | Sum.inl x, Sum.inl y => f x y
  | Sum.inr i, Sum.inr j => decide (i = j)
  | _, _ => false

/-- Zero-padding of `f : X → Y → Bool` with additional rows `X₀` and columns `Y₀`. -/
@[expose] def zeroPad (f : X → Y → Bool) (X₀ Y₀ : Type*) : (X ⊕ X₀) → (Y ⊕ Y₀) → Bool
  | Sum.inl x, Sum.inl y => f x y
  | _, _ => false

/-- **Block-diagonal identity additivity**: adding an identity block `I_d` increases `χ₁` by
exactly `d`. -/
theorem partitionCoverNumberFun_blockDiagId (f : X → Y → Bool) (d : ℕ) :
    partitionCoverNumberFun true (blockDiagId f d) Set.univ Set.univ =
      partitionCoverNumberFun true f Set.univ Set.univ + (d : ℕ∞) := by
  classical
  refine le_antisymm ?_ ?_
  · cases htop : partitionCoverNumberFun true f Set.univ Set.univ with
    | top => simp
    | coe r =>
      obtain ⟨C, hC⟩ := partitionCoverNumber_le_iff.1 htop.le
      let C' : Fin r ⊕ Fin d → Set (X ⊕ Fin d) × Set (Y ⊕ Fin d) :=
        Sum.elim
          (fun w => (Sum.inl '' (C w).1, Sum.inl '' (C w).2))
          (fun i => ({Sum.inr i}, {Sum.inr i}))
      have hC' : IsPartitionCover true (fun x y b => blockDiagId f d x y = b)
          Set.univ Set.univ C' := by
        refine ⟨?_, ?_⟩
        · rintro (w | i) x _ hx y _ hy
          · obtain ⟨x', hx', rfl⟩ := hx
            obtain ⟨y', hy', rfl⟩ := hy
            exact hC.1 w x' trivial hx' y' trivial hy'
          · simp only [C', Sum.elim_inr, Set.mem_singleton_iff] at hx hy
            subst hx; subst hy
            simp [blockDiagId]
        · rintro (x | i) _ (y | j) _ hne
          · obtain ⟨w, ⟨hxw, hyw⟩, huniq⟩ := hC.2 x trivial y trivial hne
            refine ⟨Sum.inl w, ⟨⟨x, hxw, rfl⟩, ⟨y, hyw, rfl⟩⟩, ?_⟩
            rintro (w' | k) ⟨hx', hy'⟩
            · obtain ⟨x', hx'', heqx⟩ := hx'
              obtain ⟨y', hy'', heqy⟩ := hy'
              cases heqx; cases heqy
              exact congrArg Sum.inl (huniq w' ⟨hx'', hy''⟩)
            · simp [C'] at hx'
          · exact absurd rfl hne
          · exact absurd rfl hne
          · have hij : i = j := by
              by_contra h
              exact hne (by simp [blockDiagId, h])
            subst hij
            refine ⟨Sum.inr i, ⟨rfl, rfl⟩, ?_⟩
            rintro (w' | k) ⟨hx', _⟩
            · obtain ⟨_, _, hcontra⟩ := hx'
              exact absurd hcontra (by simp)
            · simp only [C', Sum.elim_inr, Set.mem_singleton_iff, Sum.inr.injEq] at hx'
              exact congrArg Sum.inr hx'.symm
      exact hC'.partitionCoverNumber_le.trans_eq (by
        simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add])
  · refine le_partitionCoverNumber_iff.2 fun r C hC => ?_
    have hdiag (i : Fin d) : ∃! w : Fin r, Sum.inr i ∈ (C w).1 ∧ Sum.inr i ∈ (C w).2 :=
      hC.2 (Sum.inr i) trivial (Sum.inr i) trivial (by simp [blockDiagId])
    let idx : Fin d → Fin r := fun i => (hdiag i).choose
    have hidx_mem (i : Fin d) : Sum.inr i ∈ (C (idx i)).1 ∧ Sum.inr i ∈ (C (idx i)).2 :=
      (hdiag i).choose_spec.1
    have hidx_inj : Function.Injective idx := by
      intro i j hij
      have h1 : blockDiagId f d (Sum.inr i) (Sum.inr j) = true :=
        hC.1 (idx i) (Sum.inr i) trivial (hidx_mem i).1 (Sum.inr j) trivial (hij ▸ (hidx_mem j).2)
      simpa [blockDiagId] using h1
    let diagSet : Finset (Fin r) := Finset.univ.image idx
    have hcard_diag : diagSet.card = d := by
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_fin]
    let remSet : Finset (Fin r) := Finset.univ \ diagSet
    have hcard_rem : remSet.card + d = r := by
      have hsub : diagSet ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.card_sdiff_add_card_eq_card hsub
      simpa [remSet, hcard_diag] using this
    have hnot_diag (i : Fin d) (y : Y) : Sum.inl y ∉ (C (idx i)).2 := by
      intro hy
      have := hC.1 (idx i) (Sum.inr i) trivial (hidx_mem i).1 (Sum.inl y) trivial hy
      simp [blockDiagId] at this
    let Cf : {w : Fin r // w ∈ remSet} → Set X × Set Y :=
      fun w => ({x | Sum.inl x ∈ (C w.val).1}, {y | Sum.inl y ∈ (C w.val).2})
    have hCf : IsPartitionCover true (fun x y b => f x y = b) Set.univ Set.univ Cf := by
      refine ⟨fun w x _ hx y _ hy => hC.1 w.val (Sum.inl x) trivial hx (Sum.inl y) trivial hy,
        fun x _ y _ hne => ?_⟩
      obtain ⟨w, ⟨hxw, hyw⟩, huniq⟩ := hC.2 (Sum.inl x) trivial (Sum.inl y) trivial hne
      have hw_rem : w ∈ remSet := by
        simp only [remSet, Finset.mem_sdiff, Finset.mem_univ, true_and, diagSet, Finset.mem_image]
        rintro ⟨i, -, rfl⟩
        exact hnot_diag i y hyw
      exact ⟨⟨w, hw_rem⟩, ⟨hxw, hyw⟩, fun w' hw' => Subtype.ext (huniq w'.val hw')⟩
    have hle_f : partitionCoverNumberFun true f Set.univ Set.univ ≤ (remSet.card : ℕ∞) := by
      rw [partitionCoverNumberFun]
      exact hCf.partitionCoverNumber_le.trans_eq (by simp only [Fintype.card_coe])
    calc
      partitionCoverNumberFun true f Set.univ Set.univ + (d : ℕ∞)
          ≤ (remSet.card : ℕ∞) + (d : ℕ∞) := add_le_add_left hle_f _
      _ = ((remSet.card + d : ℕ) : ℕ∞) := by rw [Nat.cast_add]
      _ = (r : ℕ∞) := by rw [hcard_rem]

/-- Zero-padding a Boolean function by extra all-zero rows and columns preserves its 1-partition
number `χ₁`. -/
theorem partitionCoverNumberFun_zeroPad (f : X → Y → Bool) (X₀ Y₀ : Type*) :
    partitionCoverNumberFun true (zeroPad f X₀ Y₀) Set.univ Set.univ =
      partitionCoverNumberFun true f Set.univ Set.univ := by
  refine le_antisymm ?_ ?_
  · refine le_partitionCoverNumber_iff.2 fun r C hC => ?_
    let C' : Fin r → Set (X ⊕ X₀) × Set (Y ⊕ Y₀) :=
      fun w => (Sum.inl '' (C w).1, Sum.inl '' (C w).2)
    have hC' : IsPartitionCover true (fun x y b => zeroPad f X₀ Y₀ x y = b)
        Set.univ Set.univ C' := by
      refine ⟨?_, ?_⟩
      · rintro w _ _ ⟨x, hx, rfl⟩ _ _ ⟨y, hy, rfl⟩
        exact hC.1 w x trivial hx y trivial hy
      · rintro (x | x₀) _ (y | y₀) _ hne
        · obtain ⟨w, ⟨hxw, hyw⟩, huniq⟩ := hC.2 x trivial y trivial hne
          refine ⟨w, ⟨⟨x, hxw, rfl⟩, ⟨y, hyw, rfl⟩⟩, ?_⟩
          rintro w' ⟨⟨x', hx', heqx⟩, ⟨y', hy', heqy⟩⟩
          cases heqx; cases heqy
          exact huniq w' ⟨hx', hy'⟩
        · exact absurd rfl hne
        · exact absurd rfl hne
        · exact absurd rfl hne
    exact hC'.partitionCoverNumber_le.trans_eq (by simp only [Fintype.card_fin])
  · refine le_partitionCoverNumber_iff.2 fun r C hC => ?_
    let C' : Fin r → Set X × Set Y :=
      fun w => ({x | Sum.inl x ∈ (C w).1}, {y | Sum.inl y ∈ (C w).2})
    have hC' : IsPartitionCover true (fun x y b => f x y = b) Set.univ Set.univ C' :=
      ⟨fun w x _ hx y _ hy => hC.1 w (Sum.inl x) trivial hx (Sum.inl y) trivial hy,
        fun x _ y _ hne => hC.2 (Sum.inl x) trivial (Sum.inl y) trivial hne⟩
    exact hC'.partitionCoverNumber_le.trans_eq (by simp only [Fintype.card_fin])

end MatrixOperations

end Cslib.Communication
