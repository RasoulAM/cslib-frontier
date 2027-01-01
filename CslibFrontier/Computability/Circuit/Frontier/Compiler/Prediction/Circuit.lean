/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Compiler.Prediction.Shift
public import CslibFrontier.Computability.Circuit.Frontier.Compiler.Prediction.Single
public import Cslib.Computability.Circuit.Basic
import CslibFrontier.Computability.Circuit.Boolean.BitListSynthesis

/-!
# A Boolean circuit for the signed register

The predictor is evaluated once and its outputs remain available through every stage.
For each block a row computes the validity bits for capacities zero through `d` and the
`d` payloads. Each new bit uses at most seven binary gates, independent of the capacity.
For one agreement, shared prefix flags replace the register rows.
The final output lists the payloads and a single acceptance bit.
-/

namespace Cslib.Circuits.Frontier.Compiler.Prediction

open Boolean.BitListSynthesis (full_bin_mem synthesis_mux)

private abbrev B2 : Interpretation (fullSignature 2 Bool) Bool :=
  fullInterpretation (k := 2)

private abbrev Row (d : ℕ) (I : Type*) := Fin (d + 1) ⊕ Fin d × I

private def row {k : ℕ} {I : Type*} (d : ℕ) (pad : I → Bool) (x : Fin k → I → Bool)
    (p : Fin k → Bool) (g : Fin k → Bool → Bool) : Row d I → Bool :=
  Sum.elim (fun j => fits p g j) fun ji => slot pad x g ji.1 ji.2

private theorem synthesis_mux_of {n a b : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    {w u v : (Fin n → Bool) → Bool} (hw : w ∈ s)
    (hu : Synthesis B2 s {u} a) (hv : Synthesis B2 s {v} b) :
    Synthesis B2 s {fun z => if w z then u z else v z} (a + b + 3) :=
  (hu.union hv).trans (synthesis_mux (Set.mem_union_left _ hw)
    (Set.mem_union_right _ (Set.mem_union_right _ rfl))
    (Set.mem_union_right _ (Set.mem_union_left _ rfl)))

private theorem row_synthesis {n k d : ℕ} {I : Type*} {s : Set ((Fin n → Bool) → Bool)}
    (pad : I → Bool) (x : (Fin n → Bool) → Fin (k + 1) → I → Bool)
    (p : (Fin n → Bool) → Fin (k + 1) → Bool) (g : (Fin n → Bool) → Fin (k + 1) → Bool → Bool)
    (hx : ∀ i, (fun z => x z 0 i) ∈ s) (hp : (fun z => p z 0) ∈ s)
    (hg : ∀ b, (fun z => g z 0 b) ∈ s)
    (hr : ∀ a, (fun z => row d pad (Fin.tail (x z)) (Fin.tail (p z)) (Fin.tail (g z)) a) ∈ s)
    (a : Row d I) :
    Synthesis B2 s {fun z => row d pad (x z) (p z) (g z) a} 7 := by
  have skip := full_bin_mem (hg true) hp (fun b r => !b && r)
  have take := full_bin_mem (hg true) hp (fun b r => !b || r)
  rcases a with j | ⟨⟨v, hv⟩, i⟩
  · cases j using Fin.cases with
    | zero =>
      exact (synthesis_mux_of (hg false) (Synthesis.full_const false)
        (skip.full_binary (Synthesis.of_mem (hr (.inl 0))) (· && ·))).mono .rfl .rfl (by decide)
    | succ j =>
      exact synthesis_mux_of (hg false)
        (take.full_binary (Synthesis.of_mem (hr (.inl j.castSucc))) (· && ·))
        (skip.full_binary (Synthesis.of_mem (hr (.inl j.succ))) (· && ·))
  · have old := Synthesis.of_mem (I := B2) (hr (.inr (⟨v, hv⟩, i)))
    cases v with
    | zero =>
      simp only [row, Sum.elim_inr, slot, ite_apply]
      have pick := full_bin_mem (hg true) (hx i) (fun b r => if b then pad i else r)
      exact (synthesis_mux_of (hg false) pick old).mono .rfl .rfl (by decide)
    | succ v =>
      simp only [row, Sum.elim_inr, slot, ite_apply]
      exact (synthesis_mux_of (hg false) (Synthesis.of_mem (hr (.inr (⟨v, by lia⟩, i)))) old).mono
        .rfl .rfl (by decide)

private theorem rows_synthesis {n k d : ℕ} {I : Type*} [Fintype I]
    {s : Set ((Fin n → Bool) → Bool)} (pad : I → Bool)
    (x : (Fin n → Bool) → Fin k → I → Bool) (p : (Fin n → Bool) → Fin k → Bool)
    (g : (Fin n → Bool) → Fin k → Bool → Bool)
    (hx : ∀ j i, (fun z => x z j i) ∈ s) (hp : ∀ j, (fun z => p z j) ∈ s)
    (hg : ∀ j b, (fun z => g z j b) ∈ s) :
    Synthesis B2 s
      (Set.range fun a : Row d I => fun z => row d pad (x z) (p z) (g z) a)
      (Fintype.card (Row d I) * (1 + k * 7)) := by
  induction k with
  | zero =>
    refine (Synthesis.family _ (fun _ => 1) ?_).mono .rfl .rfl (by simp)
    rintro (j | ⟨j, i⟩)
    · exact Synthesis.full_const true
    · exact Synthesis.full_const (pad i)
  | succ k ih =>
    refine ((ih (fun z => Fin.tail (x z)) (fun z => Fin.tail (p z)) (fun z => Fin.tail (g z))
      (fun j => hx j.succ) (fun j => hp j.succ) (fun j => hg j.succ)).trans
      (Synthesis.family _ (fun _ => 7) (row_synthesis pad x p g
        (fun i => Set.mem_union_left _ (hx 0 i)) (Set.mem_union_left _ (hp 0))
        (fun b => Set.mem_union_left _ (hg 0 b)) (fun a => Set.mem_union_right _ ⟨a, rfl⟩)))).mono
      .rfl .rfl ?_
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Nat.succ_mul, ← add_assoc 1, Nat.mul_add _ _ 7]
    lia

/-- Realize the signed register using one copy of a full binary predictor. The input
and output equivalences cost no gates. The input indices of the blocks may overlap.
Each guess has two bits, selection and sign, indexed by false and true respectively. -/
public theorem exists_shift_circuit {n k a b : ℕ} {I : Type*} [Fintype I]
    (c : Circuit (fullSignature 2 Bool) n k) (d : ℕ) (pad : I → Bool)
    (index : Fin k → I → Fin n) (input : Fin n ⊕ Fin k × Bool ≃ Fin a)
    (output : Fin d × I ⊕ Unit ≃ Fin b) :
    ∃ v : Circuit (fullSignature 2 Bool) a b,
      v.size ≤ c.size + (d + 1 + d * Fintype.card I) * (1 + k * 7) ∧
      ∀ (z : Fin a → Bool),
        let x := fun i => z (input (.inl i))
        let g := fun j r => z (input (.inr (j, r)))
        v.eval fullInterpretation z ∘ output =
          Sum.elim (fun ji => slot pad (fun j i => x (index j i)) g ji.1 ji.2)
            (fun _ => fits (c.eval fullInterpretation x) g d) := by
  let c' := c.mapInputs (fun i => input (.inl i))
  have hraw (i : Fin a) : (fun z : Fin a → Bool => z i) ∈ available B2 c'.program :=
    inputs_subset_available c'.program ⟨i, rfl⟩
  have hpred (j : Fin k) :
      (fun z => c.eval fullInterpretation (fun i => z (input (.inl i))) j) ∈
        available B2 c'.program :=
    ⟨c'.outputs j, funext fun z => congrFun (c.eval_mapInputs _ fullInterpretation z) j⟩
  obtain ⟨g₂, p₂, hg₂, _, hout⟩ := rows_synthesis (d := d) pad
    (fun z j i => z (input (.inl (index j i))))
    (fun z => c.eval fullInterpretation (fun i => z (input (.inl i))))
    (fun z j r => z (input (.inr (j, r))))
    (fun j i => hraw (input (.inl (index j i)))) hpred (fun j r => hraw (input (.inr (j, r))))
    c'.size c'.program Set.Subset.rfl
  choose wires hw using fun r => mem_available.mp (hout ⟨r, rfl⟩)
  refine ⟨⟨p₂, Sum.elim (fun ji => wires (.inr ji))
    (fun _ => wires (.inl (.last d))) ∘ output.symm⟩, by simpa [Row, c'] using hg₂, fun z => ?_⟩
  funext o
  simp only [Circuit.eval, Function.comp_apply, Equiv.symm_apply_apply]
  cases o with
  | inl ji => exact hw (.inr ji) z
  | inr => exact hw (.inl (.last d)) z

private theorem prefixes_synthesis {n k : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    (p g : (Fin n → Bool) → Fin k → Bool)
    (hp : ∀ j, (fun z => p z j) ∈ s) (hg : ∀ j, (fun z => g z j) ∈ s) (q : ℕ) (hq : q ≤ k) :
    Synthesis B2 s
      ((Set.range fun l : Fin (q + 1) => fun z => seen (g z) l.val) ∪
        {fun z => good (p z) (g z) q})
      (2 + 3 * q) := by
  induction q with
  | zero =>
    refine ((Synthesis.full_const false).union (Synthesis.full_const true)).mono
      .rfl ?_ (by lia)
    rintro f (⟨l, rfl⟩ | rfl)
    · left
      simp [seen]
    · right
      simp [good]
  | succ q ih =>
    let i : Fin k := ⟨q, hq⟩
    let s' : Set ((Fin n → Bool) → Bool) :=
      s ∪ ((Set.range fun l : Fin (q + 1) => fun z => seen (g z) l.val) ∪
        {fun z => good (p z) (g z) q})
    have hstep : Synthesis B2 s'
        ({fun z => seen (g z) (q + 1)} ∪ {fun z => good (p z) (g z) (q + 1)}) 3 := by
      have hs0 : (fun z => seen (g z) q) ∈ s' :=
        Set.mem_union_right _ (Set.mem_union_left _ ⟨Fin.last q, rfl⟩)
      have hg0 : (fun z => good (p z) (g z) q) ∈ s' :=
        Set.mem_union_right _ (Set.mem_union_right _ rfl)
      have hgi : (fun z => g z i) ∈ s' := Set.mem_union_left _ (hg i)
      have hpi : (fun z => p z i) ∈ s' := Set.mem_union_left _ (hp i)
      have hseen : Synthesis B2 s' {fun z => seen (g z) (q + 1)} 1 := by
        have eq : (fun z => seen (g z) (q + 1)) = fun z => seen (g z) q || g z i :=
          funext fun z => seen_succ (g z) i
        rw [eq]
        exact full_bin_mem hs0 hgi (· || ·)
      have hgood : Synthesis B2 s' {fun z => good (p z) (g z) (q + 1)} 2 := by
        have eq : (fun z => good (p z) (g z) (q + 1)) =
            fun z => good (p z) (g z) q && (!g z i || p z i) :=
          funext fun z => good_succ (p z) (g z) i
        rw [eq]
        exact (Synthesis.of_mem (I := B2) hg0).full_binary
          (full_bin_mem hgi hpi (fun u v => !u || v)) (· && ·)
      exact hseen.union hgood
    refine ((ih (by lia)).comp hstep).mono .rfl ?_ (by lia)
    rintro f (⟨l, rfl⟩ | rfl)
    · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp l.isLt) with hl | hl
      · exact Set.mem_union_right _ (Set.mem_union_left _ (by simp [hl]))
      · exact Set.mem_union_left _ (Set.mem_union_left _ ⟨⟨l.val, hl⟩, rfl⟩)
    · exact Set.mem_union_right _ (Set.mem_union_right _ rfl)

/-- With one agreement the router needs only three gates per input block after
initialization, four per payload output bit, and one for the acceptance bit, independent
of the number of errors. -/
public theorem exists_eraseFirst_circuit {n d a b : ℕ} {I : Type*} [Fintype I]
    (c : Circuit (fullSignature 2 Bool) n (d + 1)) (pad : I → Bool)
    (index : Fin (d + 1) → I → Fin n) (input : Fin n ⊕ Fin (d + 1) ≃ Fin a)
    (output : Fin d × I ⊕ Unit ≃ Fin b) :
    ∃ v : Circuit (fullSignature 2 Bool) a b,
      v.size ≤ c.size + 3 + 3 * (d + 1) + 4 * (d * Fintype.card I) ∧
      ∀ (z : Fin a → Bool),
        let x := fun i => z (input (.inl i))
        let g := fun j => z (input (.inr j))
        v.eval fullInterpretation z ∘ output =
          Sum.elim (fun ji => eraseFirst pad (fun j i => x (index j i)) g ji.1 ji.2)
            (fun _ => seen g (d + 1) && good (c.eval fullInterpretation x) g (d + 1)) := by
  let c' := c.mapInputs (fun i => input (.inl i))
  let x : (Fin a → Bool) → Fin n → Bool := fun z i => z (input (.inl i))
  let g : (Fin a → Bool) → Fin (d + 1) → Bool := fun z j => z (input (.inr j))
  let p : (Fin a → Bool) → Fin (d + 1) → Bool := fun z => c.eval fullInterpretation (x z)
  have hraw (i : Fin a) : (fun z : Fin a → Bool => z i) ∈ available B2 c'.program :=
    inputs_subset_available c'.program ⟨i, rfl⟩
  have hpred (j : Fin (d + 1)) : (fun z => p z j) ∈ available B2 c'.program :=
    ⟨c'.outputs j, funext fun z => congrFun (c.eval_mapInputs _ fullInterpretation z) j⟩
  have hpre := prefixes_synthesis p g hpred (fun j => hraw (input (.inr j))) (d + 1) le_rfl
  let mid : Set ((Fin a → Bool) → Bool) := available B2 c'.program ∪
    ((Set.range fun l : Fin (d + 2) => fun z => seen (g z) l.val) ∪
      {fun z => good (p z) (g z) (d + 1)})
  let payload : Fin d × I → (Fin a → Bool) → Bool :=
    fun ji z => eraseFirst pad (fun j i => x z (index j i)) (g z) ji.1 ji.2
  have hpay : Synthesis B2 mid (Set.range payload) (4 * (d * Fintype.card I)) := by
    refine (Synthesis.family payload (fun _ => 4) fun ⟨j, i⟩ => ?_).mono .rfl .rfl ?_
    · have bit (l) : (fun z => x z (index l i)) ∈ mid :=
        Set.mem_union_left _ (hraw (input (.inl (index l i))))
      have hflag : (fun z => seen (g z) (j.val + 1)) ∈ mid :=
        Set.mem_union_right _ (Set.mem_union_left _ ⟨⟨j.val + 1, by lia⟩, rfl⟩)
      have hmark : (fun z => g z j.succ) ∈ mid := Set.mem_union_left _ (hraw (input (.inr j.succ)))
      simp only [payload, eraseFirst, ite_apply]
      exact synthesis_mux_of hflag
        (full_bin_mem hmark (bit j.succ) (fun u w => if u then pad i else w))
        (Synthesis.of_mem (bit j.castSucc))
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        smul_eq_mul]
      lia
  have hsLast : (fun z => seen (g z) (d + 1)) ∈ mid :=
    Set.mem_union_right _ (Set.mem_union_left _ ⟨Fin.last (d + 1), rfl⟩)
  have hgLast : (fun z => good (p z) (g z) (d + 1)) ∈ mid :=
    Set.mem_union_right _ (Set.mem_union_right _ rfl)
  have hacc : Synthesis B2 mid {fun z => seen (g z) (d + 1) && good (p z) (g z) (d + 1)} 1 :=
    full_bin_mem hsLast hgLast (· && ·)
  obtain ⟨g₂, p₂, hg₂, _, hout⟩ := (hpre.trans (hpay.union hacc)) c'.size c'.program Set.Subset.rfl
  choose wp hwp using fun ji =>
    mem_available.mp (hout (Set.mem_union_left _ (Set.mem_range_self ji)))
  obtain ⟨wa, hwa⟩ := mem_available.mp (hout (Set.mem_union_right _ (Set.mem_singleton_self _)))
  refine ⟨⟨p₂, Sum.elim wp (fun _ => wa) ∘ output.symm⟩, ?_, fun z => ?_⟩
  · simp only [c', Circuit.mapInputs] at hg₂ ⊢
    lia
  · funext o
    simp only [Circuit.eval, Function.comp_apply, Equiv.symm_apply_apply]
    cases o with
    | inl ji => exact hwp ji z
    | inr => exact hwa z

end Cslib.Circuits.Frontier.Compiler.Prediction
