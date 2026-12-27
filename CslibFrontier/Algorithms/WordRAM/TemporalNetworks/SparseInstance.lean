/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Basic
public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.Signed.Encoding
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Networks with a list of requirements as word-RAM inputs

A `SparseInstance` is a simple temporal network with uncertain durations whose requirements are
given as a list, so that its code has a length linear in the numbers of requirements and links.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.WordRAM Cslib.Algorithms.TemporalNetworks

/-- The least length in the list of requirements from `p` to `q`, or `⊤` if there is none. -/
@[expose] def leastReq {n : ℕ} (reqs : List (Fin n × Fin n × ℤ)) (p q : Fin n) : WithTop ℤ :=
  reqs.foldr (fun (a, b, c) x => if a = p ∧ b = q then min (c : WithTop ℤ) x else x) ⊤

theorem leastReq_le {n : ℕ} {reqs : List (Fin n × Fin n × ℤ)} {p q : Fin n} {c : ℤ}
    (h : (p, q, c) ∈ reqs) : leastReq reqs p q ≤ c := by
  induction reqs with
  | nil => simp at h
  | cons r reqs ih =>
    obtain ⟨a, b, d⟩ := r
    simp only [leastReq, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp
    · split_ifs
      · exact (min_le_right _ _).trans (ih h)
      · exact ih h

theorem mem_of_leastReq_eq {n : ℕ} {reqs : List (Fin n × Fin n × ℤ)} {p q : Fin n} {c : ℤ}
    (h : leastReq reqs p q = c) : (p, q, c) ∈ reqs := by
  induction reqs with
  | nil => simp [leastReq] at h
  | cons r reqs ih =>
    obtain ⟨a, b, d⟩ := r
    simp only [leastReq, List.foldr_cons] at ih h
    split_ifs at h with hab
    · obtain ⟨rfl, rfl⟩ := hab
      rcases min_choice (d : WithTop ℤ) (reqs.foldr
        (fun (a', b', c) x => if a' = a ∧ b' = b then min (c : WithTop ℤ) x else x) ⊤) with e | e
      · rw [e] at h
        rw [WithTop.coe_injective h]
        exact List.mem_cons_self
      · rw [e] at h
        exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons_of_mem _ (ih h)

/-- A simple temporal network with uncertain durations, with a list of requirements. A requirement
`(p, q, c)` says that `q` comes at most `c` after `p`. -/
structure SparseInstance where
  /-- The number of time-points. -/
  n : ℕ
  /-- The number of contingent links. -/
  m : ℕ
  /-- The requirements. There may be several for one pair of time-points; the least counts. -/
  reqs : List (Fin n × Fin n × ℤ)
  /-- The activations of the links. -/
  act : Fin m → Fin n
  /-- The ends of the links. -/
  tgt : Fin m → Fin n
  /-- The least durations. -/
  lower : Fin m → ℤ
  /-- The greatest durations. -/
  upper : Fin m → ℤ
  /-- Least durations are positive and at most the greatest ones, and links end at different
  time-points. -/
  wellFormed : STNU.WellFormed ⟨leastReq reqs, act, tgt, lower, upper⟩
  /-- No link starts where a link ends: activations are executable, as the source assumes. -/
  act_ne_tgt (j k : Fin m) : tgt j ≠ act k

namespace SparseInstance

variable (I : SparseInstance)

/-- The network. -/
@[expose] def net : STNU (Fin I.n) (Fin I.m) ℤ := ⟨leastReq I.reqs, I.act, I.tgt, I.lower, I.upper⟩

/-- There are at most as many links as time-points. -/
theorem m_le_n : I.m ≤ I.n := by
  simpa using Fintype.card_le_of_injective _ I.wellFormed.tgt_injective

/-- The three words of a requirement. -/
@[expose] def reqWords : Fin I.n × Fin I.n × ℤ → List ℕ
  | (p, q, c) => [p, q, Signed.encode c]

/-- The four words of a link: its activation, its end, its least and its greatest duration. -/
@[expose] def linkWords (k : Fin I.m) : List ℕ :=
  [I.act k, I.tgt k, Signed.encode (I.lower k), Signed.encode (I.upper k)]

/-- The input: the numbers of time-points, links and requirements, then the words of the
requirements, and then those of the links. -/
@[expose] def encode : List ℕ :=
  [I.n, I.m, I.reqs.length] ++ I.reqs.flatMap I.reqWords ++ (List.finRange I.m).flatMap I.linkWords

/-- The largest absolute value of a bound. -/
@[expose] def maxAbs : ℕ :=
  max (I.reqs.foldr (fun (_, _, c) x => max c.natAbs x) 0)
    (Finset.univ.sup fun k => max (I.lower k).natAbs (I.upper k).natAbs)

/-- A bound for all words that the program uses. -/
@[expose] def wordBound : ℕ :=
  100 * (I.n + I.m + 1) * (I.reqs.length + I.m * I.n + I.m + I.n + 1) * (I.maxAbs + 1)

theorem natAbs_req_le {p q : Fin I.n} {c : ℤ} (h : (p, q, c) ∈ I.reqs) : c.natAbs ≤ I.maxAbs := by
  refine le_trans ?_ (le_max_left _ _)
  generalize I.reqs = reqs at h
  induction reqs with
  | nil => simp at h
  | cons r reqs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem natAbs_lower_le (k : Fin I.m) : (I.lower k).natAbs ≤ I.maxAbs :=
  ((le_max_left _ _).trans (Finset.le_sup (f := fun k => max (I.lower k).natAbs (I.upper k).natAbs)
    (Finset.mem_univ k))).trans (le_max_right _ _)

theorem natAbs_upper_le (k : Fin I.m) : (I.upper k).natAbs ≤ I.maxAbs :=
  ((le_max_right _ _).trans (Finset.le_sup (f := fun k => max (I.lower k).natAbs (I.upper k).natAbs)
    (Finset.mem_univ k))).trans (le_max_right _ _)

private theorem length_reqs : (I.reqs.flatMap I.reqWords).length = 3 * I.reqs.length := by
  have : ∀ r ∈ I.reqs, (I.reqWords r).length = 3 := fun ⟨_, _, _⟩ _ => rfl
  rw [List.length_flatMap, List.map_congr_left this]
  simp [Nat.mul_comm]

private theorem length_links :
    ((List.finRange I.m).flatMap I.linkWords).length = 4 * I.m := by
  simp [List.length_flatMap, linkWords, Nat.mul_comm]

theorem length_encode : I.encode.length = 3 * I.reqs.length + 4 * I.m + 3 := by
  simp only [encode, List.length_append, length_reqs, length_links, List.length_cons,
    List.length_nil]
  omega

/-! ### The input in memory -/

variable {r : ℕ}

theorem init_req {i : ℕ} (hi : i < I.reqs.length) (j : Fin 3) :
    (Data.init I.encode : Data r).mem (4 + 3 * i + j) = (I.reqWords I.reqs[i])[j]'(j.isLt) := by
  rw [encode, List.append_assoc, show 4 + 3 * i + j = [I.n, I.m, I.reqs.length].length + 1 +
    (i * 3 + j) by simp only [List.length_cons, List.length_nil]; omega, Data.init_mem_append,
    List.getD_append _ _ _ _ (by rw [length_reqs]; omega), List.getD_eq_getElem?_getD,
    List.getElem?_flatMap_mul_add _ _ 3 (fun ⟨_, _, _⟩ _ => rfl) hi j.isLt]
  rw [List.getElem?_eq_getElem (h := j.isLt)]
  rfl

theorem init_link (k : Fin I.m) (j : Fin 4) :
    (Data.init I.encode : Data r).mem (4 + 3 * I.reqs.length + 4 * k + j) =
      (I.linkWords k)[j]'(j.isLt) := by
  have hk : (k : ℕ) < (List.finRange I.m).length := by simp
  rw [encode, show 4 + 3 * I.reqs.length + 4 * k + j =
    ([I.n, I.m, I.reqs.length] ++ I.reqs.flatMap I.reqWords).length + 1 + (k * 4 + j) by
      simp only [List.length_append, length_reqs, List.length_cons, List.length_nil]; omega,
    Data.init_mem_append, List.getD_eq_getElem?_getD,
    List.getElem?_flatMap_mul_add _ _ 4 (fun _ _ => rfl) hk j.isLt]
  rw [List.getElem?_eq_getElem (h := j.isLt)]
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta, Option.getD_some]
  rfl

theorem le_wordBound : 50 * (I.reqs.length + I.m * I.n + I.m + I.n + 1) + 50 * (I.maxAbs + 1) ≤
    I.wordBound := by
  unfold wordBound
  generalize I.reqs.length + I.m * I.n + I.m + I.n = b
  have h₁ : (b + 1) * (I.maxAbs + 1) ≤ (I.n + I.m + 1) * ((b + 1) * (I.maxAbs + 1)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have h₂ : 100 * (I.n + I.m + 1) * (b + 1) * (I.maxAbs + 1) =
    100 * ((I.n + I.m + 1) * ((b + 1) * (I.maxAbs + 1))) := by ring
  have h₃ : (b + 1) * (I.maxAbs + 1) = b * I.maxAbs + b + I.maxAbs + 1 := by ring
  omega

theorem inputFits_encode {w : ℕ} (hw : Fits w I.wordBound) : InputFits w I.encode := by
  have hB := I.le_wordBound
  refine ⟨hw.of_le (by rw [length_encode]; omega), fun v hv => hw.of_le ?_⟩
  simp only [encode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_finRange, true_and, linkWords] at hv
  rcases hv with ((rfl | rfl | rfl) | ⟨⟨p, q, c⟩, ha, hv⟩) | ⟨k, rfl | rfl | rfl | rfl⟩
  · omega
  · omega
  · omega
  · have := p.isLt
    have := q.isLt
    have := Signed.encode_le_two_mul_add_one (I.natAbs_req_le ha)
    simp only [reqWords, List.mem_cons, List.not_mem_nil, or_false] at hv
    omega
  · have := (I.act k).isLt; omega
  · have := (I.tgt k).isLt; omega
  · have := Signed.encode_le_two_mul_add_one (I.natAbs_lower_le k); omega
  · have := Signed.encode_le_two_mul_add_one (I.natAbs_upper_le k); omega

end SparseInstance

end Cslib.Algorithms.WordRAM.TemporalNetworks
