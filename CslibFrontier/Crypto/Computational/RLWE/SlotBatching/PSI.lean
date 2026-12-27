/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching
public import CslibFrontier.Init

import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homomorphic Batched Private Set Intersection and Slot-Varying BSGS Evaluation

Formalizes computable slot-varying baby-step/giant-step (BSGS) polynomial evaluation and batched
single-chunk / partitioned `α`-chunk private set intersection (PSI) over CRT-packed BGV and BFV
ciphertexts on top of `CslibFrontier.Crypto.Computational.RLWE.SlotBatching`,
`CslibFrontier.Crypto.Computational.RLWE.BGV.Basic`, and
`CslibFrontier.Crypto.Computational.RLWE.BFV` (background: [BrakerskiGentryVaikuntanathan2014],
[FanVercauteren2012], [GentryHaleviSmart2012], [SmartVercauteren2014]):

1. **Matching polynomials and information-theoretic sender privacy** (`psiListMulXSub`,
   `psiBinCoeffs`, `psiBinPoly`, `coeff_psiBinPoly`, `eval_psiBinPoly_eq_zero_iff`,
   `psiMatch_uniform_of_not_mem`): expands `r * ∏_{y ∈ bin} (X - y)` computably as a coefficient
   list matching `psiBinPoly`, proves exact root membership
   `eval x (psiBinPoly r bin) = 0 ↔ x ∈ bin` over any prime `t` with `r ≠ 0`, and proves that for
   `x ∉ bin` a uniform nonzero mask `r ∈ (ZMod t)ˣ` produces a uniformly random nonzero field
   element independent of `bin`.
2. **Slot-varying packed-coefficient BSGS evaluation** (`slotPlainMul`, `powTableVec`,
   `slotBSGSWith`, `slotPolyEvalBGV`, `slotPolyEvalBGVNoise`, `slotPolyEvalBFV`,
   `slotPolyEvalBFVNoise`): unlike scalar-coefficient evaluators
   (`CslibFrontier/Crypto/Computational/RLWE/BGV/PolyEvalBSGS.lean` and
   `CslibFrontier/Crypto/Computational/RLWE/BFV/PolyEvalBSGS.lean`), each degree coefficient
   `C i : Negacyclic ℤ d` is a distinct CRT-packed plaintext polynomial (lifted via centered
   `RLWE.centerLiftPoly`). Balanced binary-split `Vector`-backed baby powers `[1, ct, …, ct^k]`
   and giant powers `[1, ct^k, …, ct^{(r-1)k}]` are built with `materializeCiphertext` at every
   step, yielding exact phase invariants and worst-case `ℓ_∞` noise bounds for both BGV and BFV
   (including BFV's `q % t` remainder wrap).
3. **Batched single-chunk and partitioned `α`-chunk packed PSI** (`psiSlotPlaintext`,
   `slotPSIBGV`, `slotPSIBFV`, `slotPSIPartitionedBGV`, `slotPSIPartitionedBFV`): packs every
   SIMD slot's distinct bin polynomial coefficients via `batchEquiv.symm` and `centerLiftPoly`
   (`‖C i‖_∞ ≤ t / 2`), evaluates once per chunk, and proves exact masked residue equality,
   single-chunk membership equivalence `decrypt_slot = 0 ↔ query ∈ bin`, and partitioned `α`-chunk
   equivalence `(∃ c, decrypt_chunk c slot = 0) ↔ ∃ c, query ∈ chunks c slot` with fixed per-chunk
   multiplicative depth determined solely by `(k, r)`.

## Scope

* All homomorphic evaluators, coefficient expanders, plaintext packers, and worst-case `ℕ` noise
  bounds are computable (`0` `noncomputable` definitions in the homomorphic path); only the
  specification polynomial `psiBinPoly` uses Mathlib's noncomputable `Polynomial.C`/`Polynomial.X`.
* Correctness results are deterministic algebraic phase identities and worst-case base-`2 ^ b`
  gadget `ℓ_∞` noise bounds; `psiMatch_uniform_of_not_mem` is an exact information-theoretic PMF
  equality for one non-matching query under a uniform unit mask `r ∈ (ZMod t)ˣ` (no computational
  security game, multi-query correlation analysis, hashing-load analysis, or asymptotic runtime
  claim is proved).
* `slotBSGSWith` computes baby powers `ct^i` (`i ≤ k`) and giant powers `ct^(j*k)` (`j < r`) by
  balanced binary splitting (`⌈log₂ k⌉` and `⌈log₂ r⌉` sequential multiplication layers, plus `1`
  multiplication combining `giant[j]` with `chunk[j]`), guarding key-switching hypotheses on
  `k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →` and input phase hypotheses on `1 < k * r →`. Partitioned
  `α`-chunk PSI returns a materialized `Vector (Ciphertext (2 ^ m) q) α`.
* `slotPolyEvalBGV_phase_and_noise_le` holds for all `t : ℕ` (including `t = 0`) with no
  `[NeZero t]`; `slotPolyEvalBFV_phase_and_noise_le` tracks the `q % t` remainder wrap and holds
  for all `t : ℕ`, while the `slotPSI*` decryption theorems assume `[Fact t.Prime]` (deriving
  `NeZero t` internally) and localize `hlen` to the queried slot `(row, col)`. Partitioned
  `α`-chunk PSI theorems also guard modulus, secret/key-switch, phase, and decryption-bound
  hypotheses on `α ≠ 0 →`.
* Witness `W1a` verifies 4-slot packed BGV PSI at `m = 2, t = 17, ζ = 2, k = 2, r = 2` with four
  distinct non-empty sender bins (degrees up to `3`), distinct nonzero masks, `s = negacyclicX`
  (`s ^ 2 ≠ s`), nonzero masks `1` and errors `1`, checking both true matches (`= 0`) and exact
  nonzero masked residues on non-matches. Witness `W1b` verifies `α = 2` partitioned packed BFV PSI
  at `m = 2, t = 17, q = 2 ^ 42` (`q % 17 = 4 ≠ 0`), checking chunk-1 match, chunk-0 match, and
  double miss. Witness `W2` checks `bin = []`, `r_giant = 0`, `α = 0`, and `q = 0` boundaries,
  directly invoking `slotPolyEvalBGV_phase_and_noise_le`, `slotPolyEvalBFV_phase_and_noise_le`,
  and both partitioned `α = 0` PSI theorems.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.psiListMulXSub`,
  `Cslib.Crypto.RLWE.SlotBatching.psiBinCoeffs`,
  `Cslib.Crypto.RLWE.SlotBatching.psiBinPoly`: computable matching-polynomial coefficient expansion
  and specification polynomial `r * ∏_{y ∈ bin} (X - y)`.
* `Cslib.Crypto.RLWE.SlotBatching.slotPlainMul`,
  `Cslib.Crypto.RLWE.SlotBatching.powTableVec`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBSGSWith`: materialized plaintext-polynomial multiplication,
  balanced binary-split `Vector` power table, and generic slot-varying BSGS evaluator.
* `Cslib.Crypto.RLWE.SlotBatching.slotPolyEvalBGV`,
  `Cslib.Crypto.RLWE.SlotBatching.slotPolyEvalBGVNoise`,
  `Cslib.Crypto.RLWE.SlotBatching.slotPolyEvalBFV`,
  `Cslib.Crypto.RLWE.SlotBatching.slotPolyEvalBFVNoise`: computable slot-varying BSGS evaluators
  and worst-case `ℕ` noise bounds for BGV and BFV.
* `Cslib.Crypto.RLWE.SlotBatching.psiSlotPlaintext`,
  `Cslib.Crypto.RLWE.SlotBatching.slotPSIBGV`,
  `Cslib.Crypto.RLWE.SlotBatching.slotPSIBFV`,
  `Cslib.Crypto.RLWE.SlotBatching.slotPSIPartitionedBGV`,
  `Cslib.Crypto.RLWE.SlotBatching.slotPSIPartitionedBFV`: centered CRT slot-polynomial encoder and
  single-chunk / partitioned `α`-chunk packed PSI evaluators.

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.coeff_psiBinPoly`,
  `Cslib.Crypto.RLWE.SlotBatching.eval_psiBinPoly_eq_zero_iff`,
  `Cslib.Crypto.RLWE.SlotBatching.psiMatch_uniform_of_not_mem`: coefficient agreement, exact root
  membership equivalence, and information-theoretic uniform masking on non-matches.
* `Cslib.Crypto.RLWE.SlotBatching.slotPolyEvalBGV_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.SlotBatching.slotPolyEvalBFV_phase_and_noise_le`: phase invariants and
  worst-case `ℕ` noise bounds for slot-varying packed-coefficient BSGS over BGV and BFV.
* `Cslib.Crypto.RLWE.SlotBatching.bgv_batchEquiv_decrypt_slotPSI_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.bgv_batchEquiv_decrypt_slotPSI_eq_zero_iff`,
  `Cslib.Crypto.RLWE.SlotBatching.bfv_batchEquiv_decrypt_slotPSI_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.bfv_batchEquiv_decrypt_slotPSI_eq_zero_iff`: exact masked
  residue decryption and single-chunk membership equivalence over packed BGV and BFV.
* `Cslib.Crypto.RLWE.SlotBatching.bgv_batchEquiv_decrypt_slotPSIPartitioned_exists_zero_iff`,
  `Cslib.Crypto.RLWE.SlotBatching.bfv_batchEquiv_decrypt_slotPSIPartitioned_exists_zero_iff`:
  partitioned `α`-chunk packed PSI membership equivalence over BGV and BFV.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), 2014.
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE
open scoped BigOperators

/-! ### 1. Matching Polynomials and Information-Theoretic Sender Privacy -/

/-- Multiply a polynomial coefficient list (little-endian) by `X - y`. -/
@[expose] def psiListMulXSub {R : Type*} [CommRing R] (y : R) (cs : List R) : List R :=
  match cs with
  | [] => []
  | _ => List.zipWith (· + ·) (0 :: cs) (cs.map (-y * ·) ++ [0])

/-- Computable little-endian coefficient list of `r * ∏_{y ∈ bin} (X - y)`. -/
@[expose] def psiBinCoeffs {R : Type*} [CommRing R] (r : R) : List R → List R
  | [] => [r]
  | y :: ys => psiListMulXSub y (psiBinCoeffs r ys)

/-- Specification polynomial `r * ∏_{y ∈ bin} (X - y)` over `ZMod t`. -/
@[expose] noncomputable def psiBinPoly {t : ℕ} (r : ZMod t) (bin : List (ZMod t)) :
    Polynomial (ZMod t) :=
  Polynomial.C r * (bin.map fun y => Polynomial.X - Polynomial.C y).prod

private theorem length_psiBinCoeffs {R : Type*} [CommRing R] (r : R) :
    ∀ bin : List R, (psiBinCoeffs r bin).length = bin.length + 1
  | [] => rfl
  | y :: ys => by
    have ih := length_psiBinCoeffs r ys
    cases h : psiBinCoeffs r ys with
    | nil => simp [h] at ih
    | cons c cs =>
      simp only [psiBinCoeffs, h, psiListMulXSub, List.length_zipWith, List.length_cons,
        List.length_append, List.length_map]
      rw [h, List.length_cons] at ih
      omega

private theorem getD_psiListMulXSub {R : Type*} [CommRing R] (y : R) (cs : List R) (i : ℕ) :
    (psiListMulXSub y cs).getD i 0 =
      (match i with | 0 => 0 | j + 1 => cs.getD j 0) + (-y) * cs.getD i 0 := by
  cases cs with
  | nil => cases i <;> simp [psiListMulXSub]
  | cons c rest =>
    simp only [psiListMulXSub]
    cases i with
    | zero => simp
    | succ j =>
      dsimp only
      simp only [List.getD_eq_getElem?_getD]
      by_cases hj : j < rest.length
      · rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_zipWith,
          List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
        simp only [Option.getD_some, List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_cons_succ]
      · by_cases heq : j = rest.length
        · subst heq
          rw [List.getElem?_eq_getElem (by simp), List.getElem_zipWith,
            List.getElem?_eq_getElem (by simp), List.getElem?_eq_none (by simp)]
          simp
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega),
            List.getElem?_eq_none (by simp; omega)]
          simp

/-- **Coefficient agreement (`coeff_psiBinPoly`)**: the computable list `psiBinCoeffs r bin`
agrees with `psiBinPoly r bin` at every degree `i`. -/
theorem coeff_psiBinPoly {t : ℕ} (r : ZMod t) :
    ∀ (bin : List (ZMod t)) (i : ℕ), (psiBinPoly r bin).coeff i = (psiBinCoeffs r bin).getD i 0
  | [], i => by
    cases i <;> simp [psiBinPoly, psiBinCoeffs]
  | y :: ys, i => by
    have ih := coeff_psiBinPoly r ys
    have hmul : psiBinPoly r (y :: ys) = (Polynomial.X - Polynomial.C y) * psiBinPoly r ys := by
      simp only [psiBinPoly, List.map_cons, List.prod_cons]
      ring
    rw [hmul, psiBinCoeffs, getD_psiListMulXSub, sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul]
    cases i with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero]
      simp [ih 0, sub_eq_add_neg, neg_mul]
    | succ j =>
      rw [Polynomial.coeff_X_mul]
      simp [ih j, ih (j + 1), sub_eq_add_neg, neg_mul]

private theorem sum_psiBinCoeffs_eq_eval {t : ℕ} (r : ZMod t) (bin : List (ZMod t))
    (n : ℕ) (hlen : bin.length < n) (x : ZMod t) :
    (∑ i ∈ Finset.range n, (psiBinCoeffs r bin).getD i 0 * x ^ i) =
      (psiBinPoly r bin).eval x := by
  have hdeg : (psiBinPoly r bin).degree < n := by
    refine (Polynomial.degree_lt_iff_coeff_zero _ n).mpr fun i hi => ?_
    rw [coeff_psiBinPoly, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [length_psiBinCoeffs]; omega)]
    rfl
  by_cases hf : psiBinPoly r bin = 0
  · rw [hf, Polynomial.eval_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← coeff_psiBinPoly, hf, Polynomial.coeff_zero, zero_mul]
  · rw [Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt hf).mpr hdeg) x]
    exact Finset.sum_congr rfl fun i _ => by rw [coeff_psiBinPoly]

/-- **Exact root membership (`eval_psiBinPoly_eq_zero_iff`)**: over a prime modulus `t` and any
nonzero mask `r`, `psiBinPoly r bin` vanishes at `x` if and only if `x ∈ bin`. -/
theorem eval_psiBinPoly_eq_zero_iff {t : ℕ} [Fact t.Prime] {r : ZMod t} (hr : r ≠ 0)
    (bin : List (ZMod t)) (x : ZMod t) :
    (psiBinPoly r bin).eval x = 0 ↔ x ∈ bin := by
  simp only [psiBinPoly, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero, hr, false_or,
    Polynomial.eval_list_prod, List.map_map, List.prod_eq_zero_iff, List.mem_map,
    Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X]
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact (sub_eq_zero.mp hxy) ▸ hy
  · intro hx
    exact ⟨x, hx, sub_self x⟩

/-- **Information-theoretic sender privacy (`psiMatch_uniform_of_not_mem`)**: when `x ∉ bin`,
multiplying the matching polynomial by a uniformly random unit `r ∈ (ZMod t)ˣ` yields a uniformly
random nonzero field element, revealing zero information about `bin`. -/
theorem psiMatch_uniform_of_not_mem {t : ℕ} [Fact t.Prime] (bin : List (ZMod t))
    (x : ZMod t) (hx : x ∉ bin) :
    (Cslib.Probability.PMF.uniformOfFintype (ZMod t)ˣ).map
        (fun r => (psiBinPoly r.val bin).eval x) =
      (Cslib.Probability.PMF.uniformOfFintype (ZMod t)ˣ).map Units.val := by
  have hprod : (bin.map (x - ·)).prod ≠ 0 := by
    intro h0
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
    exact hx ((sub_eq_zero.mp hxy) ▸ hy)
  let u : (ZMod t)ˣ := Units.mk0 _ hprod
  relabel_uniform (Equiv.mulRight u)
  simp [psiBinPoly, u, Polynomial.eval_list_prod, List.map_map, Function.comp_def]

/-! ### 2. Slot-Varying Packed-Coefficient BSGS Evaluation -/

/-- Plaintext-polynomial multiplication `castPoly p * ct` materialized into flat `Vector` buffers
to avoid stacking unmemoized `Negacyclic` closures. -/
@[expose] def slotPlainMul {d q : ℕ} (p : Negacyclic ℤ d) (ct : Ciphertext d q) :
    Ciphertext d q :=
  materializeCiphertext ⟨castPoly p * ct.mask, castPoly p * ct.body⟩

/-- Balanced binary-split power table `[1, x, x^2, …, x^n]` stored as a `Vector α (n + 1)`. -/
@[expose] def powTableVec {α : Type*} (mul : α → α → α) (one x : α) : (n : ℕ) → Vector α (n + 1)
  | 0 => ⟨#[one], rfl⟩
  | 1 => (powTableVec mul one x 0).push x
  | n + 2 =>
    let ih := powTableVec mul one x (n + 1)
    let m := (n + 2) / 2
    let m' := (n + 2) - m
    ih.push (mul (ih[m]'(by omega)) (ih[m']'(by omega)))

/-- Generic materialized `Vector`-backed BSGS evaluator for degree-`< k * r` coefficient tables
`cs : ℕ → β`, computing balanced binary-split baby powers `[1, …, x^k]` and giant powers
`[1, x^k, …, x^((r-1)k)]` and combining chunks `∑ j < r, giant[j] * (∑ i < k, cs(jk+i) * baby[i])`.
Returns `zero` when `k = 0 ∨ r = 0`, skips giant powers when `r = 1`, and uses zero multiplications
whenever `¬ (k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r))`. -/
@[expose] def slotBSGSWith {α β : Type*} (add mul : α → α → α) (pmul : β → α → α)
    (zero one : α) (k r : ℕ) (cs : ℕ → β) (x : α) : α :=
  if hk : k = 0 ∨ r = 0 then zero
  else if hr : r = 1 then
    let baby := powTableVec mul one x (k - 1)
    Fin.foldl k (fun acc i => add acc (pmul (cs i.val) (baby[i.val]'(by omega)))) zero
  else
    let baby := powTableVec mul one x k
    let giant := powTableVec mul one (baby[k]'(by omega)) (r - 1)
    let chunk (j : ℕ) : α :=
      Fin.foldl k (fun acc i => add acc (pmul (cs (j * k + i.val)) (baby[i.val]'(by omega)))) zero
    Fin.foldl (r - 1)
      (fun acc j => add acc (mul (giant[j.val + 1]'(by omega)) (chunk (j.val + 1))))
      (chunk 0)

private theorem powTableVec_rel {R α β : Type*} [Ring R] {P : R → α → β → Prop}
    (mul₁ : α → α → α) (mul₂ : β → β → β) (one₁ : α) (one₂ : β) (x : R) (x₁ : α) (x₂ : β)
    (h0 : P 1 one₁ one₂) :
    ∀ (n : ℕ), (1 ≤ n → P x x₁ x₂) →
      (2 ≤ n → ∀ {r₁ r₂ a₁ a₂ b₁ b₂}, P r₁ a₁ a₂ → P r₂ b₁ b₂ →
        P (r₁ * r₂) (mul₁ a₁ b₁) (mul₂ a₂ b₂)) →
      ∀ j (hj : j ≤ n),
        P (x ^ j) ((powTableVec mul₁ one₁ x₁ n)[j]'(by omega))
                  ((powTableVec mul₂ one₂ x₂ n)[j]'(by omega))
  | 0, _, _, j, hj => by
    have : j = 0 := by omega
    subst this
    simpa [powTableVec] using h0
  | 1, hx, _, j, hj => by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simpa [powTableVec] using h0
    · simpa [powTableVec] using hx le_rfl
  | n + 2, hx, hmul, j, hj => by
    by_cases htop : j = n + 2
    · subst htop
      set m := (n + 2) / 2
      set m' := (n + 2) - m
      have h1 := powTableVec_rel mul₁ mul₂ one₁ one₂ x x₁ x₂ h0 (n + 1)
        (fun _ => hx (by omega)) (fun _ => hmul (by omega)) m (by omega)
      have h2 := powTableVec_rel mul₁ mul₂ one₁ one₂ x x₁ x₂ h0 (n + 1)
        (fun _ => hx (by omega)) (fun _ => hmul (by omega)) m' (by omega)
      have hres := hmul (by omega) h1 h2
      rw [← pow_add, show m + m' = n + 2 by omega] at hres
      simpa only [powTableVec, Vector.getElem_push_eq] using hres
    · have hlt : j < n + 2 := by omega
      have hprev := powTableVec_rel mul₁ mul₂ one₁ one₂ x x₁ x₂ h0 (n + 1)
        (fun _ => hx (by omega)) (fun _ => hmul (by omega)) j (by omega)
      simpa only [powTableVec, Vector.getElem_push_lt hlt] using hprev

private theorem chunk_fold_rel {R α β γ : Type*} [Ring R] {P : R → α → β → Prop}
    (add₁ : α → α → α) (pmul₁ : γ → α → α) (zero₁ : α)
    (add₂ : β → β → β) (pmul₂ : γ → β → β) (zero₂ : β)
    (cs : ℕ → γ) (f : γ → R) (x : R) (nTop base : ℕ)
    (baby₁ : Vector α (nTop + 1)) (baby₂ : Vector β (nTop + 1))
    (h0 : P 0 zero₁ zero₂)
    (hadd : ∀ {r₁ r₂ a₁ a₂ b₁ b₂}, P r₁ a₁ a₂ → P r₂ b₁ b₂ →
      P (r₁ + r₂) (add₁ a₁ b₁) (add₂ a₂ b₂))
    (hbaby : ∀ i (hi : i ≤ nTop), P (x ^ i) (baby₁[i]'(by omega)) (baby₂[i]'(by omega))) :
    ∀ k (hk : k ≤ nTop + 1),
      (∀ i, i < k → ∀ {r₁ a₁ a₂}, P r₁ a₁ a₂ →
        P (f (cs (base + i)) * r₁) (pmul₁ (cs (base + i)) a₁) (pmul₂ (cs (base + i)) a₂)) →
      P (∑ i ∈ Finset.range k, f (cs (base + i)) * x ^ i)
        (Fin.foldl k (fun acc i => add₁ acc (pmul₁ (cs (base + i.val)) (baby₁[i.val]'(by omega))))
          zero₁)
        (Fin.foldl k (fun acc i => add₂ acc (pmul₂ (cs (base + i.val)) (baby₂[i.val]'(by omega))))
          zero₂)
  | 0, _, _ => by simpa only [Finset.range_zero, Finset.sum_empty, Fin.foldl_zero] using h0
  | i + 1, hk, hpmul => by
    rw [Finset.sum_range_succ, Fin.foldl_succ_last, Fin.foldl_succ_last]
    exact hadd (chunk_fold_rel add₁ pmul₁ zero₁ add₂ pmul₂ zero₂ cs f x nTop base baby₁ baby₂
      h0 hadd hbaby i (by omega) fun j hj => hpmul j (by omega))
      (hpmul i (by omega) (hbaby i (by omega)))

private theorem slotBSGSWith_rel {R α β γ : Type*} [CommRing R] {P : R → α → β → Prop}
    (add₁ mul₁ : α → α → α) (pmul₁ : γ → α → α) (zero₁ one₁ : α)
    (add₂ mul₂ : β → β → β) (pmul₂ : γ → β → β) (zero₂ one₂ : β)
    (k r : ℕ) (cs : ℕ → γ) (f : γ → R) (x : R) (x₁ : α) (x₂ : β)
    (h0 : P 0 zero₁ zero₂) (h1 : k ≠ 0 → r ≠ 0 → P 1 one₁ one₂)
    (hx : 1 < k * r → P x x₁ x₂)
    (hadd : k ≠ 0 → r ≠ 0 → ∀ {r₁ r₂ a₁ a₂ b₁ b₂}, P r₁ a₁ a₂ → P r₂ b₁ b₂ →
      P (r₁ + r₂) (add₁ a₁ b₁) (add₂ a₂ b₂))
    (hpmul : ∀ idx, idx < k * r → ∀ {r₁ a₁ a₂}, P r₁ a₁ a₂ →
      P (f (cs idx) * r₁) (pmul₁ (cs idx) a₁) (pmul₂ (cs idx) a₂))
    (hmul : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →
      ∀ {r₁ r₂ a₁ a₂ b₁ b₂}, P r₁ a₁ a₂ → P r₂ b₁ b₂ →
        P (r₁ * r₂) (mul₁ a₁ b₁) (mul₂ a₂ b₂)) :
    P (∑ idx ∈ Finset.range (k * r), f (cs idx) * x ^ idx)
      (slotBSGSWith add₁ mul₁ pmul₁ zero₁ one₁ k r cs x₁)
      (slotBSGSWith add₂ mul₂ pmul₂ zero₂ one₂ k r cs x₂) := by
  by_cases hkr : k = 0 ∨ r = 0
  · simp only [slotBSGSWith, hkr, ↓reduceDIte]
    rcases hkr with rfl | rfl <;> simpa using h0
  push Not at hkr
  obtain ⟨hk0, hr0⟩ := hkr
  by_cases hr1 : r = 1
  · subst hr1
    have hbaby := powTableVec_rel mul₁ mul₂ one₁ one₂ x x₁ x₂ (h1 hk0 hr0) (k - 1)
      (fun h => hx (by omega)) (fun h => hmul ⟨hk0, hr0, Or.inl (by omega)⟩)
    simp only [slotBSGSWith, hk0, hr0, or_self, ↓reduceDIte, mul_one]
    simpa only [zero_add] using
      chunk_fold_rel add₁ pmul₁ zero₁ add₂ pmul₂ zero₂ cs f x (k - 1) 0 _ _ h0
        (hadd hk0 hr0) hbaby k (by omega)
        (fun i hi => hpmul (0 + i) (by rw [zero_add, mul_one]; exact hi))
  · have hm : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) := ⟨hk0, hr0, Or.inr (by omega)⟩
    have hr2 : 2 ≤ r := by omega
    have hbaby := powTableVec_rel mul₁ mul₂ one₁ one₂ x x₁ x₂ (h1 hk0 hr0) k
      (fun _ => hx (by nlinarith)) (fun _ => hmul hm)
    have hgiant := powTableVec_rel mul₁ mul₂ one₁ one₂ (x ^ k) _ _ (h1 hk0 hr0) (r - 1)
      (fun _ => hbaby k le_rfl) (fun _ => hmul hm)
    have hchunk (j : ℕ) (hj : j < r) :=
      chunk_fold_rel add₁ pmul₁ zero₁ add₂ pmul₂ zero₂ cs f x k (j * k) _ _ h0 (hadd hk0 hr0)
        hbaby k (by omega) (fun i hi => hpmul (j * k + i) (by nlinarith))
    have hfold : ∀ m (hmr : m ≤ r - 1),
        P (∑ idx ∈ Finset.range ((m + 1) * k), f (cs idx) * x ^ idx)
          (Fin.foldl m (fun acc j => add₁ acc (mul₁
              ((powTableVec mul₁ one₁ ((powTableVec mul₁ one₁ x₁ k)[k]'(by omega))
                (r - 1))[j.val + 1]'(by omega))
              (Fin.foldl k (fun a i => add₁ a (pmul₁ (cs ((j.val + 1) * k + i.val))
                ((powTableVec mul₁ one₁ x₁ k)[i.val]'(by omega)))) zero₁)))
            (Fin.foldl k (fun a i => add₁ a (pmul₁ (cs (0 * k + i.val))
              ((powTableVec mul₁ one₁ x₁ k)[i.val]'(by omega)))) zero₁))
          (Fin.foldl m (fun acc j => add₂ acc (mul₂
              ((powTableVec mul₂ one₂ ((powTableVec mul₂ one₂ x₂ k)[k]'(by omega))
                (r - 1))[j.val + 1]'(by omega))
              (Fin.foldl k (fun a i => add₂ a (pmul₂ (cs ((j.val + 1) * k + i.val))
                ((powTableVec mul₂ one₂ x₂ k)[i.val]'(by omega)))) zero₂)))
            (Fin.foldl k (fun a i => add₂ a (pmul₂ (cs (0 * k + i.val))
              ((powTableVec mul₂ one₂ x₂ k)[i.val]'(by omega)))) zero₂)) := by
      intro m hmr
      induction m with
      | zero =>
        rw [zero_add, one_mul, Fin.foldl_zero, Fin.foldl_zero]
        simpa only [zero_mul, zero_add] using hchunk 0 (by omega)
      | succ m' ih =>
        rw [Fin.foldl_succ_last, Fin.foldl_succ_last,
          show (m' + 1 + 1) * k = (m' + 1) * k + k by ring, Finset.sum_range_add]
        have hhi := hmul hm (hgiant (m' + 1) (by omega)) (hchunk (m' + 1) (by omega))
        rw [Finset.mul_sum, ← pow_mul, mul_comm k] at hhi
        have hsum :
            (∑ i ∈ Finset.range k, x ^ ((m' + 1) * k) * (f (cs ((m' + 1) * k + i)) * x ^ i)) =
              ∑ i ∈ Finset.range k, f (cs ((m' + 1) * k + i)) * x ^ ((m' + 1) * k + i) :=
          Finset.sum_congr rfl fun i _ => by rw [pow_add, mul_left_comm]
        rw [hsum] at hhi
        exact hadd hk0 hr0 (ih (by omega)) hhi
    simp only [slotBSGSWith, hk0, hr0, or_self, hr1, ↓reduceDIte]
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r), mul_comm r k] using hfold (r - 1) le_rfl

private theorem slotBSGSWith_const_cs {α β γ : Type*} (add mul : α → α → α)
    (pmul : α → α) (zero one : α) (k r : ℕ) (cs₁ : ℕ → β) (cs₂ : ℕ → γ) (x : α) :
    slotBSGSWith add mul (fun _ a => pmul a) zero one k r cs₁ x =
      slotBSGSWith add mul (fun _ a => pmul a) zero one k r cs₂ x := rfl

private theorem phase_slotPlainMul {d q : ℕ} (s : Negacyclic (ZMod q) d)
    (p : Negacyclic ℤ d) (ct : Ciphertext d q) :
    (slotPlainMul p ct).phase s = castPoly p * ct.phase s := by
  rw [slotPlainMul, materializeCiphertext_eq, Ciphertext.phase, Ciphertext.phase]
  ring

/-- Computable slot-varying BSGS evaluator over BGV ciphertexts. -/
@[expose] def slotPolyEvalBGV {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (k r : ℕ) (cs : ℕ → Negacyclic ℤ d) (ct : Ciphertext d q) : Ciphertext d q :=
  slotBSGSWith
    (fun x y => materializeCiphertext (x + y))
    (fun x y => materializeCiphertext (mulRelin b ℓ rlk x y))
    slotPlainMul 0 ⟨0, 1⟩ k r cs ct

/-- Computable worst-case `ℕ` noise bound matching `slotPolyEvalBGV` node-for-node. -/
@[expose] def slotPolyEvalBGVNoise (d t b ℓ B_ksk B_p B_in k r : ℕ) : ℕ :=
  slotBSGSWith (· + ·)
    (fun B₁ B₂ => d * B₁ * B₂ + t * ℓ * d * (2 ^ b - 1) * B_ksk)
    (fun _ B => d * B_p * B) 0 1 k r (fun _ => ()) B_in

/-- **Phase invariant and worst-case `ℕ` noise bound for `slotPolyEvalBGV`** (holds for all
`t : ℕ`, including `t = 0`, with no `[NeZero t]`). -/
theorem slotPolyEvalBGV_phase_and_noise_le {d t q : ℕ}
    (b ℓ B_ksk B_p B_in k r : ℕ) (cs : ℕ → Negacyclic ℤ d)
    (hB_p : ∀ idx, idx < k * r → ∀ i : Fin d, |(cs idx).coeffs i| ≤ B_p)
    (hq_pos : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → 0 < q)
    (hq_decomp : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →
      IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (hph_in : 1 < k * r → ∃ v_in : Negacyclic ℤ d,
      ct.phase s = castPoly v_in ∧ castPoly (q := t) v_in = m ∧
      ∀ i : Fin d, |v_in.coeffs i| ≤ B_in) :
    ∃ v : Negacyclic ℤ d,
      (slotPolyEvalBGV b ℓ rlk k r cs ct).phase s = castPoly v ∧
      castPoly (q := t) v = ∑ idx ∈ Finset.range (k * r), castPoly (q := t) (cs idx) * m ^ idx ∧
      ∀ i : Fin d, |v.coeffs i| ≤ slotPolyEvalBGVNoise d t b ℓ B_ksk B_p B_in k r := by
  let P (a : Negacyclic (ZMod t) d) (c : Ciphertext d q) (B : ℕ) :=
    ∃ v : Negacyclic ℤ d, c.phase s = castPoly v ∧ castPoly (q := t) v = a ∧
      ∀ i : Fin d, |v.coeffs i| ≤ B
  rw [slotPolyEvalBGVNoise, slotBSGSWith_const_cs _ _ _ _ _ _ _ _ cs]
  exact slotBSGSWith_rel (P := P)
    (fun x y => materializeCiphertext (x + y))
    (fun x y => materializeCiphertext (mulRelin b ℓ rlk x y))
    slotPlainMul 0 ⟨0, 1⟩
    (· + ·) (fun B₁ B₂ => d * B₁ * B₂ + t * ℓ * d * (2 ^ b - 1) * B_ksk)
    (fun _ B => d * B_p * B) 0 1 k r cs (castPoly (q := t)) m ct B_in
    ⟨0, by simp [Ciphertext.phase], by simp, fun _ => by simp⟩
    (fun _ _ => ⟨1, by simp [Ciphertext.phase], by simp, Negacyclic.abs_one_coeffs_le⟩)
    hph_in
    (fun _ _ _ _ _ _ _ _ ⟨v₁, hp₁, hm₁, hb₁⟩ ⟨v₂, hp₂, hm₂, hb₂⟩ => by
      rw [materializeCiphertext_eq]
      exact ⟨v₁ + v₂, BGV.add_phase_and_noise_le s _ _ v₁ v₂ _ _ hp₁ hp₂ hm₁ hm₂ hb₁ hb₂⟩)
    (fun idx hidx _ _ _ ⟨v, hp, hm, hb⟩ => by
      refine ⟨cs idx * v, ?_, ?_, fun i => by
        simpa only [Nat.cast_mul] using
          Negacyclic.abs_mul_coeffs_le (hB_p idx hidx) hb i⟩
      · rw [phase_slotPlainMul, hp, ← map_mul]
      · rw [map_mul, hm])
    (fun hm _ _ _ _ _ _ ⟨v₁, hp₁, hm₁, hb₁⟩ ⟨v₂, hp₂, hm₂, hb₂⟩ => by
      have : NeZero q := ⟨(hq_pos hm).ne'⟩
      rw [materializeCiphertext_eq]
      exact ⟨_, BGV.mul_phase_and_noise_le b ℓ B_ksk _ _ (hq_decomp hm) s rlk e_int
        (hrlk hm) (he hm) _ _ v₁ v₂ _ _ hp₁ hp₂ hm₁ hm₂ hb₁ hb₂⟩)

private theorem bfvPlainMul_phase_and_noise_le {d t q B_p B : ℕ}
    (s : Negacyclic (ZMod q) d) (p : Negacyclic ℤ d) (hp : ∀ i : Fin d, |p.coeffs i| ≤ B_p)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : BFV.PhaseRel t s ct (BFV.plainLift m) v) (hv : ∀ i : Fin d, |v.coeffs i| ≤ B) :
    ∃ v' : Negacyclic ℤ d,
      BFV.PhaseRel t s (slotPlainMul p ct) (BFV.plainLift (castPoly (q := t) p * m)) v' ∧
      ∀ i : Fin d, |v'.coeffs i| ≤ (d * B_p * (B + q % t) : ℕ) := by
  have hmul_ph : (slotPlainMul p ct).phase s =
      castPoly ((BFV.delta q t : ℤ) • (p * BFV.plainLift m) + p * v) := by
    rw [phase_slotPlainMul, hph, ← map_mul, mul_add, mul_smul_comm]
  rcases Nat.eq_zero_or_pos t with rfl | htPos
  · refine ⟨p * v, by simpa [BFV.PhaseRel, BFV.delta] using hmul_ph, fun i => ?_⟩
    exact (Negacyclic.abs_mul_coeffs_le hp hv i).trans
      (by exact_mod_cast Nat.mul_le_mul_left (d * B_p) (Nat.le_add_right B (q % 0)))
  have : NeZero t := ⟨htPos.ne'⟩
  have ht : (0 : ℤ) < t := Int.natCast_pos.mpr htPos
  obtain ⟨w, hw⟩ := exists_quot_of_castPoly_eq t (p * BFV.plainLift m)
    (BFV.plainLift (castPoly (q := t) p * m)) (by
      rw [map_mul]
      ext i
      simp)
  have hwb (i : Fin d) : |w.coeffs i| ≤ (d * B_p : ℕ) := by
    have htw := quot_coeff_eq hw i
    have hpm := Negacyclic.abs_mul_coeffs_le hp (fun j =>
      (abs_of_nonneg (BFV.plainLift_nonneg m j)).trans_le (BFV.plainLift_le m j)) i
    have hr_lo := BFV.plainLift_nonneg (castPoly (q := t) p * m) i
    have hr_hi := BFV.plainLift_le (castPoly (q := t) p * m) i
    have hpm_b := abs_le.mp hpm
    have htm1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
    have hdBp : ((d * B_p : ℕ) : ℤ) = (d : ℤ) * (B_p : ℤ) := Nat.cast_mul d B_p
    push_cast [htm1] at hpm_b hr_hi
    have hi1 : w.coeffs i < (d * B_p : ℕ) + 1 := lt_of_mul_lt_mul_left (by nlinarith) ht.le
    have hi2 : -((d * B_p : ℕ) + 1 : ℤ) < w.coeffs i := lt_of_mul_lt_mul_left (by nlinarith) ht.le
    exact abs_le.mpr ⟨by omega, by omega⟩
  refine ⟨p * v - ((q % t : ℕ) : ℤ) • w, ?_, fun i => ?_⟩
  · rw [BFV.PhaseRel, hmul_ph, hw, smul_add, map_add, map_add, BFV.castPoly_delta_mul_t]
    simp only [map_add, map_sub]
    abel
  · have h1 := Negacyclic.abs_mul_coeffs_le hp hv i
    have h2 : |(((q % t : ℕ) : ℤ) • w).coeffs i| ≤ ((q % t : ℕ) : ℤ) * (d * B_p : ℕ) := by
      simpa only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (Int.natCast_nonneg _)] using
        mul_le_mul_of_nonneg_left (hwb i) (Int.natCast_nonneg _)
    simp only [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_mul, Nat.cast_add] at h1 h2 ⊢
    linarith [abs_sub ((p * v).coeffs i) ((((q % t : ℕ) : ℤ) • w).coeffs i)]

/-- Computable slot-varying BSGS evaluator over BFV ciphertexts. -/
@[expose] def slotPolyEvalBFV {d q : ℕ} (t b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (k r : ℕ) (cs : ℕ → Negacyclic ℤ d) (ct : Ciphertext d q) : Ciphertext d q :=
  slotBSGSWith
    (fun x y => materializeCiphertext (x + y))
    (fun x y => materializeCiphertext (BFV.mul t b ℓ rlk x y))
    slotPlainMul (BFV.trivialCt t 0) (BFV.trivialCt t (BFV.plainLift (1 : Negacyclic (ZMod t) d)))
    k r cs ct

/-- Computable worst-case `ℕ` noise bound matching `slotPolyEvalBFV` node-for-node. -/
@[expose] def slotPolyEvalBFVNoise (d t q b ℓ B_ksk B_s B_p B_in k r : ℕ) : ℕ :=
  slotBSGSWith
    (fun B₁ B₂ => B₁ + B₂ + q % t)
    (BFV.mulNoise d t q b ℓ B_ksk B_s)
    (fun _ B => d * B_p * (B + q % t)) 0 0 k r (fun _ => ()) B_in

/-- **Phase invariant and worst-case `ℕ` noise bound for `slotPolyEvalBFV`** (holds for all
`t : ℕ`, including `t = 0`). -/
theorem slotPolyEvalBFV_phase_and_noise_le {d t q : ℕ}
    (b ℓ B_ksk B_s B_p B_in k r : ℕ) (cs : ℕ → Negacyclic ℤ d)
    (hB_p : ∀ idx, idx < k * r → ∀ i : Fin d, |(cs idx).coeffs i| ≤ B_p)
    (hq_pos : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → 0 < q)
    (hq_decomp : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ d)
    (hs : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey d q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ d)
    (hrlk : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →
      IsKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_rlk)
    (he : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (hph_in : 1 < k * r → ∃ v_in : Negacyclic ℤ d,
      BFV.PhaseRel t (castPoly s) ct (BFV.plainLift m) v_in ∧
      ∀ i : Fin d, |v_in.coeffs i| ≤ B_in) :
    ∃ v : Negacyclic ℤ d,
      BFV.PhaseRel t (castPoly s) (slotPolyEvalBFV t b ℓ rlk k r cs ct)
        (BFV.plainLift (∑ idx ∈ Finset.range (k * r), castPoly (q := t) (cs idx) * m ^ idx)) v ∧
      ∀ i : Fin d, |v.coeffs i| ≤ slotPolyEvalBFVNoise d t q b ℓ B_ksk B_s B_p B_in k r := by
  let P (a : Negacyclic (ZMod t) d) (c : Ciphertext d q) (B : ℕ) :=
    ∃ v : Negacyclic ℤ d, BFV.PhaseRel t (castPoly s) c (BFV.plainLift a) v ∧
      ∀ i : Fin d, |v.coeffs i| ≤ B
  rw [slotPolyEvalBFVNoise, slotBSGSWith_const_cs _ _ _ _ _ _ _ _ cs]
  exact slotBSGSWith_rel (P := P)
    (fun x y => materializeCiphertext (x + y))
    (fun x y => materializeCiphertext (BFV.mul t b ℓ rlk x y))
    slotPlainMul (BFV.trivialCt t 0) (BFV.trivialCt t (BFV.plainLift (1 : Negacyclic (ZMod t) d)))
    (fun B₁ B₂ => B₁ + B₂ + q % t) (BFV.mulNoise d t q b ℓ B_ksk B_s)
    (fun _ B => d * B_p * (B + q % t)) 0 0 k r cs (castPoly (q := t)) m ct B_in
    ⟨0, by simpa only [BFV.plainLift_zero] using BFV.phaseRel_trivialCt 0, fun _ => by simp⟩
    (fun _ _ =>
      ⟨0, BFV.phaseRel_trivialCt (BFV.plainLift (1 : Negacyclic (ZMod t) d)), fun _ => by simp⟩)
    hph_in
    (fun _ _ _ _ _ _ _ _ ⟨v₁, hp₁, hv₁⟩ ⟨v₂, hp₂, hv₂⟩ => by
      rw [materializeCiphertext_eq]
      rcases Nat.eq_zero_or_pos t with rfl | htPos
      · refine ⟨v₁ + v₂, ?_, fun i => ?_⟩
        · simpa [BFV.PhaseRel, Ciphertext.phase_add, BFV.delta, map_add] using
            congrArg₂ (· + ·) hp₁ hp₂
        · simp only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add]
          linarith [abs_add_le (v₁.coeffs i) (v₂.coeffs i), hv₁ i, hv₂ i,
            Int.natCast_nonneg (q % 0)]
      · have : NeZero t := ⟨htPos.ne'⟩
        exact ⟨_, BFV.phase_add_noise_le _ _ _ _ _ v₁ v₂ hp₁ hp₂ hv₁ hv₂⟩)
    (fun idx hidx _ _ _ ⟨v, hp, hv⟩ =>
      bfvPlainMul_phase_and_noise_le _ (cs idx) (hB_p idx hidx) _ _ v hp hv)
    (fun hm _ _ _ _ _ _ h₁ h₂ => by
      have : NeZero q := ⟨(hq_pos hm).ne'⟩
      rw [materializeCiphertext_eq]
      exact BFV.mul_phaseRel_le b ℓ B_ksk B_s _ _ (hq_decomp hm) s (hs hm) rlk e_rlk (hrlk hm)
        (he hm) h₁ h₂)

/-! ### 3. Batched Single-Chunk and Partitioned `α`-Chunk Packed PSI -/

/-- Centered CRT plaintext polynomial encoding the degree-`idx` coefficient of every SIMD slot's
sender matching polynomial `psiBinCoeffs (masks row col) (bins row col)`, bounded by `t / 2`. -/
@[expose] def psiSlotPlaintext {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (masks : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (bins : Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (idx : ℕ) : Negacyclic ℤ (2 ^ m) :=
  centerLiftPoly ((batchEquiv hm ζ hprim).symm
    fun row col => (psiBinCoeffs (masks row col) (bins row col)).getD idx 0)

private theorem batchEquiv_psiSlot_sum {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (k r : ℕ)
    (masks : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (bins : Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (q_pt : Negacyclic (ZMod t) (2 ^ m))
    (row : Fin 2) (col : Fin (2 ^ m / 2))
    (hlen : (bins row col).length < k * r) :
    batchEquiv hm ζ hprim
      (∑ idx ∈ Finset.range (k * r),
        castPoly (q := t) (psiSlotPlaintext hm ζ hprim masks bins idx) * q_pt ^ idx) row col =
      (psiBinPoly (masks row col) (bins row col)).eval (batchEquiv hm ζ hprim q_pt row col) := by
  have hcast (idx : ℕ) :
      castPoly (q := t) (psiSlotPlaintext hm ζ hprim masks bins idx) =
        (batchEquiv hm ζ hprim).symm
          fun r' c' => (psiBinCoeffs (masks r' c') (bins r' c')).getD idx 0 := by
    simp [psiSlotPlaintext]
  simp_rw [hcast, map_sum, Finset.sum_apply, map_mul, map_pow, RingEquiv.apply_symm_apply]
  exact sum_psiBinCoeffs_eq_eval (masks row col) (bins row col) (k * r) hlen _

/-- Single-chunk packed BGV PSI evaluator. -/
@[expose] def slotPSIBGV {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ : ℕ) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (k r : ℕ) (masks : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (bins : Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  slotPolyEvalBGV b ℓ rlk k r (psiSlotPlaintext hm ζ hprim masks bins) ct

/-- **Exact masked residue decryption for single-chunk packed BGV PSI**: each slot decrypts to
`(psiBinPoly (masks row col) (bins row col)).eval (batchEquiv ... query row col)`. -/
theorem bgv_batchEquiv_decrypt_slotPSI_eq {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ B_ksk B_in k r : ℕ)
    (masks : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (bins : Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (hq_decomp : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →
      IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (query : Negacyclic (ZMod t) (2 ^ m))
    (hph_in : 1 < k * r → ∃ v_in : Negacyclic ℤ (2 ^ m),
      ct.phase s = castPoly v_in ∧ castPoly (q := t) v_in = query ∧
      ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_in)
    (hdec : 2 * slotPolyEvalBGVNoise (2 ^ m) t b ℓ B_ksk (t / 2) B_in k r < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) (hlen : (bins row col).length < k * r) :
    batchEquiv hm ζ hprim
      (BGV.decrypt t s (slotPSIBGV hm ζ hprim b ℓ rlk k r masks bins ct)) row col =
      (psiBinPoly (masks row col) (bins row col)).eval (batchEquiv hm ζ hprim query row col) := by
  have : NeZero t := ⟨(Fact.out : t.Prime).ne_zero⟩
  obtain ⟨v, hph, hmod, hv⟩ := slotPolyEvalBGV_phase_and_noise_le b ℓ B_ksk (t / 2) B_in k r
    (psiSlotPlaintext hm ζ hprim masks bins)
    (fun _ _ i => abs_centerLiftPoly_le _ i) (fun _ => by omega) hq_decomp s rlk e_int hrlk he
    ct query hph_in
  rw [slotPSIBGV, BGV.decrypt_of_phase s _ v _ hph hmod fun i => by have := hv i; omega]
  exact batchEquiv_psiSlot_sum hm ζ hprim k r masks bins query row col hlen

/-- **Single-chunk packed BGV PSI membership equivalence**: under a nonzero mask at `(row, col)`,
the decrypted slot equals `0` if and only if the queried element belongs to `bins row col`. -/
theorem bgv_batchEquiv_decrypt_slotPSI_eq_zero_iff {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ B_ksk B_in k r : ℕ)
    (masks : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (bins : Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (hq_decomp : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →
      IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (query : Negacyclic (ZMod t) (2 ^ m))
    (hph_in : 1 < k * r → ∃ v_in : Negacyclic ℤ (2 ^ m),
      ct.phase s = castPoly v_in ∧ castPoly (q := t) v_in = query ∧
      ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_in)
    (hdec : 2 * slotPolyEvalBGVNoise (2 ^ m) t b ℓ B_ksk (t / 2) B_in k r < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) (hlen : (bins row col).length < k * r)
    (hmask : masks row col ≠ 0) :
    batchEquiv hm ζ hprim
      (BGV.decrypt t s (slotPSIBGV hm ζ hprim b ℓ rlk k r masks bins ct)) row col = 0 ↔
      batchEquiv hm ζ hprim query row col ∈ bins row col := by
  rw [bgv_batchEquiv_decrypt_slotPSI_eq hm ζ hprim b ℓ B_ksk B_in k r masks bins hq_decomp
    s rlk e_int hrlk he ct query hph_in hdec row col hlen]
  exact eval_psiBinPoly_eq_zero_iff hmask _ _

/-- Single-chunk packed BFV PSI evaluator. -/
@[expose] def slotPSIBFV {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ : ℕ) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (k r : ℕ) (masks : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (bins : Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  slotPolyEvalBFV t b ℓ rlk k r (psiSlotPlaintext hm ζ hprim masks bins) ct

/-- **Exact masked residue decryption for single-chunk packed BFV PSI**: each slot decrypts to
`(psiBinPoly (masks row col) (bins row col)).eval (batchEquiv ... query row col)`. -/
theorem bfv_batchEquiv_decrypt_slotPSI_eq {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ B_ksk B_s B_in k r : ℕ)
    (masks : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (bins : Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (hq_decomp : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ (2 ^ m))
    (hs : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey (2 ^ m) q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →
      IsKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_rlk)
    (he : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (query : Negacyclic (ZMod t) (2 ^ m))
    (hph_in : 1 < k * r → ∃ v_in : Negacyclic ℤ (2 ^ m),
      BFV.PhaseRel t (castPoly s) ct (BFV.plainLift query) v_in ∧
      ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_in)
    (hdec : 2 * (t * slotPolyEvalBFVNoise (2 ^ m) t q b ℓ B_ksk B_s (t / 2) B_in k r +
      (q % t) * (t - 1)) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) (hlen : (bins row col).length < k * r) :
    batchEquiv hm ζ hprim
      (BFV.decrypt t (castPoly s) (slotPSIBFV hm ζ hprim b ℓ rlk k r masks bins ct)) row col =
      (psiBinPoly (masks row col) (bins row col)).eval (batchEquiv hm ζ hprim query row col) := by
  have : NeZero t := ⟨(Fact.out : t.Prime).ne_zero⟩
  obtain ⟨v, hph, hv⟩ := slotPolyEvalBFV_phase_and_noise_le b ℓ B_ksk B_s (t / 2) B_in k r
    (psiSlotPlaintext hm ζ hprim masks bins)
    (fun _ _ i => abs_centerLiftPoly_le _ i) (fun _ => by omega) hq_decomp s hs rlk e_rlk hrlk he
    ct query hph_in
  rw [slotPSIBFV, BFV.decrypt_correct_of_nat_bound (castPoly s) _ _ v hph hv hdec]
  exact batchEquiv_psiSlot_sum hm ζ hprim k r masks bins query row col hlen

/-- **Single-chunk packed BFV PSI membership equivalence**: under a nonzero mask at `(row, col)`,
the decrypted slot equals `0` if and only if the queried element belongs to `bins row col`. -/
theorem bfv_batchEquiv_decrypt_slotPSI_eq_zero_iff {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ B_ksk B_s B_in k r : ℕ)
    (masks : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (bins : Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (hq_decomp : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ (2 ^ m))
    (hs : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey (2 ^ m) q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →
      IsKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_rlk)
    (he : k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (query : Negacyclic (ZMod t) (2 ^ m))
    (hph_in : 1 < k * r → ∃ v_in : Negacyclic ℤ (2 ^ m),
      BFV.PhaseRel t (castPoly s) ct (BFV.plainLift query) v_in ∧
      ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_in)
    (hdec : 2 * (t * slotPolyEvalBFVNoise (2 ^ m) t q b ℓ B_ksk B_s (t / 2) B_in k r +
      (q % t) * (t - 1)) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) (hlen : (bins row col).length < k * r)
    (hmask : masks row col ≠ 0) :
    batchEquiv hm ζ hprim
      (BFV.decrypt t (castPoly s) (slotPSIBFV hm ζ hprim b ℓ rlk k r masks bins ct)) row col = 0 ↔
      batchEquiv hm ζ hprim query row col ∈ bins row col := by
  rw [bfv_batchEquiv_decrypt_slotPSI_eq hm ζ hprim b ℓ B_ksk B_s B_in k r masks bins hq_decomp
    s hs rlk e_rlk hrlk he ct query hph_in hdec row col hlen]
  exact eval_psiBinPoly_eq_zero_iff hmask _ _

/-- Partitioned `α`-chunk packed BGV PSI evaluator returning a materialized `Vector` of `α`
ciphertexts, keeping per-chunk multiplicative depth fixed by `(k, r)` independent of `α`. -/
@[expose] def slotPSIPartitionedBGV {m t q α : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ : ℕ) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (k r : ℕ) (masks : Fin α → Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (chunks : Fin α → Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (ct : Ciphertext (2 ^ m) q) : Vector (Ciphertext (2 ^ m) q) α :=
  Vector.ofFn fun c => slotPSIBGV hm ζ hprim b ℓ rlk k r (masks c) (chunks c) ct

/-- **Partitioned `α`-chunk packed BGV PSI membership equivalence**: some chunk decrypts to `0` at
`(row, col)` if and only if the queried element appears in some sender chunk at `(row, col)`. -/
theorem bgv_batchEquiv_decrypt_slotPSIPartitioned_exists_zero_iff {m t q α : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ B_ksk B_in k r : ℕ)
    (masks : Fin α → Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (chunks : Fin α → Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (hq_decomp : α ≠ 0 → k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : α ≠ 0 → k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →
      IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : α ≠ 0 → k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (query : Negacyclic (ZMod t) (2 ^ m))
    (hph_in : α ≠ 0 → 1 < k * r → ∃ v_in : Negacyclic ℤ (2 ^ m),
      ct.phase s = castPoly v_in ∧ castPoly (q := t) v_in = query ∧
      ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_in)
    (hdec : α ≠ 0 → 2 * slotPolyEvalBGVNoise (2 ^ m) t b ℓ B_ksk (t / 2) B_in k r < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2))
    (hlen : ∀ c, (chunks c row col).length < k * r) (hmask : ∀ c, masks c row col ≠ 0) :
    (∃ c : Fin α, batchEquiv hm ζ hprim
      (BGV.decrypt t s ((slotPSIPartitionedBGV hm ζ hprim b ℓ rlk k r masks chunks ct)[c.val]))
      row col = 0) ↔
      ∃ c : Fin α, batchEquiv hm ζ hprim query row col ∈ chunks c row col :=
  exists_congr fun c => by
    have hα : α ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt c.isLt)
    rw [slotPSIPartitionedBGV, Vector.getElem_ofFn]
    exact bgv_batchEquiv_decrypt_slotPSI_eq_zero_iff hm ζ hprim b ℓ B_ksk B_in k r
      (masks c) (chunks c) (hq_decomp hα) s rlk e_int (hrlk hα) (he hα) ct query (hph_in hα)
      (hdec hα) row col (hlen c) (hmask c)

/-- Partitioned `α`-chunk packed BFV PSI evaluator returning a materialized `Vector` of `α`
ciphertexts, keeping per-chunk multiplicative depth fixed by `(k, r)` independent of `α`. -/
@[expose] def slotPSIPartitionedBFV {m t q α : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ : ℕ) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (k r : ℕ) (masks : Fin α → Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (chunks : Fin α → Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (ct : Ciphertext (2 ^ m) q) : Vector (Ciphertext (2 ^ m) q) α :=
  Vector.ofFn fun c => slotPSIBFV hm ζ hprim b ℓ rlk k r (masks c) (chunks c) ct

/-- **Partitioned `α`-chunk packed BFV PSI membership equivalence**: some chunk decrypts to `0` at
`(row, col)` if and only if the queried element appears in some sender chunk at `(row, col)`. -/
theorem bfv_batchEquiv_decrypt_slotPSIPartitioned_exists_zero_iff {m t q α : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ B_ksk B_s B_in k r : ℕ)
    (masks : Fin α → Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (chunks : Fin α → Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (hq_decomp : α ≠ 0 → k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ (2 ^ m))
    (hs : α ≠ 0 → k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey (2 ^ m) q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrlk : α ≠ 0 → k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) →
      IsKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_rlk)
    (he : α ≠ 0 → k ≠ 0 ∧ r ≠ 0 ∧ (2 < k ∨ 1 < r) → ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (query : Negacyclic (ZMod t) (2 ^ m))
    (hph_in : α ≠ 0 → 1 < k * r → ∃ v_in : Negacyclic ℤ (2 ^ m),
      BFV.PhaseRel t (castPoly s) ct (BFV.plainLift query) v_in ∧
      ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_in)
    (hdec : α ≠ 0 → 2 * (t * slotPolyEvalBFVNoise (2 ^ m) t q b ℓ B_ksk B_s (t / 2) B_in k r +
      (q % t) * (t - 1)) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2))
    (hlen : ∀ c, (chunks c row col).length < k * r) (hmask : ∀ c, masks c row col ≠ 0) :
    (∃ c : Fin α, batchEquiv hm ζ hprim
      (BFV.decrypt t (castPoly s)
        ((slotPSIPartitionedBFV hm ζ hprim b ℓ rlk k r masks chunks ct)[c.val]))
      row col = 0) ↔
      ∃ c : Fin α, batchEquiv hm ζ hprim query row col ∈ chunks c row col :=
  exists_congr fun c => by
    have hα : α ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt c.isLt)
    rw [slotPSIPartitionedBFV, Vector.getElem_ofFn]
    exact bfv_batchEquiv_decrypt_slotPSI_eq_zero_iff hm ζ hprim b ℓ B_ksk B_s B_in k r
      (masks c) (chunks c) (hq_decomp hα) s (hs hα) rlk e_rlk (hrlk hα) (he hα) ct query
      (hph_in hα) (hdec hα) row col (hlen c) (hmask c)

/-! ### 4. Closed Non-Vacuous and Boundary Witnesses -/

private def psiWitS : Negacyclic ℤ 4 := negacyclicX

private theorem psiWitS_bd (i : Fin 4) : |psiWitS.coeffs i| ≤ (1 : ℕ) := by
  simp only [psiWitS, negacyclicX, coeffs_negacyclicMonomial]
  split_ifs <;> simp

private theorem slotBSGSWith_two_two {α β : Type*} (add mul : α → α → α) (pmul : β → α → α)
    (zero one : α) (cs : ℕ → β) (x : α) :
    slotBSGSWith add mul pmul zero one 2 2 cs x =
      let x2 := mul x x
      add (add (add zero (pmul (cs 0) one)) (pmul (cs 1) x))
        (mul x2 (add (add zero (pmul (cs 2) one)) (pmul (cs 3) x))) := by
  simp only [slotBSGSWith, OfNat.ofNat_ne_zero, or_self, ↓reduceDIte,
    show (2 : ℕ) ≠ 1 by decide, Fin.foldl_succ_last, Fin.foldl_zero,
    powTableVec, Vector.getElem_push_eq,
    Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv, Nat.zero_mul, Nat.one_mul, Fin.val_last]
  rfl

-- Witness 1a: Closed 4-slot packed BGV PSI at `m = 2, t = 17, ζ = 2, q = 2 ^ 30, b = 1, ℓ = 30`,
-- `k = 2, r = 2`, `s = negacyclicX` (`s ^ 2 ≠ s`), nonzero mask `1`, nonzero error `1`, four
-- distinct non-empty sender bins (degrees up to `3`) and distinct nonzero masks, checking both
-- true matches (`= 0`) and exact nonzero masked residues on non-matches in the same ciphertext.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let q := 2 ^ 30
    let s : Negacyclic (ZMod q) 4 := castPoly psiWitS
    let rlk := kskEncrypt (d := 4) (q := q) (ℓ := 30) 1 s (s ^ 2)
      (fun _ => 1) (fun _ => (17 : ℤ) • (1 : Negacyclic ℤ 4))
    let masks : Fin 2 → Fin 2 → ZMod 17 := ![![5, 3], ![11, 6]]
    let bins : Fin 2 → Fin 2 → List (ZMod 17) := ![![[3, 7, 11], [1, 4]], ![[2, 5, 9], [8]]]
    let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let query := (batchEquiv (by decide : 1 ≤ 2) (2 : ZMod 17) hprim).symm ![![7, 6], ![2, 1]]
    let ct := BGV.encrypt 17 s 1 1 query
    let out := slotPSIBGV (by decide : 1 ≤ 2) (2 : ZMod 17) hprim 1 30 rlk 2 2 masks bins ct
    s ^ 2 ≠ s ∧
    batchEquiv (by decide : 1 ≤ 2) (2 : ZMod 17) hprim (BGV.decrypt 17 s out)
      0 (0 : Fin 2) = 0 ∧
    batchEquiv (by decide : 1 ≤ 2) (2 : ZMod 17) hprim (BGV.decrypt 17 s out)
      0 (1 : Fin 2) = 13 ∧
    batchEquiv (by decide : 1 ≤ 2) (2 : ZMod 17) hprim (BGV.decrypt 17 s out)
      1 (0 : Fin 2) = 0 ∧
    batchEquiv (by decide : 1 ≤ 2) (2 : ZMod 17) hprim (BGV.decrypt 17 s out)
      1 (1 : Fin 2) = 9 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let q := 2 ^ 30
  let s : Negacyclic (ZMod q) 4 := castPoly psiWitS
  let rlk := kskEncrypt (d := 4) (q := q) (ℓ := 30) 1 s (s ^ 2)
    (fun _ => 1) (fun _ => (17 : ℤ) • (1 : Negacyclic ℤ 4))
  let masks : Fin 2 → Fin 2 → ZMod 17 := ![![5, 3], ![11, 6]]
  let bins : Fin 2 → Fin 2 → List (ZMod 17) := ![![[3, 7, 11], [1, 4]], ![[2, 5, 9], [8]]]
  let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
  let query := (batchEquiv (by decide : 1 ≤ 2) (2 : ZMod 17) hprim).symm ![![7, 6], ![2, 1]]
  have hs_ne : s ^ 2 ≠ s := fun h => by
    have h0 := congrArg (fun p => p.coeffs 2) h
    have hsq : (s ^ 2).coeffs 2 = 1 := by
      rw [sq]
      change (castPoly (q := q) psiWitS * castPoly (q := q) psiWitS).coeffs 2 = 1
      rw [← map_mul, psiWitS, negacyclicX, ← negacyclicMonomial_add, mapPoly_negacyclicMonomial,
        coeffs_negacyclicMonomial]
      simp
    have h1 : s.coeffs 2 = 0 := by simp [s, psiWitS, negacyclicX, coeffs_negacyclicMonomial]
    rw [hsq, h1] at h0
    have : Fact (1 < q) := ⟨by norm_num [q]⟩
    exact one_ne_zero h0
  have hdec : 2 * slotPolyEvalBGVNoise 4 17 1 30 1 8 25 2 2 < q := by
    rw [slotPolyEvalBGVNoise, slotBSGSWith_two_two]
    norm_num [q]
  have hph_in : ∃ v_in : Negacyclic ℤ 4, (BGV.encrypt 17 s 1 1 query).phase s = castPoly v_in ∧
      castPoly (q := 17) v_in = query ∧ ∀ i : Fin 4, |v_in.coeffs i| ≤ 25 :=
    ⟨centerLiftPoly query + (17 : ℤ) • 1, BGV.phase_encrypt 17 s 1 1 query,
      by
        rw [map_add, castPoly_centerLiftPoly,
          show ((17 : ℤ) • (1 : Negacyclic ℤ 4)) = ((17 : ℕ) : ℤ) • 1 from rfl,
          castPoly_smul_self, add_zero],
      BGV.abs_encrypt_phase_le query Negacyclic.abs_one_coeffs_le⟩
  have heq (row col : Fin 2) := bgv_batchEquiv_decrypt_slotPSI_eq (by decide : 1 ≤ 2) (2 : ZMod 17)
    hprim 1 30 1 25 2 2 masks bins (fun _ => le_rfl) s rlk (fun _ => 1)
    (fun _ => isKSK_kskEncrypt _ _ _ _ _) (fun _ _ => Negacyclic.abs_one_coeffs_le) _ query
    (fun _ => hph_in) hdec row col (by fin_cases row <;> fin_cases col <;> decide)
  refine ⟨hs_ne, ?_, ?_, ?_, ?_⟩
  · rw [heq 0 0, RingEquiv.apply_symm_apply, ← sum_psiBinCoeffs_eq_eval _ _ 4 (by decide)]
    decide
  · rw [heq 0 1, RingEquiv.apply_symm_apply, ← sum_psiBinCoeffs_eq_eval _ _ 4 (by decide)]
    decide
  · rw [heq 1 0, RingEquiv.apply_symm_apply, ← sum_psiBinCoeffs_eq_eval _ _ 4 (by decide)]
    decide
  · rw [heq 1 1, RingEquiv.apply_symm_apply, ← sum_psiBinCoeffs_eq_eval _ _ 4 (by decide)]
    decide

private theorem psiWit_mulN_le {B₁ B₂ : ℕ} (h₁ : B₁ ≤ 3000) (h₂ : B₂ ≤ 3000) :
    BFV.mulNoise 4 17 (2 ^ 42) 1 42 1 1 B₁ B₂ ≤ 268 * (B₁ + B₂) + 2228 := by
  have hprod : ((17 : ℚ) / (2 ^ 42 : ℕ)) * ((4 : ℚ) * (B₁ : ℚ) * (B₂ : ℚ)) ≤ 1 := by
    have h1q : (B₁ : ℚ) ≤ 3000 := by exact_mod_cast h₁
    have h2q : (B₂ : ℚ) ≤ 3000 := by exact_mod_cast h₂
    have hB : (4 : ℚ) * (B₁ : ℚ) * (B₂ : ℚ) ≤ 36000000 := by nlinarith
    have h0 : (0 : ℚ) ≤ 17 / (2 ^ 42 : ℕ) := by positivity
    calc ((17 : ℚ) / (2 ^ 42 : ℕ)) * ((4 : ℚ) * (B₁ : ℚ) * (B₂ : ℚ))
        ≤ ((17 : ℚ) / (2 ^ 42 : ℕ)) * 36000000 := mul_le_mul_of_nonneg_left hB h0
      _ ≤ 1 := by norm_num
  have htnb : BFV.tensorNoiseBound 4 17 (2 ^ 42) 1 B₁ B₂ ≤ (268 * (B₁ + B₂) + 2060 : ℕ) := by
    dsimp only [BFV.tensorNoiseBound, BFV.scaledProdNoiseBound]
    rw [show (2 ^ 42 : ℕ) % 17 = 4 by norm_num]
    cast_linarith
  have hfl := Nat.floor_le_of_le htnb
  dsimp only [BFV.mulNoise]
  omega

-- Witness 1b: Closed `α = 2` partitioned packed BFV PSI at `m = 2, t = 17, q = 2 ^ 42`
-- (`q % 17 = 4 ≠ 0`, activating BFV's remainder-wrap term!), verifying chunk-1 match at `(0, 0)`,
-- double miss at `(0, 1)`, and chunk-0 match at `(1, 0)`.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let q := 2 ^ 42
    let s : Negacyclic (ZMod q) 4 := castPoly psiWitS
    let rlk := kskEncrypt (d := 4) (q := q) (ℓ := 42) 1 s (s ^ 2) (fun _ => 1) (fun _ => 1)
    let masks : Fin 2 → Fin 2 → Fin 2 → ZMod 17 :=
      ![![![5, 3], ![2, 7]], ![![11, 6], ![4, 9]]]
    let chunks : Fin 2 → Fin 2 → Fin 2 → List (ZMod 17) :=
      ![![![[3, 4], [1, 5]], ![[7, 8], [2, 9]]],
        ![![[7, 10], [8, 12]], ![[1, 6], [3, 4]]]]
    let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let query :=
      (batchEquiv (by decide : 1 ≤ 2) (2 : ZMod 17) hprim).symm ![![7, 6], ![7, 1]]
    let ct := BFV.encrypt 17 s 1 1 query
    let out := slotPSIPartitionedBFV (by decide : 1 ≤ 2) (2 : ZMod 17) hprim 1 42 rlk 2 2
      masks chunks ct
    q % 17 = 4 ∧
    (∃ c : Fin 2, batchEquiv (by decide : 1 ≤ 2) (2 : ZMod 17) hprim
      (BFV.decrypt 17 s (out[c.val])) 0 (0 : Fin 2) = 0) ∧
    (¬ ∃ c : Fin 2, batchEquiv (by decide : 1 ≤ 2) (2 : ZMod 17) hprim
      (BFV.decrypt 17 s (out[c.val])) 0 (1 : Fin 2) = 0) ∧
    (∃ c : Fin 2, batchEquiv (by decide : 1 ≤ 2) (2 : ZMod 17) hprim
      (BFV.decrypt 17 s (out[c.val])) 1 (0 : Fin 2) = 0) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let q := 2 ^ 42
  let s : Negacyclic (ZMod q) 4 := castPoly psiWitS
  let rlk := kskEncrypt (d := 4) (q := q) (ℓ := 42) 1 s (s ^ 2) (fun _ => 1) (fun _ => 1)
  let masks : Fin 2 → Fin 2 → Fin 2 → ZMod 17 :=
    ![![![5, 3], ![2, 7]], ![![11, 6], ![4, 9]]]
  let chunks : Fin 2 → Fin 2 → Fin 2 → List (ZMod 17) :=
    ![![![[3, 4], [1, 5]], ![[7, 8], [2, 9]]],
      ![![[7, 10], [8, 12]], ![[1, 6], [3, 4]]]]
  let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
  let query :=
    (batchEquiv (by decide : 1 ≤ 2) (2 : ZMod 17) hprim).symm ![![7, 6], ![7, 1]]
  have hdec : 2 * (17 * slotPolyEvalBFVNoise 4 17 q 1 42 1 1 8 1 2 2 + (q % 17) * 16) < q := by
    have hrem : q % 17 = 4 := by norm_num [q]
    have hb2 : BFV.mulNoise 4 17 q 1 42 1 1 1 1 ≤ 2764 :=
      (psiWit_mulN_le (by omega) (by omega)).trans (by omega)
    have htop : BFV.mulNoise 4 17 q 1 42 1 1 (BFV.mulNoise 4 17 q 1 42 1 1 1 1) 296 ≤ 822308 :=
      (psiWit_mulN_le (hb2.trans (by omega)) (by omega)).trans (by omega)
    rw [slotPolyEvalBFVNoise, slotBSGSWith_two_two, hrem]
    have hq_val : q = 4398046511104 := by norm_num [q]
    have h296 : 0 + 4 * 8 * (0 + 4) + 4 + 4 * 8 * (1 + 4) + 4 = 296 := rfl
    dsimp only
    rw [h296]
    omega
  have hiff (row col : Fin 2) := bfv_batchEquiv_decrypt_slotPSIPartitioned_exists_zero_iff
    (by decide : 1 ≤ 2) (2 : ZMod 17) hprim 1 42 1 1 1 2 2 masks chunks
    (fun _ _ => le_rfl) psiWitS (fun _ _ => psiWitS_bd) rlk (fun _ => 1)
    (fun _ _ => isKSK_kskEncrypt _ _ _ _ _) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
    _ query (fun _ _ => ⟨1, BFV.phase_encrypt 17 s 1 1 query, Negacyclic.abs_one_coeffs_le⟩)
    (fun _ => hdec) row col (fun c => by fin_cases c <;> fin_cases row <;> fin_cases col <;> decide)
    (fun c => by fin_cases c <;> fin_cases row <;> fin_cases col <;> decide)
  refine ⟨by norm_num [q], ?_, ?_, ?_⟩
  · rw [hiff 0 0, RingEquiv.apply_symm_apply]
    exact ⟨1, by decide⟩
  · rw [hiff 0 1, RingEquiv.apply_symm_apply]
    rintro ⟨c, hc⟩
    fin_cases c <;> exact absurd hc (by decide)
  · rw [hiff 1 0, RingEquiv.apply_symm_apply]
    exact ⟨0, by decide⟩

-- Witness 2: Closed zero-binder degenerate witness (`bin = []` empty bin, `r_giant = 0`, `α = 0`,
-- and `q = 0` boundaries), invoking `slotPolyEvalBGV_phase_and_noise_le`,
-- `slotPolyEvalBFV_phase_and_noise_le`, and both `α = 0` partitioned PSI theorems directly.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let rlk : KeySwitchKey 4 0 0 := ⟨Fin.elim0⟩
    let ct : Ciphertext 4 0 := 0
    (¬ (psiBinPoly (1 : ZMod 17) []).eval 5 = 0) ∧
    (∃ v : Negacyclic ℤ 4,
      (slotPolyEvalBGV 0 0 rlk 2 0 (fun _ => 0) ct).phase 0 = castPoly v ∧
      castPoly (q := 17) v = 0 ∧ ∀ i : Fin 4, |v.coeffs i| ≤ 0) ∧
    (∃ v : Negacyclic ℤ 4,
      BFV.PhaseRel 17 (castPoly (0 : Negacyclic ℤ 4))
        (slotPolyEvalBFV 17 0 0 rlk 2 0 (fun _ => 0) ct)
        (BFV.plainLift (0 : Negacyclic (ZMod 17) 4)) v ∧
      ∀ i : Fin 4, |v.coeffs i| ≤ 0) ∧
    ((∃ c : Fin 0, batchEquiv (by decide : 1 ≤ 2) (2 : ZMod 17) hprim
      (BGV.decrypt 17 0 ((slotPSIPartitionedBGV (α := 0) (by decide : 1 ≤ 2) (2 : ZMod 17) hprim
        0 0 rlk 2 0 Fin.elim0 Fin.elim0 ct)[c.val])) 0 (0 : Fin 2) = 0) ↔
      ∃ c : Fin 0, (0 : ZMod 17) ∈
        (Fin.elim0 c : Fin 2 → Fin (2 ^ 2 / 2) → List (ZMod 17)) 0 (0 : Fin 2)) ∧
    ((∃ c : Fin 0, batchEquiv (by decide : 1 ≤ 2) (2 : ZMod 17) hprim
      (BFV.decrypt 17 (castPoly (0 : Negacyclic ℤ 4))
        ((slotPSIPartitionedBFV (α := 0) (by decide : 1 ≤ 2) (2 : ZMod 17) hprim
          0 0 rlk 2 0 Fin.elim0 Fin.elim0 ct)[c.val])) 0 (0 : Fin 2) = 0) ↔
      ∃ c : Fin 0,
        (0 : ZMod 17) ∈
          (Fin.elim0 c : Fin 2 → Fin (2 ^ 2 / 2) → List (ZMod 17)) 0 (0 : Fin 2)) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
  let rlk : KeySwitchKey 4 0 0 := ⟨Fin.elim0⟩
  have hbgv := slotPolyEvalBGV_phase_and_noise_le (d := 4) (t := 17) (q := 0)
    0 0 0 0 0 2 0 (fun _ => 0) (fun _ _ _ => by simp) (fun h => absurd rfl h.2.1)
    (fun h => absurd rfl h.2.1) 0 rlk Fin.elim0 (fun h => absurd rfl h.2.1)
    (fun h => absurd rfl h.2.1) 0 0 (fun h => absurd h (by omega))
  have hbfv := slotPolyEvalBFV_phase_and_noise_le (d := 4) (t := 17) (q := 0)
    0 0 0 0 0 0 2 0 (fun _ => 0) (fun _ _ _ => by simp) (fun h => absurd rfl h.2.1)
    (fun h => absurd rfl h.2.1) 0 (fun h => absurd rfl h.2.1) rlk Fin.elim0
    (fun h => absurd rfl h.2.1) (fun h => absurd rfl h.2.1) 0 0 (fun h => absurd h (by omega))
  have hp_bgv := bgv_batchEquiv_decrypt_slotPSIPartitioned_exists_zero_iff (α := 0) (m := 2)
    (t := 17) (q := 0) (by decide) (2 : ZMod 17) hprim 0 0 0 0 2 0 Fin.elim0 Fin.elim0
    (fun h => absurd rfl h) 0 rlk Fin.elim0 (fun h => absurd rfl h) (fun h => absurd rfl h) 0 0
    (fun h => absurd rfl h) (fun h => absurd rfl h) 0 (0 : Fin 2)
    (fun c => c.elim0) (fun c => c.elim0)
  have hp_bfv := bfv_batchEquiv_decrypt_slotPSIPartitioned_exists_zero_iff (α := 0) (m := 2)
    (t := 17) (q := 0) (by decide) (2 : ZMod 17) hprim 0 0 0 0 0 2 0 Fin.elim0 Fin.elim0
    (fun h => absurd rfl h) 0 (fun h => absurd rfl h) rlk Fin.elim0 (fun h => absurd rfl h)
    (fun h => absurd rfl h) 0 0 (fun h => absurd rfl h) (fun h => absurd rfl h) 0 (0 : Fin 2)
    (fun c => c.elim0) (fun c => c.elim0)
  have hbgv' : ∃ v : Negacyclic ℤ 4,
      (slotPolyEvalBGV 0 0 rlk 2 0 (fun _ => 0) 0).phase 0 = castPoly v ∧
      castPoly (q := 17) v = 0 ∧ ∀ i : Fin 4, |v.coeffs i| ≤ 0 := by
    simpa [slotPolyEvalBGVNoise, slotBSGSWith] using hbgv
  have hbfv' : ∃ v : Negacyclic ℤ 4,
      BFV.PhaseRel 17 (castPoly (0 : Negacyclic ℤ 4))
        (slotPolyEvalBFV 17 0 0 rlk 2 0 (fun _ => 0) 0)
        (BFV.plainLift (0 : Negacyclic (ZMod 17) 4)) v ∧ ∀ i : Fin 4, |v.coeffs i| ≤ 0 := by
    simpa [slotPolyEvalBFVNoise, slotBSGSWith] using hbfv
  exact ⟨by rw [eval_psiBinPoly_eq_zero_iff (by decide)]; simp,
    hbgv', hbfv',
    by simpa only [map_zero, Pi.zero_apply] using hp_bgv,
    by simpa only [map_zero, Pi.zero_apply] using hp_bfv⟩

end Cslib.Crypto.RLWE.SlotBatching
