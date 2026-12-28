/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Parameterized.OracleProtocol
import CslibFrontier.Computability.Complexity.Parameterized.VertexCoverPacking
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Init
import Mathlib.Tactic.NormNum

/-!
# Parameterized Oracle Protocol and Vertex Cover Packing Concrete Witnesses

Consolidated concrete oracle-protocol and vertex-cover / independent-set packing witnesses.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.Parameterized.OracleProtocol

open Cslib Cslib.Complexity Cslib.Complexity.OracleProtocol Turing.MultiTapeTM

/-- Concrete 2-round adaptive oracle communication protocol: Player 1 sends `b.headD false`, reads
the oracle's reply `[r₁]`, sends `r₁`, and outputs `(r₂ == b.getLastD false)`. Checks `exec`,
`reconstructHist`, `verifyTranscript`, and `exec_of_verifyTranscript` on a concrete run. -/
example :
    let step : List Bool × List (List Bool) → Bool ⊕ Bool := fun (b, hist) =>
      match hist with
      | [] => Sum.inr (b.headD false)
      | [r₁] => Sum.inr (r₁.headD false)
      | [_, r₂] => Sum.inl (r₂.headD false == b.getLastD false)
      | _ => Sum.inl false
    let oracle : List Bool → List Bool := fun msgs => [!msgs.getLastD false]
    let st := exec step oracle [true, true] 3
    st = ⟨[true, false], [[false], [true]], some true⟩ ∧
      st.hist = reconstructHist oracle st.msgs ∧
      verifyTranscript step [true, true] [true, false] [[false], [true]] true = true ∧
      verifyTranscript step [true, false] [true, false] [[false], [true]] false = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Concrete instantiation of `IsOracleProtocol.of_polyTime_compression` (leading-bit language over
`List Bool` compressed to a 1-bit string) and `exists_poly_packing_threshold` (cubic packing
`d = 3` strictly beating exponent `e = 5 / 2`). -/
example :
    (∃ step oracle,
      IsOracleProtocol encBits {w : List Bool | w.headD false = true}
        step oracle (fun _ => 1)) ∧
      ∃ r : ℕ → ℕ, PolynomiallyBounded r ∧ (∀ n, 1 ≤ r n) ∧
        ∀ n m : ℕ,
          (m : ℝ) ≤ 4 * ((2 * r n * (n + 1) ^ 2 + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) →
            m < (r n) ^ 3 := by
  have hget : (fun w : List Bool => [w.headD false]) =
      (fun b : Bool => [b]) ∘ fun w : List Bool => w.getD 0 false :=
    funext fun w => by cases w <;> rfl
  have hcomp : ComputableInPolyTime (fun w : List Bool => [w.headD false]) encBits encBits :=
    hget ▸ (ComputableInPolyTime.of_eq (f := fun b : Bool => [b])
      (encIn := encBool) (encOut := encBits) fun _ => rfl).comp
      (ComputableInPolyTime.bitsGetDWithInput ComputableInPolyTime.id'
        (ComputableInPolyTime.const 0) false)
  refine ⟨IsOracleProtocol.of_polyTime_compression (Z := {[true]}) hcomp
    (fun w => by cases w with | nil => simp | cons b _ => cases b <;> simp) (fun _ => le_rfl),
    exists_poly_packing_threshold (by decide : 1 ≤ 3) (by norm_num : ((5 : ℝ) / 2) < (3 : ℕ))
      4 2 2⟩

/-- Concrete non-integer real-exponent witness (`d = 3 / 2`, `e = 4 / 3`,
`t ^ (2 / 3 + 1 / (t + 1))` cost): instantiates `eventually_rpow_inv_add_of_tendsto_zero`,
`exists_poly_real_packing_threshold`, `mem_coNPPoly_of_expOracleProtocol_realPacking`, and
`mem_coNPPoly_of_expCompression_realPacking` for a non-`NP`-hard language without any `hκPoly`
assumption. -/
example :
    (∃ t : ℕ → ℕ, PolynomiallyBounded t ∧ (∀ n, 1 ≤ t n) ∧
      ∀ n m k : ℕ, (m : ℝ) ≤ 2 * ((k : ℝ) + 1) ^ ((4 : ℝ) / 3) →
        (k : ℝ) ≤ ((t n : ℝ) ^ (1 / ((3 : ℝ) / 2) + (1 : ℝ) / ((t n : ℝ) + 1))) *
          ((n + 1 : ℕ) : ℝ) → m < t n) ∧
    ({w : List Bool | w.headD false = true} ∈ coNPPoly encBits) ∧
    ({w : List Bool | w.headD false = true} ∈ coNPPoly encBits) := by
  let L : Set (List Bool) := {w | w.headD false = true}
  let f : ℕ → ℝ := fun t => (t : ℝ) ^ (1 / ((3 : ℝ) / 2) + (1 : ℝ) / ((t : ℝ) + 1))
  have hf : ∀ ε > 0, ∀ᶠ t : ℕ in Filter.atTop, f t ≤ (t : ℝ) ^ (1 / ((3 : ℝ) / 2) + ε) :=
    eventually_rpow_inv_add_of_tendsto_zero tendsto_one_div_add_atTop_nhds_zero_nat
      (Filter.Eventually.of_forall fun _ => le_rfl)
  have hhead : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool :=
    (funext fun w => by cases w <;> rfl : (fun w : List Bool => w.headD false) =
      fun w => w.getD 0 false) ▸
      ComputableInPolyTime.bitsGetDWithInput ComputableInPolyTime.id'
        (ComputableInPolyTime.const 0) false
  have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hP : ComputableInPolyTime (fun l : List (List Bool) => [l.any fun w => w.headD false])
      (encList encBits) encBits :=
    hsing.comp (ComputableInPolyTime.anyWithInput ComputableInPolyTime.id'
      (hhead.comp (ComputableInPolyTime.snd _ _)))
  have hOR : ∀ l : List (List Bool), l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, (fun _ => true) (a, b) = true) →
      ([l.any fun w => w.headD false] ∈ L ↔ ∃ a ∈ l, a ∈ L) := fun _ _ _ => by simp [L]
  have hparam : ∀ n (l : List (List Bool)), l ≠ [] → (∀ a ∈ l, (encBits a).length ≤ n) →
      (∀ a ∈ l, ∀ b ∈ l, (fun _ => true) (a, b) = true) →
      ((1 : ℕ) : ℝ) ≤ f l.length * ((n + 1 : ℕ) : ℝ) := fun n l hl _ _ => by
    have hlen : (1 : ℝ) ≤ (l.length : ℝ) := by exact_mod_cast List.length_pos_iff.2 hl
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    simpa using mul_le_mul (Real.one_le_rpow hlen (by positivity)) hn1 zero_le_one (by positivity)
  have hker : IsKernelization encBits (fun _ => 1) L (fun w => [w.headD false]) (fun _ => 1) :=
    ⟨hsing.comp hhead, fun w => by
        cases w with
        | nil => simp [L]
        | cons b _ => cases b <;> simp [L],
      fun _ => le_rfl, fun _ => le_rfl⟩
  have hbound : ∀ k : ℕ, ((1 : ℕ) : ℝ) ≤ 1 * ((k : ℝ) + 1) ^ ((4 : ℝ) / 3) := fun k => by
    simpa using Real.one_le_rpow
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ (k : ℝ) + 1) (by norm_num)
  have hcomp : HasExpCompression encBits (fun _ => 1) L ((4 : ℝ) / 3) :=
    ⟨L, fun w => [w.headD false], fun _ => 1, 1, hker.isCompression, hbound⟩
  have hprot : HasExpOracleProtocol encBits (fun _ => 1) L ((4 : ℝ) / 3) :=
    HasExpKernel.hasExpOracleProtocol ⟨fun w => [w.headD false], fun _ => 1, 1, hker, hbound⟩
  refine ⟨exists_poly_real_packing_threshold (by norm_num) (by norm_num) hf
      (show PolynomiallyBounded fun n => n + 1 by fun_prop) 2,
    mem_coNPPoly_of_expOracleProtocol_realPacking Decoder.bits (by norm_num) (by norm_num)
      (isPolyEquivalence_const_true encBits) hP hOR hf (by fun_prop) hparam hprot,
    mem_coNPPoly_of_expCompression_realPacking Decoder.bits (by norm_num) (by norm_num)
      (isPolyEquivalence_const_true encBits) hP hOR hf (by fun_prop) hparam hcomp⟩

/-- Instantiation check for the `NP`-hard real-exponent packing collapse corollaries
(`NP ⊆ coNP/poly` and `PH = Σ₃`) for both oracle protocols and compressions. -/
example {α β γ : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    {κ : β → ℕ} {d e : ℝ} (hd : 0 < d) (he : e < d) (hA : NPHard enc A)
    {r : α × α → Bool} (hr : IsPolyEquivalence enc r)
    {P : List α → β} (hP : ComputableInPolyTime P (encList enc) encB)
    (hOR : ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      (P l ∈ B ↔ ∃ a ∈ l, a ∈ A))
    {f : ℕ → ℝ} (hf : ∀ ε > 0, ∀ᶠ t : ℕ in Filter.atTop, f t ≤ (t : ℝ) ^ (1 / d + ε))
    {p : ℕ → ℕ} (hp : PolynomiallyBounded p)
    (hparam : ∀ n (l : List α), l ≠ [] → (∀ a ∈ l, (enc a).length ≤ n) →
      (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) → (κ (P l) : ℝ) ≤ f l.length * (p n : ℝ))
    (hProt : HasExpOracleProtocol encB κ B e) (hComp : HasExpCompression encB κ B e)
    (encC : γ ↪ List Bool) :
    (NP encC ⊆ coNPPoly encC ∧ PH encC = SigmaP 3 encC) ∧
    (NP encC ⊆ coNPPoly encC ∧ PH encC = SigmaP 3 encC) :=
  ⟨⟨NP_subset_coNPPoly_of_expOracleProtocol_realPacking hd he hA hr hP hOR hf hp hparam hProt encC,
    PH_eq_SigmaP_three_of_expOracleProtocol_realPacking hd he hA hr hP hOR hf hp hparam hProt encC⟩,
   ⟨NP_subset_coNPPoly_of_expCompression_realPacking hd he hA hr hP hOR hf hp hparam hComp encC,
    PH_eq_SigmaP_three_of_expCompression_realPacking hd he hA hr hP hOR hf hp hparam hComp encC⟩⟩

end CslibFrontierTests.Computability.Complexity.Parameterized.OracleProtocol

namespace CslibFrontierTests.Computability.Complexity.Parameterized.VertexCoverPacking

open Cslib.Complexity Turing.MultiTapeTM

/-- Complete graph `K₃` with independent-set target `2`: a concrete NO-instance on `3` vertices. -/
def k3No : IndependentSetInstance :=
  ⟨⟨[0, 1, 2], [(0, 1), (1, 2), (0, 2)]⟩, 2⟩

/-- Path graph `P₃` (`0 - 1 - 2`) with independent-set target `2`: a concrete YES-instance on `3`
vertices (`{0, 2}` is independent), `indepSetEquiv`-equivalent to `k3No`. -/
def p3Yes : IndependentSetInstance :=
  ⟨⟨[0, 1, 2], [(0, 1), (1, 2)]⟩, 2⟩

/-- Concrete nontrivial 4-instance (`2 × 2` grid) positive and negative packing tests into both
`IndependentSet` and `VertexCover`: `[k3No, k3No, p3Yes, k3No]` packs into a YES instance, whereas
`[k3No, k3No, k3No, k3No]` packs into a NO instance. -/
example :
    indepSetEquiv (k3No, p3Yes) = true ∧
    packIndependentSet [k3No, k3No, p3Yes, k3No] ∈ IndependentSet ∧
    packVertexCover [k3No, k3No, p3Yes, k3No] ∈ VertexCover ∧
    packVertexCover [k3No, k3No, k3No, k3No] ∉ VertexCover := by
  have hk3 : k3No ∉ IndependentSet := by
    rw [mem_IndependentSet_iff]
    rintro ⟨S, hSV, hInd, hcard⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 (show 1 < S.card from hcard.symm ▸ by decide)
    have hu' : u = 0 ∨ u = 1 ∨ u = 2 := by simpa [k3No] using hSV u hu
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by simpa [k3No] using hSV v hv
    have hadj : k3No.graph.toSimpleGraph.Adj u v := by
      rw [Graph.toSimpleGraph_adj]
      rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;> simp_all [k3No]
    exact hInd hu hv huv hadj
  have hp3 : p3Yes ∈ IndependentSet := by
    rw [mem_IndependentSet_iff]
    refine ⟨{0, 2}, fun v hv => by simp [p3Yes] at hv ⊢; omega, fun u hu v hv huv => ?_, by decide⟩
    dsimp only; rw [Graph.toSimpleGraph_adj]
    have hu' : u = 0 ∨ u = 2 := by simpa using hu
    have hv' : v = 0 ∨ v = 2 := by simpa using hv
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> simp_all [p3Yes]
  have heq : indepSetEquiv (k3No, p3Yes) = true := indepSetEquiv_eq_true_iff.2 (by decide)
  have heq_kk : indepSetEquiv (k3No, k3No) = true := indepSetEquiv_eq_true_iff.2 (by decide)
  have heq_pp : indepSetEquiv (p3Yes, p3Yes) = true := indepSetEquiv_eq_true_iff.2 (by decide)
  have heq_pk : indepSetEquiv (p3Yes, k3No) = true := indepSetEquiv_eq_true_iff.2 (by decide)
  have hrelYes : ∀ x ∈ [k3No, k3No, p3Yes, k3No], ∀ y ∈ [k3No, k3No, p3Yes, k3No],
      indepSetEquiv (x, y) = true := by
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      assumption
  have hrelNo : ∀ x ∈ [k3No, k3No, k3No, k3No], ∀ y ∈ [k3No, k3No, k3No, k3No],
      indepSetEquiv (x, y) = true := by
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      exact heq_kk
  refine ⟨heq, ?_, ?_, ?_⟩
  · exact (packIndependentSet_mem_iff (by simp) hrelYes).2 ⟨p3Yes, by simp, hp3⟩
  · exact (packVertexCover_mem_iff (by simp) hrelYes).2 ⟨p3Yes, by simp, hp3⟩
  · rw [packVertexCover_mem_iff (by simp) hrelNo]
    rintro ⟨x, hx, hxI⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact hk3 hxI

/-- Concrete instantiation of the matching `O(|V| ^ 2)` compression/oracle-protocol upper bounds,
the `O(k ^ 6)` Buss kernel witness, and the contrapositive `O(|V| ^ (3/2))` and `O(k ^ (3/2))`
sparsification/kernelization impossibility under `¬ coNP ⊆ NP/poly`. -/
example (hsep : ¬ coNP encBits ⊆ NPPoly encBits) :
    HasExpCompression encVertexCoverInstance (fun x => x.graph.distinctVertices.length)
      VertexCover 2 ∧
    HasExpOracleProtocol encVertexCoverInstance (fun x => x.graph.distinctVertices.length)
      VertexCover 2 ∧
    HasExpKernel encVertexCoverInstance (fun x => x.k) VertexCover 6 ∧
    ¬ HasExpCompression encVertexCoverInstance (fun x => x.graph.distinctVertices.length)
      VertexCover (3 / 2) ∧
    ¬ HasExpOracleProtocol encVertexCoverInstance (fun x => x.k) VertexCover (3 / 2) ∧
    ¬ HasExpKernel encVertexCoverInstance (fun x => x.k) VertexCover (3 / 2) :=
  ⟨VertexCover_hasExpCompression_two, VertexCover_hasExpOracleProtocol_two,
    VertexCover_hasExpKernel_six,
    fun h => hsep (coNP_subset_NPPoly_of_expCompression_VertexCover_vertices (by norm_num) h _),
    fun h => hsep (coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_param (by norm_num) h _),
    fun h => hsep (coNP_subset_NPPoly_of_expKernel_VertexCover_param (by norm_num) h _)⟩

/-- Cross-module definitional unfolding checks for `indepSetEquiv`, `QuadraticPack.ceilRoot`,
`packIndependentSet`, and `packVertexCover` without `import all`. -/
example :
    let x₁ : IndependentSetInstance := ⟨⟨[0], []⟩, 1⟩
    indepSetEquiv (k3No, p3Yes) = true ∧
    QuadraticPack.ceilRoot 2 4 = 2 ∧
    (packIndependentSet [x₁, x₁, x₁, x₁]).graph.vertices = [0, 1, 2, 3] ∧
    (packIndependentSet [x₁, x₁, x₁, x₁]).graph.edges =
      [(0, 0), (0, 1), (1, 0), (1, 1), (2, 2), (2, 3), (3, 2), (3, 3)] ∧
    (packVertexCover [x₁, x₁, x₁, x₁]).k = 2 :=
  ⟨rfl, rfl, rfl, rfl, by decide⟩

end CslibFrontierTests.Computability.Complexity.Parameterized.VertexCoverPacking
