/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.DualMode
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp

/-!
# Internal Sampling-Bridge Combinators for PVW08 OT

Private Layer-A `sampleExp` / `sampleNonzeroExp`-to-uniform `CloseTo` bind combinators, CRS
canonicality helpers, and dyadic budget arithmetic shared by
`UCObliviousTransfer.Sampling.Protocol` and `UCObliviousTransfer.Sampling.Simulator`. Never
re-exported publicly by `UCObliviousTransfer.Sampling`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PVWOTInternal

open Cslib.Crypto Probability
open scoped ENNReal NNReal

/-- Add two `ℝ≥0∞`-coerced dyadic error terms sharing the denominator `2 ^ κ`. -/
theorem coe_div_two_pow_add (a b : ℝ≥0) (κ : ℕ) :
    (((a / 2 ^ κ : ℝ≥0) : ℝ≥0∞)) + (((b / 2 ^ κ : ℝ≥0) : ℝ≥0∞)) =
      ((((a + b) / 2 ^ κ : ℝ≥0) : ℝ≥0∞)) := by
  rw [← ENNReal.coe_add, ← add_div]

/-- Replace one `F.sampleExp κ desc` draw by a uniform `ZMod (F.order desc)` draw across
`ε`-close continuations, incurring `1 / 2 ^ κ` statistical distance. -/
theorem closeTo_sampleExp_bind {α : Type} (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) {ε : ℝ≥0∞} (f g : ZMod (F.order desc) → PMF α)
    (hf : ∀ r, CloseTo (f r) (g r) ε) :
    CloseTo ((F.sampleExp κ desc).eval.bind fun r => f (r : ZMod (F.order desc)))
      ((PMF.uniformOfFintype (ZMod (F.order desc))).bind g)
      ((((1 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + ε) := by
  have hL : ((F.sampleExp κ desc).eval.bind fun r => f (r : ZMod (F.order desc))) =
      ((F.sampleExp κ desc).eval.map (Nat.cast : ℕ → ZMod (F.order desc))).bind f := by
    rw [PMF.bind_map]
    rfl
  rw [hL]
  exact (F.closeTo_uniform_sampleExp κ desc).symm.bind fun r _ => hf r

private theorem closeTo_bind2_of_one {α β γ : Type} {n : ℕ} (p : PMF β) (q : PMF γ)
    (u : β → ZMod n) (v : γ → ZMod n) (κ : ℕ)
    (hone : ∀ {δ : ℝ≥0∞} (f g : ZMod n → PMF α), (∀ r, CloseTo (f r) (g r) δ) →
      CloseTo (p.bind fun r => f (u r)) (q.bind fun r => g (v r))
        ((((1 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + δ))
    {ε : ℝ≥0∞} (f g : ZMod n → ZMod n → PMF α) (hf : ∀ r₁ r₂, CloseTo (f r₁ r₂) (g r₁ r₂) ε) :
    CloseTo (p.bind fun r₁ => p.bind fun r₂ => f (u r₁) (u r₂))
      (q.bind fun r₁ => q.bind fun r₂ => g (v r₁) (v r₂))
      ((((2 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + ε) := by
  have h2 : (((2 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) =
      (((1 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + (((1 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
    rw [coe_div_two_pow_add, one_add_one_eq_two]
  rw [h2, add_assoc]
  exact hone _ _ fun r₁ => hone (f r₁) (g r₁) (hf r₁)

/-- Replace two independent `F.sampleExp κ desc` draws by uniform `ZMod (F.order desc)` draws
across `ε`-close continuations, incurring `2 / 2 ^ κ` statistical distance. -/
theorem closeTo_sampleExp_bind2 {α : Type} (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) {ε : ℝ≥0∞} (f g : ZMod (F.order desc) → ZMod (F.order desc) → PMF α)
    (hf : ∀ r₁ r₂, CloseTo (f r₁ r₂) (g r₁ r₂) ε) :
    CloseTo
      ((F.sampleExp κ desc).eval.bind fun r₁ =>
        (F.sampleExp κ desc).eval.bind fun r₂ =>
          f (r₁ : ZMod (F.order desc)) (r₂ : ZMod (F.order desc)))
      ((PMF.uniformOfFintype (ZMod (F.order desc))).bind fun r₁ =>
        (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun r₂ => g r₁ r₂)
      ((((2 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + ε) :=
  closeTo_bind2_of_one _ _ _ id κ (fun f' g' => closeTo_sampleExp_bind F desc κ f' g') f g hf

/-- The DDH CRS triple `(g^a, g^b, (g^a)^b)` built via `F.smul` equals
`crsOfExponents F desc a b (a * b)`. -/
theorem ddhCRS_eq_crsOfExponents (F : PrimeOrderGroupFamily) (desc : F.Desc) (a b : ℕ) :
    ({ h := F.smul (desc, a, F.encode desc (F.generator desc)),
       u := F.smul (desc, b, F.encode desc (F.generator desc)),
       v := F.smul (desc, b, F.smul (desc, a, F.encode desc (F.generator desc))) } : CRSTriple) =
      crsOfExponents F desc (a : ZMod (F.order desc)) (b : ZMod (F.order desc))
        ((a : ZMod (F.order desc)) * (b : ZMod (F.order desc))) := by
  simp only [crsOfExponents, F.smul_encode, smul_smul, mul_comm]

/-- Replace one `F.sampleNonzeroExp κ desc` draw by a `pvwUnifNonzeroExp (F.order desc)` draw
across `ε`-close continuations, incurring `1 / 2 ^ κ` statistical distance. -/
theorem closeTo_sampleNonzeroExp_bind {α : Type} (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) {ε : ℝ≥0∞} (f g : ZMod (F.order desc) → PMF α)
    (hf : ∀ r, CloseTo (f r) (g r) ε) :
    CloseTo ((F.sampleNonzeroExp κ desc).eval.bind fun r => f (r : ZMod (F.order desc)))
      ((pvwUnifNonzeroExp (F.order desc)).eval.bind fun r => g (r : ZMod (F.order desc)))
      ((((1 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + ε) := by
  have : Fact (F.order desc).Prime := ⟨F.prime_order desc⟩
  have hL : ((F.sampleNonzeroExp κ desc).eval.bind fun r => f (r : ZMod (F.order desc))) =
      ((F.sampleNonzeroExp κ desc).eval.map (Nat.cast : ℕ → ZMod (F.order desc))).bind f := by
    rw [PMF.bind_map]
    rfl
  have hR : ((pvwUnifNonzeroExp (F.order desc)).eval.bind fun r =>
        g (r : ZMod (F.order desc))) =
      ((PMF.uniformOfFintype (ZMod (F.order desc))ˣ).map Units.val).bind g := by
    rw [bind_eval_pvwUnifNonzeroExp, PMF.bind_map]
    simp only [Function.comp_def, ZMod.natCast_zmod_val]
  rw [hL, hR]
  exact (F.closeTo_sampleNonzeroExp_units κ desc).bind fun r _ => hf r

/-- Replace two independent `F.sampleNonzeroExp κ desc` draws by
`pvwUnifNonzeroExp (F.order desc)` draws across `ε`-close continuations, incurring `2 / 2 ^ κ`
statistical distance. -/
theorem closeTo_sampleNonzeroExp_bind2 {α : Type} (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) {ε : ℝ≥0∞} (f g : ZMod (F.order desc) → ZMod (F.order desc) → PMF α)
    (hf : ∀ r₁ r₂, CloseTo (f r₁ r₂) (g r₁ r₂) ε) :
    CloseTo
      ((F.sampleNonzeroExp κ desc).eval.bind fun r₁ =>
        (F.sampleNonzeroExp κ desc).eval.bind fun r₂ =>
          f (r₁ : ZMod (F.order desc)) (r₂ : ZMod (F.order desc)))
      ((pvwUnifNonzeroExp (F.order desc)).eval.bind fun r₁ =>
        (pvwUnifNonzeroExp (F.order desc)).eval.bind fun r₂ =>
          g (r₁ : ZMod (F.order desc)) (r₂ : ZMod (F.order desc)))
      ((((2 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + ε) :=
  closeTo_bind2_of_one _ _ _ _ κ (fun f' g' => closeTo_sampleNonzeroExp_bind F desc κ f' g') f g hf

end Cslib.Crypto.Protocols.UC.PVWOTInternal
