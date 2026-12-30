/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.SubExp.Basic
public import CslibFrontier.Crypto.Primitives.PRG.NC0
public import CslibFrontier.Crypto.Primitives.PuncturablePRF
import CslibFrontier.Crypto.Computational.SubExp.Reduction
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth

/-!
# Sub-exponential circuit security of GGM puncturable PRFs

Lifts the concrete single-point selective security theorem
`Cslib.Crypto.ggmPPRF_selective_privacy_of_circuit_secure`
(`CslibFrontier/Crypto/Primitives/PuncturablePRF.lean`) into the
`Cslib.Crypto.CircuitIndistinguishableAt` and `Cslib.Crypto.SubExpCircuitIndistinguishableWithExp`
vocabulary of `CslibFrontier/Crypto/Computational/SubExp/Basic.lean`, and instantiates the
construction directly from `Cslib.Crypto.PRG.SubExpNC0PRG`.

## Main definitions

* `Cslib.Crypto.PuncturablePRF.ggmPPRFRealWordDist`,
  `Cslib.Crypto.PuncturablePRF.ggmPPRFIdealWordDist`: word-level real and ideal selective
  single-point GGM PPRF challenge distributions on packed words of length `(n + 1) * κ`.

## Main results

* `Cslib.Crypto.PuncturablePRF.circuitIndistinguishableAt_ggmPPRF`: concrete
  `CircuitIndistinguishableAt` selective security of the GGM PPRF.
* `Cslib.Crypto.PuncturablePRF.eventually_circuitIndistinguishableAt_ggmPPRF`,
  `Cslib.Crypto.PuncturablePRF.subExpCircuitIndistinguishableWithExp_ggmPPRF`,
  `Cslib.Crypto.PuncturablePRF.subExpCircuitIndistinguishable_ggmPPRF`: uniform-in-`xStar` and
  per-schedule sub-exponential selective circuit security from any `PRG.IsSubexponentiallySecure`
  length-doubling generator of polynomial circuit complexity.
* `Cslib.Crypto.PuncturablePRF.eventually_circuitIndistinguishableAt_ggmPPRF_of_subExpNC0PRG`,
  `Cslib.Crypto.PuncturablePRF.subExpCircuitIndistinguishable_ggmPPRF_of_subExpNC0PRG`:
  sub-exponential selective circuit security of the GGM PPRF directly from `PRG.SubExpNC0PRG`.

## References

* [O. Goldreich, S. Goldwasser, S. Micali, *How to construct random functions*][GGM1986],
  Section 3.2.
* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997], Section 4.
* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021], Definition 2.1 (p. 5) and Theorem 5.5 (p. 22)
  (`arXiv:2008.09317v1`).

Built on `CslibFrontier/Crypto/Primitives/PuncturablePRF.lean` (Samuel Schlesinger, Phillipp
Schoppmann) and `CslibFrontier/Foundations/Data/Nat/NthRootGrowth.lean` (Samuel Schlesinger,
Olivia Daniels).
-/

public section

namespace Cslib.Crypto.PuncturablePRF

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto
open Turing.MultiTapeTM Filter
open scoped NNReal

/-! ### Word-level GGM PPRF challenge distributions -/

/-- Word-level real selective single-point GGM PPRF challenge distribution at punctured point
`xStar : BitString n`, encoding `(ggmPuncture G k xStar, GGM.evalBits G k xStar)` via `packPPRF`
as a word of exact length `(n + 1) * κ`. -/
@[expose] noncomputable def ggmPPRFRealWordDist {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xStar : BitString n) :
    PMF (List Bool) :=
  (pprfRealDist G xStar).map fun p => List.ofFn (packPPRF p.fst.copath p.snd)

/-- Word-level ideal selective single-point GGM PPRF challenge distribution at punctured point
`xStar : BitString n`, encoding `(ggmPuncture G k xStar, y_rand)` via `packPPRF` as a word of
exact length `(n + 1) * κ`. -/
@[expose] noncomputable def ggmPPRFIdealWordDist {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xStar : BitString n) :
    PMF (List Bool) :=
  (pprfIdealDist G xStar).map fun p => List.ofFn (packPPRF p.fst.copath p.snd)

/-- Every word in the support of `ggmPPRFRealWordDist G xStar` has length `(n + 1) * κ`. -/
theorem length_of_mem_support_ggmPPRFRealWordDist {κ n : ℕ}
    {G : PRG.Generator (BitString κ) (BitString (2 * κ))} {xStar : BitString n} {bs : List Bool}
    (h : bs ∈ (ggmPPRFRealWordDist G xStar).support) :
    bs.length = (n + 1) * κ := by
  obtain ⟨p, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  simp

/-- Every word in the support of `ggmPPRFIdealWordDist G xStar` has length `(n + 1) * κ`. -/
theorem length_of_mem_support_ggmPPRFIdealWordDist {κ n : ℕ}
    {G : PRG.Generator (BitString κ) (BitString (2 * κ))} {xStar : BitString n} {bs : List Bool}
    (h : bs ∈ (ggmPPRFIdealWordDist G xStar).support) :
    bs.length = (n + 1) * κ := by
  obtain ⟨p, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  simp

/-! ### Concrete selective security -/

private theorem circuitIndistinguishableAt_of_bitString_advantage {w sizeBound : ℕ} {err : ℝ≥0}
    {P Q : PMF (BitString w)}
    (h : ∀ D : BitString w → Bool, complexity interpretation (single D) ≤ sizeBound + 2 →
      Game.advantage (P.bind fun z => PMF.pure (D z)) (Q.bind fun z => PMF.pure (D z)) ≤ err) :
    CircuitIndistinguishableAt w sizeBound err (P.map List.ofFn) (Q.map List.ofFn) := by
  refine ⟨?_, ?_, fun D hDsize => ?_⟩
  · intro bs hbs
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
    simp
  · intro bs hbs
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
    simp
  · let F : Circuit signature w (2 * w + 1) := substituteCircuit (delimitExactSub w)
    have hF (z : BitString w) :
        F.eval interpretation z = toFixedBitString w (List.ofFn z) := by
      simp [F, toFixedBitString_ofFn_eq_substitute]
    let test : BitString w → Bool := fun z => (D.comp F).eval interpretation z 0
    have htest : complexity interpretation (single test) ≤ sizeBound + 2 := by
      refine (complexity_le_of_computes (D.comp F)
        (Circuit.computes_single_iff.mpr fun _ => rfl)).trans ?_
      simp only [Circuit.size_comp, F, size_substituteCircuit]
      omega
    have hmap (R : PMF (BitString w)) :
        (R.map List.ofFn).map (fun bs => D.eval interpretation (toFixedBitString w bs) 0) =
          R.bind fun z => PMF.pure (test z) := by
      simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, test,
        Circuit.eval_comp, hF]
    simpa only [circuitDistinguishingAdvantage, hmap] using h test htest

/-- **Concrete `CircuitIndistinguishableAt` selective security of the GGM puncturable PRF**:
lifts `Cslib.Crypto.ggmPPRF_selective_privacy_of_circuit_secure` to framed word distributions of
width `(n + 1) * κ` with `+ 2` framing-gate overhead and advantage loss `2 * n`. -/
theorem circuitIndistinguishableAt_ggmPPRF {κ n sizeBound : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) {ε : ℝ≥0}
    (hG : G.Secure (PRG.IsCircuitTest
      (sizeBound + 2 + (n + 1) * κ * (n * complexity interpretation ⇑G + 1))) ε)
    (xStar : BitString n) :
    CircuitIndistinguishableAt ((n + 1) * κ) sizeBound ((2 * (n : ℝ≥0)) * ε)
      (ggmPPRFRealWordDist G xStar) (ggmPPRFIdealWordDist G xStar) := by
  have hreal : ggmPPRFRealWordDist G xStar =
      ((pprfRealDist G xStar).map fun p => packPPRF p.fst.copath p.snd).map List.ofFn := by
    rw [ggmPPRFRealWordDist, PMF.map_comp]
    rfl
  have hideal : ggmPPRFIdealWordDist G xStar =
      ((pprfIdealDist G xStar).map fun p => packPPRF p.fst.copath p.snd).map List.ofFn := by
    rw [ggmPPRFIdealWordDist, PMF.map_comp]
    rfl
  rw [hreal, hideal]
  refine circuitIndistinguishableAt_of_bitString_advantage fun D hD => ?_
  simpa only [PMF.bind_map, Function.comp_def] using
    ggmPPRF_selective_privacy_of_circuit_secure G hG xStar D hD

/-! ### Sub-exponential selective circuit security -/

/-- **Uniform-in-`xStar` sub-exponential selective circuit security of the GGM puncturable PRF**:
given a length-doubling generator family `G` that is `PRG.IsSubexponentiallySecure` at reciprocal
exponent `d` with polynomially bounded De Morgan circuit complexity, and a polynomially bounded
input-length schedule `n`, eventually for every `m` with `m ^ (d + 1) ≤ κ` and EVERY punctured
point `xStar : BitString (n κ)`, the real and ideal GGM PPRF distributions are
`(2 ^ m, (2 ^ m)⁻¹)`-indistinguishable against De Morgan circuits. -/
theorem eventually_circuitIndistinguishableAt_ggmPPRF
    {G : ∀ κ, PRG.Generator (BitString κ) (BitString (2 * κ))} {d : ℕ}
    (hG : PRG.IsSubexponentiallySecure G d)
    (hsize : PolynomiallyBounded fun κ => complexity interpretation ⇑(G κ))
    {n : ℕ → ℕ} (hn : PolynomiallyBounded n) :
    ∀ᶠ κ in atTop, ∀ m : ℕ, m ^ (d + 1) ≤ κ → ∀ xStar : BitString (n κ),
      CircuitIndistinguishableAt ((n κ + 1) * κ) (2 ^ m) ((2 : ℝ≥0) ^ m)⁻¹
        (ggmPPRFRealWordDist (G κ) xStar) (ggmPPRFIdealWordDist (G κ) xStar) := by
  let ov (κ : ℕ) : ℕ :=
    2 + (n κ + 1) * κ * (n κ * complexity interpretation ⇑(G κ) + 1) + 2 * n κ
  have hovPoly : PolynomiallyBounded ov := by
    dsimp only [ov]
    fun_prop
  obtain ⟨C, e, hCe⟩ := polynomiallyBounded_iff_le.mp hovPoly
  have hroot : ∀ᶠ κ in atTop, ov κ ≤ 2 ^ Nat.nthRoot (d + 1) κ :=
    (Nat.eventually_mul_pow_le_two_pow_nthRoot (Nat.succ_pos d) C e).mono fun κ hκ =>
      (hCe κ).trans hκ
  have hshift := Cslib.ForMathlib.Nat.eventually_mul_add_pow_le d 2 2
  filter_upwards [hG, hroot, hshift] with κ hGκ hκov hκshift m hm xStar
  let r := max m (Nat.nthRoot (d + 1) κ)
  have hrpow : r ^ (d + 1) ≤ κ := by
    rcases le_total m (Nat.nthRoot (d + 1) κ) with hle | hle
    · simpa only [r, max_eq_right hle] using Nat.pow_nthRoot_le (Or.inl (Nat.succ_pos d).ne')
    · simpa only [r, max_eq_left hle] using hm
  have hM : (2 * r + 2) ^ d ≤ κ := hκshift r hrpow
  have hov_r : ov κ ≤ 2 ^ r :=
    hκov.trans (Nat.pow_le_pow_right (by omega) (le_max_right m _))
  obtain ⟨hsz, hadv⟩ := subexp_budget_absorb (r := r) (le_max_left m _)
    (show 2 + (n κ + 1) * κ * (n κ * complexity interpretation ⇑(G κ) + 1) ≤ 2 ^ r by
      dsimp only [ov] at hov_r
      omega)
    (show 2 * n κ ≤ 2 ^ r by
      dsimp only [ov] at hov_r
      omega)
  have hsec := (hGκ (2 * r + 2) hM).of_admissible
    (fun A (hA : PRG.IsCircuitTest _ A) =>
      let ⟨f, hf, hEq⟩ := hA
      ⟨f, hf.trans (by omega : 2 ^ m + 2 +
        (n κ + 1) * κ * (n κ * complexity interpretation ⇑(G κ) + 1) ≤ 2 ^ (2 * r + 2)), hEq⟩)
  refine (circuitIndistinguishableAt_ggmPPRF (G κ) hsec xStar).mono le_rfl ?_
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hadv

/-- **Sub-exponential selective circuit security of the GGM puncturable PRF** at reciprocal exponent
`d + 1` for any schedule of punctured points `xStar : ∀ κ, BitString (n κ)`. -/
theorem subExpCircuitIndistinguishableWithExp_ggmPPRF
    {G : ∀ κ, PRG.Generator (BitString κ) (BitString (2 * κ))} {d : ℕ}
    (hG : PRG.IsSubexponentiallySecure G d)
    (hsize : PolynomiallyBounded fun κ => complexity interpretation ⇑(G κ))
    {n : ℕ → ℕ} (hn : PolynomiallyBounded n) (xStar : ∀ κ, BitString (n κ)) :
    SubExpCircuitIndistinguishableWithExp (d + 1) (fun κ => (n κ + 1) * κ)
      (fun κ => ggmPPRFRealWordDist (G κ) (xStar κ))
      (fun κ => ggmPPRFIdealWordDist (G κ) (xStar κ)) := by
  refine ⟨Nat.succ_pos d,
    fun κ bs hbs => (length_of_mem_support_ggmPPRFRealWordDist hbs).le,
    fun κ bs hbs => (length_of_mem_support_ggmPPRFIdealWordDist hbs).le, ?_⟩
  filter_upwards [eventually_circuitIndistinguishableAt_ggmPPRF hG hsize hn] with κ hκ m hm
  exact hκ m hm (xStar κ)

/-- Existential-exponent sub-exponential selective circuit security of the GGM puncturable PRF. -/
theorem subExpCircuitIndistinguishable_ggmPPRF
    {G : ∀ κ, PRG.Generator (BitString κ) (BitString (2 * κ))} {d : ℕ}
    (hG : PRG.IsSubexponentiallySecure G d)
    (hsize : PolynomiallyBounded fun κ => complexity interpretation ⇑(G κ))
    {n : ℕ → ℕ} (hn : PolynomiallyBounded n) (xStar : ∀ κ, BitString (n κ)) :
    SubExpCircuitIndistinguishable (fun κ => (n κ + 1) * κ)
      (fun κ => ggmPPRFRealWordDist (G κ) (xStar κ))
      (fun κ => ggmPPRFIdealWordDist (G κ) (xStar κ)) :=
  (subExpCircuitIndistinguishableWithExp_ggmPPRF hG hsize hn xStar).subExp

/-! ### Instantiation from `PRG.SubExpNC0PRG` -/

/-- **Uniform-in-`xStar` sub-exponential GGM puncturable PRF from `PRG.SubExpNC0PRG`**:
every `PRG.SubExpNC0PRG` yields a reciprocal exponent `d > 0` at which the GGM PPRF over
`G.doublingGen` is uniformly selectively circuit-indistinguishable across all punctured points
`xStar : BitString (n κ)` for any polynomially bounded `n`. -/
theorem eventually_circuitIndistinguishableAt_ggmPPRF_of_subExpNC0PRG {G : PRG.NC0PRGFamily}
    (hG : PRG.SubExpNC0PRG G) {n : ℕ → ℕ} (hn : PolynomiallyBounded n) :
    ∃ d : ℕ, 0 < d ∧
      ∀ᶠ κ in atTop, ∀ m : ℕ, m ^ d ≤ κ → ∀ xStar : BitString (n κ),
        CircuitIndistinguishableAt ((n κ + 1) * κ) (2 ^ m) ((2 : ℝ≥0) ^ m)⁻¹
          (ggmPPRFRealWordDist (G.doublingGen κ) xStar)
          (ggmPPRFIdealWordDist (G.doublingGen κ) xStar) := by
  obtain ⟨d, _, hsec⟩ := hG.exists_isSubexponentiallySecure_doublingGen
  exact ⟨d + 1, Nat.succ_pos d,
    eventually_circuitIndistinguishableAt_ggmPPRF hsec
      G.polynomiallyBounded_complexity_doublingGen hn⟩

/-- **Sub-exponential selective circuit security of the GGM puncturable PRF from
`PRG.SubExpNC0PRG`**: for any polynomially bounded input-length schedule `n` and punctured point
family `xStar`, the GGM PPRF instantiated with `G.doublingGen` is
`SubExpCircuitIndistinguishable`. -/
theorem subExpCircuitIndistinguishable_ggmPPRF_of_subExpNC0PRG {G : PRG.NC0PRGFamily}
    (hG : PRG.SubExpNC0PRG G) {n : ℕ → ℕ} (hn : PolynomiallyBounded n)
    (xStar : ∀ κ, BitString (n κ)) :
    SubExpCircuitIndistinguishable (fun κ => (n κ + 1) * κ)
      (fun κ => ggmPPRFRealWordDist (G.doublingGen κ) (xStar κ))
      (fun κ => ggmPPRFIdealWordDist (G.doublingGen κ) (xStar κ)) := by
  obtain ⟨_, _, hsec⟩ := hG.exists_isSubexponentiallySecure_doublingGen
  exact subExpCircuitIndistinguishable_ggmPPRF hsec
    G.polynomiallyBounded_complexity_doublingGen hn xStar

end Cslib.Crypto.PuncturablePRF
