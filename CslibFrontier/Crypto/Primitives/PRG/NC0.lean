/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Crypto.Computational.SubExp.Basic
public import CslibFrontier.Crypto.Primitives.PRG.Circuit
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.Data.BitString.EssentialVars
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Families
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Coordinate
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.RealizePPT

/-!
# Boolean pseudorandom generators in `NC⁰`

Defines constant input locality (`HasLocality`, via `Cslib.BitString.essVars`), multilinear
integer degree (`HasZDegree`, via `Cslib.BitString.totalDegree` and `Cslib.BitString.bitVal`),
uniform polynomial-time `NC⁰` Boolean PRG families with polynomial stretch (`NC0PRGFamily`), and
the sub-exponential `NC⁰` PRG hardness assumption (`SubExpNC0PRG`), following [JainLinSahai2021]
(Definition 2.1, p. 5, and Theorem 5.5, p. 22, `arXiv:2008.09317v1`) and aligning with the
integer-root De Morgan circuit security convention of `Cslib.Crypto.PRG.IsSubexponentiallySecure`
[RazborovRudich1997].

Every `c`-local Boolean function depends on at most `c` seed bits, so it admits both a multilinear
polynomial expansion of degree at most `c` over `ℤ` (`HasLocality.hasZDegree`) and a De Morgan
circuit of size at most `5 * 2 ^ c` (`HasLocality.complexity_coord_le`). Because any polynomial
stretch `n ^ τ` with `τ > 1` eventually exceeds `2 * n`, prefix truncation turns every
`NC0PRGFamily` into a uniform polynomial-time length-doubling generator (`doublingGen` /
`doublingWord`) with linear De Morgan circuit complexity (`complexity_doublingGen_le`) and zero
circuit-size or advantage loss on all sufficiently large seeds (`secure_doublingGen_of_le`),
yielding both `IsSubexponentiallySecure` and `SubExpCircuitIndistinguishable`.

## Main definitions

* `Cslib.Crypto.PRG.HasLocality`: constant input locality `c` for a Boolean function family.
* `Cslib.Crypto.PRG.HasZDegree`: multilinear `ℤ`-degree bound `d` for a Boolean function family.
* `Cslib.Crypto.PRG.NC0PRGFamily`: uniform polynomial-time `NC⁰` PRG family with polynomial
  stretch `n ^ τ` (`τ > 1`), constant locality, and multilinear `ℤ`-degree.
* `Cslib.Crypto.PRG.SubExpNC0PRG`: sub-exponential De Morgan circuit pseudorandomness of an
  `NC0PRGFamily` ([JainLinSahai2021], Definition 2.1, p. 5, and Theorem 5.5, p. 22;
  [RazborovRudich1997], Section 4).
* `Cslib.Crypto.PRG.NC0PRGFamily.doublingGen`,
  `Cslib.Crypto.PRG.NC0PRGFamily.doublingWord`: length-doubling generator derived by prefix
  truncation (zero-padded at small seed lengths).

## Main results

* `Cslib.Crypto.PRG.HasLocality.complexity_coord_le`,
  `Cslib.Crypto.PRG.HasLocality.complexity_le`: constant-per-bit and linear-in-output De Morgan
  circuit-size bounds from constant input locality.
* `Cslib.Crypto.PRG.HasLocality.hasZDegree`: every `c`-local Boolean family has multilinear
  `ℤ`-degree at most `c`.
* `Cslib.Crypto.PRG.NC0PRGFamily.outLen_poly`: polynomial upper bound on `G.outLen` derived from
  `G.eval_poly`.
* `Cslib.Crypto.PRG.NC0PRGFamily.eventually_two_mul_le_outLen`: polynomial stretch `τ > 1`
  eventually satisfies `2 * n ≤ G.outLen n`.
* `Cslib.Crypto.PRG.NC0PRGFamily.computableInPolyTime_doublingWord`,
  `Cslib.Crypto.PRG.NC0PRGFamily.complexity_doublingGen_le`,
  `Cslib.Crypto.PRG.NC0PRGFamily.polynomiallyBounded_complexity_doublingGen`: uniform
  polynomial-time and linear circuit-size certificates for the derived length-doubling generator.
* `Cslib.Crypto.PRG.NC0PRGFamily.secure_doublingGen_of_le`,
  `Cslib.Crypto.PRG.SubExpNC0PRG.exists_isSubexponentiallySecure_doublingGen`,
  `Cslib.Crypto.PRG.SubExpNC0PRG.subExpCircuitIndistinguishable_eval`,
  `Cslib.Crypto.PRG.SubExpNC0PRG.subExpCircuitIndistinguishable_doublingGen`: zero-loss prefix
  truncation and sub-exponential length-doubling PRG derivations from `SubExpNC0PRG`.

## References

* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021], Definition 2.1 (p. 5) and Theorem 5.5 (p. 22)
  (`arXiv:2008.09317v1`).
* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997], Section 4 (p. 30).

Uses `CslibFrontier/Foundations/Data/Nat/NthRootGrowth.lean` (Samuel Schlesinger, Olivia Daniels)
and `CslibFrontier/Probability/Uniform.lean` (Karn Seth, Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.PRG

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto
open Turing.MultiTapeTM Filter Finset
open scoped BigOperators NNReal

/-! ### Constant input locality and multilinear `ℤ`-degree -/

/-- A Boolean function family `G : ∀ n, BitString n → BitString (m n)` has **constant input
locality `c`** when every output bit `j : Fin (m n)` has at most `c` essential input coordinates
(`BitString.essVars`). -/
@[expose] def HasLocality (c : ℕ) {m : ℕ → ℕ}
    (G : ∀ n, BitString n → BitString (m n)) : Prop :=
  ∀ (n : ℕ) (j : Fin (m n)), (BitString.essVars (fun x => G n x j)).card ≤ c

/-- Monotonicity of constant input locality. -/
theorem HasLocality.mono {c₁ c₂ : ℕ} {m : ℕ → ℕ} {G : ∀ n, BitString n → BitString (m n)}
    (h : HasLocality c₁ G) (hc : c₁ ≤ c₂) : HasLocality c₂ G :=
  fun n j => (h n j).trans hc

/-- A Boolean function family `G : ∀ n, BitString n → BitString (m n)` has **multilinear
`ℤ`-degree at most `d`** when every output bit `j : Fin (m n)`, read as `0`/`1` in `ℤ` via
`BitString.bitVal ℤ`, has multilinear total degree at most `d` (`BitString.totalDegree`). -/
@[expose] def HasZDegree (d : ℕ) {m : ℕ → ℕ}
    (G : ∀ n, BitString n → BitString (m n)) : Prop :=
  ∀ (n : ℕ) (j : Fin (m n)), BitString.totalDegree (fun x => BitString.bitVal ℤ (G n x j)) ≤ d

/-- Monotonicity of multilinear `ℤ`-degree. -/
theorem HasZDegree.mono {d₁ d₂ : ℕ} {m : ℕ → ℕ} {G : ∀ n, BitString n → BitString (m n)}
    (h : HasZDegree d₁ G) (hd : d₁ ≤ d₂) : HasZDegree d₂ G :=
  fun n j => (h n j).trans hd

/-! ### Circuit complexity and multilinear expansion from locality -/

/-- Any Boolean function whose essential variables lie in `vars : Finset (Fin n)` is synthesized
over the De Morgan basis with at most `5 * 2 ^ vars.card - 4` gates. -/
private theorem synthesis_of_essVars_subset {n : ℕ} (vars : Finset (Fin n)) (f : BooleanFunction n)
    (hsub : BitString.essVars f ⊆ vars) :
    Synthesis interpretation (inputs n) {f} (5 * 2 ^ vars.card - 4) := by
  classical
  induction vars using Finset.induction_on generalizing f with
  | empty =>
    have hconst : f = fun _ => f (fun _ => false) :=
      funext fun x => BitString.eq_of_agree_on_essVars f fun i hi => absurd (hsub hi) (by simp)
    rw [hconst, Finset.card_empty, pow_zero]
    exact Synthesis.const (f fun _ => false)
  | insert i s hi ih =>
    let fT : BooleanFunction n := fun x => f (Function.update x i true)
    let fF : BooleanFunction n := fun x => f (Function.update x i false)
    have hstep (b : Bool) : BitString.essVars (fun x => f (Function.update x i b)) ⊆ s :=
      (BitString.essVars_cofactor_subset f i b).trans
        ((Finset.erase_subset_erase i hsub).trans (Finset.erase_insert hi).le)
    have hT := ih fT (hstep true)
    have hF := ih fF (hstep false)
    have hxi : Synthesis interpretation (inputs n) {fun x => x i} 0 :=
      Synthesis.of_mem ⟨i, rfl⟩
    have hcomb := (hxi.and hT).or (hxi.not.and hF)
    have heq : (fun x => (x i && fT x) || (!x i && fF x)) = f := by
      funext x
      have hu : Function.update x i (x i) = x := Function.update_eq_self i x
      cases h : x i <;> (rw [h] at hu; simp [fT, fF, hu])
    rw [heq] at hcomb
    rw [Finset.card_insert_of_notMem hi, pow_succ]
    have hpos : 1 ≤ 2 ^ s.card := Nat.one_le_pow _ 2 (by omega)
    exact hcomb.mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Every output coordinate of a `c`-local Boolean family has De Morgan circuit complexity at most
`5 * 2 ^ c`. -/
theorem HasLocality.complexity_coord_le {c : ℕ} {m : ℕ → ℕ}
    {G : ∀ n, BitString n → BitString (m n)} (h : HasLocality c G) (n : ℕ) (j : Fin (m n)) :
    complexity interpretation (single fun x => G n x j) ≤ 5 * 2 ^ c :=
  ((synthesis_of_essVars_subset (BitString.essVars fun x => G n x j) (fun x => G n x j)
    Subset.rfl).complexity_le.trans (Nat.sub_le _ _)).trans
    (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by omega) (h n j)))

/-- A `c`-local Boolean family has De Morgan circuit complexity at most `m n * (5 * 2 ^ c)`. -/
theorem HasLocality.complexity_le {c : ℕ} {m : ℕ → ℕ}
    {G : ∀ n, BitString n → BitString (m n)} (h : HasLocality c G) (n : ℕ) :
    complexity interpretation (G n) ≤ m n * (5 * 2 ^ c) := by
  refine (complexity_pi_le (I := interpretation) fun j x => G n x j).trans ?_
  refine (Finset.sum_le_sum fun j _ => h.complexity_coord_le n j).trans_eq ?_
  simp

/-- Every `c`-local Boolean family has multilinear `ℤ`-degree at most `c`. -/
theorem HasLocality.hasZDegree {c : ℕ} {m : ℕ → ℕ}
    {G : ∀ n, BitString n → BitString (m n)} (h : HasLocality c G) : HasZDegree c G :=
  fun n j => BitString.totalDegree_le_of_mem_lowDegree <|
    BitString.mem_lowDegree_of_dependsOn
      (fun _ _ hxy => congrArg (BitString.bitVal ℤ)
        (BitString.eq_of_agree_on_essVars (fun x => G n x j) fun i hi => hxy i hi))
      (h n j)

/-! ### `NC⁰` PRG family and sub-exponential assumption -/

/-- **Uniform polynomial-time Boolean PRG family in `NC⁰`** ([JainLinSahai2021], Theorem 5.5,
p. 22, `arXiv:2008.09317v1`): uniform polynomial-time evaluation, constant input locality
`locality`, multilinear `ℤ`-degree `zDegree ≤ locality`, and polynomial stretch
`outLen n ≥ ⌊n ^ stretchExp⌋₊` for a constant `stretchExp > 1`. -/
structure NC0PRGFamily where
  /-- Output bit-length schedule `m(n)`. -/
  outLen : ℕ → ℕ
  /-- Family of Boolean PRG maps `G_n : {0,1}^n → {0,1}^{m(n)}`. -/
  eval : ∀ n, BitString n → BitString (outLen n)
  /-- Constant input locality `c` (each output bit depends on at most `c` input bits). -/
  locality : ℕ
  /-- Constant multilinear `ℤ`-degree `d ≤ c`. -/
  zDegree : ℕ
  /-- Polynomial stretch exponent `τ > 1`. -/
  stretchExp : ℝ
  /-- Strict polynomial stretch `1 < τ`. -/
  stretch_gt_one : 1 < stretchExp
  /-- Asymptotic stretch lower bound `⌊n ^ τ⌋₊ ≤ outLen n`. -/
  stretch_bound : ∀ᶠ (n : ℕ) in atTop, ⌊(n : ℝ) ^ stretchExp⌋₊ ≤ outLen n
  /-- Constant input locality certificate. -/
  hasLocality : HasLocality locality eval
  /-- Multilinear `ℤ`-degree certificate. -/
  hasZDegree : HasZDegree zDegree eval
  /-- The multilinear `ℤ`-degree is bounded by the input locality. -/
  zDegree_le_locality : zDegree ≤ locality
  /-- Uniform polynomial-time evaluation on `(1^n, x)`. -/
  eval_poly : ComputableInPolyTime
    (fun p : ℕ × List Bool => List.ofFn (eval p.1 (BitString.ofList p.1 p.2)))
    (encProd encUnary encBits) encBits

/-- Construct an `NC0PRGFamily` from constant locality alone, deriving `zDegree := locality` and
`HasZDegree locality eval` via `HasLocality.hasZDegree`. -/
@[expose] def NC0PRGFamily.ofLocality (outLen : ℕ → ℕ)
    (eval : ∀ n, BitString n → BitString (outLen n)) (locality : ℕ) (stretchExp : ℝ)
    (stretch_gt_one : 1 < stretchExp)
    (stretch_bound : ∀ᶠ (n : ℕ) in atTop, ⌊(n : ℝ) ^ stretchExp⌋₊ ≤ outLen n)
    (hasLocality : HasLocality locality eval)
    (eval_poly : ComputableInPolyTime
      (fun p : ℕ × List Bool => List.ofFn (eval p.1 (BitString.ofList p.1 p.2)))
      (encProd encUnary encBits) encBits) : NC0PRGFamily where
  outLen := outLen
  eval := eval
  locality := locality
  zDegree := locality
  stretchExp := stretchExp
  stretch_gt_one := stretch_gt_one
  stretch_bound := stretch_bound
  hasLocality := hasLocality
  hasZDegree := hasLocality.hasZDegree
  zDegree_le_locality := le_rfl
  eval_poly := eval_poly

/-- **Sub-exponentially secure Boolean PRG in `NC⁰`** ([JainLinSahai2021], Definition 2.1, p. 5,
and Theorem 5.5, p. 22, `arXiv:2008.09317v1`; following the integer-root circuit-security convention
of `Cslib.Crypto.PRG.IsSubexponentiallySecure` [RazborovRudich1997], Section 4, p. 30): there exists
a reciprocal exponent `d > 0` such that for all sufficiently large seed lengths `n` and every `m`
with `m ^ d ≤ n`, `G.eval n` resists De Morgan circuit tests of size at most `2 ^ m` with
advantage at most `(2 ^ m)⁻¹`. -/
@[expose] def SubExpNC0PRG (G : NC0PRGFamily) : Prop :=
  ∃ d : ℕ, 0 < d ∧
    ∀ᶠ n in atTop, ∀ m : ℕ, m ^ d ≤ n →
      (Generator.mk (G.eval n)).Secure (IsCircuitTest (2 ^ m)) ((2 : ℝ≥0) ^ m)⁻¹

/-! ### Length-doubling PRG derived from `NC0PRGFamily` -/

namespace NC0PRGFamily

variable (G : NC0PRGFamily)

/-- The output bit-length schedule `G.outLen` is polynomially bounded, derived from
`G.eval_poly`. -/
theorem outLen_poly : PolynomiallyBounded G.outLen := by
  have ha : PolynomiallyBounded fun n : ℕ => (encUnary n).length := by
    simpa only [encUnary_apply, List.length_replicate, id_eq] using
      (by fun_prop : PolynomiallyBounded fun n => n)
  have hb : PolynomiallyBounded fun _ : ℕ => (encBits ([] : List Bool)).length := by
    simpa only [encBits_apply, List.length_nil] using
      (by fun_prop : PolynomiallyBounded fun _ => 0)
  simpa only [encBits_apply, List.length_ofFn, id_eq] using
    G.eval_poly.polynomiallyBounded_length_prod (a := id) (b := fun _ => ([] : List Bool)) ha hb

/-- Length-doubling generator `n ↦ 2 * n` obtained by prefix truncation of `G.eval n` (padded with
`false` at small seed lengths where `G.outLen n < 2 * n`). -/
@[expose] def doublingGen (n : ℕ) : Generator (BitString n) (BitString (2 * n)) where
  toFun x i := if h : i.val < G.outLen n then G.eval n x ⟨i.val, h⟩ else false

/-- Word-level realization of `G.doublingGen`, taking any seed `seed : List Bool` to a bit list of
exact length `2 * seed.length`. -/
@[expose] def doublingWord (seed : List Bool) : List Bool :=
  (List.ofFn (G.eval seed.length (BitString.ofList seed.length seed)) ++
    List.replicate (2 * seed.length) false).take (2 * seed.length)

/-- `G.doublingWord seed` always has length `2 * seed.length`. -/
@[simp, scoped grind =]
theorem length_doublingWord (seed : List Bool) :
    (G.doublingWord seed).length = 2 * seed.length := by
  simp only [doublingWord, List.length_take, List.length_append, List.length_ofFn,
    List.length_replicate]
  omega

/-- On any `n`-bit string, `G.doublingGen n` agrees bitwise with `G.doublingWord`. -/
@[simp, scoped grind =]
theorem ofFn_doublingGen (n : ℕ) (x : BitString n) :
    List.ofFn (G.doublingGen n x) = G.doublingWord (List.ofFn x) := by
  have heval : ∀ (m : ℕ), m = n →
      List.ofFn (G.eval m (BitString.ofList m (List.ofFn x))) = List.ofFn (G.eval n x) := by
    rintro _ rfl
    rw [BitString.ofList_ofFn]
  have hword : G.doublingWord (List.ofFn x) =
      (List.ofFn (G.eval n x) ++ List.replicate (2 * n) false).take (2 * n) := by
    rw [doublingWord, heval _ List.length_ofFn, List.length_ofFn]
  rw [hword]
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.length_ofFn] at h₁
  simp only [doublingGen, Generator.coe_mk, List.getElem_ofFn, List.getElem_take]
  by_cases hi : i < G.outLen n
  · rw [dite_eq_left hi, List.getElem_append_left (by simpa using hi)]
    simp
  · rw [dite_eq_right hi, List.getElem_append_right (by simp; omega)]
    simp

/-- `G.doublingWord` is uniformly computable in polynomial time. -/
theorem computableInPolyTime_doublingWord :
    ComputableInPolyTime G.doublingWord encBits encBits := by
  have heval : ComputableInPolyTime
      (fun seed : List Bool => List.ofFn (G.eval seed.length (BitString.ofList seed.length seed)))
      encBits encBits :=
    G.eval_poly.comp ((ComputableInPolyTime.length_bits).prod (.of_eq fun _ => rfl))
  have hlen2 : ComputableInPolyTime (fun seed : List Bool => 2 * seed.length) encBits encUnary :=
    by realize_ppt
  have hrep : ComputableInPolyTime
      (fun seed : List Bool => List.replicate (2 * seed.length) false) encBits encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp hlen2
  exact (ComputableInPolyTime.bitsTake).comp ((heval.bitsAppend hrep).prod hlen2)

/-- `G.doublingGen` inherits constant input locality `G.locality`. -/
theorem hasLocality_doublingGen : HasLocality G.locality (fun n => ⇑(G.doublingGen n)) := by
  intro n j
  by_cases hj : j.val < G.outLen n
  · have heq : (fun x => G.doublingGen n x j) = fun x => G.eval n x ⟨j.val, hj⟩ :=
      funext fun x => by simp only [doublingGen, Generator.coe_mk, dite_eq_left hj]
    rw [heq]
    exact G.hasLocality n ⟨j.val, hj⟩
  · have heq : (fun x => G.doublingGen n x j) = fun _ => false :=
      funext fun x => by simp only [doublingGen, Generator.coe_mk, dite_eq_right hj]
    rw [heq, BitString.essVars_const_false, Finset.card_empty]
    exact Nat.zero_le _

/-- Linear De Morgan circuit-size upper bound for `G.doublingGen n`. -/
theorem complexity_doublingGen_le (n : ℕ) :
    complexity interpretation ⇑(G.doublingGen n) ≤ 2 * n * (5 * 2 ^ G.locality) :=
  G.hasLocality_doublingGen.complexity_le n

/-- `G.doublingGen` has polynomially bounded (in fact linear) De Morgan circuit complexity. -/
theorem polynomiallyBounded_complexity_doublingGen :
    PolynomiallyBounded (fun n => complexity interpretation ⇑(G.doublingGen n)) :=
  PolynomiallyBounded.mono_of_le (by fun_prop) G.complexity_doublingGen_le

/-- Because `G.stretchExp > 1`, polynomial stretch eventually satisfies `2 * n ≤ G.outLen n`. -/
theorem eventually_two_mul_le_outLen : ∀ᶠ n in atTop, 2 * n ≤ G.outLen n := by
  have hgt : 0 < G.stretchExp - 1 := sub_pos.mpr G.stretch_gt_one
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (G.stretchExp - 1)) atTop atTop :=
    (tendsto_rpow_atTop hgt).comp tendsto_natCast_atTop_atTop
  filter_upwards [G.stretch_bound, htend.eventually_ge_atTop (3 : ℝ), eventually_ge_atTop 1]
    with n hstretch h3 hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hpow : (n : ℝ) ^ G.stretchExp = (n : ℝ) * (n : ℝ) ^ (G.stretchExp - 1) := by
    conv_lhs => rw [show G.stretchExp = 1 + (G.stretchExp - 1) by ring]
    rw [Real.rpow_add hnpos, Real.rpow_one]
  have hge : ((2 * n : ℕ) : ℝ) ≤ (n : ℝ) ^ G.stretchExp := by
    rw [hpow, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith
  exact (Nat.le_floor hge).trans hstretch

/-- Prefix projection from `BitString m` to `BitString k` (`k ≤ m`) as a surjective additive
homomorphism. -/
private def prefixHom {k m : ℕ} (hkm : k ≤ m) : BitString m →+ BitString k where
  toFun y i := y ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem prefixHom_surjective {k m : ℕ} (hkm : k ≤ m) :
    Function.Surjective (prefixHom hkm) := fun z =>
  ⟨fun j => if hj : j.val < k then z ⟨j.val, hj⟩ else false,
    funext fun i => by simp [prefixHom, i.isLt]⟩

/-- **Zero-loss prefix truncation**: whenever `2 * n ≤ G.outLen n`, circuit security of
`G.eval n` transfers verbatim (zero gate loss, zero error loss) to `G.doublingGen n`. -/
theorem secure_doublingGen_of_le {n t : ℕ} {ε : ℝ≥0} (hle : 2 * n ≤ G.outLen n)
    (hsec : (Generator.mk (G.eval n)).Secure (IsCircuitTest t) ε) :
    (G.doublingGen n).Secure (IsCircuitTest t) ε := by
  rintro _ ⟨test, htest, rfl⟩
  let π : BitString (G.outLen n) → BitString (2 * n) := prefixHom hle
  have hcomp : ∀ x, G.doublingGen n x = π (G.eval n x) := fun x =>
    funext fun i => by simp [doublingGen, π, prefixHom, lt_of_lt_of_le i.isLt hle]
  have hreal : (G.doublingGen n).realExperiment (fun z => PMF.pure (test z)) =
      (Generator.mk (G.eval n)).realExperiment (fun y => PMF.pure (test (π y))) := by
    simp only [Generator.realExperiment, Generator.outputDist, Generator.coe_mk, PMF.map,
      Function.comp_def, PMF.bind_bind, PMF.pure_bind, hcomp]
  have hideal : Generator.idealExperiment (fun z => PMF.pure (test z)) =
      Generator.idealExperiment (fun y => PMF.pure (test (π y))) := by
    rw [Generator.idealExperiment, Generator.idealExperiment,
      ← Cslib.Probability.PMF.uniformOfFintype_map_addHom (prefixHom hle)
        (prefixHom_surjective hle),
      PMF.bind_map]
    rfl
  have htest' : complexity interpretation (single (test ∘ π)) ≤ t := by
    have hw : complexity interpretation π = 0 :=
      complexity_wiring (fun i : Fin (2 * n) => (⟨i.val, lt_of_lt_of_le i.isLt hle⟩ : Fin _))
    exact (complexity_comp_le π (single test)).trans (by rw [hw, zero_add]; exact htest)
  rw [Generator.advantage, hreal, hideal]
  exact hsec (fun y => PMF.pure (test (π y))) ⟨test ∘ π, htest', rfl⟩

end NC0PRGFamily

/-! ### Sub-exponential consequences of `SubExpNC0PRG` -/

/-- **Sub-exponential length-doubling PRG from `SubExpNC0PRG`**: every sub-exponentially secure
`NC⁰` PRG family induces a sub-exponentially secure length-doubling generator (`G.doublingGen`) at
the exact same reciprocal exponent `d > 0`. -/
theorem SubExpNC0PRG.exists_isSubexponentiallySecure_doublingGen {G : NC0PRGFamily}
    (h : SubExpNC0PRG G) :
    ∃ d : ℕ, 0 < d ∧ IsSubexponentiallySecure G.doublingGen d := by
  obtain ⟨d, hd, hsec⟩ := h
  refine ⟨d, hd, ?_⟩
  filter_upwards [hsec, G.eventually_two_mul_le_outLen] with n hn hle m hm
  exact G.secure_doublingGen_of_le hle (hn m hm)

/-- `SubExpNC0PRG G` implies `SubExpCircuitIndistinguishable` of the full output ensemble
`G.eval n` from `BitString.uniformList (G.outLen n)` at width `G.outLen`. -/
theorem SubExpNC0PRG.subExpCircuitIndistinguishable_eval {G : NC0PRGFamily}
    (h : SubExpNC0PRG G) :
    SubExpCircuitIndistinguishable G.outLen
      (fun n => (Generator.mk (G.eval n)).outputDist.map List.ofFn)
      (fun n => BitString.uniformList (G.outLen n)) := by
  obtain ⟨d, _, hsec⟩ := h
  refine ⟨d + 1, Nat.succ_pos d, ?_, ?_, ?_⟩
  · intro n bs hbs
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
    simp
  · intro n bs hbs
    exact (BitString.length_of_mem_support_uniformList hbs).le
  · filter_upwards [hsec, Cslib.ForMathlib.Nat.eventually_mul_add_pow_le d 1 2]
      with n hn hshift m hm
    have hsz : 2 ^ m + 2 ≤ 2 ^ (m + 2) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      rw [pow_add]
      omega
    have herr : ((2 : ℝ≥0) ^ (m + 2))⁻¹ ≤ ((2 : ℝ≥0) ^ m)⁻¹ :=
      inv_anti₀ (by positivity) (by gcongr <;> norm_num)
    exact CircuitIndistinguishableAt.of_prg_secure (Generator.mk (G.eval n))
      ((hn (m + 2) (by simpa only [one_mul] using hshift m hm)).mono herr
        |>.of_admissible fun _ ⟨f, hf, hA⟩ => ⟨f, hf.trans hsz, hA⟩)

/-- `SubExpNC0PRG G` implies `SubExpCircuitIndistinguishable` of the derived length-doubling
generator `G.doublingGen` from `BitString.uniformList (2 * n)` at width `2 * n`. -/
theorem SubExpNC0PRG.subExpCircuitIndistinguishable_doublingGen {G : NC0PRGFamily}
    (h : SubExpNC0PRG G) :
    SubExpCircuitIndistinguishable (fun n => 2 * n)
      (fun n => (G.doublingGen n).outputDist.map List.ofFn)
      (fun n => BitString.uniformList (2 * n)) := by
  obtain ⟨_, _, hsec⟩ := h.exists_isSubexponentiallySecure_doublingGen
  exact SubExpCircuitIndistinguishable.of_isSubexponentiallySecure hsec

end Cslib.Crypto.PRG
