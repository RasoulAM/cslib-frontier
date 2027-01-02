/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SubExp.Basic
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Circuit.Boolean.TMToCircuit
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# General PPT postprocessing and integer-root lifting bridges for sub-exponential security

Provides domain-independent reduction combinators for `Cslib.Crypto.CircuitIndistinguishableAt` and
`Cslib.Crypto.SubExpCircuitIndistinguishableWithExp`:

* universal `Game.advantage`-to-`CircuitIndistinguishableAt` lifting;
* compilation of uniform strict-PPT randomized postprocessing (`IsPPTOn`) into a monotone
  polynomial circuit-size overhead transferring `CircuitIndistinguishableAt`;
* integer-root lifting turning concrete polynomial-overhead, polynomial-loss reductions (with
  optional inverse-root and `2 ^ (-κ)` sampling error terms) into
  `SubExpCircuitIndistinguishableWithExp (d + 1)`.

## Main results

* `Cslib.Crypto.subexp_budget_absorb`: pure `ℕ`/`ℝ≥0` budget-absorption inequality absorbing
  additive circuit overhead and multiplicative advantage loss bounded by `2 ^ r` into
  `2 ^ (2 * r + 2)`.
* `Cslib.Crypto.circuitIndistinguishableAt_of_forall_advantage_le`: lift a universal
  `Game.advantage` bound across all Boolean maps `List Bool → Bool` to
  `CircuitIndistinguishableAt` for every circuit size bound.
* `Cslib.Crypto.circuitIndistinguishableAt_bind_isPPTOn`: general uniform strict-PPT postprocessing
  bridge lifting any `IsPPTOn` randomized reduction into `CircuitIndistinguishableAt` with an
  explicit monotone polynomial circuit-size overhead.
* `Cslib.Crypto.subExp_of_concrete_poly_reduction`: general integer-root lifting lemma turning a
  concrete polynomial-overhead, polynomial-loss reduction into
  `SubExpCircuitIndistinguishableWithExp (d + 1)`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Section 9.3.
* [O. Goldreich, *Foundations of Cryptography, Volume 1*][Goldreich2001], Section 3.2.
* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997], Section 4.

Built on `CslibFrontier/Foundations/Data/Nat/NthRootGrowth.lean` (Samuel Schlesinger, Olivia
Daniels) and `CslibFrontier/Probability/PMF/Bind.lean` (Josha Dekker, Devon Tuma, Kexing Ying,
Karn Seth, Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto

open Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Probability Turing.MultiTapeTM Filter
open scoped ENNReal NNReal

/-- Pure `ℕ`/`ℝ≥0` budget-absorption inequality: whenever `m ≤ r`, `overhead ≤ 2 ^ r`, and
`loss ≤ 2 ^ r`, the inner budget `2 ^ (2 * r + 2)` simultaneously absorbs `2 ^ m + overhead` and
reduces `loss * (2 ^ (2 * r + 2))⁻¹` to at most `(2 ^ m)⁻¹`. -/
theorem subexp_budget_absorb {m r overhead loss : ℕ}
    (hmr : m ≤ r) (hov : overhead ≤ 2 ^ r) (hloss : loss ≤ 2 ^ r) :
    2 ^ m + overhead ≤ 2 ^ (2 * r + 2) ∧
      (loss : ℝ≥0) * ((2 : ℝ≥0) ^ (2 * r + 2))⁻¹ ≤ ((2 : ℝ≥0) ^ m)⁻¹ := by
  constructor
  · have h1 : 2 ^ m ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hmr
    calc 2 ^ m + overhead ≤ 2 ^ r + 2 ^ r := Nat.add_le_add h1 hov
      _ = 2 ^ (r + 1) := by rw [← two_mul, pow_succ']
      _ ≤ 2 ^ (2 * r + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  · have hsplit : ((2 : ℝ≥0) ^ (2 * r + 2)) =
        (2 : ℝ≥0) ^ r * (2 : ℝ≥0) ^ r * (2 : ℝ≥0) ^ 2 := by
      rw [← pow_add, ← pow_add, show r + r + 2 = 2 * r + 2 by omega]
    have hloss' : (loss : ℝ≥0) ≤ (2 : ℝ≥0) ^ r := by exact_mod_cast hloss
    have hinv : ((2 : ℝ≥0) ^ r * (2 : ℝ≥0) ^ 2)⁻¹ ≤ ((2 : ℝ≥0) ^ m)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      have hmr' : (2 : ℝ≥0) ^ m ≤ (2 : ℝ≥0) ^ r := by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hmr
      simpa only [mul_one] using mul_le_mul' hmr' (by norm_num : (1 : ℝ≥0) ≤ (2 : ℝ≥0) ^ 2)
    calc (loss : ℝ≥0) * ((2 : ℝ≥0) ^ (2 * r + 2))⁻¹
        ≤ (2 : ℝ≥0) ^ r * ((2 : ℝ≥0) ^ r * ((2 : ℝ≥0) ^ r * (2 : ℝ≥0) ^ 2))⁻¹ := by
          rw [hsplit, mul_assoc]
          exact mul_le_mul_left hloss' _
      _ = ((2 : ℝ≥0) ^ r * (2 : ℝ≥0) ^ 2)⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      _ ≤ ((2 : ℝ≥0) ^ m)⁻¹ := hinv

/-- Lift a universal `Game.advantage` bound across all Boolean maps `List Bool → Bool` to
`CircuitIndistinguishableAt` for every circuit size bound `sizeBound`. -/
theorem circuitIndistinguishableAt_of_forall_advantage_le {w sizeBound : ℕ} {ε : ℝ≥0}
    {X Y : PMF (List Bool)}
    (hX : ∀ bs ∈ X.support, bs.length ≤ w) (hY : ∀ bs ∈ Y.support, bs.length ≤ w)
    (hadv : ∀ f : List Bool → Bool, Game.advantage (X.map f) (Y.map f) ≤ ε) :
    CircuitIndistinguishableAt w sizeBound ε X Y :=
  ⟨hX, hY, fun D _ => hadv fun bs => D.eval interpretation (toFixedBitString w bs) 0⟩

private theorem bind_map_eq_bind_coins {α β : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {prog : α → ProbComp β}
    {evalRed : List Bool → List Bool → List Bool} {c dCoin wIn : ℕ}
    (hlaw : ∀ a length, c * ((encIn a).length + 1) ^ dCoin ≤ length →
      (ProbComp.eval (prog a)).map encOut =
        (BitString.uniformList length).map fun coins => evalRed coins (encIn a))
    (P : PMF α) (hP : ∀ bs ∈ (P.map encIn).support, bs.length ≤ wIn) :
    P.bind (fun a => (ProbComp.eval (prog a)).map encOut) =
      (BitString.uniformList (c * (wIn + 1) ^ dCoin)).bind fun coins =>
        (P.map encIn).map (evalRed coins) := by
  have hcongr :
      P.bind (fun a => (ProbComp.eval (prog a)).map encOut) =
        P.bind fun a =>
          (BitString.uniformList (c * (wIn + 1) ^ dCoin)).map fun coins =>
            evalRed coins (encIn a) := by
    refine PMF.bind_congr_on_support P _ _ fun a ha => hlaw a _ ?_
    have hlen : (encIn a).length ≤ wIn :=
      hP (encIn a) ((PMF.mem_support_map_iff encIn P (encIn a)).mpr ⟨a, ha, rfl⟩)
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) dCoin)
  rw [hcongr]
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  exact PMF.bind_comm P (BitString.uniformList (c * (wIn + 1) ^ dCoin)) _

/-- **General PPT-to-circuit postprocessing lemma**: any uniform strict-PPT randomized reduction
`prog : α → ProbComp β` (`IsPPTOn encIn encOut prog`) compiles into a monotone polynomially
bounded circuit-size overhead `p (wIn + wOut)` transferring `CircuitIndistinguishableAt` across
`bind (fun a => (ProbComp.eval (prog a)).map encOut)`. -/
theorem circuitIndistinguishableAt_bind_isPPTOn {α β : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {prog : α → ProbComp β}
    (hprog : IsPPTOn encIn encOut prog) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ Monotone p ∧
      ∀ {wIn wOut sizeBound : ℕ} {err : ℝ≥0} {X Y : PMF α},
        (∀ a ∈ X.support, ∀ b ∈ (ProbComp.eval (prog a)).support, (encOut b).length ≤ wOut) →
        (∀ a ∈ Y.support, ∀ b ∈ (ProbComp.eval (prog a)).support, (encOut b).length ≤ wOut) →
        CircuitIndistinguishableAt wIn (sizeBound + p (wIn + wOut)) err
          (X.map encIn) (Y.map encIn) →
        CircuitIndistinguishableAt wOut sizeBound err
          (X.bind fun a => (ProbComp.eval (prog a)).map encOut)
          (Y.bind fun a => (ProbComp.eval (prog a)).map encOut) := by
  obtain ⟨c, dCoin, evalRed, hevalRed, hlaw⟩ := hprog.exists_padded_coin_evaluator
  have hframed : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        Cslib.Encoding.delimit (evalRed p.1 (Cslib.Encoding.undelimit p.2)))
      (encProd encBits encBits) encBits := by
    fun_prop
  obtain ⟨q, hqPoly, hqMono, hq⟩ :=
    exists_multiOutput_circuit_of_computableInPolyTime_aux hframed
  refine ⟨fun n => q (c * (n + 1) ^ dCoin + (2 * n + 2)), by fun_prop,
    fun a b hab => hqMono (by gcongr), fun {wIn wOut sizeBound err X Y} hXout hYout hind => ?_⟩
  have hXin := hind.1
  have hYin := hind.2.1
  rw [bind_map_eq_bind_coins hlaw X hXin, bind_map_eq_bind_coins hlaw Y hYin]
  refine CircuitIndistinguishableAt.bind_of_support
    (BitString.uniformList (c * (wIn + 1) ^ dCoin)) _ _ fun coins hcoins => ?_
  obtain ⟨R, hRsize, hReval⟩ := hq coins (2 * wIn + 1) (2 * wOut + 1)
  have hcoinLen : coins.length = c * (wIn + 1) ^ dCoin :=
    BitString.length_of_mem_support_uniformList hcoins
  have hRbound : R.size ≤ q (c * (wIn + wOut + 1) ^ dCoin + (2 * (wIn + wOut) + 2)) := by
    refine hRsize.trans (hqMono ?_)
    have hpow : c * (wIn + 1) ^ dCoin ≤ c * (wIn + wOut + 1) ^ dCoin := by gcongr; omega
    simp only [encBits_apply, hcoinLen]
    omega
  have hout (P : PMF α)
      (hPin : ∀ bs ∈ (P.map encIn).support, bs.length ≤ wIn)
      (hPout : ∀ a ∈ P.support, ∀ b ∈ (ProbComp.eval (prog a)).support, (encOut b).length ≤ wOut) :
      ∀ bs ∈ (P.map encIn).support, (evalRed coins bs).length ≤ wOut := by
    intro bs hbs
    supp_cases hbs with ⟨a, ha, rfl⟩
    have hlenA : (encIn a).length ≤ wIn :=
      hPin (encIn a) (by simp only [supp_norm]; exact ⟨a, ha, rfl⟩)
    have hmem : evalRed coins (encIn a) ∈ ((ProbComp.eval (prog a)).map encOut).support := by
      have hlenBound : c * ((encIn a).length + 1) ^ dCoin ≤ c * (wIn + 1) ^ dCoin :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hlenA 1) dCoin)
      rw [hlaw a _ hlenBound]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨coins, hcoins, rfl⟩
    supp_cases hmem with ⟨b, hb, hbeq⟩
    rw [← hbeq]
    exact hPout a ha b hb
  refine CircuitIndistinguishableAt.map_circuit R hRbound
    (hout X hXin hXout) (hout Y hYin hYout) ?_ ?_ hind
  · intro bs hbs
    have h := hReval (toFixedBitString wIn bs)
    rw [undelimit_ofFn_toFixedBitString (hXin bs hbs)] at h
    exact h
  · intro bs hbs
    have h := hReval (toFixedBitString wIn bs)
    rw [undelimit_ofFn_toFixedBitString (hYin bs hbs)] at h
    exact h

private theorem mul_inv_two_pow_le_quarter {a t m r : ℕ}
    (ha : 4 * a ≤ 2 ^ t) (hmtr : m + t + 2 ≤ r) :
    (a : ℝ≥0) * ((2 : ℝ≥0) ^ r)⁻¹ ≤ (1 / 4 : ℝ≥0) * ((2 : ℝ≥0) ^ m)⁻¹ := by
  have hnat : 4 * a * 2 ^ m ≤ 2 ^ r := calc
    4 * a * 2 ^ m ≤ 2 ^ t * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) ha
    _ = 2 ^ (m + t) := by rw [← pow_add, add_comm]
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : (a : ℝ≥0) * ((2 : ℝ≥0) ^ m * 4) ≤ (2 : ℝ≥0) ^ r := by
    have h1' : ((4 * a * 2 ^ m : ℕ) : ℝ≥0) ≤ ((2 ^ r : ℕ) : ℝ≥0) := by exact_mod_cast hnat
    push_cast at h1'
    calc
      (a : ℝ≥0) * ((2 : ℝ≥0) ^ m * 4) = 4 * (a : ℝ≥0) * (2 : ℝ≥0) ^ m := by ring
      _ ≤ (2 : ℝ≥0) ^ r := h1'
  rw [← div_eq_mul_inv, one_div, mul_comm ((4 : ℝ≥0)⁻¹), ← mul_inv, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h1

private theorem eventually_le_two_pow_nthRoot {d : ℕ} (hd : 0 < d) {f : ℕ → ℕ}
    (hf : PolynomiallyBounded f) : ∀ᶠ κ in atTop, f κ ≤ 2 ^ Nat.nthRoot d κ := by
  obtain ⟨C, k, hCk⟩ := polynomiallyBounded_iff_le.mp hf
  filter_upwards [Nat.eventually_mul_pow_le_two_pow_nthRoot hd C k] with κ hκ
  exact (hCk κ).trans hκ

/-- **General integer-root sub-exponential lifting theorem**: if `(X_in, Y_in)` is
`SubExpCircuitIndistinguishableWithExp d wIn` and a concrete reduction maps
`CircuitIndistinguishableAt (wIn κ) (sizeBound + overhead κ) err` to
`CircuitIndistinguishableAt (wOut κ) sizeBound (loss κ * err + invScale * (2 ^ Nat.nthRoot d κ)⁻¹ +
sampPoly κ / 2 ^ κ)` with polynomially bounded `overhead`, `loss`, `invScale`, and `sampPoly`,
then `(X_out, Y_out)` is `SubExpCircuitIndistinguishableWithExp (d + 1) wOut`. -/
theorem subExp_of_concrete_poly_reduction {d : ℕ} {wIn wOut : ℕ → ℕ}
    {X_in Y_in X_out Y_out : ℕ → PMF (List Bool)}
    {overhead loss invScale sampPoly : ℕ → ℕ}
    (hIn : SubExpCircuitIndistinguishableWithExp d wIn X_in Y_in)
    (hXout : ∀ κ, ∀ bs ∈ (X_out κ).support, bs.length ≤ wOut κ)
    (hYout : ∀ κ, ∀ bs ∈ (Y_out κ).support, bs.length ≤ wOut κ)
    (hoverhead : PolynomiallyBounded overhead)
    (hloss : PolynomiallyBounded loss)
    (hinvScale : PolynomiallyBounded invScale)
    (hsamp : PolynomiallyBounded sampPoly)
    (hred : ∀ᶠ κ in atTop, ∀ (sizeBound : ℕ) (err : ℝ≥0),
      CircuitIndistinguishableAt (wIn κ) (sizeBound + overhead κ) err (X_in κ) (Y_in κ) →
      CircuitIndistinguishableAt (wOut κ) sizeBound
        ((loss κ : ℝ≥0) * err +
          (invScale κ : ℝ≥0) * ((2 : ℝ≥0) ^ Nat.nthRoot d κ)⁻¹ +
          (sampPoly κ : ℝ≥0) / (2 : ℝ≥0) ^ κ)
        (X_out κ) (Y_out κ)) :
    SubExpCircuitIndistinguishableWithExp (d + 1) wOut X_out Y_out := by
  obtain ⟨hd, -, -, hsecIn⟩ := hIn
  have hd1 : 0 < d + 1 := Nat.succ_pos d
  have hshift := Cslib.ForMathlib.Nat.eventually_mul_add_pow_le d 2 4
  have hov := eventually_le_two_pow_nthRoot hd (show PolynomiallyBounded (fun κ => 2 * overhead κ)
    by fun_prop)
  have hlo := eventually_le_two_pow_nthRoot hd1 (show PolynomiallyBounded (fun κ => 4 * loss κ)
    by fun_prop)
  have hin := eventually_le_two_pow_nthRoot hd1 (show PolynomiallyBounded (fun κ => 4 * invScale κ)
    by fun_prop)
  have hsa := eventually_le_two_pow_nthRoot hd1 (show PolynomiallyBounded (fun κ => 4 * sampPoly κ)
    by fun_prop)
  refine ⟨hd1, hXout, hYout, ?_⟩
  filter_upwards [hsecIn, hred, hshift, hov, hlo, hin, hsa] with
    κ hκIn hκRed hκShift hκOv hκLo hκInSc hκSa m hm
  set r := Nat.nthRoot d κ
  set t := Nat.nthRoot (d + 1) κ
  have hr : r ^ d ≤ κ := Nat.pow_nthRoot_le (Or.inl hd.ne')
  have ht : t ^ (d + 1) ≤ κ := Nat.pow_nthRoot_le (Or.inl hd1.ne')
  have hmt : m ≤ t := (Nat.le_nthRoot_iff hd1.ne').2 hm
  have htr : 2 * t + 4 ≤ r := (Nat.le_nthRoot_iff hd.ne').2 (hκShift t ht)
  have hrk : r ≤ κ := (Nat.le_self_pow (Nat.ne_of_gt hd) r).trans hr
  have hsz : 2 ^ m + overhead κ ≤ 2 ^ r := by
    have h2m : 2 * 2 ^ m ≤ 2 ^ r := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hind := hκRed (2 ^ m) ((2 : ℝ≥0) ^ r)⁻¹ ((hκIn r hr).mono hsz le_rfl)
  refine hind.mono le_rfl ?_
  have hb1 : (loss κ : ℝ≥0) * ((2 : ℝ≥0) ^ r)⁻¹ ≤ (1 / 4 : ℝ≥0) * ((2 : ℝ≥0) ^ m)⁻¹ :=
    mul_inv_two_pow_le_quarter hκLo (by omega)
  have hb2 : (invScale κ : ℝ≥0) * ((2 : ℝ≥0) ^ r)⁻¹ ≤ (1 / 4 : ℝ≥0) * ((2 : ℝ≥0) ^ m)⁻¹ :=
    mul_inv_two_pow_le_quarter hκInSc (by omega)
  have hb3 : (sampPoly κ : ℝ≥0) / (2 : ℝ≥0) ^ κ ≤ (1 / 4 : ℝ≥0) * ((2 : ℝ≥0) ^ m)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_inv_two_pow_le_quarter hκSa (by omega)
  calc
    (loss κ : ℝ≥0) * ((2 : ℝ≥0) ^ r)⁻¹ + (invScale κ : ℝ≥0) * ((2 : ℝ≥0) ^ r)⁻¹ +
        (sampPoly κ : ℝ≥0) / (2 : ℝ≥0) ^ κ
      ≤ (1 / 4 : ℝ≥0) * ((2 : ℝ≥0) ^ m)⁻¹ + (1 / 4 : ℝ≥0) * ((2 : ℝ≥0) ^ m)⁻¹ +
          (1 / 4 : ℝ≥0) * ((2 : ℝ≥0) ^ m)⁻¹ := add_le_add (add_le_add hb1 hb2) hb3
    _ = ((1 / 4 : ℝ≥0) + 1 / 4 + 1 / 4) * ((2 : ℝ≥0) ^ m)⁻¹ := by ring
    _ ≤ 1 * ((2 : ℝ≥0) ^ m)⁻¹ :=
      mul_le_mul_of_nonneg_right (by rw [← NNReal.coe_le_coe]; push_cast; norm_num) zero_le
    _ = ((2 : ℝ≥0) ^ m)⁻¹ := one_mul _

end Cslib.Crypto
