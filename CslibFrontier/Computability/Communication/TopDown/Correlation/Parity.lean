/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.AverageCase
public import CslibFrontier.Computability.Communication.RoundProtocol
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Computability.Circuit.Boolean.XorLemma
import CslibFrontier.Computability.Communication.TopDown.Correlation.Density
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Purely top-down protocol hard-core lemma and Yao XOR correlation decay for parity

This module amplifies the purely top-down constant-error parity bound
(`RoundProtocol.agreement_parity_lt_of_triangular`) into inverse-polynomial (polynomially small)
correlation decay against parity using only protocol-level combinators
(`RoundProtocol.restrictBlock`, `RoundProtocol.restrictSuffix`,
`RoundProtocol.strictMajorityProtocol`), Impagliazzo's hard-core lemma [Impagliazzo1995]
(`exists_hardCoreMeasure_kwRoundProtocol`), and Yao's XOR lemma [Yao1982]
(`RoundProtocol.abs_agreement_parity_sub_half_le`), with no switching lemma. The tail term
`(127 / 128) ^ r` decays exponentially in `r` only down to the additive hard-core floor `ε₀`;
because `RoundProtocol.strictMajorityProtocol` encodes the `T`-bit evaluation vector over
`(Fin T → Bool) ⊕ Fin T ⊕ M` and adds `2` rounds, the hard-core and alphabet-budget hypotheses
force `ε₀ = Ω_d((r / n) ^ (1 / (2 * (d + 1))))`, yielding optimal decay
`O_d((log n / n) ^ (1 / (2 * (d + 1))))` in `n` (see the circuit corollary
`Cslib.Circuits.Boolean.Unbounded.abs_agreement_parity_sub_half_le_rpow` in
`CslibFrontier.Computability.Circuit.Boolean.TopDownCorrelation`).

## Main definitions

* `Cslib.Communication.RoundProtocol.restrictBlock`: restrict a multi-block KW protocol to one
  block.
* `Cslib.Communication.RoundProtocol.restrictSuffix`: fix the trailing bits of a KW protocol.
* `Cslib.Communication.RoundProtocol.strictMajorityProtocol`: combine `T` KW protocols into a
  `(d + 2)`-round KW protocol for their strict majority.

## Main results

* `Cslib.Communication.exists_hardCoreMeasure_kwRoundProtocol`: Impagliazzo's hard-core lemma for
  `KWRoundProtocol`s.
* `Cslib.Communication.RoundProtocol.abs_agreement_parity_sub_half_le`: purely top-down
  correlation decay for `KWRoundProtocol`s against parity.

## References

* [O. Korten, *Top-Down Lower Bounds for All Depths*][Korten2026]
* [R. Impagliazzo, *Hard-core distributions for somewhat hard problems*][Impagliazzo1995]
* [A. C. Yao, *Theory and applications of trapdoor functions*][Yao1982]
-/

public section

namespace Cslib.Communication

open Cslib.BitString Cslib.Circuits.Frontier Finset
open scoped BigOperators

namespace RoundProtocol

variable {M : Type*}

/-- Restrict a multi-block KW protocol `P` on `r * m` bits to block `i` by fixing all other blocks
to `t` and optionally negating the output when `b = true`. Preserves both rounds and alphabet. -/
@[expose] def restrictBlock {r m d : ℕ} (P : KWRoundProtocol (Fin (r * m)) M d)
    (i : Fin r) (t : Fin r → BitString m) (b : Bool) : KWRoundProtocol (Fin m) M d :=
  let φ : BitString m → BitString (r * m) :=
    fun y => BitString.blocksEquiv.symm (Function.update t i y)
  let Q := (P.comap φ φ).mapOutput fun p => (finProdFinEquiv.symm p).2
  if b then Q.swapPlayers else Q

/-- Restricting a multi-block KW protocol for `g` to block `i` solves the restricted KW game. -/
theorem restrictBlock_solvesKW {r m d : ℕ} {g : BitString (r * m) → Bool}
    {P : KWRoundProtocol (Fin (r * m)) M d} (hP : P.SolvesKW g)
    (i : Fin r) (t : Fin r → BitString m) (b : Bool) :
    (P.restrictBlock i t b).SolvesKW
      (fun y => g (BitString.blocksEquiv.symm (Function.update t i y)) ^^ b) := by
  let φ : BitString m → BitString (r * m) :=
    fun y => BitString.blocksEquiv.symm (Function.update t i y)
  have hbase : ((P.comap φ φ).mapOutput fun p => (finProdFinEquiv.symm p).2).SolvesKW
      (fun y => g (φ y)) := by
    intro x y hx hy
    rw [run_mapOutput, run_comap]
    have hdiff : φ x (P.run (φ x) (φ y)) ≠ φ y (P.run (φ x) (φ y)) := hP (φ x) (φ y) hx hy
    set p := P.run (φ x) (φ y)
    have hcoord : (finProdFinEquiv.symm p).1 = i := by
      by_contra hne
      apply hdiff
      simp only [φ, BitString.blocksEquiv_symm_apply, Function.update_of_ne hne]
    simpa only [DiffersAt, φ, BitString.blocksEquiv_symm_apply, hcoord,
      Function.update_self] using hdiff
  cases b
  · simpa [restrictBlock, φ] using hbase
  · simpa [restrictBlock, φ] using hbase.swapPlayers

/-- Restrict a KW protocol on `a + b` bits by fixing the last `b` bits to `z` and optionally
negating when `flip = true`. Preserves both rounds and alphabet. -/
@[expose] def restrictSuffix {a b d : ℕ} (ha : 0 < a)
    (P : KWRoundProtocol (Fin (a + b)) M d) (z : BitString b) (flip : Bool) :
    KWRoundProtocol (Fin a) M d :=
  let φ : BitString a → BitString (a + b) := fun y => Fin.append y z
  let proj : Fin (a + b) → Fin a := fun p =>
    if h : p.val < a then ⟨p.val, h⟩ else ⟨0, ha⟩
  let Q := (P.comap φ φ).mapOutput proj
  if flip then Q.swapPlayers else Q

/-- Restricting the trailing `b` bits of a KW protocol for `g` solves the prefix KW game. -/
theorem restrictSuffix_solvesKW {a b d : ℕ} (ha : 0 < a) {g : BitString (a + b) → Bool}
    {P : KWRoundProtocol (Fin (a + b)) M d} (hP : P.SolvesKW g)
    (z : BitString b) (flip : Bool) :
    (P.restrictSuffix ha z flip).SolvesKW (fun y => g (Fin.append y z) ^^ flip) := by
  let φ : BitString a → BitString (a + b) := fun y => Fin.append y z
  let proj : Fin (a + b) → Fin a := fun p =>
    if h : p.val < a then ⟨p.val, h⟩ else ⟨0, ha⟩
  have hbase : ((P.comap φ φ).mapOutput proj).SolvesKW (fun y => g (φ y)) := by
    intro x y hx hy
    rw [run_mapOutput, run_comap]
    have hdiff : φ x (P.run (φ x) (φ y)) ≠ φ y (P.run (φ x) (φ y)) := hP (φ x) (φ y) hx hy
    set p := P.run (φ x) (φ y)
    have hlt : p.val < a := by
      by_contra hge
      have hge' : a ≤ p.val := not_lt.mp hge
      let q : Fin b := ⟨p.val - a, by omega⟩
      have hp : p = Fin.natAdd a q := Fin.ext (by simp [q]; omega)
      apply hdiff
      dsimp only [φ]
      rw [hp, Fin.append_right, Fin.append_right]
    have hp : p = Fin.castAdd b ⟨p.val, hlt⟩ := Fin.ext rfl
    simp only [DiffersAt, proj, hlt, ↓reduceDIte]
    dsimp only [φ] at hdiff
    rw [hp, Fin.append_left, Fin.append_left] at hdiff
    exact hdiff
  cases flip
  · simpa [restrictSuffix, φ, proj] using hbase
  · simpa [restrictSuffix, φ, proj] using hbase.swapPlayers

/-- **Two-round strict-majority protocol combinator**: given `T` Boolean functions `g : Fin T →
BitString m → Bool` and `d`-round KW protocols `P l` for each `g l`, Alice first sends the
`T`-bit evaluation vector `fun l => g l x`, Bob responds with an index `l : Fin T` where
`g l x = false` and `g l y = true`, and both then run `P l`. Uses `d + 2` rounds and alphabet
`(Fin T → Bool) ⊕ Fin T ⊕ M`. -/
@[expose] def strictMajorityProtocol {m T d : ℕ} (hT : 0 < T)
    (g : Fin T → BitString m → Bool)
    (P : (l : Fin T) → KWRoundProtocol (Fin m) M d) :
    KWRoundProtocol (Fin m) ((Fin T → Bool) ⊕ Fin T ⊕ M) (d + 2) :=
  let liftM : ∀ {k : ℕ}, KWRoundProtocol (Fin m) M k →
      KWRoundProtocol (Fin m) ((Fin T → Bool) ⊕ Fin T ⊕ M) k
    | _, .output i => .output i
    | _, .alice send next =>
      (RoundProtocol.alice send next).embedAlphabet (fun a => Sum.inr (Sum.inr a)) fun
        | Sum.inr (Sum.inr a) => a
        | _ => send (fun _ => false)
    | _, .bob send next =>
      (RoundProtocol.bob send next).embedAlphabet (fun a => Sum.inr (Sum.inr a)) fun
        | Sum.inr (Sum.inr a) => a
        | _ => send (fun _ => false)
  .alice (fun x => Sum.inl (fun l => g l x)) fun
    | Sum.inl v =>
      .bob (fun y =>
          match Fin.find? fun l => (!v l) && g l y with
          | some l => Sum.inr (Sum.inl l)
          | none => Sum.inr (Sum.inl ⟨0, hT⟩)) fun
        | Sum.inr (Sum.inl l) => liftM (P l)
        | _ => liftM (P ⟨0, hT⟩)
    | _ =>
      .bob (fun _ => Sum.inr (Sum.inl ⟨0, hT⟩)) fun _ => liftM (P ⟨0, hT⟩)

/-- `strictMajorityProtocol` solves the KW game of the pointwise strict majority of `g`. -/
theorem strictMajorityProtocol_solvesKW {m T d : ℕ} (hT : 0 < T)
    {g : Fin T → BitString m → Bool}
    {P : (l : Fin T) → KWRoundProtocol (Fin m) M d}
    (hP : ∀ l, (P l).SolvesKW (g l)) :
    (strictMajorityProtocol hT g P).SolvesKW (fun x => strictMajority T (fun l => g l x)) := by
  intro x y hx hy
  have hx' : weight (fun l => g l x) ≤ T / 2 := strictMajority_eq_false_iff.mp hx
  have hy' : T / 2 < weight (fun l => g l y) := strictMajority_eq_true_iff.mp hy
  have hex : ∃ l : Fin T, g l x = false ∧ g l y = true := by
    by_contra! hall
    have hsub : (univ.filter fun l : Fin T => g l y = true) ⊆
        (univ.filter fun l : Fin T => g l x = true) := by
      intro l hl
      have hly : g l y = true := (mem_filter.mp hl).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      cases hlx : g l x with
      | true => rfl
      | false => exact absurd hly (hall l hlx)
    have hle := card_le_card hsub
    change weight (fun l => g l y) ≤ weight (fun l => g l x) at hle
    omega
  simp only [strictMajorityProtocol, run_alice, run_bob]
  cases hf : Fin.find? (fun l : Fin T => (!g l x) && g l y) with
  | none =>
    obtain ⟨l, hlx, hly⟩ := hex
    have := Fin.find?_eq_none_iff.mp hf l
    simp [hlx, hly] at this
  | some l =>
    have hcond : (!g l x) && g l y = true := Fin.eq_true_of_find?_eq_some hf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    have hPl := hP l x y hcond.1 hcond.2
    dsimp only
    generalize P l = Q at hPl ⊢
    cases Q with
    | output _ => exact hPl
    | alice _ _ | bob _ _ => rwa [run_embedAlphabet _ _ (fun _ => rfl)]

end RoundProtocol

section HardCoreAndXor

private theorem agreement_eq_expect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : (ι → Bool) → Bool) :
    agreement {x | f x = true} {x | g x = true} =
      𝔼 x : ι → Bool, if g x = f x then (1 : ℝ) else 0 := by
  rw [agreement_eq_card_div]
  simp [Fintype.expect_eq_sum_div_card]

private theorem agreement_reindex {ι κ : Type*} [Finite ι] [Finite κ] (e : ι ≃ κ)
    (f g : (κ → Bool) → Bool) :
    agreement {x | f (x ∘ e.symm) = true} {x | g (x ∘ e.symm) = true} =
      agreement {x | f x = true} {x | g x = true} := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  rw [agreement_eq_expect, agreement_eq_expect]
  exact Fintype.expect_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ fun _ => rfl

/-- **Impagliazzo's hard-core lemma for `KWRoundProtocol`s** [Impagliazzo1995]: if every Boolean
function admitting a `(d + 2)`-round KW protocol over `(Fin T → Bool) ⊕ Fin T ⊕ M` agrees with `f`
on at most a `1 - δ` fraction of inputs (with `0 < δ ≤ 1`, `0 < ε`, and
`1 ≤ 3 * ε ^ 2 * δ ^ 2 * T`), then there exists a measure `μ` of density at least `δ` on which
every Boolean function admitting a `d`-round KW protocol over `M` agrees with `f` on at most a
`1 / 2 + ε` fraction of `μ`. -/
theorem exists_hardCoreMeasure_kwRoundProtocol {n d T : ℕ} {M : Type*}
    {f : BooleanFunction n} {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    (hT : 1 ≤ 3 * ε ^ 2 * δ ^ 2 * T)
    (hf : ∀ (h : BooleanFunction n)
      (P : KWRoundProtocol (Fin n) ((Fin T → Bool) ⊕ Fin T ⊕ M) (d + 2)),
      P.SolvesKW h → agreement {x | f x = true} {x | h x = true} ≤ 1 - δ) :
    ∃ μ : BitString n → ℝ,
      (∀ x, μ x ∈ Set.Icc (0 : ℝ) 1) ∧
      δ * 2 ^ n ≤ ∑ x, μ x ∧
      ∀ (g : BooleanFunction n) (P : KWRoundProtocol (Fin n) M d),
        P.SolvesKW g → ∑ x with g x = f x, μ x ≤ (1 / 2 + ε) * ∑ x, μ x := by
  obtain ⟨μ, hμIcc, hμmass, hμhard⟩ :=
    Cslib.Circuits.Boolean.exists_hardCoreMeasure_of_strictMajority_closed (f := f)
      (Small := fun g => ∃ P : KWRoundProtocol (Fin n) M d, P.SolvesKW g)
      (Large := fun h =>
        ∃ P : KWRoundProtocol (Fin n) ((Fin T → Bool) ⊕ Fin T ⊕ M) (d + 2), P.SolvesKW h)
      hδ hε hT
      (fun j hjpos_imp hjT gs hgs => by
        have hjpos : 0 < j := hjpos_imp hδ1
        choose Ps hPs using hgs
        let emb : ((Fin j → Bool) ⊕ Fin j ⊕ M) → ((Fin T → Bool) ⊕ Fin T ⊕ M)
          | Sum.inl v => Sum.inl fun l => if h : l.val < j then v ⟨l.val, h⟩ else false
          | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl (Fin.castLE hjT.le l))
          | Sum.inr (Sum.inr a) => Sum.inr (Sum.inr a)
        let ret : ((Fin T → Bool) ⊕ Fin T ⊕ M) → ((Fin j → Bool) ⊕ Fin j ⊕ M)
          | Sum.inl v => Sum.inl fun l => v (Fin.castLE hjT.le l)
          | Sum.inr (Sum.inl l) =>
            if h : l.val < j then Sum.inr (Sum.inl ⟨l.val, h⟩) else Sum.inr (Sum.inl ⟨0, hjpos⟩)
          | Sum.inr (Sum.inr a) => Sum.inr (Sum.inr a)
        have hret_emb (u : (Fin j → Bool) ⊕ Fin j ⊕ M) : ret (emb u) = u := by
          rcases u with v | l | a
          · simp only [emb, ret, Sum.inl.injEq]
            funext l
            simp [l.isLt]
          · simp [emb, ret, l.isLt]
          · rfl
        exact ⟨(RoundProtocol.strictMajorityProtocol hjpos gs Ps).embedAlphabet emb ret,
          (RoundProtocol.strictMajorityProtocol_solvesKW hjpos hPs).embedAlphabet emb ret hret_emb⟩)
      (fun h ⟨P, hP⟩ => by
        have hb := hf h P hP
        rwa [agreement_eq_card_div, Fintype.card_fin] at hb)
  exact ⟨μ, hμIcc, hμmass, fun g P hP => hμhard g ⟨P, hP⟩⟩

private theorem parity_mul_eq_xorPower (r m : ℕ) :
    parity (r * m) = Cslib.Circuits.Boolean.xorPower (parity m) r := by
  funext x
  change parityOn univ x = parityOn univ fun i : Fin r => parityOn univ (BitString.block x i)
  simp only [parityOn_eq_sum, BitString.block_apply]
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv finProdFinEquiv
    (fun p : Fin r × Fin m => x (finProdFinEquiv p)) x fun _ => rfl).symm

private theorem parity_append {a b : ℕ} (y : BitString a) (z : BitString b) :
    parity (a + b) (Fin.append y z) = (parity a y ^^ parity b z) := by
  simp only [parity, parityOn_eq_sum, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Bool.add_eq_xor]

private theorem exists_suffix_agreement_parity_le {a b : ℕ} (g : BitString (a + b) → Bool) :
    ∃ z : BitString b,
      agreement {x | parity (a + b) x = true} {x | g x = true} ≤
        agreement {y | parity a y = true} {y | (g (Fin.append y z) ^^ parity b z) = true} := by
  have havg : agreement {x | parity (a + b) x = true} {x | g x = true} =
      𝔼 z : BitString b,
        agreement {y | parity a y = true} {y | (g (Fin.append y z) ^^ parity b z) = true} := by
    simp_rw [agreement_eq_expect]
    rw [← Fintype.expect_equiv (Fin.appendEquiv a b)
      (fun p : BitString a × BitString b =>
        if g (Fin.append p.1 p.2) = parity (a + b) (Fin.append p.1 p.2) then (1 : ℝ) else 0)
      (fun x => if g x = parity (a + b) x then (1 : ℝ) else 0) (fun _ => rfl),
      Fintype.expect_prod_type, Finset.expect_comm]
    refine expect_congr rfl fun z _ => expect_congr rfl fun y _ => ?_
    rw [parity_append]
    cases g (Fin.append y z) <;> cases parity a y <;> cases parity b z <;> rfl
  by_contra! hall
  have hlt : (𝔼 z : BitString b,
      agreement {y | parity a y = true} {y | (g (Fin.append y z) ^^ parity b z) = true}) <
      𝔼 _z : BitString b, agreement {x | parity (a + b) x = true} {x | g x = true} :=
    Finset.expect_lt_expect (fun z _ => (hall z).le) ⟨fun _ => false, mem_univ _, hall _⟩
  rw [Fintype.expect_const] at hlt
  linarith

namespace RoundProtocol

variable {M : Type*} [Fintype M]

private theorem nonneg_mBits_of_alphabet_bound {T : ℕ} {mBits : ℝ}
    (hM : ((2 : ℝ) ^ T + T + Fintype.card M) ≤ (2 : ℝ) ^ mBits) : 0 ≤ mBits := by
  have h1 : (2 : ℝ) ^ (0 : ℝ) ≤ (2 : ℝ) ^ mBits := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ T := one_le_pow₀ (by norm_num)
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have hM0 : (0 : ℝ) ≤ Fintype.card M := Nat.cast_nonneg _
    rw [Real.rpow_zero]
    linarith
  exact (Real.rpow_le_rpow_left_iff one_lt_two).mp h1

private theorem agreement_parity_mul_le {d r m T : ℕ}
    (P : KWRoundProtocol (Fin (r * m)) M d) {g : BitString (r * m) → Bool} (hsol : P.SolvesKW g)
    {mBits ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀' : ε₀ ≤ 1 / 2)
    (hT : 1 ≤ 3 * ε₀ ^ 2 * (1 / 128) ^ 2 * T)
    (hM : ((2 : ℝ) ^ T + T + Fintype.card M) ≤ (2 : ℝ) ^ mBits)
    (hbudget : 128 * (194 : ℝ) ^ ((d + 1) * d / 2) * (32768 * (mBits + 3)) ^ (d + 1) ≤ (m : ℝ)) :
    agreement {x | parity (r * m) x = true} {x | g x = true} ≤
      1 / 2 + ε₀ + (1 / 2 - ε₀) * (127 / 128 : ℝ) ^ r := by
  have hmBits : 0 ≤ mBits := nonneg_mBits_of_alphabet_bound hM
  have hcardM : (Fintype.card ((Fin T → Bool) ⊕ Fin T ⊕ M) : ℝ) ≤ (2 : ℝ) ^ mBits := by
    simpa only [Fintype.card_sum, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, add_assoc] using hM
  obtain ⟨μ, hμIcc, hμmass, hμhard⟩ :=
    exists_hardCoreMeasure_kwRoundProtocol (n := m) (d := d) (T := T) (M := M)
      (f := parity m) (δ := 1 / 128) (ε := ε₀) (by norm_num) (by norm_num) hε₀ hT
      fun h Q hQ => (Q.agreement_parity_lt_of_triangular hQ hcardM hmBits
        (by simpa [Nat.succ_sub_one] using hbudget)).le.trans_eq (by norm_num)
  let G : (Fin r → BitString m) → Bool := fun t => g (BitString.blocksEquiv.symm t)
  have hG (i : Fin r) (t : Fin r → BitString m) (b : Bool) :
      ∑ y with (G (Function.update t i y) ^^ b) = parity m y, μ y ≤ (1 / 2 + ε₀) * ∑ y, μ y :=
    hμhard _ (P.restrictBlock i t b) (P.restrictBlock_solvesKW hsol i t b)
  have hbound := Cslib.Circuits.Boolean.card_eq_sum_le (parity m) hμIcc r G hG
  have hcard : #{x : BitString (r * m) | g x = parity (r * m) x} =
      #{t : Fin r → BitString m | G t = ∑ i, parity m (t i)} := by
    rw [parity_mul_eq_xorPower]
    exact card_equiv BitString.blocksEquiv fun x => by
      simp only [mem_filter, mem_univ, true_and, G, Equiv.symm_apply_apply]
      rw [Cslib.Circuits.Boolean.xorPower_apply]
      rfl
  rw [← hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hbound
  push_cast at hbound
  have hsum_le : ∑ y : BitString m, μ y ≤ (2 : ℝ) ^ m := by
    calc ∑ y : BitString m, μ y ≤ ∑ _y : BitString m, (1 : ℝ) :=
          sum_le_sum fun y _ => (hμIcc y).2
      _ = (2 : ℝ) ^ m := by simp
  have hpow : ((2 : ℝ) ^ m - ∑ y : BitString m, μ y) ^ r ≤ ((127 / 128 : ℝ) * 2 ^ m) ^ r :=
    pow_le_pow_left₀ (sub_nonneg.2 hsum_le) (by linarith) r
  rw [agreement_eq_card_div, Fintype.card_fin,
    show (2 : ℝ) ^ (r * m) = ((2 : ℝ) ^ m) ^ r by rw [mul_comm, pow_mul],
    div_le_iff₀ (by positivity)]
  calc (#{x : BitString (r * m) | g x = parity (r * m) x} : ℝ)
      ≤ (1 / 2 + ε₀) * ((2 : ℝ) ^ m) ^ r +
          (1 / 2 - ε₀) * ((2 : ℝ) ^ m - ∑ y : BitString m, μ y) ^ r := hbound
    _ ≤ (1 / 2 + ε₀) * ((2 : ℝ) ^ m) ^ r +
          (1 / 2 - ε₀) * ((127 / 128 : ℝ) * 2 ^ m) ^ r := by
        linarith [mul_le_mul_of_nonneg_left hpow (by linarith : (0 : ℝ) ≤ 1 / 2 - ε₀)]
    _ = (1 / 2 + ε₀ + (1 / 2 - ε₀) * (127 / 128 : ℝ) ^ r) * ((2 : ℝ) ^ m) ^ r := by
        rw [mul_pow]; ring

/-- **Purely top-down two-sided correlation bound for `KWRoundProtocol`s on arbitrary `n` bits**:
splits `n = r * (n / r) + n % r`, averages out the trailing `n % r` bits, and applies
`agreement_parity_mul_le` to both `P` and `P.swapPlayers`. -/
theorem abs_agreement_parity_sub_half_le {n d r T : ℕ} (hr : 0 < r)
    (P : KWRoundProtocol (Fin n) M d) {g : BitString n → Bool} (hsol : P.SolvesKW g)
    {mBits ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hT : 1 ≤ 3 * ε₀ ^ 2 * (1 / 128) ^ 2 * T)
    (hM : ((2 : ℝ) ^ T + T + Fintype.card M) ≤ (2 : ℝ) ^ mBits)
    (hbudget : 128 * (194 : ℝ) ^ ((d + 1) * d / 2) * (32768 * (mBits + 3)) ^ (d + 1) ≤
      ((n / r : ℕ) : ℝ)) :
    |agreement {x | parity n x = true} {x | g x = true} - 1 / 2| ≤
      ε₀ + (1 / 2 - ε₀) * (127 / 128 : ℝ) ^ r := by
  by_cases hε₀' : ε₀ ≤ 1 / 2
  · have hmBits : 0 ≤ mBits := nonneg_mBits_of_alphabet_bound hM
    have h194 : (1 : ℝ) ≤ (194 : ℝ) ^ ((d + 1) * d / 2) := one_le_pow₀ (by norm_num)
    have hC : (1 : ℝ) ≤ (32768 * (mBits + 3)) ^ (d + 1) := one_le_pow₀ (by linarith)
    have hdiv_ge : (128 : ℝ) ≤ (n / r : ℕ) := by
      have hprod : (128 : ℝ) ≤
          128 * (194 : ℝ) ^ ((d + 1) * d / 2) * (32768 * (mBits + 3)) ^ (d + 1) := by
        calc (128 : ℝ) = 128 * 1 * 1 := by ring
          _ ≤ 128 * (194 : ℝ) ^ ((d + 1) * d / 2) * (32768 * (mBits + 3)) ^ (d + 1) := by gcongr
      exact hprod.trans hbudget
    have hdiv_pos : 0 < n / r := by
      have : 128 ≤ n / r := by exact_mod_cast hdiv_ge
      omega
    have hrm_pos : 0 < r * (n / r) := Nat.mul_pos hr hdiv_pos
    have heq : r * (n / r) + n % r = n := Nat.div_add_mod n r
    let e : Fin (r * (n / r) + n % r) ≃ Fin n := finCongr heq
    have hone (Q : KWRoundProtocol (Fin n) M d) {h : BitString n → Bool} (hQ : Q.SolvesKW h) :
        agreement {x | parity n x = true} {x | h x = true} ≤
          1 / 2 + ε₀ + (1 / 2 - ε₀) * (127 / 128 : ℝ) ^ r := by
      let h' : BitString (r * (n / r) + n % r) → Bool := fun x => h (x ∘ e.symm)
      have hpar_e (x : BitString (r * (n / r) + n % r)) :
          parity n (x ∘ e.symm) = parity (r * (n / r) + n % r) x := by
        simp only [parity, parityOn_eq_sum]
        exact Equiv.sum_comp e.symm x
      have hag_eq : agreement {x | parity n x = true} {x | h x = true} =
          agreement {x | parity (r * (n / r) + n % r) x = true} {x | h' x = true} := by
        rw [← agreement_reindex e (parity n) h]
        simp only [hpar_e, h']
      let Q' : KWRoundProtocol (Fin (r * (n / r) + n % r)) M d :=
        (Q.comap (fun x => x ∘ e.symm) (fun y => y ∘ e.symm)).mapOutput e.symm
      have hQ' : Q'.SolvesKW h' := by
        intro x y hx hy
        rw [run_mapOutput, run_comap]
        exact hQ (x ∘ e.symm) (y ∘ e.symm) hx hy
      obtain ⟨z, hz⟩ := exists_suffix_agreement_parity_le h'
      have hstep := (Q'.restrictSuffix hrm_pos z (parity (n % r) z)).agreement_parity_mul_le
        (Q'.restrictSuffix_solvesKW hrm_pos hQ' z (parity (n % r) z))
        hε₀ hε₀' hT hM hbudget
      linarith
    have h1 := hone P hsol
    have h2 := hone P.swapPlayers hsol.swapPlayers
    rw [agreement_not_right] at h2
    rw [abs_le]
    constructor <;> linarith
  · have hcorr := abs_correlation_le_one {x | parity n x = true} {x | g x = true}
    rw [correlation_eq_two_mul_agreement_sub_one, abs_le] at hcorr
    have hpow : (127 / 128 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hgt : (1 / 2 : ℝ) < ε₀ := not_le.mp hε₀'
    rw [abs_le]
    constructor <;> nlinarith

end RoundProtocol

end HardCoreAndXor

end Cslib.Communication
