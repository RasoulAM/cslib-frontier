/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Catalytic.TransparentProgram.Basic
public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Foundations.Data.BitString.ZModTwo

/-!
# Uniform De Morgan Formula Compiler to Transparent `ZMod 2` Programs

Compiles any De Morgan formula `φ : Formula Boolean.signature n` of depth `d` into a single
input-independent transparent register program `ofBooleanFormula φ` on `2 * d + 1` single-bit
`ZMod 2` registers (`length ≤ 4 * 4 ^ d`), following the commutator construction of Buhrman,
Cleve, Koucký, Loff, and Speelman [BuhrmanCleveKouckyLoffSpeelman2014] (after Ben-Or and Cleve
[BenOrCleve1992]):

* `Cslib.Catalytic.ofBooleanFormulaAux`, `Cslib.Catalytic.ofBooleanFormula`: uniform De Morgan
  formula compiler (`length_ofBooleanFormula_le`, `computesTransparently_ofBooleanFormula`), using
  `Cslib.BitString.bitEquiv` for the `ZMod 2 ≃+* Bool` encoding.

## References

* [M. Ben-Or and R. Cleve, *Computing Algebraic Formulas Using a Constant Number of Registers*,
  SIAM J. Comput. 21(1), pp. 54–58, 1992][BenOrCleve1992]
* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
-/

public section

namespace Cslib.Catalytic

open Cslib.BitString (bitEquiv bitEquiv_symm_and bitEquiv_symm_xor)
open scoped Cslib.BitString

/-! ### Uniform De Morgan formula compiler over `ZMod 2` (after Ben-Or-Cleve / BCKLS) -/

open Cslib.Circuits in
private theorem depth_arg_lt {σ : Signature} {n : ℕ} {op : σ.Op}
    (args : Fin (σ.Arity op) → Formula σ n) (j : Fin (σ.Arity op)) :
    (args j).depth < (Formula.gate op args).depth :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (args i).depth) (Finset.mem_univ j))

/-- Combine compiled binary subformulas `(P, Q)` into a commutator with De Morgan parity flip for
`AND` (`isOr = false`) or `OR` (`isOr = true`). -/
@[expose] def ofBooleanFormulaBinary {n r : ℕ} (isOr : Bool) (k : ℕ) (hk : 2 * (k + 1) < r)
    (dst : Fin r) (hdst : dst.val = 0 ∨ 2 * (k + 1) < dst.val) (neg : Bool)
    (P Q : TransparentProgram r (Fin n) (ZMod 2)) : TransparentProgram r (Fin n) (ZMod 2) :=
  let a : Fin r := ⟨2 * k + 1, by omega⟩
  let b : Fin r := ⟨2 * k + 2, by omega⟩
  have ha : dst ≠ a := fun h => by
    have hv : dst.val = 2 * k + 1 := congrArg Fin.val h
    omega
  have hb : dst ≠ b := fun h => by
    have hv : dst.val = 2 * k + 2 := congrArg Fin.val h
    omega
  let core := TransparentProgram.commutatorMul dst a b true ha hb P Q
  if neg ^^ isOr then .addConst dst 1 :: core else core

open Cslib.Circuits in
/-- Compile a De Morgan formula `φ : Formula Boolean.signature n` (with parity flag `neg`) into a
uniform (input-independent) `ZMod 2` transparent register program on `r > 2 * φ.depth` single-bit
registers. -/
@[expose] def ofBooleanFormulaAux {n r : ℕ} :
    (φ : Formula Boolean.signature n) → (hφ : 2 * φ.depth < r) →
    (dst : Fin r) → (dst.val = 0 ∨ 2 * φ.depth < dst.val) →
    Bool → TransparentProgram r (Fin n) (ZMod 2)
  | .input i, _, dst, _, neg =>
    if neg then [.addConst dst 1, .addInput dst i true] else [.addInput dst i true]
  | .gate (.const b) _, _, dst, _, neg =>
    [.addConst dst (bitEquiv.symm (b ^^ neg))]
  | .gate .not args, hφ, dst, hdst, neg =>
    have hd0 : (args 0).depth < (Formula.gate (σ := Boolean.signature) Boolean.Op.not args).depth :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun i : Fin 1 => (args i).depth) (Finset.mem_univ 0))
    ofBooleanFormulaAux (args 0) (by omega) dst
      (hdst.elim Or.inl fun h => Or.inr (by omega)) (!neg)
  | .gate .and args, hφ, dst, hdst, neg =>
    let k := Finset.univ.sup fun i : Fin 2 => (args i).depth
    have hd0 : (args 0).depth ≤ k :=
      Finset.le_sup (f := fun i : Fin 2 => (args i).depth) (Finset.mem_univ (0 : Fin 2))
    have hd1 : (args 1).depth ≤ k :=
      Finset.le_sup (f := fun i : Fin 2 => (args i).depth) (Finset.mem_univ (1 : Fin 2))
    have hdepth : (Formula.gate (σ := Boolean.signature) Boolean.Op.and args).depth = k + 1 := rfl
    ofBooleanFormulaBinary false k (by omega) dst (by rwa [hdepth] at hdst) neg
      (ofBooleanFormulaAux (args 0) (by omega) ⟨2 * k + 1, by omega⟩
        (Or.inr (by dsimp only; omega)) false)
      (ofBooleanFormulaAux (args 1) (by omega) ⟨2 * k + 2, by omega⟩
        (Or.inr (by dsimp only; omega)) false)
  | .gate .or args, hφ, dst, hdst, neg =>
    let k := Finset.univ.sup fun i : Fin 2 => (args i).depth
    have hd0 : (args 0).depth ≤ k :=
      Finset.le_sup (f := fun i : Fin 2 => (args i).depth) (Finset.mem_univ (0 : Fin 2))
    have hd1 : (args 1).depth ≤ k :=
      Finset.le_sup (f := fun i : Fin 2 => (args i).depth) (Finset.mem_univ (1 : Fin 2))
    have hdepth : (Formula.gate (σ := Boolean.signature) Boolean.Op.or args).depth = k + 1 := rfl
    ofBooleanFormulaBinary true k (by omega) dst (by rwa [hdepth] at hdst) neg
      (ofBooleanFormulaAux (args 0) (by omega) ⟨2 * k + 1, by omega⟩
        (Or.inr (by dsimp only; omega)) true)
      (ofBooleanFormulaAux (args 1) (by omega) ⟨2 * k + 2, by omega⟩
        (Or.inr (by dsimp only; omega)) true)

private theorem computesTransparently_flipConst {r : ℕ} {ι : Type*}
    {P : TransparentProgram r ι (ZMod 2)} {dst : Fin r} {f : (ι → ZMod 2) → Bool}
    (hP : TransparentProgram.ComputesTransparently P dst (fun inp => bitEquiv.symm (f inp)))
    (flip : Bool) :
    TransparentProgram.ComputesTransparently (if flip then .addConst dst 1 :: P else P) dst
      (fun inp => bitEquiv.symm (f inp ^^ flip)) := by
  cases flip
  · simpa only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false] using hP
  · have h := TransparentProgram.computesTransparently_append
      (TransparentProgram.computesTransparently_addConst (ι := ι) dst (1 : ZMod 2)) hP
    have hfn : (fun inp => (1 : ZMod 2) + bitEquiv.symm (f inp)) =
        (fun inp => bitEquiv.symm (f inp ^^ true)) := funext fun inp => by
      rw [bitEquiv_symm_xor]
      grind
    rw [hfn] at h
    simpa only [↓reduceIte, List.singleton_append] using h

open Cslib.Circuits in
private theorem ofBooleanFormulaAux_binary_spec {n r : ℕ} (isOr : Bool)
    (args : Fin 2 → Formula Boolean.signature n)
    (hk : 2 * ((Finset.univ.sup fun i : Fin 2 => (args i).depth) + 1) < r)
    (dst : Fin r)
    (hdst : dst.val = 0 ∨ 2 * ((Finset.univ.sup fun i : Fin 2 => (args i).depth) + 1) < dst.val)
    (neg : Bool)
    (hih : ∀ (i : Fin 2) (hi : 2 * (args i).depth < r) (d : Fin r)
      (hd : d.val = 0 ∨ 2 * (args i).depth < d.val),
      3 * (ofBooleanFormulaAux (args i) hi d hd isOr).length + 5 ≤ 11 * 4 ^ (args i).depth ∧
      TransparentProgram.ComputesTransparently (ofBooleanFormulaAux (args i) hi d hd isOr) d
        (fun inp => bitEquiv.symm
          ((args i).eval Boolean.interpretation (fun j => bitEquiv (inp j)) ^^ isOr))) :
    let k := Finset.univ.sup fun i : Fin 2 => (args i).depth
    have hd0 : (args 0).depth ≤ k :=
      Finset.le_sup (f := fun i : Fin 2 => (args i).depth) (Finset.mem_univ (0 : Fin 2))
    have hd1 : (args 1).depth ≤ k :=
      Finset.le_sup (f := fun i : Fin 2 => (args i).depth) (Finset.mem_univ (1 : Fin 2))
    let prog := ofBooleanFormulaBinary isOr k hk dst hdst neg
      (ofBooleanFormulaAux (args 0) (by omega) ⟨2 * k + 1, by omega⟩
        (Or.inr (by dsimp only; omega)) isOr)
      (ofBooleanFormulaAux (args 1) (by omega) ⟨2 * k + 2, by omega⟩
        (Or.inr (by dsimp only; omega)) isOr)
    3 * prog.length + 5 ≤ 11 * 4 ^ (k + 1) ∧
    TransparentProgram.ComputesTransparently prog dst
      (fun inp => bitEquiv.symm
        ((if isOr then
            (args 0).eval Boolean.interpretation (fun j => bitEquiv (inp j)) ||
              (args 1).eval Boolean.interpretation (fun j => bitEquiv (inp j))
          else
            (args 0).eval Boolean.interpretation (fun j => bitEquiv (inp j)) &&
              (args 1).eval Boolean.interpretation (fun j => bitEquiv (inp j))) ^^ neg)) := by
  intro k hd0 hd1 prog
  obtain ⟨hPlen, hP⟩ := hih 0 (by omega) ⟨2 * k + 1, by omega⟩ (Or.inr (by dsimp only; omega))
  obtain ⟨hQlen, hQ⟩ := hih 1 (by omega) ⟨2 * k + 2, by omega⟩ (Or.inr (by dsimp only; omega))
  have hp0 : 4 ^ (args 0).depth ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hd0
  have hp1 : 4 ^ (args 1).depth ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hd1
  constructor
  · have hpk : 4 ^ (k + 1) = 4 * 4 ^ k := pow_succ' 4 k
    cases neg <;> cases isOr <;>
      simp only [prog, ofBooleanFormulaBinary, Bool.xor_false, Bool.xor_true, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        TransparentProgram.length_commutatorMul] <;> omega
  · have hcore := TransparentProgram.computesTransparently_commutatorMul_pair hk dst hdst true hP hQ
    simp only [signedOne_true, one_mul, ← bitEquiv_symm_and] at hcore
    have hflip := computesTransparently_flipConst hcore (neg ^^ isOr)
    have hdm :
        (fun inp : Fin n → ZMod 2 => bitEquiv.symm
          ((((args 0).eval Boolean.interpretation (fun j => bitEquiv (inp j)) ^^ isOr) &&
            ((args 1).eval Boolean.interpretation (fun j => bitEquiv (inp j)) ^^ isOr)) ^^
            (neg ^^ isOr))) =
        (fun inp => bitEquiv.symm
          ((if isOr then
              (args 0).eval Boolean.interpretation (fun j => bitEquiv (inp j)) ||
                (args 1).eval Boolean.interpretation (fun j => bitEquiv (inp j))
            else
              (args 0).eval Boolean.interpretation (fun j => bitEquiv (inp j)) &&
                (args 1).eval Boolean.interpretation (fun j => bitEquiv (inp j))) ^^ neg)) :=
      funext fun inp => by
        cases isOr <;>
          cases (args 0).eval Boolean.interpretation (fun j => bitEquiv (inp j)) <;>
          cases (args 1).eval Boolean.interpretation (fun j => bitEquiv (inp j)) <;>
          cases neg <;> rfl
    rwa [hdm] at hflip

open Cslib.Circuits in
private theorem ofBooleanFormulaAux_spec {n r : ℕ} :
    ∀ (φ : Formula Boolean.signature n) (hφ : 2 * φ.depth < r)
      (dst : Fin r) (hdst : dst.val = 0 ∨ 2 * φ.depth < dst.val) (neg : Bool),
      3 * (ofBooleanFormulaAux φ hφ dst hdst neg).length + 5 ≤ 11 * 4 ^ φ.depth ∧
      TransparentProgram.ComputesTransparently (ofBooleanFormulaAux φ hφ dst hdst neg) dst
        (fun inp => bitEquiv.symm
          (φ.eval Boolean.interpretation (fun j => bitEquiv (inp j)) ^^ neg))
  | .input i, _, dst, _, neg => by
    have hbase : TransparentProgram.ComputesTransparently
        ([.addInput dst i true] : TransparentProgram r (Fin n) (ZMod 2)) dst
        (fun inp => bitEquiv.symm (bitEquiv (inp i))) := by
      have h := TransparentProgram.computesTransparently_addInput (R := ZMod 2) dst i true
      have hfn : (fun inp : Fin n → ZMod 2 => signedOne (R := ZMod 2) true * inp i) =
          (fun inp => bitEquiv.symm (bitEquiv (inp i))) :=
        funext fun inp => by simp
      rwa [hfn] at h
    exact ⟨by cases neg <;> simp [ofBooleanFormulaAux, Formula.depth],
      by simpa [ofBooleanFormulaAux, Formula.eval] using computesTransparently_flipConst hbase neg⟩
  | .gate (.const b) _, _, dst, _, neg =>
    ⟨by simp [ofBooleanFormulaAux, Formula.depth],
      TransparentProgram.computesTransparently_addConst dst (bitEquiv.symm (b ^^ neg))⟩
  | .gate .not args, hφ, dst, hdst, neg => by
    have hd0 : (args 0).depth < (Formula.gate (σ := Boolean.signature) Boolean.Op.not args).depth :=
      depth_arg_lt args 0
    obtain ⟨ihLen, ihComp⟩ := ofBooleanFormulaAux_spec (r := r) (args 0) (by omega) dst
      (hdst.elim Or.inl fun h => Or.inr (by omega)) (!neg)
    have hpow : 4 ^ (args 0).depth ≤
        4 ^ (Formula.gate (σ := Boolean.signature) Boolean.Op.not args).depth :=
      Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hd0)
    have hfn : (fun inp : Fin n → ZMod 2 => bitEquiv.symm
          ((args 0).eval Boolean.interpretation (fun j => bitEquiv (inp j)) ^^ !neg)) =
        (fun inp : Fin n → ZMod 2 => bitEquiv.symm
          ((Formula.gate (σ := Boolean.signature) Boolean.Op.not args).eval
            Boolean.interpretation (fun j => bitEquiv (inp j)) ^^ neg)) :=
      funext fun inp => by
        simp only [Formula.eval, Boolean.interpretation]
        cases (args 0).eval Boolean.interpretation (fun j => bitEquiv (inp j)) <;>
          cases neg <;> rfl
    exact ⟨by simp only [ofBooleanFormulaAux]; omega, by rwa [hfn] at ihComp⟩
  | .gate .and args, hφ, dst, hdst, neg =>
    ofBooleanFormulaAux_binary_spec false args hφ dst hdst neg
      (fun i hi d hd => ofBooleanFormulaAux_spec (args i) hi d hd false)
  | .gate .or args, hφ, dst, hdst, neg =>
    ofBooleanFormulaAux_binary_spec true args hφ dst hdst neg
      (fun i hi d hd => ofBooleanFormulaAux_spec (args i) hi d hd true)

open Cslib.Circuits in
theorem three_mul_length_ofBooleanFormulaAux {n r : ℕ}
    (φ : Formula Boolean.signature n) (hφ : 2 * φ.depth < r)
    (dst : Fin r) (hdst : dst.val = 0 ∨ 2 * φ.depth < dst.val) (neg : Bool) :
    3 * (ofBooleanFormulaAux φ hφ dst hdst neg).length + 5 ≤ 11 * 4 ^ φ.depth :=
  (ofBooleanFormulaAux_spec φ hφ dst hdst neg).1

open Cslib.Circuits in
theorem computesTransparently_ofBooleanFormulaAux {n r : ℕ}
    (φ : Formula Boolean.signature n) (hφ : 2 * φ.depth < r)
    (dst : Fin r) (hdst : dst.val = 0 ∨ 2 * φ.depth < dst.val) (neg : Bool) :
    TransparentProgram.ComputesTransparently (ofBooleanFormulaAux φ hφ dst hdst neg) dst
      (fun inp => bitEquiv.symm
        (φ.eval Boolean.interpretation (fun j => bitEquiv (inp j)) ^^ neg)) :=
  (ofBooleanFormulaAux_spec φ hφ dst hdst neg).2

open Cslib.Circuits in
/-- Compile a De Morgan formula `φ : Formula Boolean.signature n` into a single input-independent
transparent `ZMod 2` program on `2 * φ.depth + 1` single-bit registers (`∃ P, ∀ x S`): for every
input assignment `inp : Fin n → ZMod 2` and initial catalytic state `S`, it adds
`bitEquiv.symm (φ.eval Boolean.interpretation (fun j => bitEquiv (inp j)))` to register `0` while
restoring all other registers. Unlike Ben-Or-Cleve [BenOrCleve1992] (`3` registers), this
commutator construction uses `2 * φ.depth + 1` registers. -/
@[expose] def ofBooleanFormula {n : ℕ} (φ : Formula Boolean.signature n) :
    TransparentProgram (2 * φ.depth + 1) (Fin n) (ZMod 2) :=
  ofBooleanFormulaAux φ (Nat.lt_succ_self (2 * φ.depth)) (0 : Fin (2 * φ.depth + 1)) (Or.inl rfl)
    false

open Cslib.Circuits in
theorem length_ofBooleanFormula_le {n : ℕ} (φ : Formula Boolean.signature n) :
    (ofBooleanFormula φ).length ≤ 4 * 4 ^ φ.depth := by
  have h := three_mul_length_ofBooleanFormulaAux φ (Nat.lt_succ_self (2 * φ.depth))
    (0 : Fin (2 * φ.depth + 1)) (Or.inl rfl) false
  change 3 * (ofBooleanFormula φ).length + 5 ≤ 11 * 4 ^ φ.depth at h
  omega

open Cslib.Circuits in
theorem computesTransparently_ofBooleanFormula {n : ℕ} (φ : Formula Boolean.signature n) :
    TransparentProgram.ComputesTransparently (ofBooleanFormula φ) (0 : Fin (2 * φ.depth + 1))
      (fun inp => bitEquiv.symm (φ.eval Boolean.interpretation (fun j => bitEquiv (inp j)))) := by
  have h := computesTransparently_ofBooleanFormulaAux φ (Nat.lt_succ_self (2 * φ.depth))
    (0 : Fin (2 * φ.depth + 1)) (Or.inl rfl) false
  simpa [ofBooleanFormula] using h

end Cslib.Catalytic
