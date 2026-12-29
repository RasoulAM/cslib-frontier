/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.AccData
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.ProgSem
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Tactic.EncLen

/-!
# The accepting runs, in terms of the checking program

[Fortnow2026, Section 5.4]. The strings of `Cslib.Complexity.TwoQueries.WCtx.accFn` that are
accepting runs, in terms of the accepting data of the checking program, and the facts about the
runs that the algorithm of `Cslib.Complexity.TwoQueries.WinWinCore` needs: the first
configuration gives a run, a run at the last step gives the answer, a run with no small circuit
has a hard table, the request of a small circuit is a long unsatisfiable formula, and a proof of
that request in the proof system gives a run that reaches a later step.

## Main results

* `Cslib.Complexity.TwoQueries.WCtx.accFn_iff`: a string is accepted if and only if it has the
  length of the runs and room for its parts, and its parts are accepted data of the checking program
  and a table that satisfies the clauses of its tableau.
* `Cslib.Complexity.TwoQueries.WCtx.circFn_iff`: a string is a checked certificate if and only if
  it has the length of the certificates and its circuit violates no clause of the tableau.
* `Cslib.Complexity.TwoQueries.WCtx.rep_of_acc`: an accepted run has a code of the configuration
  at the step that its number says (Claim 11 for the runs).
* `Cslib.Complexity.TwoQueries.WCtx.exists_acc`, `Cslib.Complexity.TwoQueries.WCtx.finFn_iff`,
  `Cslib.Complexity.TwoQueries.WCtx.hard_of_no_circ`, `Cslib.Complexity.TwoQueries.WCtx.gapFn_spec`
  and `Cslib.Complexity.TwoQueries.WCtx.exists_run_succ`: the facts of the case analysis of
  [Fortnow2026, Section 5.4].

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

@[expose] public section

namespace Cslib.Complexity.TwoQueries

open Cslib.BitString
  (binaryValue binaryValue_snoc binaryValue_replicate_false binaryValue_lt_two_pow)

open Cslib.Logic.PL Cslib.MCSP Cslib.Circuits Cslib.Circuits.Boolean
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime

local notation "𝒮" => (encCNF '' SAT : Set Str)

variable {E A : Set Str}

/-- The complement of a bit string has the value that is the rest of the largest value. -/
private theorem binaryValue_map_not (w : Str) :
    binaryValue (w.map not) + binaryValue w + 1 = 2 ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [binaryValue]
  | append_singleton w b ih =>
    simp only [List.map_append, List.map_cons, List.map_nil, binaryValue_snoc,
      List.length_append, List.length_singleton, pow_succ]
    cases b <;> simp <;> omega

theorem length_dataStr (x : Str) (h ℓ : ℕ) :
    (dataStr x h ℓ).length = 2 * x.length + 1 + (2 * h + 1 + ℓ) := by
  unfold dataStr
  enc_len

/-- The layout of a run: the complement of the number of the step, the code of the
configuration, the free part of the data, the table, and a filler. -/
private def mkRun (ib c π z F : Str) : Str := ib.map not ++ (c ++ (π ++ (z ++ F)))

private theorem length_mkRun (ib c π z F : Str) :
    (mkRun ib c π z F).length = ib.length + c.length + π.length + z.length + F.length := by
  simp only [mkRun, List.length_append, List.length_map]
  omega

namespace WCtx

variable (Z : WCtx E A)

private theorem wu_dataStr (x : Str) (h ℓ : ℕ) : Z.wu (dataStr x h ℓ) = Z.I.C.width x := by
  simp [wu, xu_dataStr]

private theorem mu_dataStr (x : Str) (h ℓ : ℕ) : Z.mu (dataStr x h ℓ) = h ^ Z.μ := by
  simp [mu, hu_dataStr]

private theorem s0u_dataStr (x : Str) (h ℓ : ℕ) :
    s0u (dataStr x h ℓ) = List.replicate (ℓ / 16) false := by
  simp [s0u, lu_dataStr]

private theorem zCnt_dataStr (x : Str) (h ℓ : ℕ) (y : Str) :
    zCnt (dataStr x h ℓ, y) = min y.length (2 ^ ℓ) := by
  simp [zCnt, lu_dataStr]

/-- The parts of a run, from its layout. -/
private theorem slices_mkRun (x : Str) (h ℓ : ℕ) {ib c π z F : Str}
    (hib : ib.length = Z.I.C.width x + 1) (hc : c.length = Z.I.C.width x)
    (hπ : π.length = h ^ Z.μ) (hz : z.length = 2 ^ ℓ) :
    Z.yIb (dataStr x h ℓ, mkRun ib c π z F) = ib ∧ Z.yCd (dataStr x h ℓ, mkRun ib c π z F) = c ∧
      Z.yPi (dataStr x h ℓ, mkRun ib c π z F) = π ∧
      Z.yZ (dataStr x h ℓ, mkRun ib c π z F) = z := by
  have hA : (ib.map not).length = Z.I.C.width x + 1 := by simpa using hib
  have h1 : (mkRun ib c π z F).drop (Z.I.C.width x + 1) = c ++ (π ++ (z ++ F)) :=
    List.drop_left' hA
  have h2 : (mkRun ib c π z F).drop (2 * Z.I.C.width x + 1) = π ++ (z ++ F) := by
    rw [show 2 * Z.I.C.width x + 1 = (Z.I.C.width x + 1) + Z.I.C.width x by ring,
      ← List.drop_drop, h1]
    exact List.drop_left' hc
  have h3 : (mkRun ib c π z F).drop (2 * Z.I.C.width x + 1 + h ^ Z.μ) = z ++ F := by
    rw [show 2 * Z.I.C.width x + 1 + h ^ Z.μ = (2 * Z.I.C.width x + 1) + h ^ Z.μ by ring,
      ← List.drop_drop, h2]
    exact List.drop_left' hπ
  have hmin : min (mkRun ib c π z F).length (2 ^ ℓ) = z.length := by
    rw [hz, length_mkRun]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [yIb, wu_dataStr]
    rw [mkRun, List.take_left' hA, List.map_map]
    exact (List.map_congr_left fun a _ => Bool.not_not a).trans (List.map_id _)
  · simp only [yCd, wu_dataStr]
    rw [h1]
    exact List.take_left' hc
  · simp only [yPi, wu_dataStr, mu_dataStr]
    rw [h2]
    exact List.take_left' hπ
  · simp only [yZ, wu_dataStr, mu_dataStr, zCnt_dataStr]
    rw [h3, hmin]
    exact List.take_left' rfl

/-- **The accepted strings**: a string is accepted if and only if it has the length of the runs,
has room for its parts, and its parts are accepted data of the checking program and the values of
the wires of its tableau. -/
theorem accFn_iff (x : Str) (h ℓ : ℕ) (y : Str) :
    Z.accFn (dataStr x h ℓ, y) = true ↔
      y.length = Z.aLen.eval (dataStr x h ℓ).length ∧
      2 * Z.I.C.width x + 1 + h ^ Z.μ + 2 ^ ℓ ≤ y.length ∧
      Pfun Z.I ⟨List.replicate (ℓ / 16) false, ⟨Z.P.e, x, h, ℓ, Z.yIb (dataStr x h ℓ, y),
        Z.yCd (dataStr x h ℓ, y)⟩, Z.yPi (dataStr x h ℓ, y)⟩ = true ∧
      tabZOk Z.I.K ⟨PDat.tabArg ⟨Z.P.e, x, h, ℓ, Z.yIb (dataStr x h ℓ, y),
        Z.yCd (dataStr x h ℓ, y)⟩ (List.replicate (ℓ / 16) false) (h ^ Z.μ), ℓ,
        Z.yZ (dataStr x h ℓ, y)⟩ = true := by
  have hpos := Nat.two_pow_pos ℓ
  simp only [accFn, datum, targ, Bool.and_eq_true, decide_eq_true_eq, wu_dataStr, mu_dataStr,
    s0u_dataStr, xu_dataStr, hu_dataStr, lu_dataStr, length_dataStr]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, by omega, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩

/-- Accepted strings have parts of the right lengths. -/
private theorem length_parts {x : Str} {h ℓ : ℕ} {y : Str}
    (hfit : 2 * Z.I.C.width x + 1 + h ^ Z.μ + 2 ^ ℓ ≤ y.length) :
    (Z.yIb (dataStr x h ℓ, y)).length = Z.I.C.width x + 1 ∧
      (Z.yCd (dataStr x h ℓ, y)).length = Z.I.C.width x ∧
      (Z.yPi (dataStr x h ℓ, y)).length = h ^ Z.μ ∧
      (Z.yZ (dataStr x h ℓ, y)).length = 2 ^ ℓ := by
  have hpos := Nat.two_pow_pos ℓ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [yIb, wu_dataStr, List.length_map, List.length_take]
    omega
  · simp only [yCd, wu_dataStr, List.length_take, List.length_drop]
    omega
  · simp only [yPi, wu_dataStr, mu_dataStr, List.length_take, List.length_drop]
    omega
  · simp only [yZ, wu_dataStr, mu_dataStr, zCnt_dataStr, List.length_take, List.length_drop]
    omega

/-- The step that a run reaches is the number of the step in its data. -/
private theorem rankFn_eq {x : Str} {h ℓ : ℕ} {y : Str} (hfit : Z.I.C.width x + 1 ≤ y.length) :
    Z.rankFn (dataStr x h ℓ, y) = binaryValue (Z.yIb (dataStr x h ℓ, y)) := by
  have hlen : (y.take (Z.I.C.width x + 1)).length = Z.I.C.width x + 1 := by
    simp only [List.length_take]
    omega
  have := binaryValue_map_not (y.take (Z.I.C.width x + 1))
  rw [hlen] at this
  simp only [rankFn, yIb, wu_dataStr]
  omega

end WCtx

private theorem le_length_reqEnc (a : TabArg) (cert : Str) (s' h' : ℕ) :
    h' ≤ (reqEnc ⟨a, cert, s', h'⟩).length := by
  obtain ⟨e, s, v, m, t⟩ := a
  simp only [reqEnc_apply, reqEncFields, encProd_apply, tabEnc_apply]
  enc_len

/-- The length `ℓ` of the addresses of the table is at most logarithmic in the table. -/
private theorem le_log_of_two_pow_le {d h ℓ : ℕ} (hℓ : 2 ^ ℓ ≤ h ^ (2 * d)) :
    ℓ ≤ 2 * d * (Nat.log 2 h + 1) := by
  have h1 : h < 2 ^ (Nat.log 2 h + 1) := Nat.lt_pow_succ_log_self one_lt_two h
  have h2 : h ^ (2 * d) ≤ (2 ^ (Nat.log 2 h + 1)) ^ (2 * d) := Nat.pow_le_pow_left h1.le _
  rw [← pow_mul] at h2
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (hℓ.trans h2)
  nlinarith [this]

namespace WCtx

variable (Z : WCtx E A)

/-- **The cap of the check of a certificate covers all the clause numbers** when `2 ^ ℓ` is at
most `h ^ (2 d)`. -/
private theorem cap_certArg {x : Str} {h ℓ : ℕ} {y : Str} (hℓ : 2 ^ ℓ ≤ h ^ (2 * Z.d))
    {cert : Str} :
    Z.I.K.q (Z.targ (dataStr x h ℓ, y)) ≤ Z.d * Nat.log 2 ((reqEnc
      ⟨Z.targ (dataStr x h ℓ, y), cert, h + 2, h⟩).length + 1) + (Z.I.K.S + 7 + Z.d) := by
  have hq : Z.I.K.q (Z.targ (dataStr x h ℓ, y)) = Z.I.K.S + 2 * (ℓ / 4) + 7 := by
    rw [Z.I.K.q_eq]
    simp only [targ, PDat.tabArg, lu_dataStr]
  have hl := le_log_of_two_pow_le hℓ
  have hlog : Nat.log 2 h ≤ Nat.log 2 ((reqEnc
      ⟨Z.targ (dataStr x h ℓ, y), cert, h + 2, h⟩).length + 1) :=
    Nat.log_mono_right (Nat.le_succ_of_le (le_length_reqEnc _ _ _ _))
  rw [hq]
  have h3 : 2 * (ℓ / 4) ≤ Z.d * (Nat.log 2 h + 1) := by nlinarith [Nat.div_mul_le_self ℓ 4]
  nlinarith [h3, Nat.mul_le_mul_left Z.d hlog]

theorem rep_of_acc (hE : ∀ u ∈ E, u ∉ 𝒮) {x : Str} {h ℓ : ℕ} {y : Str}
    (hn : PNum Z.I Z.P (h ^ Z.μ) x h ℓ) (hacc : Z.accFn (dataStr x h ℓ, y) = true) :
    Z.I.C.rep x (binaryValue (Z.yIb (dataStr x h ℓ, y))) (Z.yCd (dataStr x h ℓ, y)) := by
  obtain ⟨-, hfit, hP, -⟩ := (Z.accFn_iff x h ℓ y).1 hacc
  obtain ⟨-, -, hπ, -⟩ := Z.length_parts hfit
  exact rep_of_Pfun hE Z.P hn.toPRun _ _ _ _ _ hπ rfl hP

private theorem binaryValue_yIb_le {x : Str} {h ℓ : ℕ} {y : Str}
    (hacc : Z.accFn (dataStr x h ℓ, y) = true) :
    binaryValue (Z.yIb (dataStr x h ℓ, y)) ≤ 2 ^ Z.I.C.width x := by
  obtain ⟨-, -, hP, -⟩ := (Z.accFn_iff x h ℓ y).1 hacc
  exact ((Pfun_iff _ _ _ _ _ _ _ _).1 hP).2.2.2.1

/-- **A run that has reached the last step gives the answer of `A`.** -/
theorem finFn_iff (hE : ∀ u ∈ E, u ∉ 𝒮) {x : Str} {h ℓ : ℕ} {y : Str}
    (hn : PNum Z.I Z.P (h ^ Z.μ) x h ℓ) (hacc : Z.accFn (dataStr x h ℓ, y) = true)
    (htop : Z.topFn (dataStr x h ℓ, y) = true) :
    Z.finFn (dataStr x h ℓ, y) = true ↔ x ∈ A := by
  have hb : binaryValue (Z.yIb (dataStr x h ℓ, y)) = 2 ^ Z.I.C.width x := by
    simpa [topFn, wu_dataStr] using htop
  have hrep := Z.rep_of_acc hE hn hacc
  rw [hb] at hrep
  simp only [finFn, xu_dataStr]
  exact (Z.I.C.done_iff hrep).symm

/-- **Accepted data are a run**: data accepted by the checking program, with a code of the
configuration, make an accepting run when the length of the runs is large enough. -/
private theorem exists_run {x : Str} {h ℓ : ℕ} (hn : PNum Z.I Z.P (h ^ Z.μ) x h ℓ)
    (hroom : 2 * Z.I.C.width x + 1 + h ^ Z.μ + 2 ^ ℓ ≤ Z.aLen.eval (dataStr x h ℓ).length)
    {ib c π : Str} (hib : ib.length = Z.I.C.width x + 1) (hc : c.length = Z.I.C.width x)
    (hπ : π.length = h ^ Z.μ)
    (hP : Pfun Z.I ⟨List.replicate (ℓ / 16) false, ⟨Z.P.e, x, h, ℓ, ib, c⟩, π⟩ = true) :
    ∃ y, Z.accFn (dataStr x h ℓ, y) = true ∧ Z.yIb (dataStr x h ℓ, y) = ib ∧
      Z.yCd (dataStr x h ℓ, y) = c := by
  obtain ⟨z, hzl, hz⟩ := exists_table_of_Pfun Z.P hn.toPRun hn.rr hπ hP
  obtain ⟨e1, e2, e3, e4⟩ := Z.slices_mkRun x h ℓ (F := List.replicate
    (Z.aLen.eval (dataStr x h ℓ).length - (2 * Z.I.C.width x + 1 + h ^ Z.μ + 2 ^ ℓ)) false)
    hib hc hπ hzl
  refine ⟨mkRun ib c π z (List.replicate
    (Z.aLen.eval (dataStr x h ℓ).length - (2 * Z.I.C.width x + 1 + h ^ Z.μ + 2 ^ ℓ)) false),
    ?_, e1, e2⟩
  rw [accFn_iff, e1, e2, e3, e4]
  refine ⟨?_, ?_, hP, hz⟩ <;> rw [length_mkRun] <;> simp [hib, hc, hπ, hzl] <;> omega

/-- **The first configuration is an accepting run.** -/
theorem exists_acc {x : Str} {h ℓ : ℕ} (hn : PNum Z.I Z.P (h ^ Z.μ) x h ℓ)
    (hroom : 2 * Z.I.C.width x + 1 + h ^ Z.μ + 2 ^ ℓ ≤ Z.aLen.eval (dataStr x h ℓ).length) :
    ∃ y, Z.accFn (dataStr x h ℓ, y) = true := by
  have hc0 : (Z.I.C.start x).length = Z.I.C.width x := Z.I.C.length_rep (Z.I.C.rep_start x)
  have hs : (List.replicate (ℓ / 16) false).length = ℓ / 16 := List.length_replicate ..
  have hib : (List.replicate (Z.I.C.width x + 1) false).length = Z.I.C.width x + 1 :=
    List.length_replicate ..
  have hπ : (List.replicate (h ^ Z.μ) false).length = h ^ Z.μ := List.length_replicate ..
  obtain ⟨y, hy, -, -⟩ := Z.exists_run hn hroom hib hc0 hπ
    (Pfun_of_start hs hib (binaryValue_replicate_false _))
  exact ⟨y, hy⟩

private theorem clen_dataStr (x : Str) (h ℓ : ℕ) (y : Str) :
    Z.clen (dataStr x h ℓ, y) = Z.I.certLen h ℓ := by
  simp [clen, hu_dataStr, lu_dataStr]

private theorem targ_dataStr (x : Str) (h ℓ : ℕ) (y : Str) :
    Z.targ (dataStr x h ℓ, y) = PDat.tabArg ⟨Z.P.e, x, h, ℓ, Z.yIb (dataStr x h ℓ, y),
      Z.yCd (dataStr x h ℓ, y)⟩ (List.replicate (ℓ / 16) false) (h ^ Z.μ) := by
  simp [targ, s0u_dataStr, xu_dataStr, hu_dataStr, lu_dataStr, mu_dataStr]

private theorem certArg_pairStr (x : Str) (h ℓ : ℕ) (y c' : Str) :
    Z.certArg (pairStr (dataStr x h ℓ) y, c') =
      ⟨Z.targ (dataStr x h ℓ, y), c'.take (Z.I.certLen h ℓ), h + 2, h⟩ := by
  simp [certArg, pairDecoder_pairStr, clen_dataStr, hu_dataStr]

/-- **The checked certificates**: the circuit of the certificate has no satisfying clause number,
and the string has the length of the certificates. -/
theorem circFn_iff {x : Str} {h ℓ : ℕ} {y c' : Str} (hℓ : 2 ^ ℓ ≤ h ^ (2 * Z.d)) :
    Z.circFn (pairStr (dataStr x h ℓ) y, c') = true ↔
      c'.length = Z.cLen.eval (pairStr (dataStr x h ℓ) y).length ∧
      Z.I.certLen h ℓ ≤ c'.length ∧
      (⟨Z.I.K.q (Z.targ (dataStr x h ℓ, y)), SuccinctVerifier.certificateCircuit
        (Z.I.K.Dec (Z.targ (dataStr x h ℓ, y))) (h + 2) (c'.take (Z.I.certLen h ℓ))⟩ :
        Σ n, Circuit signature n 1) ∉ CircuitSAT := by
  have hcap := Z.cap_certArg (x := x) (h := h) (y := y)
    (cert := c'.take (Z.I.certLen h ℓ)) hℓ
  have hiff := tabCertOk_iff Z.I.K Z.d (Z.I.K.S + 7 + Z.d)
    ⟨Z.targ (dataStr x h ℓ, y), c'.take (Z.I.certLen h ℓ), h + 2, h⟩ hcap
  simp only [circFn, Bool.and_eq_true, decide_eq_true_eq, pairDecoder_pairStr, clen_dataStr,
    certArg_pairStr]
  rw [hiff, and_assoc]

/-- **A run with no small circuit has a hard table.** -/
theorem hard_of_no_circ {x : Str} {h ℓ : ℕ} {y : Str} (hn : PNum Z.I Z.P (h ^ Z.μ) x h ℓ)
    (hacc : Z.accFn (dataStr x h ℓ, y) = true) (hℓ : 2 ^ ℓ ≤ h ^ (2 * Z.d))
    (hcl : Z.I.certLen h ℓ ≤ Z.cLen.eval (pairStr (dataStr x h ℓ) y).length)
    (hno : ¬ ∃ c', Z.circFn (pairStr (dataStr x h ℓ) y, c') = true) :
    (Z.tableFn (pairStr (dataStr x h ℓ) y)).length = 2 ^ ℓ ∧
      ∀ t : ℕ, t ^ 4 ≤ h → HardTable ℓ t (Z.tableFn (pairStr (dataStr x h ℓ) y)) := by
  obtain ⟨-, hfit, -, hz⟩ := (Z.accFn_iff x h ℓ y).1 hacc
  have hzl := (Z.length_parts hfit).2.2.2
  have htab : Z.tableFn (pairStr (dataStr x h ℓ) y) = Z.yZ (dataStr x h ℓ, y) := by
    simp [tableFn, pairDecoder_pairStr]
  rw [htab]
  refine ⟨hzl, fun t ht => ⟨hzl, fun f hf hfz => hno ?_⟩⟩
  have htle : t ≤ h := by
    by_cases ht0 : t = 0
    · omega
    · exact (Nat.le_self_pow (by norm_num : 4 ≠ 0) t).trans ht
  obtain ⟨cert, hcert, hnot⟩ := exists_cert_of_table_Pfun hn.rr hz hfz (hf.trans htle)
  refine ⟨cert ++ List.replicate (Z.cLen.eval (pairStr (dataStr x h ℓ) y).length -
    Z.I.certLen h ℓ) false, ?_⟩
  rw [Z.circFn_iff hℓ]
  have hcert' : cert.length = Z.I.certLen h ℓ := hcert
  simp only [List.length_append, List.length_replicate, hcert']
  refine ⟨by omega, by omega, ?_⟩
  rw [List.take_left' hcert']
  rw [targ_dataStr]
  exact hnot

/-- **The formula of a checked certificate** is long and not satisfiable. -/
theorem gapFn_spec {x : Str} {h ℓ : ℕ} {y c' : Str} (hℓ : 2 ^ ℓ ≤ h ^ (2 * Z.d))
    (hcirc : Z.circFn (pairStr (dataStr x h ℓ) y, c') = true) :
    h ≤ (Z.gapFn (pairStr (dataStr x h ℓ) y, c')).length ∧
      Z.gapFn (pairStr (dataStr x h ℓ) y, c') ∉ 𝒮 := by
  obtain ⟨-, -, hnot⟩ := (Z.circFn_iff hℓ).1 hcirc
  have hg : Z.gapFn (pairStr (dataStr x h ℓ) y, c') =
      Z.I.req ⟨Z.targ (dataStr x h ℓ, y), c'.take (Z.I.certLen h ℓ), h + 2, h⟩ := by
    simp only [gapFn, certArg_pairStr]
  rw [hg]
  exact ⟨Z.I.req_len _ _ _ _, fun hmem => hnot ((Z.I.req_iff _ _ _ _).1 hmem)⟩

/-- **A proof of the formula of a certificate makes the run go further.** -/
theorem exists_run_succ (hE : ∀ u ∈ E, u ∉ 𝒮) {x : Str} {h ℓ : ℕ} {y c' : Str}
    (hn : PNum Z.I Z.P (h ^ Z.μ) x h ℓ) (hℓ : 2 ^ ℓ ≤ h ^ (2 * Z.d))
    (hroom : 2 * Z.I.C.width x + 1 + h ^ Z.μ + 2 ^ ℓ ≤ Z.aLen.eval (dataStr x h ℓ).length)
    (hacc : Z.accFn (dataStr x h ℓ, y) = true) (htop : Z.topFn (dataStr x h ℓ, y) = false)
    (hcirc : Z.circFn (pairStr (dataStr x h ℓ) y, c') = true)
    (hgap : Z.gapFn (pairStr (dataStr x h ℓ) y, c') ∈ E) :
    ∃ y', Z.accFn (dataStr x h ℓ, y') = true ∧
      Z.rankFn (dataStr x h ℓ, y) < Z.rankFn (dataStr x h ℓ, y') := by
  have hpos := Nat.two_pow_pos ℓ
  obtain ⟨-, hfit, -, -⟩ := (Z.accFn_iff x h ℓ y).1 hacc
  obtain ⟨hibl, hcml, hπl, -⟩ := Z.length_parts hfit
  have hrep := Z.rep_of_acc hE hn hacc
  have hle := Z.binaryValue_yIb_le hacc
  have hne : binaryValue (Z.yIb (dataStr x h ℓ, y)) ≠ 2 ^ Z.I.C.width x := by
    intro heq
    simp [topFn, wu_dataStr, heq] at htop
  set ib := Z.yIb (dataStr x h ℓ, y) with hib
  set cm := Z.yCd (dataStr x h ℓ, y) with hcm
  obtain ⟨c'', hedge⟩ := Z.I.C.exists_edge hrep
  have hc''l : c''.length = Z.I.C.width x := Z.I.C.length_rep (Z.I.C.rep_edge hrep hedge)
  have hlt : binaryValue ib + 1 < 2 ^ (Z.I.C.width x + 1) := by
    have := Nat.two_pow_pos (Z.I.C.width x)
    rw [pow_succ]
    omega
  set ibn := Cslib.BitString.binaryWord (Z.I.C.width x + 1) (binaryValue ib + 1) with hibn
  have hibnl : ibn.length = Z.I.C.width x + 1 := Cslib.BitString.length_binaryWord hlt
  have hbibn : binaryValue ibn = binaryValue ib + 1 := Cslib.BitString.binaryValue_binaryWord _ _
  obtain ⟨hcl, hcertl, -⟩ := (Z.circFn_iff hℓ).1 hcirc
  set cert := c'.take (Z.I.certLen h ℓ) with hcert
  have hcertl' : cert.length = Z.I.certLen h ℓ := List.length_take_of_le hcertl
  have hg : Z.gapFn (pairStr (dataStr x h ℓ) y, c') =
      Z.I.req ⟨PDat.tabArg ⟨Z.P.e, x, h, ℓ, ib, cm⟩ (List.replicate (ℓ / 16) false)
        (h ^ Z.μ), cert, h + 2, h⟩ := by
    simp only [gapFn, certArg_pairStr, targ_dataStr]
    rfl
  rw [hg] at hgap
  obtain ⟨wit, hwitl, hVE⟩ := (Z.I.VE_iff _).1 hgap
  have hs : (List.replicate (ℓ / 16) false).length = ℓ / 16 := List.length_replicate ..
  have hroomn := hn.room _ ib cm cert hs hibl hcml hcertl'
  set fill := List.replicate (h ^ Z.μ - (Z.I.C.width x + (Z.I.C.width x + 1) +
    Z.I.certLen h ℓ + wit.length)) false
    with hfill
  have hπ'l : (cm ++ (ib ++ (cert ++ (wit ++ fill)))).length = h ^ Z.μ := by
    simp only [List.length_append, hcml, hibl, hcertl', hfill, List.length_replicate]
    omega
  have hP' : Pfun Z.I ⟨List.replicate (ℓ / 16) false, ⟨Z.P.e, x, h, ℓ, ibn, c''⟩,
      cm ++ (ib ++ (cert ++ (wit ++ fill)))⟩ = true := by
    refine Pfun_of_step hs hibnl hibl hc''l hcml hcertl' (by omega) hbibn hedge ?_ ?_
    · rw [hπ'l]
      exact hwitl
    · rw [hπ'l]
      exact hVE
  obtain ⟨y', hy', e1, e2⟩ := Z.exists_run hn hroom hibnl hc''l hπ'l hP'
  refine ⟨y', hy', ?_⟩
  obtain ⟨-, hfit', -, -⟩ := (Z.accFn_iff x h ℓ y').1 hy'
  have hr1 := Z.rankFn_eq (x := x) (h := h) (ℓ := ℓ) (y := y) (by omega)
  have hr2 := Z.rankFn_eq (x := x) (h := h) (ℓ := ℓ) (y := y') (by omega)
  rw [hr1, hr2, e1, hbibn]
  exact Nat.lt_succ_self _

theorem accFn_length {u y : Str} (h : Z.accFn (u, y) = true) :
    y.length = Z.aLen.eval u.length := by
  simp only [accFn, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

theorem circFn_length {v c : Str} (h : Z.circFn (v, c) = true) :
    c.length = Z.cLen.eval v.length := by
  simp only [circFn, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem rankFn_anti {u y y' : Str} (h : ∀ m, binaryValue (y.take m) ≤ binaryValue (y'.take m)) :
    Z.rankFn (u, y') ≤ Z.rankFn (u, y) := by
  unfold rankFn
  exact Nat.sub_le_sub_left (h _) _

theorem length_pairStr (u y : Str) : (pairStr u y).length = 2 * u.length + 1 + y.length := by
  unfold pairStr
  enc_len

end WCtx

end Cslib.Complexity.TwoQueries
