/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Sampling.FisherYates
public import CslibFrontier.Foundations.Data.BitString.Counter
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Privacy.DifferentialPrivacy.TraitorTracing.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Chor–Fiat–Naor + Boneh–Shaw Stateful Traitor Tracing from PRFs

Constructs the Chor–Fiat–Naor per-user PRF encryption scheme over Boneh–Shaw fingerprinting codes
and proves deterministic zero completeness failure (`cfn_statefulCompletenessFailure_eq_zero`) and
negligible false-accusation soundness (`cfn_isUniformStronglyStatefulSecure`) via a 3-hop hybrid
argument (multi-key PRF → ideal random tables → one-time pads up to nonce collision → ideal column
permutation + Boneh–Shaw soundness). See
`CslibFrontier.Privacy.DifferentialPrivacy.TraitorTracing` for Theorem 6.4 from one-way functions
and Corollary 6.6.
-/

open scoped ENNReal NNReal BigOperators

public section

namespace Cslib.Privacy

open Cslib.Probability Cslib.Crypto Turing.MultiTapeTM

/-! ### 4. Chor–Fiat–Naor + Boneh–Shaw Traitor Tracing from PRFs / OWFs (Theorem 6.4) -/

section Theorem64Construction

/-- Polynomial-time Boneh–Shaw block length `b(d) = 2 · n(d)² · (⌊log₂(d + 2)⌋ + 1)²`,
yielding tracing query complexity `k(d) = (n(d) + 1) · b(d) = Õ(n(d)³ · (log d)²)` and negligible
false-accusation probability `n(d) · exp (-(⌊log₂(d + 2)⌋ + 1)²)`. -/
@[expose] def cfnBlockLen (n : ℕ → ℕ) (d : ℕ) : ℕ :=
  2 * (n d) ^ 2 * (Nat.log 2 (d + 2) + 1) ^ 2

/-- Tracing query complexity `k(d) = (n(d) + 1) · cfnBlockLen n d` of the Boneh–Shaw
instantiation of [Vadhan2016, Theorem 6.4]. -/
@[expose] def cfnQueryCount (n : ℕ → ℕ) (d : ℕ) : ℕ :=
  (n d + 1) * cfnBlockLen n d

/-- Fixed bit-width `⌊log₂(n + 1)⌋ + 1` used to prefix each user key with its user index `i < n`.
-/
@[expose] def cfnIdxWidth (n : ℕ) : ℕ :=
  Nat.log 2 (n + 1) + 1

/-- Encode user `i`'s key as the fixed-width little-endian index `lowBits (cfnIdxWidth n) i`
followed by its `d`-bit PRF secret key `sk` (total length `cfnIdxWidth n + d`). -/
@[expose] def encodeUserKey (n i : ℕ) (sk : List Bool) : List Bool :=
  BitString.lowBits (cfnIdxWidth n) i ++ sk

/-- Length of an encoded user key is `cfnIdxWidth n + sk.length` (uniform across all `i`). -/
theorem length_encodeUserKey (n i : ℕ) (sk : List Bool) :
    (encodeUserKey n i sk).length = cfnIdxWidth n + sk.length := by
  simp [encodeUserKey, BitString.length_lowBits]

/-- Single-bit private-key decryption for a length-preserving PRF `family`: XOR the first PRF
output bit on `c.take d` with the payload bit `(c.drop d).headD false`. -/
@[expose] def prfBitDec (family : List Bool → List Bool → List Bool)
    (d : ℕ) (sk c : List Bool) : Bool :=
  ((family sk (c.take d)).headD false) ^^ (c.drop d).headD false

/-- Broadcast decryption algorithm of the Chor–Fiat–Naor construction ([Vadhan2016, Theorem 6.4,
p. 53]): extract user index `i` and PRF key `sk` from `key`, then decrypt component `i` of `ct`. -/
@[expose] def cfnDec (family : List Bool → List Bool → List Bool)
    (d n : ℕ) (key : List Bool) (ct : List (List Bool)) : Bool :=
  let w := cfnIdxWidth n
  prfBitDec family d (key.drop w) (ct.getD (BitString.lsbValue (key.take w)) [])

/-- Polynomial-time computability of `cfnBlockLen n`. -/
theorem computableInPolyTime_cfnBlockLen {n : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) :
    ComputableInPolyTime (cfnBlockLen n) encUnary encUnary := by
  have hlog : ComputableInPolyTime (fun d => Nat.log 2 (d + 2) + 1) encUnary encUnary :=
    (ComputableInPolyTime.unary_log_two.comp (by polytime)).unary_add' (.const 1)
  unfold cfnBlockLen
  polytime

/-- Polynomial-time computability of `cfnQueryCount n`. -/
theorem computableInPolyTime_cfnQueryCount {n : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) :
    ComputableInPolyTime (cfnQueryCount n) encUnary encUnary := by
  have hb := computableInPolyTime_cfnBlockLen hn
  unfold cfnQueryCount
  polytime

/-- `cfnBlockLen n d ≥ 1` whenever `1 ≤ n d`. -/
theorem one_le_cfnBlockLen {n : ℕ → ℕ} {d : ℕ} (hn : 1 ≤ n d) : 1 ≤ cfnBlockLen n d := by
  unfold cfnBlockLen
  have h1 : 1 ≤ (n d) ^ 2 := Nat.one_le_pow 2 (n d) hn
  have h2 : 1 ≤ (Nat.log 2 (d + 2) + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
  nlinarith

/-- Uniform polynomial-time computability of `cfnDec` on `(1^d, key, ct)`. -/
theorem computableInPolyTime_cfnDec {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    {n : ℕ → ℕ} (hn : ComputableInPolyTime n encUnary encUnary) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List (List Bool) => cfnDec family x.1 (n x.1) x.2.1 x.2.2)
      (encProd encUnary (encProd encBits (encList encBits))) encBool := by
  have hw : ComputableInPolyTime
      (fun x : ℕ × List Bool × List (List Bool) => cfnIdxWidth (n x.1))
      (encProd encUnary (encProd encBits (encList encBits))) encUnary :=
    (ComputableInPolyTime.unary_log_two.comp (by polytime)).unary_add' (.const 1)
  have hidx_bin : ComputableInPolyTime
      (fun x : ℕ × List Bool × List (List Bool) =>
        BitString.lsbValue (x.2.1.take (cfnIdxWidth (n x.1))))
      (encProd encUnary (encProd encBits (encList encBits))) encNat := by
    have htake : ComputableInPolyTime
        (fun x : ℕ × List Bool × List (List Bool) => x.2.1.take (cfnIdxWidth (n x.1)))
        (encProd encUnary (encProd encBits (encList encBits))) encBits := by polytime
    exact ComputableInPolyTime.bitsLsbValue htake
  have hct_get : ComputableInPolyTime
      (fun x : ℕ × List Bool × List (List Bool) =>
        x.2.2.getD (BitString.lsbValue (x.2.1.take (cfnIdxWidth (n x.1)))) [])
      (encProd encUnary (encProd encBits (encList encBits))) encBits := by
    have hlen : ComputableInPolyTime
        (fun x : ℕ × List Bool × List (List Bool) => x.2.2.length)
        (encProd encUnary (encProd encBits (encList encBits))) encUnary := by polytime
    have hlen_bin : ComputableInPolyTime
        (fun x : ℕ × List Bool × List (List Bool) => x.2.2.length)
        (encProd encUnary (encProd encBits (encList encBits))) encNat :=
      ComputableInPolyTime.unary_to_binary.comp hlen
    have hmin_bin : ComputableInPolyTime
        (fun x : ℕ × List Bool × List (List Bool) =>
          min (BitString.lsbValue (x.2.1.take (cfnIdxWidth (n x.1)))) x.2.2.length)
        (encProd encUnary (encProd encBits (encList encBits))) encNat :=
      ((ComputableInPolyTime.binary_le' hidx_bin hlen_bin).ite hidx_bin hlen_bin).of_enc_eq
        fun x => by simp only [min_def, decide_eq_true_eq]
    have hmin_un : ComputableInPolyTime
        (fun x : ℕ × List Bool × List (List Bool) =>
          min (BitString.lsbValue (x.2.1.take (cfnIdxWidth (n x.1)))) x.2.2.length)
        (encProd encUnary (encProd encBits (encList encBits))) encUnary :=
      ComputableInPolyTime.binary_to_unary_bounded hmin_bin hlen (fun _ => Nat.min_le_right _ _)
    have heq : (fun x : ℕ × List Bool × List (List Bool) =>
          x.2.2.getD (BitString.lsbValue (x.2.1.take (cfnIdxWidth (n x.1)))) []) =
        fun x => (x.2.2[min (BitString.lsbValue (x.2.1.take (cfnIdxWidth (n x.1))))
          x.2.2.length]?).getD [] := by
      funext x
      rw [List.getD_eq_getElem?_getD]
      by_cases h : BitString.lsbValue (x.2.1.take (cfnIdxWidth (n x.1))) < x.2.2.length
      · rw [Nat.min_eq_left h.le]
      · rw [Nat.min_eq_right (not_lt.mp h), List.getElem?_eq_none (not_lt.mp h),
          List.getElem?_eq_none le_rfl]
    rw [heq]
    polytime
  unfold cfnDec prfBitDec
  polytime

/-- Core Chor–Fiat–Naor traitor-tracing scheme `(Gen, Enc, Dec)` instantiated with a PRF `family`
([Vadhan2016, Theorem 6.4, pp. 52–53]). -/
@[expose] noncomputable def cfnScheme (family : List Bool → List Bool → List Bool) (d n : ℕ) :
    TraitorTracingScheme n (List Bool) (Fin n → List Bool) (Fin n → List Bool)
      (List (List Bool)) where
  gen := (PMF.uniformOfFintype (Fin n → BitString d)).map fun sks =>
    (fun i => encodeUserKey n i.val (List.ofFn (sks i)),
      fun i => List.ofFn (sks i), fun i => List.ofFn (sks i))
  enc bk m :=
    (PMF.uniformOfFintype (Fin n → BitString d)).map fun rs =>
      List.ofFn fun i =>
        List.ofFn (rs i) ++ [((family (bk i) (List.ofFn (rs i))).headD false) ^^ m]
  dec := cfnDec family d n

/-- Perfect decryption correctness of `cfnScheme` ([Vadhan2016, Definition 6.1 & Theorem 6.4]). -/
theorem cfnScheme_isCorrect (family : List Bool → List Bool → List Bool) (d n : ℕ) :
    (cfnScheme family d n).IsCorrect := by
  intro keys bk tk hgen i m ct hct
  simp only [cfnScheme, PMF.mem_support_map_iff] at hgen hct
  obtain ⟨sks, _, hEq⟩ := hgen
  obtain ⟨rfl, rfl, rfl⟩ : keys = (fun u => encodeUserKey n u.val (List.ofFn (sks u))) ∧
      bk = (fun u => List.ofFn (sks u)) ∧ tk = (fun u => List.ofFn (sks u)) := by
    simpa [Prod.ext_iff] using hEq.symm
  obtain ⟨rs, _, rfl⟩ := hct
  have hilt : i.val < 2 ^ cfnIdxWidth n :=
    lt_trans (Nat.lt_succ_of_lt i.isLt) (Nat.lt_pow_succ_log_self (by norm_num) (n + 1))
  have hlen : (BitString.lowBits (cfnIdxWidth n) i.val).length = cfnIdxWidth n :=
    BitString.length_lowBits _ _
  have hrlen : (List.ofFn (rs i)).length = d := List.length_ofFn
  simp only [cfnScheme, cfnDec, prfBitDec, encodeUserKey, List.take_left' hlen,
    List.drop_left' hlen, BitString.lsbValue_lowBits hilt, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some, List.take_left' hrlen,
    List.drop_left' hrlen, List.headD_cons, Fin.eta]
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

/-- Every user key in the support of `(cfnScheme family d n).gen` has exact length
`cfnIdxWidth n + d`. -/
theorem cfnScheme_keyLength (family : List Bool → List Bool → List Bool) (d n : ℕ)
    {keys bk tk} (hgen : (keys, bk, tk) ∈ (cfnScheme family d n).gen.support) (i : Fin n) :
    (keys i).length = cfnIdxWidth n + d := by
  obtain ⟨sks, _, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hgen
  have hkeys : keys = fun u => encodeUserKey n u.val (List.ofFn (sks u)) :=
    congrArg Prod.fst hEq.symm
  rw [hkeys, length_encodeUserKey, List.length_ofFn]

/-- Entry `(i, j)` of the permuted Boneh–Shaw codebook specified by permutation list `perm`:
`decide (i < (perm.getD j 0) / b)`. -/
@[expose] def cfnCodebookBit (b : ℕ) (perm : List ℕ) (i j : ℕ) : Bool :=
  decide (i < (perm.getD j 0) / b)

/-- Pure-`ℕ` count of `true` entries of codeword `w` in block `k` under permutation list `perm`. -/
@[expose] def bonehShawBlockCountList (n b : ℕ) (perm : List ℕ) (k : ℕ) (w : List Bool) : ℕ :=
  ((List.range ((n + 1) * b)).filter fun j =>
    decide ((perm.getD j 0) / b = k) && w.getD j false).length

/-- Typed `Option (Fin n)` Boneh–Shaw tracing algorithm returning the first `i < n` with
`b + n * count(i) ≤ n * count(i + 1)` (equivalent to `bonehShawTrace` for `1 ≤ b`). -/
@[expose] def bonehShawTraceFin (n b : ℕ) (perm : List ℕ) (w : Fin ((n + 1) * b) → Bool) :
    Option (Fin n) :=
  (List.finRange n).find? fun i =>
    decide (b + n * bonehShawBlockCountList n b perm i.val (List.ofFn w) ≤
      n * bonehShawBlockCountList n b perm (i.val + 1) (List.ofFn w))

/-- Boneh–Shaw stateful tracer for `cfnScheme` ([Vadhan2016, Theorem 6.4, p. 53]): samples a
near-uniform column permutation via `samplePermList ((n + 1) * b) d` (falling back to the identity
list `List.range ((n + 1) * b)` on `none`), encrypts the permuted Boneh–Shaw codebook, and runs
`bonehShawTraceFin`. -/
@[expose] noncomputable def cfnTracer (family : List Bool → List Bool → List Bool) (d n b : ℕ) :
    StatefulTracer n ((n + 1) * b) (Fin n → List Bool) (List (List Bool)) (List ℕ) where
  traceQuery tk :=
    (ProbComp.eval (samplePermList ((n + 1) * b) d)).bind fun permOpt =>
      let perm := permOpt.getD (List.range ((n + 1) * b))
      (PMF.uniformOfFintype (Fin ((n + 1) * b) → Fin n → BitString d)).map fun rs =>
        (perm, fun j => List.ofFn fun i =>
          List.ofFn (rs j i) ++
            [((family (tk i) (List.ofFn (rs j i))).headD false) ^^
              cfnCodebookBit b perm i.val j.val])
  traceFinish perm w := PMF.pure (bonehShawTraceFin n b perm w)

/-- The Chor–Fiat–Naor + Boneh–Shaw uniform stateful traitor-tracing scheme family
([Vadhan2016, Theorem 6.4]). -/
@[expose] noncomputable def cfnUniformTraitorTracing
    (family : List Bool → List Bool → List Bool) (n : ℕ → ℕ) :
    UniformStatefulTraitorTracing (List (List Bool)) (encList encBits) where
  userCount := n
  queryCount := cfnQueryCount n
  BK d := Fin (n d) → List Bool
  TK d := Fin (n d) → List Bool
  TraceState _ := List ℕ
  scheme d := cfnScheme family d (n d)
  tracer d := cfnTracer family d (n d) (cfnBlockLen n d)
  correct d := cfnScheme_isCorrect family d (n d)


end Theorem64Construction

end Cslib.Privacy
