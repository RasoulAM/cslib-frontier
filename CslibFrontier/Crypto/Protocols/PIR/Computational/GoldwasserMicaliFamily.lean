/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Family
public import CslibFrontier.Crypto.Protocols.PIR.Computational.GoldwasserMicali

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Growing Goldwasser-Micali Matrix cPIR Families (Step Toward Kushilevitz-Ostrovsky 1997)

Growing-database 2D matrix single-server computational Private Information Retrieval (cPIR) family
over Goldwasser-Micali encryption, as a step toward [KushilevitzOstrovsky1997] Section 3.1
(tracked under #12909; see also [KatzLindell2020], Section 15.4.4; not a verified/registered
`CslibFrontierResults/` endpoint). At security parameter `n`, the database is a flat bit string of
`N n = s n ^ 2` bits, viewed as an `s n × s n` row-major matrix via `flatToMatrixDb`.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixAnswerWord`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixReconstructWord`: validated word-level server
  answer (failing closed to `[]`) and fallible client reconstruction (`Option Bool`, failing closed
  to `none`) algorithms.
* `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixFamily`: the growing flat-database family
  combining Goldwasser-Micali one-hot queries with validated `gmMatrixAnswerWord` and
  `gmMatrixReconstructWord`.
* `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixEncodeWord`: the polynomial-time plaintext
  encoder (one-hot column selector of the encoded flat index).

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_gmMatrixFamily_keyGen`,
  `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_gmMatrixFamily_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.isStatCorrect_gmMatrixFamily_textbook`: correctness.
* `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_gmMatrixFamily_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_gmMatrixFamily_textbook`:
  adaptive chosen-index privacy over the growing index types `Fin (s n ^ 2)` from
  `QuadraticResiduosityHard` without any prime-size bounds.
* `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_gmMatrixFamily_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_gmMatrixFamily_textbook`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixWireBound_le_sqrt_mul`: `O(√(N n) · K n)`
  communication, strictly below `N n` once `8 * K n + 4 ≤ s n` (`gmMatrixWireBound_lt_sq`).
* `Cslib.Crypto.Protocols.PIR.Computational.isPPTOn_query_gmMatrixFamily`,
  `Cslib.Crypto.Protocols.PIR.Computational.computableInPolyTime_answer_gmMatrixFamily`,
  `Cslib.Crypto.Protocols.PIR.Computational.computableInPolyTime_reconstruct_gmMatrixFamily`,
  `Cslib.Crypto.Protocols.PIR.Computational.isEfficient_gmMatrixFamily`: honest-party efficiency
  (strict-PPT query generation, polynomial-time answer and reconstruction).
* `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixFamily_blum_secure_sublinear_efficient`:
  simultaneous correctness, privacy, sublinear communication, and honest-party efficiency step.

## Scope and modeling boundaries

* **Modulus generator & QR assumption (#5293 §3, #5578)**: Correctness, privacy, and efficiency
  theorems are parameterized by a caller-supplied modulus generator `gen : ℕ → ProbComp ModulusDesc`
  (native prime-pair generation remains open under #5293 §3) under `QuadraticResiduosityHard`
  (whose `[KatzLindell2020]` locator remains unverified under #5578).
* **Uniform privacy model**: `SingleServerCPIRFamily.IsChosenIndexPrivate` quantifies over uniform
  strict-PPT two-stage adversaries against the explicit binary index encoding `encFinNat`, rather
  than [KushilevitzOstrovsky1997]'s non-uniform circuit privacy model.
* **Validated decoding vs. total family interface**: `gmMatrixAnswerWord` validates canonical public
  key framing (`encProd encNat encNat (N, z)` with odd `N`, `1 < z < N`, `z.Coprime N`), canonical
  `encList encBits` framing of `s` unit ciphertexts, and `db.length = s * s`, failing closed to
  `[]`. `gmMatrixReconstructWord` returns `Option Bool`, validating canonical secret key framing
  (`encProd encNat encNat (p, q)` with odd coprime `p, q > 2`), canonical `encList encBits` framing
  of `s` unit ciphertexts modulo `p * q`, and `j < s * s`, failing closed to `none`. Because
  `SingleServerCPIRFamily.reconstruct` is total into `Bool`, `gmMatrixFamily.reconstruct` maps
  `none` to `false`.
* **Source locators**: Full proceedings text of [KushilevitzOstrovsky1997] was not locally
  inspected (`manual/sources.md#kushilevitzostrovsky1997`); exact internal theorem numbers are not
  claimed verbatim.

## References

* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364-373, Section 3.1 (exact internal theorem numbering not verified against proceedings PDF).
* [J. Katz and Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Section 15.4.4.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Validated Word-Level Algorithms and Family Definition -/

/-- Validated word-level server answer of `gmMatrixFamily` on side length `s`, flattened database
`db`, and query `q`. Checks canonical public-key framing `encProd encNat encNat (N, z)` with odd
modulus `N` and nontrivial unit `1 < z < N`, `db.length = s * s`, and canonical `encList encBits`
framing of `s` canonical unit ciphertexts modulo `N` (which for `s ≥ 1` also implies canonical outer
`encProd encBits encBits` framing of `q`), failing closed to `[]` on any malformed input. -/
@[expose] def gmMatrixAnswerWord (s : ℕ) (db q : List Bool) : List Bool :=
  let pk := undelimit q
  let ctList := dropDelimited q
  let N := ofBits (undelimit pk)
  let z := ofBits (dropDelimited pk)
  let ctWords := frames ctList
  if ((encProd encNat encNat (N, z) == pk) &&
        decide (N % 2 = 1 ∧ 1 < z ∧ z < N ∧ z.Coprime N) &&
        (db.length == s * s)) &&
      ((encList encBits ctWords == ctList) &&
        (ctWords.length == s) &&
        ctWords.all (fun w =>
          let c := ofBits w
          (encNat c == w) && decide (c < N ∧ c.Coprime N))) then
    encList encBits ((List.range s).map fun a =>
      encNat (gmHomDotNat N ((db.drop (a * s)).take s) (ctWords.map ofBits)))
  else
    []

/-- Validated fallible word-level reconstruction of `gmMatrixFamily`: checks canonical secret-key
framing `encProd encNat encNat (p, q)` with odd coprime `p, q > 2`, in-range flat index
`j < s * s`, and canonical `encList encBits` framing of `s` canonical unit row ciphertexts modulo
`p * q`, returning `some` of the decrypted row `j / s` bit and failing closed to `none` on any
malformed key, answer, or out-of-range index. -/
@[expose] def gmMatrixReconstructWord (s j : ℕ) (sk ans : List Bool) : Option Bool :=
  let p := ofBits (undelimit sk)
  let q := ofBits (dropDelimited sk)
  let N := p * q
  let rows := frames ans
  if ((encProd encNat encNat (p, q) == sk) &&
        decide (2 < p ∧ 2 < q ∧ p % 2 = 1 ∧ q % 2 = 1 ∧ p.Coprime q) &&
        decide (j < s * s)) &&
      ((encList encBits rows == ans) &&
        (rows.length == s) &&
        rows.all (fun w =>
          let c := ofBits w
          (encNat c == w) && decide (c < N ∧ c.Coprime N))) then
    some (GoldwasserMicali.decrypt sk (rows.getD (j / s) []))
  else
    none

private example :
    let db : List Bool := [false, true, true, false]
    let pk := encProd encNat encNat (77, 76)
    let cts := encList encBits [encNat 1, encNat 76]
    let q := encProd encBits encBits (pk, cts)
    gmMatrixAnswerWord 2 db q = encList encBits [encNat 76, encNat 1] ∧
    gmMatrixAnswerWord 2 db
      (encProd encBits encBits (encProd encBits encBits (encNat 77 ++ [false], encNat 76), cts)) =
      [] ∧
    gmMatrixAnswerWord 2 db
      (encProd encBits encBits (encProd encNat encNat (4, 3),
        encList encBits [encNat 1, encNat 3])) = [] ∧
    gmMatrixAnswerWord 2 db
      (encProd encBits encBits (encProd encNat encNat (77, 1), cts)) = [] ∧
    gmMatrixAnswerWord 2 db
      (encProd encBits encBits (encProd encNat encNat (77, 78), cts)) = [] ∧
    gmMatrixAnswerWord 2 db
      (encProd encBits encBits (encProd encNat encNat (77, 7), cts)) = [] ∧
    gmMatrixAnswerWord 2 db
      (encProd encBits encBits (pk,
        delimit (encNat 1) ++ (delimit (encNat 76)).dropLast ++ [true])) = [] ∧
    gmMatrixAnswerWord 2 db
      (encProd encBits encBits (pk, encList encBits [encNat 1])) = [] ∧
    gmMatrixAnswerWord 2 [false, true, true] q = [] ∧
    gmMatrixAnswerWord 2 db
      (encProd encBits encBits (pk, encList encBits [encNat 1 ++ [false], encNat 76])) = [] ∧
    gmMatrixAnswerWord 2 db
      (encProd encBits encBits (pk, encList encBits [encNat 78, encNat 76])) = [] ∧
    gmMatrixAnswerWord 2 db
      (encProd encBits encBits (pk, encList encBits [encNat 7, encNat 76])) = [] := by
  have hmal : frames (delimit (encNat 1) ++ (delimit (encNat 76)).dropLast ++ [true]) =
      [encNat 1, encNat 76] := by
    rw [List.append_assoc, frames_delimit_append, frames_of_ne_nil (by decide),
      show dropDelimited ((delimit (encNat 76)).dropLast ++ [true]) = [] by decide, frames_nil]
    decide
  simp only [gmMatrixAnswerWord, undelimit_encProd_encBits, dropDelimited_encProd_encBits,
    frames_encList, hmal]
  decide

private example :
    let sk := encProd encNat encNat (7, 11)
    let ans := encList encBits [encNat 76, encNat 1]
    gmMatrixReconstructWord 2 1 sk ans = some true ∧
    gmMatrixReconstructWord 2 3 sk ans = some false ∧
    gmMatrixReconstructWord 2 1
      (encProd encBits encBits (encNat 7 ++ [false], encNat 11)) ans = none ∧
    gmMatrixReconstructWord 2 1 (encProd encNat encNat (1, 11))
      (encList encBits [encNat 2, encNat 1]) = none ∧
    gmMatrixReconstructWord 2 1 (encProd encNat encNat (7, 1))
      (encList encBits [encNat 2, encNat 1]) = none ∧
    gmMatrixReconstructWord 2 1 (encProd encNat encNat (4, 11))
      (encList encBits [encNat 1, encNat 3]) = none ∧
    gmMatrixReconstructWord 2 1 (encProd encNat encNat (7, 4))
      (encList encBits [encNat 1, encNat 3]) = none ∧
    gmMatrixReconstructWord 2 1 (encProd encNat encNat (7, 7))
      (encList encBits [encNat 1, encNat 2]) = none ∧
    gmMatrixReconstructWord 2 1 sk
      (delimit (encNat 76) ++ (delimit (encNat 1)).dropLast ++ [true]) = none ∧
    gmMatrixReconstructWord 2 1 sk (encList encBits [encNat 76]) = none ∧
    gmMatrixReconstructWord 2 4 sk ans = none ∧
    gmMatrixReconstructWord 2 1 sk (encList encBits [encNat 76 ++ [false], encNat 1]) = none ∧
    gmMatrixReconstructWord 2 1 sk (encList encBits [encNat 78, encNat 1]) = none ∧
    gmMatrixReconstructWord 2 1 sk (encList encBits [encNat 7, encNat 1]) = none ∧
    gmMatrixReconstructWord 2 1 [] ans = none ∧
    gmMatrixReconstructWord 2 1 [true] ans = none ∧
    gmMatrixReconstructWord 2 1 [false] ans = none ∧
    gmMatrixReconstructWord 2 1 sk [] = none := by
  have hmal : frames (delimit (encNat 76) ++ (delimit (encNat 1)).dropLast ++ [true]) =
      [encNat 76, encNat 1] := by
    rw [List.append_assoc, frames_delimit_append, frames_of_ne_nil (by decide),
      show dropDelimited ((delimit (encNat 1)).dropLast ++ [true]) = [] by decide, frames_nil]
    decide
  simp only [gmMatrixReconstructWord, frames_encList, hmal, frames_nil]
  decide

/-- **Growing Goldwasser-Micali matrix cPIR family**: at security parameter `n`, the database is a
flat bit string `Fin (s n ^ 2) → Bool`, viewed as an `s n × s n` matrix in row-major order.
Queries match `gmMatrixCPIR`; server answers delegate to `gmMatrixAnswerWord` (failing closed to
`[]` on malformed queries); client reconstruction delegates to `gmMatrixReconstructWord` (mapping
`none` to `false` for the total `SingleServerCPIRFamily` interface). -/
@[expose] noncomputable def gmMatrixFamily (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (s : ℕ → ℕ) : SingleServerCPIRFamily (fun n => Fin (s n ^ 2)) where
  query n i := do
    let keys ← keyGen n
    let ct ← GoldwasserMicali.encryptWord n keys.1 (oneHotNat (s n) (i.val % s n))
    return (keys.2, encProd encBits encBits (keys.1, ct))
  answer n x q := gmMatrixAnswerWord (s n) (List.ofFn x) q
  reconstruct n i sk ans := (gmMatrixReconstructWord (s n) i.val sk ans).getD false

/-- Plaintext encoder of `gmMatrixFamily`: the one-hot column selector `oneHotNat (s n) (j % s n)`
of the binary-encoded flat index `j`. -/
@[expose] def gmMatrixEncodeWord (s : ℕ → ℕ) (n : ℕ) (w : List Bool) : List Bool :=
  oneHotNat (s n) (ofBits w % s n)

private theorem computableInPolyTime_gmMatrixEncodeWord {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => gmMatrixEncodeWord s p.1 p.2)
      (encProd encUnary encBits) encBits := by
  realize_ppt [gmMatrixEncodeWord]

/-- The server query of `gmMatrixFamily` is the public-key ciphertext query on the encoded flat
index. -/
theorem eval_serverQuery_gmMatrixFamily (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (s : ℕ → ℕ) (n : ℕ) (i : Fin (s n ^ 2)) :
    ProbComp.eval ((gmMatrixFamily keyGen s).serverQuery n i) =
      ProbComp.eval (pkCiphertextQuery keyGen GoldwasserMicali.encryptWord n
        (gmMatrixEncodeWord s n (encFinNat (s n ^ 2) i))) := by
  simp [gmMatrixFamily, SingleServerCPIRFamily.serverQuery_eq, pkCiphertextQuery_eq,
    gmMatrixEncodeWord, encFinNat_apply, pmf_norm]

/-! ### Correctness -/

private theorem gmCiphertext_valid (k : GoldwasserMicali.KeyDesc) (b : Bool) {r : ℕ}
    (hr : r.Coprime k.modulus) :
    let w := encNat (GoldwasserMicali.ciphertext k.modulus k.z b r)
    ((encNat (ofBits w) == w) &&
      decide (ofBits w < k.modulus ∧ (ofBits w).Coprime k.modulus)) = true := by
  have hpos : 0 < k.modulus := lt_trans Nat.zero_lt_one k.one_lt_modulus
  have : NeZero k.modulus := ⟨Nat.ne_of_gt hpos⟩
  simp only [ofBits_encNat, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
  refine ⟨Nat.mod_lt _ hpos, ?_⟩
  rw [GoldwasserMicali.ciphertext_eq_unit_val k.coprime_z hr b]
  exact ZMod.val_coe_unit_coprime _

private theorem keyDesc_valid_params (k : GoldwasserMicali.KeyDesc) :
    (k.modulus % 2 = 1 ∧ 1 < k.z ∧ k.z < k.modulus ∧ k.z.Coprime k.modulus) ∧
      (2 < k.p ∧ 2 < k.q ∧ k.p % 2 = 1 ∧ k.q % 2 = 1 ∧ k.p.Coprime k.q) := by
  have hp_odd : k.p % 2 = 1 := Nat.odd_iff.mp (k.prime_p.odd_of_ne_two (Nat.ne_of_gt k.two_lt_p))
  have hq_odd : k.q % 2 = 1 := Nat.odd_iff.mp (k.prime_q.odd_of_ne_two (Nat.ne_of_gt k.two_lt_q))
  have hmod_odd : k.modulus % 2 = 1 := by
    rw [GoldwasserMicali.KeyDesc.modulus, Nat.mul_mod, hp_odd, hq_odd]
  have hz_ne0 : k.z ≠ 0 := fun h0 =>
    Nat.ne_of_gt k.one_lt_modulus ((Nat.coprime_zero_left _).mp (h0 ▸ k.coprime_z))
  have hz_ne1 : k.z ≠ 1 := fun h1 => k.not_isSquare_zUnit ⟨1, Units.ext <|
    ZMod.val_injective k.modulus <| by
      have : Fact (1 < k.modulus) := ⟨k.one_lt_modulus⟩
      rw [mul_one, Units.val_one, k.val_zUnit, h1, ZMod.val_one]⟩
  exact ⟨⟨hmod_odd, by omega, k.z_lt_modulus, k.coprime_z⟩,
    ⟨k.two_lt_p, k.two_lt_q, hp_odd, hq_odd,
      (Nat.coprime_primes k.prime_p k.prime_q).mpr k.ne_pq⟩⟩

private theorem gmMatrixReconstructWord_answer_of_keyDesc {s n : ℕ}
    (x : Fin (s ^ 2) → Bool) (i : Fin (s ^ 2)) (k : GoldwasserMicali.KeyDesc) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encProd encNat encNat (k.modulus, k.z))
        (oneHotNat s (i.val % s)))).support) :
    gmMatrixReconstructWord s i.val (encProd encNat encNat (k.p, k.q))
      (gmMatrixAnswerWord s (List.ofFn x)
        (encProd encBits encBits (encProd encNat encNat (k.modulus, k.z), ct))) = some (x i) := by
  supp_cases hct [GoldwasserMicali.encryptWord, GoldwasserMicali.encryptBits] with
    ⟨ctList, hctList, rfl⟩
  rw [ProbComp.mem_support_mapM_iff] at hctList
  have hfor := hctList.imp fun _ _ h => GoldwasserMicali.exists_of_mem_support_encrypt rfl h
  have hlen : ctList.length = s := by simpa using hfor.length_eq.symm
  obtain ⟨hpk_ok, hsk_ok⟩ := keyDesc_valid_params k
  have hmap : ctList.map encBits = ctList := by simp
  have hdb_len : (List.ofFn x).length = s * s := by rw [List.length_ofFn, sq]
  have hct_get (j : ℕ) (hj : j < s) : ∃ r, r.Coprime k.modulus ∧
      ctList[j]'(hlen.symm ▸ hj) = encNat (GoldwasserMicali.ciphertext k.modulus k.z
        ((oneHotNat s (i.val % s))[j]'(by simp [hj])) r) := by
    obtain ⟨r, hr, hweq⟩ := (List.forall₂_iff_get.mp hfor).2 j (by simp [hj]) (hlen.symm ▸ hj)
    exact ⟨r, hr, by simpa only [List.get_eq_getElem] using hweq⟩
  let rowBits (a : ℕ) := ((List.ofFn x).drop (a * s)).take s
  let rows := (List.range s).map fun a =>
    encNat (gmHomDotNat k.modulus (rowBits a) (ctList.map ofBits))
  have hcts_valid : ctList.all (fun w =>
      (encNat (ofBits w) == w) && decide (ofBits w < k.modulus ∧ (ofBits w).Coprime k.modulus)) =
      true := List.all_eq_true.mpr fun w hw => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    obtain ⟨r, hr, hweq⟩ := hct_get j (hlen ▸ hj)
    simpa only [hweq] using gmCiphertext_valid k _ hr
  have hrow_valid : rows.all (fun w => (encNat (ofBits w) == w) &&
      decide (ofBits w < k.p * k.q ∧ (ofBits w).Coprime (k.p * k.q))) = true :=
    List.all_eq_true.mpr fun w hw => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hw
      obtain ⟨rF, hrF, heq⟩ := gmHomDotNat_eq_ciphertext k (rowBits a) (oneHotNat s (i.val % s))
        (ctList.map ofBits) (by simp [hlen]) fun j hj => by
          obtain ⟨r, hr, hweq⟩ := hct_get j (by simpa using hj)
          exact ⟨r, hr, by simp [hweq]⟩
      simpa only [heq] using gmCiphertext_valid k _ hrF
  have hans : gmMatrixAnswerWord s (List.ofFn x)
      (encProd encBits encBits (encProd encNat encNat (k.modulus, k.z), encList encBits ctList)) =
      encList encBits rows := by
    simp only [gmMatrixAnswerWord, undelimit_encProd, dropDelimited_encProd, encBits_apply,
      ofBits_encNat, frames_encList, hmap, hlen, hdb_len, beq_self_eq_true,
      decide_eq_true hpk_ok, hcts_valid, Bool.and_self, ↓reduceIte, rows, rowBits]
  rw [hans]
  have hi_lt : i.val < s * s := by simpa [sq] using i.isLt
  have hs_pos : 0 < s := by nlinarith
  have hdiv_lt : i.val / s < s := Nat.div_lt_of_lt_mul hi_lt
  have hget : rows.getD (i.val / s) [] =
      encNat (gmHomDotNat k.modulus (rowBits (i.val / s)) (ctList.map ofBits)) := by
    simp [rows, List.getD_eq_getElem?_getD, hdiv_lt]
  simp only [gmMatrixReconstructWord, undelimit_encProd, dropDelimited_encProd, ofBits_encNat,
    frames_encList, List.map_map, Function.comp_def, encBits_apply, List.length_map,
    List.length_range, beq_self_eq_true, decide_eq_true hsk_ok, decide_eq_true hi_lt, hrow_valid,
    Bool.and_self, ↓reduceIte, Option.some.injEq, rows, rowBits] at hget ⊢
  rw [hget, GoldwasserMicali.decrypt_encProd]
  have hrow_len : (rowBits (i.val / s)).length = s := by
    have : (i.val / s) * s + s ≤ s * s := by nlinarith
    simp only [rowBits, List.length_take, List.length_drop, hdb_len]
    omega
  rw [decryptNat_gmHomDotNat_oneHot k hrow_len ⟨i.val % s, Nat.mod_lt _ hs_pos⟩ (by simp [hlen])
    fun idx hidx => by
      obtain ⟨r, hr, hweq⟩ := hct_get idx hidx
      exact ⟨r, hr, by simp [hweq, oneHotBits_eq_oneHotNat]⟩]
  have hmul : (i.val / s) * s + i.val % s = i.val :=
    mul_comm (i.val / s) s ▸ Nat.div_add_mod i.val s
  simp [rowBits, List.getElem_take, List.getElem_drop, hmul]

/-- **Perfect correctness of `gmMatrixFamily` under `GoldwasserMicali.keyGen`**. -/
theorem isCorrect_gmMatrixFamily_keyGen (gen : ℕ → ProbComp GoldwasserMicali.KeyDesc)
    (s : ℕ → ℕ) : (gmMatrixFamily (GoldwasserMicali.keyGen gen) s).IsCorrect := by
  intro n x i
  rw [SingleServerCPIRFamily.run_eq]
  simp only [gmMatrixFamily, pmf_norm]
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  obtain ⟨k, rfl⟩ := GoldwasserMicali.exists_of_mem_support_keyGen hkeys
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
  rw [gmMatrixReconstructWord_answer_of_keyDesc x i k hct, Option.getD_some]

/-- **Perfect correctness of `gmMatrixFamily` under `GoldwasserMicali.blumKeyGen`** whenever `gen`
draws Blum moduli. -/
theorem isCorrect_gmMatrixFamily_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q) (s : ℕ → ℕ) :
    (gmMatrixFamily (GoldwasserMicali.blumKeyGen gen) s).IsCorrect := by
  intro n x i
  rw [SingleServerCPIRFamily.run_eq]
  simp only [gmMatrixFamily, GoldwasserMicali.blumKeyGen, GoldwasserMicali.blumPublicKey, pmf_norm]
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun d hd => ?_
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
  have hrec := gmMatrixReconstructWord_answer_of_keyDesc x i
    (GoldwasserMicali.KeyDesc.ofBlum d (hblum n d hd)) hct
  dsimp only [GoldwasserMicali.KeyDesc.ofBlum, GoldwasserMicali.KeyDesc.modulus] at hrec
  rw [hrec, Option.getD_some]

/-- **`1 / 2 ^ n`-statistical correctness of `gmMatrixFamily` under
`GoldwasserMicali.textbookKeyGen`**. -/
theorem isStatCorrect_gmMatrixFamily_textbook (gen : ℕ → ProbComp ModulusDesc) (s : ℕ → ℕ) :
    (gmMatrixFamily (GoldwasserMicali.textbookKeyGen gen) s).IsStatCorrect
      (fun n => 1 / 2 ^ n) := by
  intro n x i
  rw [SingleServerCPIRFamily.run_eq, gmMatrixFamily, closeTo_pure_iff]
  simp only [pmf_norm]
  let pre : Set (List Bool × List Bool) := {keys | ∃ k : GoldwasserMicali.KeyDesc,
    keys = (encProd encNat encNat (k.modulus, k.z), encProd encNat encNat (k.p, k.q))}
  have hstep : ∀ keys ∈ (ProbComp.eval (GoldwasserMicali.textbookKeyGen gen n)).support,
      keys ∈ pre →
      ((ProbComp.eval (GoldwasserMicali.encryptWord n keys.1
          (oneHotNat (s n) (i.val % s n)))).bind fun ct =>
        PMF.pure ((gmMatrixReconstructWord (s n) i.val keys.2
          (gmMatrixAnswerWord (s n) (List.ofFn x)
            (encProd encBits encBits (keys.1, ct)))).getD false)).toOuterMeasure {x i}ᶜ ≤ 0 := by
    rintro keys _ ⟨k, rfl⟩
    rw [Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support (b := x i) fun ct hct => by
      rw [gmMatrixReconstructWord_answer_of_keyDesc x i k hct, Option.getD_some]]
    simp
  refine (Cslib.Probability.PMF.toOuterMeasure_bind_failure_le _ _ pre {x i}ᶜ 0 hstep).trans ?_
  rw [add_zero]
  exact GoldwasserMicali.toOuterMeasure_not_exists_keyDesc_textbookKeyGen_le gen n

/-! ### Adaptive Chosen-Index Privacy over Growing Index Types -/

/-- Growing-family adaptive chosen-index privacy step toward #12909 for `gmMatrixFamily` under
`blumKeyGen` (after [KushilevitzOstrovsky1997], Section 3.1; parameterized by a modulus generator
`gen` under `QuadraticResiduosityHard` without any prime-size bounds, #5293 §3 / #5578;
uniform strict-PPT privacy model). -/
theorem isChosenIndexPrivate_gmMatrixFamily_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    (gmMatrixFamily (GoldwasserMicali.blumKeyGen gen) s).IsChosenIndexPrivate
      (fun n => encFinNat (s n ^ 2)) :=
  SingleServerCPIRFamily.indcpaOn_chosenIndexPrivate_family
    (GoldwasserMicali.indcpaOn_validBoundedWords_blumGoldwasserMicali hblum hQR hs)
    (computableInPolyTime_gmMatrixEncodeWord hs)
    (fun _ _ _ _ => by simp [Encryption.validBoundedWords, gmMatrixEncodeWord])
    (eval_serverQuery_gmMatrixFamily _ s)

/-- Growing-family adaptive chosen-index privacy step toward #12909 for `gmMatrixFamily` under
`textbookKeyGen` (after [KushilevitzOstrovsky1997], Section 3.1; parameterized by a modulus
generator `gen` under `QuadraticResiduosityHard` with no Blum restriction or prime-size bounds,
#5293 §3 / #5578; uniform strict-PPT privacy model). -/
theorem isChosenIndexPrivate_gmMatrixFamily_textbook {gen : ℕ → ProbComp ModulusDesc}
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    (gmMatrixFamily (GoldwasserMicali.textbookKeyGen gen) s).IsChosenIndexPrivate
      (fun n => encFinNat (s n ^ 2)) :=
  SingleServerCPIRFamily.indcpaOn_chosenIndexPrivate_family
    (GoldwasserMicali.indcpaOn_validBoundedWords_textbookGoldwasserMicali hQR hs)
    (computableInPolyTime_gmMatrixEncodeWord hs)
    (fun _ _ _ _ => by simp [Encryption.validBoundedWords, gmMatrixEncodeWord])
    (eval_serverQuery_gmMatrixFamily _ s)

/-! ### Communication -/

private theorem hasCommBound_gmMatrixFamily_of_gmMatrixCPIR
    {keyGen : ℕ → ProbComp (List Bool × List Bool)} {s : ℕ → ℕ} {bs : ℕ → ℕ → ℕ}
    (hcp : ∀ n, (gmMatrixCPIR keyGen (s n) (s n)).HasCommBound (bs n)) :
    (gmMatrixFamily keyGen s).HasCommBound fun n => bs n n := by
  intro n x i sk q hsupp
  have hsupp' : (sk, q) ∈ (ProbComp.eval
      ((gmMatrixCPIR keyGen (s n) (s n)).query n (flatToMatrixIdx (s n) i))).support := by
    simpa only [gmMatrixFamily, gmMatrixCPIR, oneHotBits_eq_oneHotNat,
      val_flatToMatrixIdx_snd] using hsupp
  have hle : ((gmMatrixFamily keyGen s).answer n x q).length ≤
      ((gmMatrixCPIR keyGen (s n) (s n)).answer n (flatToMatrixDb (s n) x) q).length := by
    simp only [gmMatrixFamily, gmMatrixAnswerWord, gmMatrixCPIR]
    split_ifs
    · apply le_of_eq
      congr 2
      apply List.ext_getElem (by simp)
      intro a h₁ h₂
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [ofFn_flatToMatrixDb_row (s n) x ⟨a, by simpa using h₁⟩]
    · simp
  exact (Nat.add_le_add_left hle q.length).trans
    (hcp n n (flatToMatrixDb (s n) x) (flatToMatrixIdx (s n) i) sk q hsupp')

/-- **Communication of `gmMatrixFamily` under `blumKeyGen`**: at most
`gmMatrixWireBound (s n) (s n) (sizeBound n) = (12 K + 3) + 2 s (4 K + 1)` bits, i.e.
`O(√(N n) · K n)` for `N n = s n ^ 2` and prime bit-length cap `K n = sizeBound n`. -/
theorem hasCommBound_gmMatrixFamily_blum {gen : ℕ → ProbComp ModulusDesc} {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (s : ℕ → ℕ) :
    (gmMatrixFamily (GoldwasserMicali.blumKeyGen gen) s).HasCommBound
      (fun n => gmMatrixWireBound (s n) (s n) (sizeBound n)) :=
  hasCommBound_gmMatrixFamily_of_gmMatrixCPIR fun n =>
    hasCommBound_gmMatrixCPIR_blum hupper (s n) (s n)

/-- **Communication of `gmMatrixFamily` under `textbookKeyGen`**. -/
theorem hasCommBound_gmMatrixFamily_textbook {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (s : ℕ → ℕ) :
    (gmMatrixFamily (GoldwasserMicali.textbookKeyGen gen) s).HasCommBound
      (fun n => gmMatrixWireBound (s n) (s n) (sizeBound n)) :=
  hasCommBound_gmMatrixFamily_of_gmMatrixCPIR fun n =>
    hasCommBound_gmMatrixCPIR_textbook hupper (s n) (s n)

/-- The matrix wire bound is `O(√N · K)`: at most `20 * s * (K + 1)` for an `s × s` matrix with
prime bit-length cap `K`, whenever `s ≥ 1`. -/
theorem gmMatrixWireBound_le_sqrt_mul (s K : ℕ) (hs : 1 ≤ s) :
    gmMatrixWireBound s s K ≤ 20 * s * (K + 1) := by
  simp only [gmMatrixWireBound]
  nlinarith

/-! ### Honest-Party Efficiency -/

/-- **Strict-PPT query generation of `gmMatrixFamily`**, given strict-PPT key generation and a
unary polynomial-time side length `s`. -/
theorem isPPTOn_query_gmMatrixFamily {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    (hkey : IsPPTOn encUnary (encProd encBits encBits) keyGen) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    IsPPTOn (encSigma encUnary fun n => encFinNat (s n ^ 2)) (encProd encBits encBits)
      (fun ⟨n, i⟩ => (gmMatrixFamily keyGen s).query n i) := by
  have _ := computableInPolyTime_gmMatrixEncodeWord hs
  have hprog : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun (⟨n, w⟩ : ℕ × List Bool) => do
        let keys ← keyGen n
        let ct ← GoldwasserMicali.encryptWord n keys.1 (gmMatrixEncodeWord s n w)
        return (keys.2, encProd encBits encBits (keys.1, ct))) := by
    have hbit := GoldwasserMicali.isPPTOn_encryptWord
    change IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun ⟨n, pk, bits⟩ => GoldwasserMicali.encryptWord n pk bits) at hbit
    realize_ppt
  have hview : ComputableInPolyTime (fun (x : Σ n, Fin (s n ^ 2)) => (x.1, encNat x.2.val))
      (encSigma encUnary fun n => encFinNat (s n ^ 2)) (encProd encUnary encBits) :=
    ComputableInPolyTime.sigmaView encUnary encBits (enc := fun n => encFinNat (s n ^ 2))
      (fun _ (i : Fin _) => encNat i.val) fun _ _ => rfl
  refine (hprog.preprocess hview).congr fun ⟨n, i⟩ => ?_
  simp only [gmMatrixFamily, gmMatrixEncodeWord, ofBits_encNat]

/-- The server answer of `gmMatrixFamily` is the word-level algorithm `gmMatrixAnswerWord` on the
flattened database `List.ofFn x`. -/
theorem answer_gmMatrixFamily (keyGen : ℕ → ProbComp (List Bool × List Bool)) (s : ℕ → ℕ)
    (n : ℕ) (x : Fin (s n ^ 2) → Bool) (q : List Bool) :
    (gmMatrixFamily keyGen s).answer n x q = gmMatrixAnswerWord (s n) (List.ofFn x) q := rfl

attribute [local fun_prop] ComputableInPolyTime.binary_gcd'

private theorem computableInPolyTime_gmCiphertextListValid {γ : Type} {encIn : γ ↪ List Bool}
    {N k : γ → ℕ} {w : γ → List Bool}
    (hN : ComputableInPolyTime N encIn encNat)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x =>
      (encList encBits (frames (w x)) == w x) &&
      ((frames (w x)).length == k x) &&
      (frames (w x)).all (fun u =>
        let c := ofBits u
        (encNat c == u) && decide (c < N x ∧ c.Coprime (N x)))) encIn encBool := by
  have hct : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (encNat (ofBits p.2) == p.2) && decide (ofBits p.2 < p.1 ∧ (ofBits p.2).Coprime p.1))
      (encProd encNat encBits) encBool := by
    have _ : ComputableInPolyTime (fun p : ℕ × List Bool => (encNat (ofBits p.2) : List Bool))
        (encProd encNat encBits) encBits :=
      (ComputableInPolyTime.bitsToNat.comp (by realize_ppt)).encoding_comp
    realize_ppt [Nat.Coprime]
  have _ : ComputableInPolyTime
      (fun x => (encList encBits (frames (w x)) : List Bool)) encIn encBits :=
    (computableInPolyTime_frames.comp hw).encoding_comp
  have _ : ComputableInPolyTime (fun x => (frames (w x)).length) encIn encUnary :=
    (ComputableInPolyTime.length encBits).comp (computableInPolyTime_frames.comp hw)
  have _ : ComputableInPolyTime
      (fun x => (frames (w x)).all (fun u =>
        (encNat (ofBits u) == u) && decide (ofBits u < N x ∧ (ofBits u).Coprime (N x))))
      encIn encBool :=
    ComputableInPolyTime.allWith hct hN (computableInPolyTime_frames.comp hw)
  realize_ppt

private theorem computableInPolyTime_gmMatrixAnswerWord {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun (⟨n, db, q⟩ : ℕ × List Bool × List Bool) => gmMatrixAnswerWord (s n) db q)
      (encProd encUnary (encProd (encList encBool) encBits)) encBits := by
  let E := encProd encUnary (encProd (encList encBool) encBits)
  have hN0 : ComputableInPolyTime (fun ⟨_, _, q⟩ => ofBits (undelimit (undelimit q))) E encNat :=
    by realize_ppt
  have hz0 : ComputableInPolyTime (fun ⟨_, _, q⟩ => ofBits (dropDelimited (undelimit q)))
      E encNat := by realize_ppt
  have hsn : ComputableInPolyTime (fun ⟨n, _, _⟩ => s n) E encUnary := by realize_ppt
  have _ : ComputableInPolyTime (fun ⟨_, _, q⟩ => (encProd encNat encNat
      (ofBits (undelimit (undelimit q)), ofBits (dropDelimited (undelimit q))) : List Bool))
      E encBits := (hN0.prod hz0).encoding_comp
  have _ : ComputableInPolyTime (fun ⟨_, db, _⟩ => db.length) E encUnary :=
    (ComputableInPolyTime.length encBool).comp (by realize_ppt)
  have hpre : ComputableInPolyTime (fun ⟨n, db, q⟩ =>
      (encProd encNat encNat (ofBits (undelimit (undelimit q)),
        ofBits (dropDelimited (undelimit q))) == undelimit q) &&
        decide (ofBits (undelimit (undelimit q)) % 2 = 1 ∧
          1 < ofBits (dropDelimited (undelimit q)) ∧
          ofBits (dropDelimited (undelimit q)) < ofBits (undelimit (undelimit q)) ∧
          (ofBits (dropDelimited (undelimit q))).Coprime (ofBits (undelimit (undelimit q)))) &&
        (db.length == s n * s n)) E encBool := by realize_ppt [Nat.Coprime]
  have hct_ok := computableInPolyTime_gmCiphertextListValid hN0 hsn
    (by realize_ppt : ComputableInPolyTime (fun ⟨_, _, q⟩ => dropDelimited q) E encBits)
  have hrow : ComputableInPolyTime (fun (⟨n, db, _⟩, a) => (db.drop (a * s n)).take (s n))
      (encProd E encUnary) (encList encBool) :=
    ComputableInPolyTime.listTakeWithInput
      (ComputableInPolyTime.listDropWithInput (by realize_ppt) (by realize_ppt)) (by realize_ppt)
  have hbody := (ComputableInPolyTime.mapWithInput
    (f := fun (⟨n, db, q⟩ : ℕ × List Bool × List Bool) (a : ℕ) =>
      encNat (gmHomDotNat (ofBits (undelimit (undelimit q)))
        ((db.drop (a * s n)).take (s n)) ((frames (dropDelimited q)).map ofBits)))
    (by realize_ppt : ComputableInPolyTime (fun ⟨n, _, _⟩ => List.range (s n)) E (encList encUnary))
    (computableInPolyTime_gmHomDotNat (by realize_ppt) hrow (by realize_ppt)).encoding_comp)
    |>.encoding_comp
  unfold gmMatrixAnswerWord
  dsimp only
  exact ComputableInPolyTime.ite (hpre.bool_and' hct_ok) hbody (.const [])

/-- **Polynomial-time server answer of `gmMatrixFamily`** on `(1ⁿ, database, query)`, with the
database encoded in canonical index order by `encFinFn`. -/
theorem computableInPolyTime_answer_gmMatrixFamily
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun (x : Σ n, (Fin (s n ^ 2) → Bool) × List Bool) =>
        (gmMatrixFamily keyGen s).answer x.1 x.2.1 x.2.2)
      (encSigma encUnary fun n => encProd (encFinFn (s n ^ 2) encBool) encBits) encBits := by
  have hview := ComputableInPolyTime.sigmaView (β := fun n => (Fin (s n ^ 2) → Bool) × List Bool)
    (enc := fun n => encProd (encFinFn (s n ^ 2) encBool) encBits) encUnary
    (encProd (encList encBool) encBits) (fun _ p => (List.ofFn p.1, p.2)) fun _ _ => rfl
  have h := (computableInPolyTime_gmMatrixAnswerWord hs).comp hview
  simpa only [Function.comp_def, answer_gmMatrixFamily] using h

private theorem computableInPolyTime_gmMatrixReconstructWord {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun (⟨n, j, sk, ans⟩ : ℕ × ℕ × List Bool × List Bool) =>
        gmMatrixReconstructWord (s n) j sk ans)
      (encProd encUnary (encProd encNat (encProd encBits encBits))) (encSilentOption encBool) := by
  let E := encProd encUnary (encProd encNat (encProd encBits encBits))
  have hp : ComputableInPolyTime (fun ⟨_, _, sk, _⟩ => ofBits (undelimit sk)) E encNat :=
    by realize_ppt
  have hq : ComputableInPolyTime (fun ⟨_, _, sk, _⟩ => ofBits (dropDelimited sk)) E encNat :=
    by realize_ppt
  have hsn : ComputableInPolyTime (fun ⟨n, _, _, _⟩ => s n) E encUnary := by realize_ppt
  have _ : ComputableInPolyTime (fun ⟨_, _, sk, _⟩ =>
      (encProd encNat encNat (ofBits (undelimit sk), ofBits (dropDelimited sk)) : List Bool))
      E encBits := (hp.prod hq).encoding_comp
  have _ : ComputableInPolyTime (fun ⟨n, _, _, _⟩ => s n * s n) E encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  have hpre : ComputableInPolyTime (fun ⟨n, j, sk, _⟩ =>
      (encProd encNat encNat (ofBits (undelimit sk), ofBits (dropDelimited sk)) == sk) &&
        decide (2 < ofBits (undelimit sk) ∧ 2 < ofBits (dropDelimited sk) ∧
          ofBits (undelimit sk) % 2 = 1 ∧ ofBits (dropDelimited sk) % 2 = 1 ∧
          (ofBits (undelimit sk)).Coprime (ofBits (dropDelimited sk))) &&
        decide (j < s n * s n)) E encBool := by realize_ppt [Nat.Coprime]
  have hrows_ok := computableInPolyTime_gmCiphertextListValid
    (by realize_ppt : ComputableInPolyTime (fun ⟨_, _, sk, _⟩ =>
      ofBits (undelimit sk) * ofBits (dropDelimited sk)) E encNat)
    hsn (by realize_ppt : ComputableInPolyTime (fun ⟨_, _, _, ans⟩ => ans) E encBits)
  have hsk : ComputableInPolyTime (fun ⟨_, _, sk, _⟩ => sk) E encBits := by realize_ppt
  have hget : ComputableInPolyTime (fun ⟨n, j, _, ans⟩ => (frames ans).getD (j / s n) [])
      E encBits := ComputableInPolyTime.listGetD_binary [] (by realize_ppt) (by realize_ppt)
  have _ : ComputableInPolyTime
      (fun ⟨n, j, sk, ans⟩ => GoldwasserMicali.decrypt sk ((frames ans).getD (j / s n) []))
      E encBool := GoldwasserMicali.computableInPolyTime_decrypt.comp (hsk.prod hget)
  have hdec : ComputableInPolyTime
      (fun ⟨n, j, sk, ans⟩ => some (GoldwasserMicali.decrypt sk ((frames ans).getD (j / s n) [])))
      E (encSilentOption encBool) := by realize_ppt
  unfold gmMatrixReconstructWord
  dsimp only
  exact ComputableInPolyTime.ite (hpre.bool_and' hrows_ok) hdec (.const none)

/-- **Polynomial-time reconstruction of `gmMatrixFamily`** on `(1ⁿ, index, state, answer)`. -/
theorem computableInPolyTime_reconstruct_gmMatrixFamily
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun (x : Σ n, Fin (s n ^ 2) × List Bool × List Bool) =>
        let (i, sk, ans) := x.2
        encBool ((gmMatrixFamily keyGen s).reconstruct x.1 i sk ans))
      (encSigma encUnary fun n => encProd (encFinNat (s n ^ 2)) (encProd encBits encBits))
      encBits := by
  have hview := ComputableInPolyTime.sigmaView
    (β := fun n => Fin (s n ^ 2) × List Bool × List Bool)
    (enc := fun n => encProd (encFinNat (s n ^ 2)) (encProd encBits encBits)) encUnary
    (encProd encNat (encProd encBits encBits)) (fun _ (i, sk, ans) => (i.val, sk, ans))
    fun _ _ => rfl
  have _ := (computableInPolyTime_gmMatrixReconstructWord hs).comp hview
  have hopt : ComputableInPolyTime
      (fun (x : Σ n, Fin (s n ^ 2) × List Bool × List Bool) =>
        (gmMatrixReconstructWord (s x.1) x.2.1.val x.2.2.1 x.2.2.2).getD false)
      (encSigma encUnary fun n => encProd (encFinNat (s n ^ 2)) (encProd encBits encBits))
      encBool := by
    realize_ppt
  exact hopt.encoding_comp

/-- **Honest-party efficiency of `gmMatrixFamily`**: strict-PPT query generation (given strict-PPT
key generation), and polynomial-time answer and reconstruction, for every unary polynomial-time
side length `s`. -/
theorem isEfficient_gmMatrixFamily {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    (hkey : IsPPTOn encUnary (encProd encBits encBits) keyGen) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    (gmMatrixFamily keyGen s).IsEfficient (fun n => encFinNat (s n ^ 2))
      (fun n => encFinFn (s n ^ 2) encBool) (fun _ => encBool) where
  query_isPPT := isPPTOn_query_gmMatrixFamily hkey hs
  answer_polyTime := computableInPolyTime_answer_gmMatrixFamily keyGen hs
  reconstruct_polyTime := computableInPolyTime_reconstruct_gmMatrixFamily keyGen hs

/-! ### Simultaneous Headline Step -/

/-- Growing-family simultaneous security, sublinearity, and efficiency step toward #12909 for
`gmMatrixFamily` under `blumKeyGen` (after [KushilevitzOstrovsky1997], Section 3.1; parameterized
by a strict-PPT Blum-modulus sampler `gen` under `QuadraticResiduosityHard`, #5293 §3 / #5578;
uniform strict-PPT privacy model): perfect correctness, adaptive chosen-index privacy over
`Fin (s n ^ 2)`, `O(√(N n) · K n)` communication (strictly below `N n` once `8 * K n + 4 ≤ s n`),
and honest-party efficiency, for every unary polynomial-time side length `s`. -/
theorem gmMatrixFamily_blum_secure_sublinear_efficient {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n))
    (hgen : IsPPTOn encUnary encModulusDesc gen) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    let P := gmMatrixFamily (GoldwasserMicali.blumKeyGen gen) s
    let B := fun n => gmMatrixWireBound (s n) (s n) (sizeBound n)
    P.IsCorrect ∧ P.IsChosenIndexPrivate (fun n => encFinNat (s n ^ 2)) ∧ P.HasCommBound B ∧
      (∀ n, 1 ≤ s n → B n ≤ 20 * s n * (sizeBound n + 1)) ∧
      (∀ n, 8 * sizeBound n + 4 ≤ s n → B n < s n ^ 2) ∧
      P.IsEfficient (fun n => encFinNat (s n ^ 2)) (fun n => encFinFn (s n ^ 2) encBool)
        (fun _ => encBool) :=
  ⟨isCorrect_gmMatrixFamily_blum hblum s,
    isChosenIndexPrivate_gmMatrixFamily_blum hblum hQR hs,
    hasCommBound_gmMatrixFamily_blum hupper s,
    fun n hn => gmMatrixWireBound_le_sqrt_mul (s n) (sizeBound n) hn,
    fun n h => by rw [sq]; exact gmMatrixWireBound_lt_sq h,
    isEfficient_gmMatrixFamily (GoldwasserMicali.isPPTOn_blumKeyGen hgen) hs⟩

end Cslib.Crypto.Protocols.PIR.Computational
