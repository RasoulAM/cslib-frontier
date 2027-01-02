/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.GoldwasserMicali
public import CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Basic
public import CslibFrontier.Crypto.Protocols.PIR.SingleServer
public import CslibFrontier.Foundations.Data.BitString.Binary

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Fixed-Shape Goldwasser–Micali Single-Server cPIR (Step Toward Kushilevitz–Ostrovsky 1997)

Fixed-shape 2D matrix and `d`-dimensional recursive single-server computational Private Information
Retrieval (cPIR) protocols over the Goldwasser–Micali XOR-homomorphic public-key encryption scheme,
as a step toward [KushilevitzOstrovsky1997] Sections 3.1–3.2 (tracked under #12909; see also
[KatzLindell2020], Section 15.4.4).

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.boolDot`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmHomDotNat`: plaintext Boolean inner product and
  homomorphic XOR dot product over Goldwasser–Micali ciphertexts modulo `N`.
* `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixWireBound`: fixed-shape 2D matrix single-server
  cPIR protocol on an `r × c` Boolean database and its explicit wire-length bound.
* `Cslib.Crypto.Protocols.PIR.Computational.multiOneHotBits`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecAnswer`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecAnswerWord`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecReconstruct`,
  `Cslib.Crypto.Protocols.PIR.Computational.flattenAnswer`,
  `Cslib.Crypto.Protocols.PIR.Computational.unflattenAnswer`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecursiveCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecursiveWireBound`: fixed-shape `d`-dimensional
  recursive single-server cPIR protocol on an `s ^ d`-bit hypercube database with zero-overhead
  `L ^ d`-bit answer serialization and its explicit wire-length bound.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.gmHomDotNat_eq_ciphertext`,
  `Cslib.Crypto.Protocols.PIR.Computational.decryptNat_gmHomDotNat_oneHot`,
  `Cslib.Crypto.Protocols.PIR.Computational.computableInPolyTime_gmHomDotNat`: homomorphic XOR
  dot-product invariant, exact selection under one-hot encrypted indicator vectors, and
  polynomial-time computability.
* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_gmMatrixCPIR_keyGen`,
  `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_gmMatrixCPIR_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.isStatCorrect_gmMatrixCPIR_textbook`: perfect
  correctness (for `keyGen` and `blumKeyGen`) and `1 / 2 ^ n`-statistical correctness (for
  `textbookKeyGen`) of `gmMatrixCPIR`.
* `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_gmMatrixCPIR_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_gmMatrixCPIR_textbook`: adaptive
  chosen-index computational privacy (and hence `IsCompPrivate` via
  `SingleServerCPIR.IsChosenIndexPrivate.isCompPrivate`) of `gmMatrixCPIR` from
  `QuadraticResiduosityHard`.
* `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_gmMatrixCPIR_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_gmMatrixCPIR_textbook`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixWireBound_lt_sq`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixWireBound_lt_itpir_communication`: explicit
  `O(B (r + c))` full framed wire-length bounds for `gmMatrixCPIR`, strictly sublinear (`< r * r`)
  for `r ≥ 8 * B + 4` and strictly below every single-server IT-PIR scheme on `Fin r × Fin r`.
* `Cslib.Crypto.Protocols.PIR.Computational.length_flattenAnswer`,
  `Cslib.Crypto.Protocols.PIR.Computational.unflattenAnswer_flattenAnswer`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecReconstruct_gmRecAnswer`: exact `L ^ d` answer
  length, serialization round-trip, and inductive algebraic correctness of the `d`-dimensional
  recursive protocol.
* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_gmRecursiveCPIR_keyGen`,
  `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_gmRecursiveCPIR_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.isStatCorrect_gmRecursiveCPIR_textbook`: perfect and
  `1 / 2 ^ n`-statistical correctness of `gmRecursiveCPIR`.
* `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_gmRecursiveCPIR_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_gmRecursiveCPIR_textbook`:
  adaptive chosen-index computational privacy of `gmRecursiveCPIR` from `QuadraticResiduosityHard`.
* `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_gmRecursiveCPIR_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_gmRecursiveCPIR_textbook`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecursiveWireBound_lt_pow`,
  `Cslib.Crypto.Protocols.PIR.Computational.exists_gmRecursiveWireBound_lt`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecursiveWireBound_lt_itpir_communication`: explicit
  `O(d s B + (2 B) ^ d)` full framed wire-length bounds for `gmRecursiveCPIR`, strictly sublinear
  (`< s ^ d`) for every `d ≥ 2` and sufficiently large `s`, and strictly below every single-server
  IT-PIR scheme on `Fin d → Fin s`.

## Scope and modeling boundaries

* **Efficiency vs. security (#12909)**: Mirroring `Cslib.Crypto.Protocols.PIR.Scheme`,
  `SingleServerCPIR` (and hence `gmMatrixCPIR` and `gmRecursiveCPIR`) does not bundle client/server
  polynomial-time efficiency certificates for `query`, `answer`, or `reconstruct`. Computational
  privacy holds against uniform strict-PPT adversaries, and all wire functions are explicit
  bitstring algorithms. Pure arithmetic `O(N ^ (1 / m))` bounds on `gmRecursiveWireBound` live in
  `CslibFrontier.Crypto.Protocols.PIR.Computational.GoldwasserMicali.Asymptotics`; growing
  `SingleServerCPIRFamily` schemes with honest-party efficiency certificates are tracked as
  follow-up layers under #12909.
* **Fixed database shape vs. security parameter (#12909)**: The database dimensions `(r, c)` and
  `(d, s)` are fixed outside the security parameter `n : ℕ`. For any realistic hard modulus
  generator, `sizeBound n` grows with `n`, so for any fixed `(r, c)` or `(d, s)` the wire bound
  exceeds the database size as `n → ∞`; strict sublinearity and IT-PIR separation hold pointwise at
  any target security parameter `n₀` once database dimensions exceed the explicit threshold
  (`r ≥ 8 * B + 4` for 2D matrix, `(12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d < s ^ (d - 1)` for
  `d`-dimensional recursive). Growing families that achieve simultaneous asymptotic privacy,
  efficiency, and sublinear communication are tracked under #12909.
* **Modulus generator & QR assumption (#5293, #5578)**: Privacy theorems are parameterized by a
  caller-supplied modulus generator `gen : ℕ → ProbComp ModulusDesc` under
  `QuadraticResiduosityHard` (native prime-pair generation is tracked in #5293 §3, and the
  `[KatzLindell2020]` locator for `QuadraticResiduosityHard` remains unverified under #5578).

## References

* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373, Sections 3.1–3.2 (exact internal theorem numbering not verified against proceedings
  PDF).
* [J. Katz and Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Section 15.4.4.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Part A: Homomorphic XOR Dot-Product Core -/

/-- Plaintext Boolean inner product (XOR of pairwise ANDs) of two bit lists. -/
@[expose] def boolDot : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | b :: bs, e :: es => (b && e) ^^ boolDot bs es

/-- Homomorphic XOR dot product of a plaintext bit list `bits` against a list of
Goldwasser–Micali ciphertexts `cts` modulo `N`, multiplying those `cts[j]` with `bits[j] = true`
starting from `1 % N`. -/
@[expose] def gmHomDotNat (N : ℕ) : List Bool → List ℕ → ℕ
  | [], _ => 1 % N
  | _, [] => 1 % N
  | b :: bs, c :: cs =>
    let rest := gmHomDotNat N bs cs
    if b then GoldwasserMicali.mulCiphertextsNat N c rest else rest

/-- Every output of `gmHomDotNat N` is strictly less than `N` whenever `0 < N`. -/
theorem gmHomDotNat_lt {N : ℕ} (hN : 0 < N) (bits : List Bool) (cts : List ℕ) :
    gmHomDotNat N bits cts < N :=
  match bits, cts with
  | [], _ | _ :: _, [] => Nat.mod_lt 1 hN
  | false :: bs, _ :: cs => gmHomDotNat_lt hN bs cs
  | true :: _, _ :: _ => Nat.mod_lt _ hN

private def gmHomDotFold (N : ℕ) (l : List (Bool × ℕ)) : ℕ :=
  l.foldl (fun acc bc => if bc.1 then bc.2 * acc % N else acc) (1 % N)

private theorem gmHomDotNat_eq_gmHomDotFold (N : ℕ) (bits : List Bool) (cts : List ℕ) :
    gmHomDotNat N bits cts = gmHomDotFold N (bits.zip cts).reverse :=
  match bits, cts with
  | [], _ | _ :: _, [] => rfl
  | b :: bs, c :: cs => by
    have ih := gmHomDotNat_eq_gmHomDotFold N bs cs
    simp only [gmHomDotFold, List.foldl_reverse] at ih ⊢
    simp only [gmHomDotNat, List.zip_cons_cons, List.foldr_cons, ih,
      GoldwasserMicali.mulCiphertextsNat]

/-- `gmHomDotNat` is polynomial-time on binary modulus `N`, Boolean list `bits`, and binary
ciphertext list `cts`. -/
@[fun_prop]
theorem computableInPolyTime_gmHomDotNat {γ : Type} {encIn : γ ↪ List Bool}
    {N : γ → ℕ} {bits : γ → List Bool} {cts : γ → List ℕ}
    (hN : ComputableInPolyTime N encIn encNat)
    (hbits : ComputableInPolyTime bits encIn (encList encBool))
    (hcts : ComputableInPolyTime cts encIn (encList encNat)) :
    ComputableInPolyTime (fun x => gmHomDotNat (N x) (bits x) (cts x)) encIn encNat := by
  let E := encProd encNat (encList (encProd encBool encNat))
  simpa only [Function.comp_def, gmHomDotNat_eq_gmHomDotFold, gmHomDotFold] using
    (ComputableInPolyTime.foldlWith_of_bounded_growth (encIn := E) (encA := encProd encBool encNat)
      (encL := encList (encProd encBool encNat)) (encB := encNat)
      (par := Prod.fst) (list := Prod.snd) (init := fun p => 1 % p.1)
      (step := fun m acc bc => if bc.1 then bc.2 * acc % m else acc)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (growth := fun p => (E p).length) .self fun p acc bc hbc => by
        have hmem := SizedListEncoding.length_elem_le (encA := encProd encBool encNat)
          (encL := encList (encProd encBool encNat)) p.2 bc hbc
        have hpair : (encNat bc.2).length ≤ (encProd encBool encNat bc).length := by enc_len
        have hlist : (encList (encProd encBool encNat) p.2).length ≤ (E p).length := by enc_len [E]
        split_ifs
        · simp only [encNat_apply, Nat.size_eq_bits_len] at hpair ⊢
          have := Nat.size_le_size (Nat.mod_le (bc.2 * acc) p.1)
          have := Nat.size_mul_le bc.2 acc
          omega
        · omega).comp (hN.prod ((ComputableInPolyTime.listReverse _).comp
      ((ComputableInPolyTime.zip encBool encNat).comp (hbits.prod hcts))))

/-- **Homomorphic XOR dot-product invariant**: under a valid `KeyDesc` `k`, if `cts` encrypts the
bit list `es` entrywise with coprime randomness, then `gmHomDotNat k.modulus bits cts` is a valid
Goldwasser–Micali encryption of `boolDot bits es` with coprime randomness. -/
theorem gmHomDotNat_eq_ciphertext (k : GoldwasserMicali.KeyDesc) (bits es : List Bool)
    (cts : List ℕ) (hlen : cts.length = es.length)
    (hcts : ∀ (j : ℕ) (hj : j < es.length),
      ∃ r : ℕ, r.Coprime k.modulus ∧
        cts[j]'(hlen.symm ▸ hj) = GoldwasserMicali.ciphertext k.modulus k.z es[j] r) :
    ∃ rF : ℕ, rF.Coprime k.modulus ∧
      gmHomDotNat k.modulus bits cts =
        GoldwasserMicali.ciphertext k.modulus k.z (boolDot bits es) rF := by
  have hN : k.modulus ≠ 0 := Nat.ne_of_gt (lt_trans Nat.zero_lt_one k.one_lt_modulus)
  match bits, es, cts with
  | [], [], [] | _ :: _, [], [] | [], _ :: _, _ :: _ =>
    exact ⟨1, Nat.coprime_one_left _, by
      simp [gmHomDotNat, boolDot, GoldwasserMicali.ciphertext, powMod_of_ne_zero hN]⟩
  | _, [], _ :: _ | _, _ :: _, [] => simp at hlen
  | b :: bs, e :: es', c :: cs =>
    obtain ⟨rRest, hrRest, hrest⟩ := gmHomDotNat_eq_ciphertext k bs es' cs (by simpa using hlen)
      fun j hj => by simpa using hcts (j + 1) (Nat.succ_lt_succ hj)
    obtain ⟨r0, hr0, hc0⟩ := hcts 0 (Nat.zero_lt_succ _)
    cases b with
    | false => exact ⟨rRest, hrRest, by simpa [gmHomDotNat, boolDot] using hrest⟩
    | true =>
      refine ⟨(if e && boolDot bs es' then k.z else 1) * r0 * rRest,
        ((by cases e && boolDot bs es' <;>
            first | exact Nat.coprime_one_left _ | exact k.coprime_z :
            Nat.Coprime (if e && boolDot bs es' then k.z else 1) k.modulus).mul_left hr0).mul_left
          hrRest,
        ?_⟩
      simp only [List.getElem_cons_zero] at hc0
      simpa only [gmHomDotNat, boolDot, Bool.true_and, ↓reduceIte, hc0, hrest] using
        GoldwasserMicali.mulCiphertextsNat_ciphertext hN k.z e (boolDot bs es') r0 rRest

/-- Plaintext Boolean inner product against a one-hot vector selects entry `j`. -/
theorem boolDot_oneHotBits {c : ℕ} {bits : List Bool} (hbits : bits.length = c) (j : Fin c) :
    boolDot bits (oneHotBits c j) = bits[j.val]'(hbits.symm ▸ j.isLt) := by
  let rec hfalse : ∀ n (bs : List Bool), boolDot bs (List.replicate n false) = false
    | 0, bs => by cases bs <;> rfl
    | n + 1, bs => by cases bs <;> simp [List.replicate_succ, boolDot, hfalse n]
  induction c generalizing bits with
  | zero => exact j.elim0
  | succ c ih =>
    cases bits with
    | nil => simp at hbits
    | cons b bs =>
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp [oneHotBits, List.finRange_succ, boolDot, Function.comp_def, Fin.succ_ne_zero,
          List.map_const', hfalse]
      · simpa [oneHotBits, List.finRange_succ, boolDot, Function.comp_def, Fin.succ_inj,
          (Fin.succ_ne_zero j').symm] using ih (by simpa using hbits) j'

/-- **Homomorphic selection via one-hot Goldwasser–Micali query**: decrypting
`gmHomDotNat k.modulus bits cts` recovers `bits[j]` whenever `cts` encrypts `oneHotBits c j`
under `k`. -/
theorem decryptNat_gmHomDotNat_oneHot (k : GoldwasserMicali.KeyDesc) {c : ℕ}
    {bits : List Bool} (hbits : bits.length = c) (j : Fin c) {cts : List ℕ}
    (hlen : cts.length = c)
    (hcts : ∀ (idx : ℕ) (hidx : idx < c),
      ∃ r : ℕ, r.Coprime k.modulus ∧
        cts[idx]'(hlen.symm ▸ hidx) =
          GoldwasserMicali.ciphertext k.modulus k.z
            ((oneHotBits c j)[idx]'(by simp [hidx])) r) :
    GoldwasserMicali.decryptNat k.p k.q (gmHomDotNat k.modulus bits cts) =
      bits[j.val]'(hbits.symm ▸ j.isLt) := by
  obtain ⟨rF, hrF, heq⟩ := gmHomDotNat_eq_ciphertext k bits (oneHotBits c j) cts (by simp [hlen])
    fun idx hidx => hcts idx (by simpa using hidx)
  rw [heq, k.decryptNat_ciphertext hrF, boolDot_oneHotBits hbits j]

/-! #### Internal Support & Correctness Helpers -/

private theorem support_encryptWord_spec {n N z : ℕ} {es : List Bool} {ct : List Bool}
    (hvalid : GoldwasserMicali.validPublicKey (encProd encNat encNat (N, z)) = true)
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encProd encNat encNat (N, z)) es)).support) :
    ∃ ctList : List (List Bool),
      ct = encList encBits ctList ∧
      List.Forall₂
        (fun b w => ∃ r : ℕ, r.Coprime N ∧ w = encNat (GoldwasserMicali.ciphertext N z b r))
        es ctList := by
  supp_cases hct [GoldwasserMicali.encryptWord, GoldwasserMicali.encryptBits] with
    ⟨ctList, hctList, rfl⟩
  rw [ProbComp.mem_support_mapM_iff] at hctList
  exact ⟨ctList, rfl,
    hctList.imp fun _ _ h => GoldwasserMicali.exists_of_mem_support_encrypt rfl hvalid h⟩

private theorem support_encryptWord_nil {n : ℕ} {es ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (GoldwasserMicali.encryptWord n [] es)).support) :
    ct = encList encBits (List.replicate es.length []) := by
  supp_cases hct [GoldwasserMicali.encryptWord, GoldwasserMicali.encryptBits] with
    ⟨ctList, hctList, rfl⟩
  rw [ProbComp.mem_support_mapM_iff] at hctList
  congr 1
  induction hctList with
  | nil => rfl
  | cons hhead _ ih =>
    rw [GoldwasserMicali.encrypt_of_validPublicKey_false _ GoldwasserMicali.validPublicKey_nil,
      ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hhead
    simp [hhead, ih, List.replicate_succ]

private theorem gmHomDotNat_zero_le_one :
    ∀ (bits : List Bool) (cts : List ℕ),
      (∀ c ∈ cts, c = 0) → gmHomDotNat 0 bits cts ≤ 1
  | [], _, _ => by simp [gmHomDotNat]
  | _ :: _, [], _ => by simp [gmHomDotNat]
  | b :: bs, c :: cs, h0 => by
    have hc : c = 0 := h0 c List.mem_cons_self
    have hrest := gmHomDotNat_zero_le_one bs cs fun x hx => h0 x (List.mem_cons_of_mem _ hx)
    cases b <;> simp [gmHomDotNat, GoldwasserMicali.mulCiphertextsNat, hc, hrest]

private theorem eval_run_eq_pure_of_keyGen {ι : Type} {P : SingleServerCPIR ι Bool}
    {gen : ℕ → ProbComp GoldwasserMicali.KeyDesc} {encode : ι → List Bool}
    (hquery : ∀ n i, P.query n i = do
      let keys ← GoldwasserMicali.keyGen gen n
      let ct ← GoldwasserMicali.encryptWord n keys.1 (encode i)
      return (keys.2, encProd encBits encBits (keys.1, ct)))
    (hdet : ∀ n x i (k : GoldwasserMicali.KeyDesc) {ct : List Bool},
      ct ∈ (ProbComp.eval
        (GoldwasserMicali.encryptWord n (encProd encNat encNat (k.modulus, k.z))
          (encode i))).support →
      P.reconstruct n i (encProd encNat encNat (k.p, k.q))
        (P.answer n x (encProd encBits encBits (encProd encNat encNat (k.modulus, k.z), ct))) =
        x i) :
    P.IsCorrect :=
  SingleServerCPIR.isCorrect_iff_forall_mem_support.mpr fun n x i _ hb => by
    supp_cases hb [SingleServerCPIR.run_eq, hquery] with ⟨_, ⟨keys, hkeys, ct, hct, rfl⟩, rfl⟩
    obtain ⟨k, rfl⟩ := GoldwasserMicali.exists_of_mem_support_keyGen hkeys
    exact hdet n x i k hct

private theorem eval_run_eq_pure_of_blumKeyGen {ι : Type} {P : SingleServerCPIR ι Bool}
    {gen : ℕ → ProbComp ModulusDesc} {encode : ι → List Bool}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hquery : ∀ n i, P.query n i = do
      let keys ← GoldwasserMicali.blumKeyGen gen n
      let ct ← GoldwasserMicali.encryptWord n keys.1 (encode i)
      return (keys.2, encProd encBits encBits (keys.1, ct)))
    (hdet : ∀ n x i (k : GoldwasserMicali.KeyDesc) {ct : List Bool},
      ct ∈ (ProbComp.eval
        (GoldwasserMicali.encryptWord n (encProd encNat encNat (k.modulus, k.z))
          (encode i))).support →
      P.reconstruct n i (encProd encNat encNat (k.p, k.q))
        (P.answer n x (encProd encBits encBits (encProd encNat encNat (k.modulus, k.z), ct))) =
        x i) :
    P.IsCorrect :=
  SingleServerCPIR.isCorrect_iff_forall_mem_support.mpr fun n x i _ hb => by
    supp_cases hb [SingleServerCPIR.run_eq, hquery, GoldwasserMicali.blumKeyGen] with
      ⟨_, ⟨_, ⟨d, hd, rfl⟩, ct, hct, rfl⟩, rfl⟩
    exact hdet n x i (GoldwasserMicali.KeyDesc.ofBlum d (hblum n d hd)) hct

private theorem isStatCorrect_of_textbookKeyGen {ι : Type} {P : SingleServerCPIR ι Bool}
    {gen : ℕ → ProbComp ModulusDesc} {encode : ι → List Bool}
    (hquery : ∀ n i, P.query n i = do
      let keys ← GoldwasserMicali.textbookKeyGen gen n
      let ct ← GoldwasserMicali.encryptWord n keys.1 (encode i)
      return (keys.2, encProd encBits encBits (keys.1, ct)))
    (hdet : ∀ n x i (k : GoldwasserMicali.KeyDesc) {ct : List Bool},
      ct ∈ (ProbComp.eval
        (GoldwasserMicali.encryptWord n (encProd encNat encNat (k.modulus, k.z))
          (encode i))).support →
      P.reconstruct n i (encProd encNat encNat (k.p, k.q))
        (P.answer n x (encProd encBits encBits (encProd encNat encNat (k.modulus, k.z), ct))) =
        x i) :
    P.IsStatCorrect (fun n => 1 / 2 ^ n) := by
  intro n x i
  rw [SingleServerCPIR.run_eq, hquery, closeTo_pure_iff]
  simp only [pmf_norm]
  refine (Cslib.Probability.PMF.toOuterMeasure_bind_le_add _ _
    {keys | ¬ ∃ k : GoldwasserMicali.KeyDesc,
      keys = (encProd encNat encNat (k.modulus, k.z), encProd encNat encNat (k.p, k.q))}
    {x i}ᶜ 0 fun keys _ hnotbad => ?_).trans
    ((add_zero _).trans_le
      (GoldwasserMicali.toOuterMeasure_not_exists_keyDesc_textbookKeyGen_le gen n))
  obtain ⟨k, rfl⟩ := not_not.mp hnotbad
  simp only [nonpos_iff_eq_zero, PMF.toOuterMeasure_apply, tsum_eq_zero_iff,
    Set.indicator_apply_eq_zero, Set.mem_compl_iff, Set.mem_singleton_iff, PMF.apply_eq_zero_iff]
  intro out hne hout
  supp_cases hout with ⟨ct, hct, rfl⟩
  exact hne (hdet n x i k hct)

private theorem length_encryptWord_le {n N z B : ℕ} {es ct : List Bool}
    (hN_lt : N < 2 ^ (2 * B))
    (hvalid : GoldwasserMicali.validPublicKey (encProd encNat encNat (N, z)) = true)
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encProd encNat encNat (N, z)) es)).support) :
    ct.length ≤ es.length * (4 * B + 1) := by
  have hN_pos : 0 < N := by
    have h := decide_eq_true_eq.mp (GoldwasserMicali.validPublicKey_encProd N z ▸ hvalid)
    omega
  obtain ⟨ctList, rfl, hfor⟩ := support_encryptWord_spec hvalid hct
  refine (length_encList_le encBits ctList (b := 2 * B) fun w hw => ?_).trans_eq
    (by rw [hfor.length_eq.symm, show 2 * (2 * B) + 1 = 4 * B + 1 by omega])
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
  obtain ⟨r, _, hweq⟩ := (List.forall₂_iff_get.mp hfor).2 j (hfor.length_eq.symm ▸ hj) hj
  simp only [List.get_eq_getElem] at hweq
  rw [encBits_apply, hweq]
  exact length_encNat_le_of_lt_two_pow (lt_trans (Nat.mod_lt _ hN_pos) hN_lt)

private theorem hasCommBound_of_blumKeyGen {ι : Type} {P : SingleServerCPIR ι Bool}
    {gen : ℕ → ProbComp ModulusDesc} {sizeBound bound : ℕ → ℕ} {encode : ι → List Bool}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hquery : ∀ n i, P.query n i = do
      let keys ← GoldwasserMicali.blumKeyGen gen n
      let ct ← GoldwasserMicali.encryptWord n keys.1 (encode i)
      return (keys.2, encProd encBits encBits (keys.1, ct)))
    (hwire : ∀ n x i N z {ct : List Bool}, N < 2 ^ (2 * sizeBound n) →
      GoldwasserMicali.validPublicKey (encProd encNat encNat (N, z)) = true →
      ct ∈ (ProbComp.eval
        (GoldwasserMicali.encryptWord n (encProd encNat encNat (N, z)) (encode i))).support →
      let q := encProd encBits encBits (encProd encNat encNat (N, z), ct)
      q.length + (P.answer n x q).length ≤ bound n) :
    P.HasCommBound bound := by
  intro n x i sk q hsupp
  supp_cases hsupp [hquery, GoldwasserMicali.blumKeyGen] with ⟨_, ⟨d, hd, rfl⟩, ct, hct, rfl, rfl⟩
  obtain ⟨hp, hq⟩ := hupper n d hd
  exact hwire n x i (d.p * d.q) (d.p * d.q - 1)
    ((Nat.mul_lt_mul'' (Nat.size_le.mp hp) (Nat.size_le.mp hq)).trans_eq
      (by rw [← pow_add, ← two_mul]))
    (GoldwasserMicali.validPublicKey_blum d) hct

private theorem hasCommBound_of_textbookKeyGen {ι : Type} {P : SingleServerCPIR ι Bool}
    {gen : ℕ → ProbComp ModulusDesc} {sizeBound bound : ℕ → ℕ} {encode : ι → List Bool}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hquery : ∀ n i, P.query n i = do
      let keys ← GoldwasserMicali.textbookKeyGen gen n
      let ct ← GoldwasserMicali.encryptWord n keys.1 (encode i)
      return (keys.2, encProd encBits encBits (keys.1, ct)))
    (hwire : ∀ n x i N z {ct : List Bool}, N < 2 ^ (2 * sizeBound n) →
      GoldwasserMicali.validPublicKey (encProd encNat encNat (N, z)) = true →
      ct ∈ (ProbComp.eval
        (GoldwasserMicali.encryptWord n (encProd encNat encNat (N, z)) (encode i))).support →
      let q := encProd encBits encBits (encProd encNat encNat (N, z), ct)
      q.length + (P.answer n x q).length ≤ bound n)
    (hwireNil : ∀ n x i, 2 ≤ sizeBound n →
      let q := encProd encBits encBits ([], encList encBits (List.replicate (encode i).length []))
      q.length + (P.answer n x q).length ≤ bound n) :
    P.HasCommBound bound := by
  intro n x i sk q hsupp
  supp_cases hsupp [hquery] with ⟨keys, hkeys, ct, hct, rfl, rfl⟩
  rcases GoldwasserMicali.exists_of_mem_support_textbookKeyGen hkeys with
    rfl | ⟨d, hd, z_p, z_q, hp_nr, hq_nr, rfl⟩
  · obtain ⟨d₀, hd₀⟩ := PMF.support_nonempty (ProbComp.eval (gen n))
    have hd₀p : 2 ^ 1 ≤ d₀.p := by
      have := d₀.two_lt_p
      omega
    have h2 : 2 ≤ sizeBound n := le_trans (Nat.lt_size.mpr hd₀p) (hupper n d₀ hd₀).1
    rw [support_encryptWord_nil hct]
    exact hwireNil n x i h2
  · obtain ⟨hp, hq⟩ := hupper n d hd
    exact hwire n x i (d.p * d.q)
      (crtCombine d.p d.q (z_p % d.p) z_q (BinaryGcd.modInv d.p d.q))
      ((Nat.mul_lt_mul'' (Nat.size_le.mp hp) (Nat.size_le.mp hq)).trans_eq
        (by rw [← pow_add, ← two_mul]))
      (GoldwasserMicali.KeyDesc.ofNonresidues d hp_nr hq_nr).validPublicKey hct

/-! ### Part B: Fixed-Shape 2D Matrix Single-Server cPIR -/

/-- Fixed-shape 2D matrix single-server cPIR over an `r × c` Boolean database (step toward
[KushilevitzOstrovsky1997], Section 3.1, tracked under #12909; fixed dimensions outside `n`, no
bundled honest-party efficiency certificates), parameterized by a Goldwasser–Micali key generator
`keyGen`.
- `query n (_, j*)`: sample `(pk, sk) ← keyGen n`, encrypt `oneHotBits c j*` with
  `GoldwasserMicali.encryptWord`, and return `(sk, encProd encBits encBits (pk, ct))`.
- `answer _ x q`: unpack modulus `N` and `c` ciphertexts from `q`, evaluate `gmHomDotNat` on every
  row `a : Fin r`, and return the framed list of `r` ciphertexts.
- `reconstruct _ (i*, _) sk ans`: decrypt the `i*`-th answer ciphertext under `sk`. -/
@[expose] noncomputable def gmMatrixCPIR
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (r c : ℕ) :
    SingleServerCPIR (Fin r × Fin c) Bool where
  query n idx := do
    let keys ← keyGen n
    let ct ← GoldwasserMicali.encryptWord n keys.1 (oneHotBits c idx.2)
    return (keys.2, encProd encBits encBits (keys.1, ct))
  answer _ x q :=
    let N := ofBits (undelimit (undelimit q))
    let cts := (frames (dropDelimited q)).map ofBits
    encList encBits (List.ofFn fun a : Fin r =>
      encNat (gmHomDotNat N (List.ofFn fun j : Fin c => x (a, j)) cts))
  reconstruct _ idx sk ans :=
    (GoldwasserMicali.decrypt sk ((frames ans).getD idx.1.val [])).getD false

/-- Explicit wire-length bound for `gmMatrixCPIR` with prime bit-length cap `B`:
`(12 * B + 3) + (r + c) * (4 * B + 1)` bits (framed public key plus `c` upload and `r` download
framed ciphertexts). -/
@[expose] def gmMatrixWireBound (r c B : ℕ) : ℕ :=
  (12 * B + 3) + (r + c) * (4 * B + 1)

private theorem gmMatrixCPIR_reconstruct_answer_of_keyDesc
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (r c n : ℕ)
    (x : Fin r × Fin c → Bool) (idx : Fin r × Fin c) (k : GoldwasserMicali.KeyDesc)
    {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encProd encNat encNat (k.modulus, k.z))
        (oneHotBits c idx.2))).support) :
    (gmMatrixCPIR keyGen r c).reconstruct n idx (encProd encNat encNat (k.p, k.q))
      ((gmMatrixCPIR keyGen r c).answer n x
        (encProd encBits encBits (encProd encNat encNat (k.modulus, k.z), ct))) = x idx := by
  obtain ⟨ctList, rfl, hfor⟩ := support_encryptWord_spec k.validPublicKey hct
  have hrow_ct : ∃ rF : ℕ, rF.Coprime k.modulus ∧
      gmHomDotNat k.modulus (List.ofFn fun j : Fin c => x (idx.1, j))
        ((frames (encList encBits ctList)).map ofBits) =
        GoldwasserMicali.ciphertext k.modulus k.z
          (boolDot (List.ofFn fun j : Fin c => x (idx.1, j)) (oneHotBits c idx.2)) rF :=
    gmHomDotNat_eq_ciphertext k _ (oneHotBits c idx.2) _
      (by simpa [frames_encList] using hfor.length_eq.symm)
      fun j hj => by
        obtain ⟨r, hr, hct_j⟩ := (List.forall₂_iff_get.mp hfor).2 j hj
          (by simpa [hfor.length_eq.symm] using hj)
        simp only [List.get_eq_getElem] at hct_j
        exact ⟨r, hr, by simp [frames_encList, hct_j]⟩
  obtain ⟨rF, hrF, hdot⟩ := hrow_ct
  have hvc := GoldwasserMicali.validCiphertext_ciphertext k.one_lt_modulus k.coprime_z hrF
    (boolDot (List.ofFn fun j : Fin c => x (idx.1, j)) (oneHotBits c idx.2))
  rw [GoldwasserMicali.validCiphertext_encNat, decide_eq_true_eq] at hvc
  simp only [gmMatrixCPIR, undelimit_encProd, dropDelimited_encProd, encBits_apply,
    ofBits_encNat, frames_encList, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_ofFn, idx.1.isLt, dite_true, Option.map_some, Option.getD_some]
  rw [show ((ctList.map encBits).map ofBits) = ((frames (encList encBits ctList)).map ofBits) by
    simp [frames_encList], hdot,
    GoldwasserMicali.decrypt_encProd (GoldwasserMicali.validSecretKey_modulusDesc k.toModulusDesc)
      hvc.2.1 hvc.2.2,
    Option.getD_some, k.decryptNat_ciphertext hrF,
    boolDot_oneHotBits (List.length_ofFn (f := fun j : Fin c => x (idx.1, j))) idx.2]
  simp

/-- **Perfect correctness of `gmMatrixCPIR` under `GoldwasserMicali.keyGen`**. -/
theorem isCorrect_gmMatrixCPIR_keyGen (gen : ℕ → ProbComp GoldwasserMicali.KeyDesc) (r c : ℕ) :
    (gmMatrixCPIR (GoldwasserMicali.keyGen gen) r c).IsCorrect :=
  eval_run_eq_pure_of_keyGen (fun _ _ => rfl) fun n x idx k _ hct =>
    gmMatrixCPIR_reconstruct_answer_of_keyDesc _ r c n x idx k hct

/-- **Perfect correctness of `gmMatrixCPIR` under `GoldwasserMicali.blumKeyGen`** whenever `gen`
draws Blum moduli. -/
theorem isCorrect_gmMatrixCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q) (r c : ℕ) :
    (gmMatrixCPIR (GoldwasserMicali.blumKeyGen gen) r c).IsCorrect :=
  eval_run_eq_pure_of_blumKeyGen hblum (fun _ _ => rfl) fun n x idx k _ hct =>
    gmMatrixCPIR_reconstruct_answer_of_keyDesc _ r c n x idx k hct

/-- **`1 / 2 ^ n`-statistical correctness of `gmMatrixCPIR` under
`GoldwasserMicali.textbookKeyGen`** (no Blum restriction required). -/
theorem isStatCorrect_gmMatrixCPIR_textbook (gen : ℕ → ProbComp ModulusDesc) (r c : ℕ) :
    (gmMatrixCPIR (GoldwasserMicali.textbookKeyGen gen) r c).IsStatCorrect
      (fun n => 1 / 2 ^ n) :=
  isStatCorrect_of_textbookKeyGen (fun _ _ => rfl) fun n x idx k _ hct =>
    gmMatrixCPIR_reconstruct_answer_of_keyDesc _ r c n x idx k hct

/-- The server query of `gmMatrixCPIR` is the public-key ciphertext query on the encrypted
indicator vector. -/
theorem eval_serverQuery_gmMatrixCPIR
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (r c n : ℕ) (idx : Fin r × Fin c) :
    ProbComp.eval ((gmMatrixCPIR keyGen r c).serverQuery n idx) =
      ProbComp.eval (pkCiphertextQuery keyGen GoldwasserMicali.encryptWord n
        (oneHotBits c idx.2)) := by
  simp [SingleServerCPIR.serverQuery_eq, gmMatrixCPIR, pkCiphertextQuery_eq, pmf_norm]

/-- Fixed-shape adaptive chosen-index computational privacy step toward #12909 for `gmMatrixCPIR`
under `blumKeyGen` (after [KushilevitzOstrovsky1997], Section 3.1; parameterized by a modulus
generator `gen` under `QuadraticResiduosityHard`, #5293 §3 / #5578; no honest-party efficiency
certificate): holds for any index encoding `encIdx : (Fin r × Fin c) ↪ List Bool` without any
prime-size bounds. -/
theorem isChosenIndexPrivate_gmMatrixCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (r c : ℕ)
    (encIdx : (Fin r × Fin c) ↪ List Bool) :
    (gmMatrixCPIR (GoldwasserMicali.blumKeyGen gen) r c).IsChosenIndexPrivate encIdx :=
  indcpaOn_chosenIndexPrivate_of_finite encIdx
    (GoldwasserMicali.indcpaOn_validBoundedWords_blumGoldwasserMicali hblum hQR (.const c))
    (fun _ _ _ _ => by simp [Encryption.validBoundedWords])
    (eval_serverQuery_gmMatrixCPIR (GoldwasserMicali.blumKeyGen gen) r c)

/-- Fixed-shape adaptive chosen-index computational privacy step toward #12909 for `gmMatrixCPIR`
under `textbookKeyGen` (after [KushilevitzOstrovsky1997], Section 3.1; parameterized by a modulus
generator `gen` under `QuadraticResiduosityHard` with no Blum restriction or prime-size bounds,
#5293 §3 / #5578; no honest-party efficiency certificate). -/
theorem isChosenIndexPrivate_gmMatrixCPIR_textbook {gen : ℕ → ProbComp ModulusDesc}
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (r c : ℕ)
    (encIdx : (Fin r × Fin c) ↪ List Bool) :
    (gmMatrixCPIR (GoldwasserMicali.textbookKeyGen gen) r c).IsChosenIndexPrivate encIdx :=
  indcpaOn_chosenIndexPrivate_of_finite encIdx
    (GoldwasserMicali.indcpaOn_validBoundedWords_textbookGoldwasserMicali hQR (.const c))
    (fun _ _ _ _ => by simp [Encryption.validBoundedWords])
    (eval_serverQuery_gmMatrixCPIR (GoldwasserMicali.textbookKeyGen gen) r c)

private theorem gmMatrixCPIR_wire_le_of_pk
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (r c n B N z : ℕ)
    (hN_lt : N < 2 ^ (2 * B))
    (hvalid : GoldwasserMicali.validPublicKey (encProd encNat encNat (N, z)) = true)
    (x : Fin r × Fin c → Bool) (idx : Fin r × Fin c) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encProd encNat encNat (N, z))
        (oneHotBits c idx.2))).support) :
    let q := encProd encBits encBits (encProd encNat encNat (N, z), ct)
    q.length + ((gmMatrixCPIR keyGen r c).answer n x q).length ≤ gmMatrixWireBound r c B := by
  have hvalid' := decide_eq_true_eq.mp (GoldwasserMicali.validPublicKey_encProd N z ▸ hvalid)
  have hN_pos : 0 < N := by omega
  have hpk_len : (encProd encNat encNat (N, z)).length ≤ 6 * B + 1 := by
    rw [length_encProd]
    dsimp only
    have hN_len := length_encNat_le_of_lt_two_pow hN_lt
    have hz_len := length_encNat_le_of_lt_two_pow (lt_trans hvalid'.2.1 hN_lt)
    omega
  have hct_len : ct.length ≤ c * (4 * B + 1) :=
    length_oneHotBits c idx.2 ▸ length_encryptWord_le hN_lt hvalid hct
  have hans_len :
      ((gmMatrixCPIR keyGen r c).answer n x
        (encProd encBits encBits (encProd encNat encNat (N, z), ct))).length ≤
        r * (4 * B + 1) := by
    simp only [gmMatrixCPIR, undelimit_encProd, dropDelimited_encProd, encBits_apply, ofBits_encNat]
    refine (length_encList_le encBits _ (b := 2 * B) fun _ hw => ?_).trans_eq
      (by rw [List.length_ofFn, show 2 * (2 * B) + 1 = 4 * B + 1 by omega])
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hw
    exact length_encNat_le_of_lt_two_pow (lt_trans (gmHomDotNat_lt hN_pos _ _) hN_lt)
  dsimp only
  rw [length_encProd, encBits_apply, encBits_apply, gmMatrixWireBound, Nat.add_mul]
  dsimp only
  omega

private theorem gmMatrixCPIR_wire_le_nil
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (r c n B : ℕ) (hB : 2 ≤ B)
    (x : Fin r × Fin c → Bool) (idx : Fin r × Fin c) :
    let q := encProd encBits encBits
      ([], encList encBits (List.replicate (oneHotBits c idx.2).length []))
    q.length + ((gmMatrixCPIR keyGen r c).answer n x q).length ≤ gmMatrixWireBound r c B := by
  have hct_len : (encList encBits (List.replicate (oneHotBits c idx.2).length [])).length ≤ c := by
    simp [length_oneHotBits]
  have hans_len :
      ((gmMatrixCPIR keyGen r c).answer n x
        (encProd encBits encBits
          ([], encList encBits (List.replicate (oneHotBits c idx.2).length [])))).length ≤
        r * 3 := by
    have hzero : ofBits (undelimit []) = 0 := rfl
    simp only [gmMatrixCPIR, undelimit_encProd, dropDelimited_encProd, encBits_apply,
      hzero, frames_encList]
    refine (length_encList_le encBits _ (b := 1) fun _ hw => ?_).trans_eq
      (by rw [List.length_ofFn])
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hw
    have hle1 : gmHomDotNat 0 (List.ofFn fun j : Fin c => x (a, j))
        (((List.replicate (oneHotBits c idx.2).length []).map encBits).map ofBits) ≤ 1 :=
      gmHomDotNat_zero_le_one _ _ fun v hv => by
        simp only [List.mem_map] at hv
        obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hv
        rw [List.eq_of_mem_replicate hw]
        rfl
    exact length_encNat_le_of_lt_two_pow (by omega : _ < 2 ^ 1)
  dsimp only
  rw [length_encProd, encBits_apply, encBits_apply, List.length_nil, gmMatrixWireBound]
  nlinarith

/-- **Explicit wire-length communication bound for `gmMatrixCPIR` under `blumKeyGen`**: when prime
sizes are at most `sizeBound n`, total query plus answer wire length is at most
`gmMatrixWireBound r c (sizeBound n) = (12 * B + 3) + (r + c) * (4 * B + 1)`. -/
theorem hasCommBound_gmMatrixCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (r c : ℕ) :
    (gmMatrixCPIR (GoldwasserMicali.blumKeyGen gen) r c).HasCommBound
      (fun n => gmMatrixWireBound r c (sizeBound n)) :=
  hasCommBound_of_blumKeyGen hupper (fun _ _ => rfl) fun n x idx N z _ hlt hv hct =>
    gmMatrixCPIR_wire_le_of_pk _ r c n (sizeBound n) N z hlt hv x idx hct

/-- **Explicit wire-length communication bound for `gmMatrixCPIR` under `textbookKeyGen`**: holds
for every supported transcript whenever prime sizes are at most `sizeBound n`. -/
theorem hasCommBound_gmMatrixCPIR_textbook {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (r c : ℕ) :
    (gmMatrixCPIR (GoldwasserMicali.textbookKeyGen gen) r c).HasCommBound
      (fun n => gmMatrixWireBound r c (sizeBound n)) :=
  hasCommBound_of_textbookKeyGen hupper (fun _ _ => rfl)
    (fun n x idx N z _ hlt hv hct =>
      gmMatrixCPIR_wire_le_of_pk _ r c n (sizeBound n) N z hlt hv x idx hct)
    (fun n x idx hB => gmMatrixCPIR_wire_le_nil _ r c n (sizeBound n) hB x idx)

/-- **Sublinearity of 2D matrix wire communication**: for any prime bit-length cap `B` and square
matrix side `r ≥ 8 * B + 4`, total wire communication `gmMatrixWireBound r r B` is strictly less
than the database size `r * r`. -/
theorem gmMatrixWireBound_lt_sq {r B : ℕ} (hr : 8 * B + 4 ≤ r) :
    gmMatrixWireBound r r B < r * r := by
  simp only [gmMatrixWireBound]
  nlinarith

/-- Pointwise framed wire-bound comparison against single-server IT-PIR (fixed-shape 2D GM matrix
step toward #12909): for any prime bit-length cap `B` and square matrix side `r ≥ 8 * B + 4`, the
wire bound `gmMatrixWireBound r r B` is strictly less than `Protocols.PIR.communication S Q A` for
every perfectly correct and perfectly private single-server IT-PIR scheme on `Fin r × Fin r`. -/
theorem gmMatrixWireBound_lt_itpir_communication {r B : ℕ} {S R Q A : Type}
    [Fintype S] [Unique S] [Fintype Q] [Fintype A]
    {P : Protocols.PIR.Scheme (Fin r × Fin r) S R Q A}
    (hcorr : P.IsCorrect) (hpriv : P.IsPrivate) (hr : 8 * B + 4 ≤ r) :
    gmMatrixWireBound r r B < Protocols.PIR.communication S Q A :=
  (gmMatrixWireBound_lt_sq hr).trans_le
    (by simpa [Fintype.card_prod, Fintype.card_fin] using P.card_le_communication hcorr hpriv)

/-! ### Part C: Kushilevitz–Ostrovsky Section 3.2 — `d`-Dimensional Recursive cPIR -/

/-- Concatenated `d`-fold one-hot Boolean indicator vector of length `d * s` for a
`d`-dimensional hypercube index `idx : Fin d → Fin s`. -/
@[expose] def multiOneHotBits {d s : ℕ} (idx : Fin d → Fin s) : List Bool :=
  (List.finRange d).flatMap (fun k => oneHotBits s (idx k))

/-- Length of `multiOneHotBits idx` is `d * s`. -/
@[simp] theorem length_multiOneHotBits {d s : ℕ} (idx : Fin d → Fin s) :
    (multiOneHotBits idx).length = d * s := by
  simp [multiOneHotBits, List.length_flatMap]

private theorem take_drop_flatMap_finRange {α : Type*} {L k : ℕ}
    (g : Fin L → List α) (hlen : ∀ i : Fin L, (g i).length = k) (i : Fin L) :
    (((List.finRange L).flatMap g).drop (i.val * k)).take k = g i := by
  induction L with
  | zero => exact i.elim0
  | succ L ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.val_zero, zero_mul, List.drop_zero] using List.take_left' (hlen 0)
    · rw [show j.succ.val * k = (g 0).length + j.val * k by
          rw [hlen 0, Fin.val_succ, add_mul, one_mul, add_comm],
        ← List.drop_drop, List.drop_left' rfl]
      exact ih (fun m => g m.succ) (fun m => hlen m.succ) j

/-- Indexing into `multiOneHotBits idx` at block `k : Fin d` and offset `j : Fin s`. -/
theorem getElem_multiOneHotBits {d s : ℕ} (idx : Fin d → Fin s) (k : Fin d) (j : Fin s)
    (h : k.val * s + j.val < (multiOneHotBits idx).length) :
    (multiOneHotBits idx)[k.val * s + j.val] = decide (j = idx k) := by
  have hslice := take_drop_flatMap_finRange (fun m => oneHotBits s (idx m))
    (fun m => length_oneHotBits s (idx m)) k
  rw [show (multiOneHotBits idx)[k.val * s + j.val] =
      (((multiOneHotBits idx).drop (k.val * s)).take s)[j.val]'(by simp [multiOneHotBits, hslice])
    from by simp [List.getElem_take, List.getElem_drop]]
  simp [multiOneHotBits, hslice, getElem_oneHotBits, Fin.ext_iff]

/-- Inductive server answer computation for Kushilevitz–Ostrovsky `d`-dimensional recursive cPIR
over an `s ^ d`-bit hypercube database `x : (Fin d → Fin s) → Bool`, modulus `N`, ciphertext
bit-width `L`, and per-coordinate encrypted indicator lists `q : Fin d → List ℕ`. For full
`L ^ d`-bit answer generation without recomputing `gmHomDotNat` across bit planes, use
`gmRecAnswerWord` (used by `gmRecursiveCPIR` and `gmRecursiveFamily`). -/
@[expose] def gmRecAnswer (N L s : ℕ) :
    (d : ℕ) → ((Fin d → Fin s) → Bool) → (Fin d → List ℕ) → ((Fin d → Fin L) → Bool)
  | 0, x, _ => fun _ => x Fin.elim0
  | d + 1, x, q =>
    let ct : (Fin d → Fin s) → ℕ :=
      fun tail => gmHomDotNat N (List.ofFn fun j : Fin s => x (Fin.cons j tail)) (q 0)
    let recAns : Fin L → (Fin d → Fin L) → Bool :=
      fun ℓ => gmRecAnswer N L s d (fun tail => (ct tail).testBit ℓ.val) (Fin.tail q)
    fun f => recAns (f 0) (Fin.tail f)

/-- Fold `count` consecutive `s`-bit chunks of `db` against `q0` via `gmHomDotNat` in a single
linear pass over `db` (avoiding repeated `List.drop (t * s)` traversals). -/
private def gmRecFoldRowsGo (N s : ℕ) : ℕ → List Bool → List ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc.reverse
  | count + 1, db, q0, acc =>
    let (chunk, rest) := db.splitAt s
    gmRecFoldRowsGo N s count rest q0 (gmHomDotNat N chunk q0 :: acc)

private theorem gmRecFoldRowsGo_eq (N s : ℕ) :
    ∀ (count : ℕ) (db : List Bool) (q0 acc : List ℕ),
      gmRecFoldRowsGo N s count db q0 acc =
        acc.reverse ++ (List.range count).map fun t => gmHomDotNat N ((db.drop (t * s)).take s) q0
  | 0, _, _, acc => by simp only [gmRecFoldRowsGo, List.range_zero, List.map_nil, List.append_nil]
  | count + 1, db, q0, acc => by
    rw [gmRecFoldRowsGo, List.splitAt_eq]
    dsimp only
    rw [gmRecFoldRowsGo_eq N s count (db.drop s) q0 _, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 2
    · simp only [Nat.zero_mul, List.drop_zero]
    · apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply, List.drop_drop, Nat.succ_mul, Nat.add_comm]

/-- Hoisted single-pass word-level recursive server answer on modulus `N`, ciphertext width `L`,
side `s`, depth `d`, little-endian flat database `db` of length `s ^ d`, and flat ciphertext list
`cts`: folds the first coordinate homomorphically once in a single linear pass over `db`, then
recurses on each of the `L` bit planes. -/
def gmRecAnswerWord (N L s : ℕ) : ℕ → List Bool → List ℕ → List Bool
  | 0, db, _ => [db.headD false]
  | 1, db, cts =>
    let c := gmHomDotNat N (db.take s) (cts.take s)
    (List.range L).map fun ℓ => c.testBit ℓ
  | d + 2, db, cts =>
    let q0 := cts.take s
    let qRest := cts.drop s
    let colCts := gmRecFoldRowsGo N s (s ^ (d + 1)) db q0 []
    (List.range L).flatMap fun ℓ =>
      gmRecAnswerWord N L s (d + 1) (colCts.map fun c => c.testBit ℓ) qRest

/-- Base equation for `gmRecAnswerWord` at depth `0`. -/
@[simp] theorem gmRecAnswerWord_zero (N L s : ℕ) (db : List Bool) (cts : List ℕ) :
    gmRecAnswerWord N L s 0 db cts = [db.headD false] := by rfl

/-- Step equation for `gmRecAnswerWord` at depth `d + 1`. -/
@[simp] theorem gmRecAnswerWord_succ (N L s d : ℕ) (db : List Bool) (cts : List ℕ) :
    gmRecAnswerWord N L s (d + 1) db cts =
      (List.range L).flatMap fun ℓ =>
        gmRecAnswerWord N L s d
          ((List.range (s ^ d)).map fun t =>
            (gmHomDotNat N ((db.drop (t * s)).take s) (cts.take s)).testBit ℓ)
          (cts.drop s) := by
  cases d with
  | zero =>
    simp only [gmRecAnswerWord, pow_zero, List.range_one, List.map_singleton, Nat.zero_mul,
      List.drop_zero, List.headD_cons]
    induction List.range L with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons, List.flatMap_cons, List.singleton_append, ih]
  | succ d =>
    simp only [gmRecAnswerWord, gmRecFoldRowsGo_eq, List.reverse_nil, List.nil_append,
      List.map_map, Function.comp_def]

/-- Tail-recursive descending fold over `0, ..., k - 1` (`k ≤ s`), prepending into `acc` so that
results emerge in ascending order without reversing. -/
private def foldFinDown {α : Type*} (s : ℕ) (step : Fin s → List α → List α) :
    (k : ℕ) → k ≤ s → List α → List α
  | 0, _, acc => acc
  | k + 1, hk, acc => foldFinDown s step k (Nat.le_of_succ_le hk) (step ⟨k, hk⟩ acc)

private theorem foldFinDown_eq {α : Type*} (s : ℕ) (step : Fin s → List α → List α)
    (g : Fin s → List α) (hstep : ∀ j acc, step j acc = g j ++ acc) :
    ∀ (k : ℕ) (hk : k ≤ s) (acc : List α),
      foldFinDown s step k hk acc =
        ((List.finRange k).flatMap fun j => g ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) ++ acc
  | 0, _, acc => by simp only [foldFinDown, List.finRange_zero, List.flatMap_nil, List.nil_append]
  | k + 1, hk, acc => by
    rw [foldFinDown, hstep, foldFinDown_eq s step g hstep k (Nat.le_of_succ_le hk),
      List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.flatMap_singleton,
      List.append_assoc]
    rfl

/-- Single-accumulator `Array (Fin s)`-backed hypercube traversal: extends the big-endian
coordinate prefix `coords` (`coords.size + rem = d`) down to `rem = 0` and evaluates `f` via
`O(1)` indexing `coords[d - 1 - i.val]`, avoiding nested `Fin.cons` closures. -/
private def collectHypercubeGo {α : Type*} (s d : ℕ) (f : (Fin d → Fin s) → α) :
    (rem : ℕ) → (coords : Array (Fin s)) → coords.size + rem = d → List α → List α
  | 0, coords, hlen, acc =>
    f (fun i => coords[d - 1 - i.val]'(by omega)) :: acc
  | rem + 1, coords, hlen, acc =>
    foldFinDown s
      (fun c acc' =>
        collectHypercubeGo s d f rem (coords.push c) (by rw [Array.size_push]; omega) acc')
      s (Nat.le_refl s) acc

/-- Collect `f tail` for every `tail : Fin d → Fin s` in little-endian order (`tail 0` varies
fastest), backed by an `Array (Fin s)` coordinate buffer and a single output accumulator. -/
private def collectHypercube {α : Type*} (s d : ℕ) (f : (Fin d → Fin s) → α) : List α :=
  collectHypercubeGo s d f d #[] (by simp) []

private theorem collectHypercubeGo_acc {α : Type*} (s d : ℕ) (f : (Fin d → Fin s) → α) :
    ∀ (rem : ℕ) (coords : Array (Fin s)) (hlen : coords.size + rem = d) (acc : List α),
      collectHypercubeGo s d f rem coords hlen acc =
        collectHypercubeGo s d f rem coords hlen [] ++ acc
  | 0, _, _, _ => rfl
  | rem + 1, coords, hlen, acc => by
    have hfold (a : List α) :
        collectHypercubeGo s d f (rem + 1) coords hlen a =
          ((List.finRange s).flatMap fun c =>
            collectHypercubeGo s d f rem (coords.push c) (by rw [Array.size_push]; omega) []) ++
            a := by
      rw [collectHypercubeGo]
      exact foldFinDown_eq s
        (fun c acc' =>
          collectHypercubeGo s d f rem (coords.push c) (by rw [Array.size_push]; omega) acc')
        (fun c =>
          collectHypercubeGo s d f rem (coords.push c) (by rw [Array.size_push]; omega) [])
        (fun c acc' => collectHypercubeGo_acc s d f rem (coords.push c) _ acc')
        s (Nat.le_refl s) a
    rw [hfold acc, hfold [], List.append_nil]

private theorem collectHypercubeGo_succ {α : Type*} (s d : ℕ) (f : (Fin d → Fin s) → α)
    (rem : ℕ) (coords : Array (Fin s)) (hlen : coords.size + (rem + 1) = d) :
    collectHypercubeGo s d f (rem + 1) coords hlen [] =
      (List.finRange s).flatMap fun c =>
        collectHypercubeGo s d f rem (coords.push c) (by rw [Array.size_push]; omega) [] := by
  rw [collectHypercubeGo]
  simpa only [List.append_nil] using foldFinDown_eq s
    (fun c acc' =>
      collectHypercubeGo s d f rem (coords.push c) (by rw [Array.size_push]; omega) acc')
    (fun c =>
      collectHypercubeGo s d f rem (coords.push c) (by rw [Array.size_push]; omega) [])
    (fun c acc' => collectHypercubeGo_acc s d f rem (coords.push c) _ acc')
    s (Nat.le_refl s) []

private theorem flatten_flatMap {α β : Type*} (l : List α) (g : α → List (List β)) :
    (l.flatMap g).flatten = l.flatMap fun a => (g a).flatten := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons, List.flatten_append, ih]

private theorem collectHypercubeGo_cons {α : Type*} (s d : ℕ) (f : (Fin (d + 1) → Fin s) → α) :
    ∀ (rem : ℕ) (coords : Array (Fin s)) (hlen : coords.size + rem = d),
      collectHypercubeGo s (d + 1) f (rem + 1) coords (by omega) [] =
        (collectHypercubeGo s d
          (fun tail => (List.finRange s).map fun j => f (Fin.cons j tail))
          rem coords hlen []).flatten
  | 0, coords, hlen => by
    rw [collectHypercubeGo_succ]
    simp only [collectHypercubeGo, List.flatten_singleton]
    have hpt (j : Fin s) :
        f (fun i => (coords.push j)[d + 1 - 1 - i.val]'(by rw [Array.size_push]; omega)) =
          f (Fin.cons j fun i => coords[d - 1 - i.val]'(by omega)) := by
      refine congrArg f (funext fun i => Fin.cases ?_ (fun m => ?_) i)
      · have hi : d + 1 - 1 - (0 : Fin (d + 1)).val = coords.size := by
          simp only [Fin.val_zero]
          omega
        simp only [Fin.cons_zero, hi, Array.getElem_push_eq]
      · have hi : d + 1 - 1 - m.succ.val = d - 1 - m.val := by rw [Fin.val_succ]; omega
        simp only [Fin.cons_succ, hi,
          Array.getElem_push_lt (by omega : d - 1 - m.val < coords.size)]
    simp only [hpt]
    induction List.finRange s with
    | nil => rfl
    | cons a as ih => simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ih]
  | rem + 1, coords, hlen => by
    rw [collectHypercubeGo_succ, collectHypercubeGo_succ, flatten_flatMap]
    have hstep (c : Fin s) :
        collectHypercubeGo s (d + 1) f (rem + 1) (coords.push c)
            (by rw [Array.size_push]; omega) [] =
          (collectHypercubeGo s d
            (fun tail => (List.finRange s).map fun j => f (Fin.cons j tail))
            rem (coords.push c) (by rw [Array.size_push]; omega) []).flatten :=
      collectHypercubeGo_cons s d f rem (coords.push c) (by rw [Array.size_push]; omega)
    simp only [hstep]

private theorem collectHypercube_zero {α : Type*} (s : ℕ) (f : (Fin 0 → Fin s) → α) :
    collectHypercube s 0 f = [f Fin.elim0] := by
  simp only [collectHypercube, collectHypercubeGo]
  congr 2
  funext i
  exact i.elim0

private theorem collectHypercube_succ {α : Type*} (s d : ℕ) (f : (Fin (d + 1) → Fin s) → α) :
    collectHypercube s (d + 1) f =
      (collectHypercube s d fun tail =>
        (List.finRange s).map fun j => f (Fin.cons j tail)).flatten :=
  collectHypercubeGo_cons s d f d #[] (by simp)

private theorem collectHypercube_map {α β : Type*} (s : ℕ) (g : α → β) :
    ∀ (d : ℕ) (f : (Fin d → Fin s) → α),
      (collectHypercube s d f).map g = collectHypercube s d (g ∘ f)
  | 0, f => by simp only [collectHypercube_zero, List.map_singleton, Function.comp_apply]
  | d + 1, f => by
    simp only [collectHypercube_succ, List.map_flatten, collectHypercube_map s (List.map g) d,
      Function.comp_def, List.map_map]

private theorem collectHypercube_const {α : Type*} (s : ℕ) :
    ∀ (d : ℕ) (a : α), collectHypercube s d (fun _ => a) = List.replicate (s ^ d) a
  | 0, a => by simp only [collectHypercube_zero, pow_zero, List.replicate_one]
  | d + 1, a => by
    simp only [collectHypercube_succ, List.map_const', List.length_finRange,
      collectHypercube_const s d (List.replicate s a), List.flatten_replicate_replicate, pow_succ]

private theorem length_collectHypercube {α : Type*} (s : ℕ) :
    ∀ (d : ℕ) (f : (Fin d → Fin s) → α), (collectHypercube s d f).length = s ^ d
  | 0, f => by simp only [collectHypercube_zero, List.length_singleton, pow_zero]
  | d + 1, f => by
    have hmap : ((collectHypercube s d fun tail =>
          (List.finRange s).map fun j => f (Fin.cons j tail)).map List.length) =
        List.replicate (s ^ d) s := by
      rw [collectHypercube_map]
      simpa only [Function.comp_def, List.length_map, List.length_finRange] using
        collectHypercube_const s d s
    simp only [collectHypercube_succ, List.length_flatten, hmap, List.sum_replicate, smul_eq_mul,
      pow_succ]

private theorem take_drop_flatten_of_length {α : Type*} (k : ℕ) :
    ∀ (L : List (List α)), (∀ xs ∈ L, xs.length = k) →
      (List.range L.length).map (fun t => (L.flatten.drop (t * k)).take k) = L
  | [], _ => rfl
  | xs :: rest, hlen => by
    have hxs : xs.length = k := hlen xs List.mem_cons_self
    have hrest : ∀ ys ∈ rest, ys.length = k := fun ys hy => hlen ys (List.mem_cons_of_mem _ hy)
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
    congr 1
    · simp only [Nat.zero_mul, List.drop_zero, List.take_left' hxs]
    · refine (List.map_congr_left fun t _ => ?_).trans (take_drop_flatten_of_length k rest hrest)
      simp only [Function.comp_apply, Nat.succ_mul, Nat.add_comm (t * k) k, ← List.drop_drop,
        List.drop_left' hxs]

/-- Inductive client reconstruction for Kushilevitz–Ostrovsky `d`-dimensional recursive cPIR using
secret primes `(p, q)` and ciphertext bit-width `L`. -/
@[expose] def gmRecReconstruct (p q L : ℕ) :
    (d : ℕ) → ((Fin d → Fin L) → Bool) → Bool
  | 0, ans => ans Fin.elim0
  | d + 1, ans =>
    GoldwasserMicali.decryptNat p q
      (BitString.lsbValue (List.ofFn fun ℓ : Fin L =>
        gmRecReconstruct p q L d (fun g => ans (Fin.cons ℓ g))))

/-- Serialize a `d`-dimensional answer function `(Fin d → Fin L) → Bool` into a raw bit string of
exact length `L ^ d` (zero framing overhead). -/
@[expose] def flattenAnswer (L : ℕ) : (d : ℕ) → ((Fin d → Fin L) → Bool) → List Bool
  | 0, f => [f Fin.elim0]
  | d + 1, f =>
    (List.finRange L).flatMap (fun ℓ => flattenAnswer L d (fun g => f (Fin.cons ℓ g)))

/-- Deserialize a raw bit string of length `L ^ d` back into `(Fin d → Fin L) → Bool`. -/
@[expose] def unflattenAnswer (L : ℕ) : (d : ℕ) → List Bool → (Fin d → Fin L) → Bool
  | 0, bs, _ => bs.headD false
  | d + 1, bs, f =>
    unflattenAnswer L d ((bs.drop ((f 0).val * L ^ d)).take (L ^ d)) (Fin.tail f)

/-- `flattenAnswer L d f` has exact length `L ^ d`. -/
@[simp] theorem length_flattenAnswer (L : ℕ) :
    ∀ (d : ℕ) (f : (Fin d → Fin L) → Bool), (flattenAnswer L d f).length = L ^ d
  | 0, _ => by simp [flattenAnswer]
  | d + 1, f => by
    simp only [flattenAnswer, List.length_flatMap, length_flattenAnswer L d,
      List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]
    rw [pow_succ']

/-- Exact round-trip serialization: `unflattenAnswer L d (flattenAnswer L d f) = f`. -/
@[simp] theorem unflattenAnswer_flattenAnswer (L : ℕ) :
    ∀ (d : ℕ) (f : (Fin d → Fin L) → Bool),
      unflattenAnswer L d (flattenAnswer L d f) = f
  | 0, f => funext fun x => by
    simp [unflattenAnswer, flattenAnswer, Subsingleton.elim x Fin.elim0]
  | d + 1, f => funext fun x => by
    simp only [unflattenAnswer, flattenAnswer,
      take_drop_flatMap_finRange (fun ℓ => flattenAnswer L d fun g => f (Fin.cons ℓ g))
        (fun _ => length_flattenAnswer L d _) (x 0),
      unflattenAnswer_flattenAnswer L d, Fin.cons_self_tail]

/-- **Inductive algebraic correctness of Kushilevitz–Ostrovsky `d`-dimensional recursive cPIR**:
for any valid `KeyDesc` `k` with `k.modulus ≤ 2 ^ L`, if each coordinate query `q m` encrypts
`oneHotBits s (idx m)` under `k`, then `gmRecReconstruct` recovers `x idx` from `gmRecAnswer`. -/
theorem gmRecReconstruct_gmRecAnswer (k : GoldwasserMicali.KeyDesc) {L s : ℕ}
    (hL : k.modulus ≤ 2 ^ L) :
    ∀ (d : ℕ) (x : (Fin d → Fin s) → Bool) (q : Fin d → List ℕ) (idx : Fin d → Fin s)
      (hq_len : ∀ m : Fin d, (q m).length = s),
      (∀ (m : Fin d) (j : ℕ) (hj : j < s),
        ∃ r : ℕ, r.Coprime k.modulus ∧
          (q m)[j]'(hq_len m ▸ hj) =
            GoldwasserMicali.ciphertext k.modulus k.z
              ((oneHotBits s (idx m))[j]'(by simp [hj])) r) →
      gmRecReconstruct k.p k.q L d (gmRecAnswer k.modulus L s d x q) = x idx
  | 0, x, _, idx, _, _ => by
    simp [gmRecReconstruct, gmRecAnswer, Subsingleton.elim idx Fin.elim0]
  | d + 1, x, q, idx, hq_len, hq_enc => by
    let ct : (Fin d → Fin s) → ℕ :=
      fun tail => gmHomDotNat k.modulus (List.ofFn fun j : Fin s => x (Fin.cons j tail)) (q 0)
    have hrec (ℓ : Fin L) : gmRecReconstruct k.p k.q L d
        (fun g => gmRecAnswer k.modulus L s (d + 1) x q (Fin.cons ℓ g)) =
        (ct (Fin.tail idx)).testBit ℓ.val := by
      simpa only [gmRecAnswer, Fin.cons_zero, Fin.tail_cons] using
        gmRecReconstruct_gmRecAnswer k hL d (fun tail => (ct tail).testBit ℓ.val)
          (Fin.tail q) (Fin.tail idx) (fun m => hq_len m.succ) (fun m => hq_enc m.succ)
    simp only [gmRecReconstruct, hrec, ← BitString.lowBits_eq_ofFn]
    rw [BitString.lsbValue_lowBits
      (lt_of_lt_of_le (gmHomDotNat_lt (lt_trans Nat.zero_lt_one k.one_lt_modulus) _ _) hL)]
    simpa [ct, Fin.cons_self_tail] using decryptNat_gmHomDotNat_oneHot k
      (List.length_ofFn (f := fun j : Fin s => x (Fin.cons j (Fin.tail idx))))
      (idx 0) (hq_len 0) (hq_enc 0)

private theorem gmRecAnswerWord_collectHypercube (N L s : ℕ) :
    ∀ (d : ℕ) (x : (Fin d → Fin s) → Bool) (cts : List ℕ),
      gmRecAnswerWord N L s d (collectHypercube s d x) cts =
        flattenAnswer L d (gmRecAnswer N L s d x fun m => (cts.drop (m.val * s)).take s)
  | 0, x, _ => by
    simp only [collectHypercube_zero, gmRecAnswerWord_zero, List.headD_cons, flattenAnswer,
      gmRecAnswer]
  | d + 1, x, cts => by
    rw [gmRecAnswerWord_succ, flattenAnswer,
      show List.range L = (List.finRange L).map Fin.val from
        List.ext_getElem (by simp) (by simp), List.flatMap_map]
    congr 1
    funext ℓ
    let chunks : List (List Bool) :=
      collectHypercube s d fun tail => (List.finRange s).map fun j => x (Fin.cons j tail)
    have hchunks_len : chunks.length = s ^ d := length_collectHypercube s d _
    have hchunks_mem : ∀ xs ∈ chunks, xs.length = s := by
      intro xs hxs
      have hlen_mem : xs.length ∈ chunks.map List.length := List.mem_map_of_mem hxs
      rw [collectHypercube_map] at hlen_mem
      simp only [Function.comp_def, List.length_map, List.length_finRange] at hlen_mem
      rw [collectHypercube_const s d s] at hlen_mem
      exact List.eq_of_mem_replicate hlen_mem
    have hslice :
        ((List.range (s ^ d)).map fun t =>
          (gmHomDotNat N (((collectHypercube s (d + 1) x).drop (t * s)).take s)
            (cts.take s)).testBit ℓ.val) =
        collectHypercube s d fun tail =>
          (gmHomDotNat N (List.ofFn fun j : Fin s => x (Fin.cons j tail))
            (cts.take s)).testBit ℓ.val := by
      have htd := take_drop_flatten_of_length s chunks hchunks_mem
      rw [hchunks_len] at htd
      calc ((List.range (s ^ d)).map fun t =>
              (gmHomDotNat N (((collectHypercube s (d + 1) x).drop (t * s)).take s)
                (cts.take s)).testBit ℓ.val)
          = ((List.range (s ^ d)).map fun t => (chunks.flatten.drop (t * s)).take s).map
              (fun chunk => (gmHomDotNat N chunk (cts.take s)).testBit ℓ.val) := by
                rw [collectHypercube_succ, List.map_map]; rfl
        _ = chunks.map (fun chunk => (gmHomDotNat N chunk (cts.take s)).testBit ℓ.val) := by
              rw [htd]
        _ = collectHypercube s d fun tail =>
              (gmHomDotNat N (List.ofFn fun j : Fin s => x (Fin.cons j tail))
                (cts.take s)).testBit ℓ.val := by
              rw [collectHypercube_map]
              simp only [Function.comp_def, List.ofFn_eq_map]
    rw [hslice, gmRecAnswerWord_collectHypercube N L s d]
    congr 1
    funext g
    simp only [gmRecAnswer, Fin.cons_zero, Fin.tail_cons, Fin.val_zero, zero_mul, List.drop_zero]
    congr 1
    funext m
    simp only [Fin.tail, Fin.val_succ, List.drop_drop, Nat.succ_mul, Nat.add_comm]

/-- Hoisted single-pass recursive server answer over a hypercube database `x : (Fin d → Fin s) →
Bool` and flat ciphertext list `cts`: flattens `x` once into little-endian order and delegates to
`gmRecAnswerWord`. -/
def gmRecAnswerHypercube (N L s : ℕ) (d : ℕ) (x : (Fin d → Fin s) → Bool) (cts : List ℕ) :
    List Bool :=
  gmRecAnswerWord N L s d (collectHypercube s d x) cts

/-- `gmRecAnswerHypercube` agrees with `flattenAnswer L d (gmRecAnswer ...)`. -/
theorem gmRecAnswerHypercube_eq_flattenAnswer (N L s : ℕ) (d : ℕ)
    (x : (Fin d → Fin s) → Bool) (cts : List ℕ) :
    gmRecAnswerHypercube N L s d x cts =
      flattenAnswer L d (gmRecAnswer N L s d x fun m => (cts.drop (m.val * s)).take s) :=
  gmRecAnswerWord_collectHypercube N L s d x cts

/-- Fixed-shape `d`-dimensional recursive single-server cPIR over an `s ^ d`-bit hypercube database
`x : (Fin d → Fin s) → Bool` (step toward [KushilevitzOstrovsky1997], Section 3.2, tracked under
#12909; fixed dimensions outside `n`, no bundled honest-party efficiency certificates),
parameterized by a Goldwasser–Micali key generator `keyGen`.
- `query n idx`: sample `(pk, sk) ← keyGen n`, encrypt `multiOneHotBits idx` (length `d * s`) via
  `GoldwasserMicali.encryptWord`, and return `(sk, encProd encBits encBits (pk, ct))`.
- `answer _ x q`: extract modulus `N`, set `L := N.size`, and run the hoisted single-pass
  `gmRecAnswerHypercube N L s d` (equal to `flattenAnswer L d (gmRecAnswer ...)`).
- `reconstruct _ _ sk ans`: extract `(p, q)` from `sk`, set `L := (p * q).size`, unflatten `ans`,
  and run `gmRecReconstruct p q L d`. -/
@[expose] noncomputable def gmRecursiveCPIR
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (d s : ℕ) :
    SingleServerCPIR (Fin d → Fin s) Bool where
  query n idx := do
    let keys ← keyGen n
    let ct ← GoldwasserMicali.encryptWord n keys.1 (multiOneHotBits idx)
    return (keys.2, encProd encBits encBits (keys.1, ct))
  answer _ x q :=
    let N := ofBits (undelimit (undelimit q))
    let L := N.size
    let cts := (frames (dropDelimited q)).map ofBits
    gmRecAnswerHypercube N L s d x cts
  reconstruct _ _ sk ans :=
    let p := ofBits (undelimit sk)
    let q := ofBits (dropDelimited sk)
    let L := (p * q).size
    gmRecReconstruct p q L d (unflattenAnswer L d ans)

/-- Unfolding equation for `gmRecursiveCPIR.answer`: equals `flattenAnswer L d (gmRecAnswer ...)`
while executing via the hoisted single-pass `gmRecAnswerHypercube`. -/
theorem gmRecursiveCPIR_answer_eq (keyGen : ℕ → ProbComp (List Bool × List Bool)) (d s n : ℕ)
    (x : (Fin d → Fin s) → Bool) (q : List Bool) :
    (gmRecursiveCPIR keyGen d s).answer n x q =
      let N := ofBits (undelimit (undelimit q))
      let L := N.size
      let cts := (frames (dropDelimited q)).map ofBits
      flattenAnswer L d (gmRecAnswer N L s d x fun m => (cts.drop (m.val * s)).take s) :=
  gmRecAnswerHypercube_eq_flattenAnswer _ _ _ d x _

/-- Explicit wire-length bound for `gmRecursiveCPIR` with prime bit-length cap `B`:
`(12 * B + 3) + d * s * (4 * B + 1) + (2 * B) ^ d` bits (framed public key, `d * s` upload
ciphertexts, and `(2 * B) ^ d` raw download bits). -/
@[expose] def gmRecursiveWireBound (d s B : ℕ) : ℕ :=
  (12 * B + 3) + d * s * (4 * B + 1) + (2 * B) ^ d

private theorem gmRecursiveCPIR_reconstruct_answer_of_keyDesc
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (d s n : ℕ)
    (x : (Fin d → Fin s) → Bool) (idx : Fin d → Fin s) (k : GoldwasserMicali.KeyDesc)
    {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encProd encNat encNat (k.modulus, k.z))
        (multiOneHotBits idx))).support) :
    (gmRecursiveCPIR keyGen d s).reconstruct n idx (encProd encNat encNat (k.p, k.q))
      ((gmRecursiveCPIR keyGen d s).answer n x
        (encProd encBits encBits (encProd encNat encNat (k.modulus, k.z), ct))) = x idx := by
  obtain ⟨ctList, rfl, hfor⟩ := support_encryptWord_spec k.validPublicKey hct
  let cts : List ℕ := (frames (encList encBits ctList)).map ofBits
  have hmul (m : Fin d) : m.val * s + s ≤ d * s := by
    simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right s m.isLt
  rw [gmRecursiveCPIR_answer_eq]
  dsimp only [gmRecursiveCPIR]
  rw [undelimit_encProd, ofBits_encNat, dropDelimited_encProd, ofBits_encNat,
    undelimit_encProd, encBits_apply, undelimit_encProd, ofBits_encNat,
    dropDelimited_encProd, encBits_apply]
  change gmRecReconstruct k.p k.q k.modulus.size d
    (unflattenAnswer k.modulus.size d (flattenAnswer k.modulus.size d _)) = x idx
  rw [unflattenAnswer_flattenAnswer]
  refine gmRecReconstruct_gmRecAnswer k (le_of_lt (Nat.size_le.mp le_rfl)) d x
    (fun m => (cts.drop (m.val * s)).take s) idx (fun m => ?_) fun m j hj => ?_
  · have := hmul m
    have hcts : cts.length = d * s := by simpa [cts, frames_encList] using hfor.length_eq.symm
    simp only [List.length_take, List.length_drop, hcts]
    omega
  · have hpos : m.val * s + j < (multiOneHotBits idx).length :=
      (Nat.add_lt_add_left hj _).trans_le ((hmul m).trans_eq (length_multiOneHotBits idx).symm)
    obtain ⟨r, hr, hct_pos⟩ := (List.forall₂_iff_get.mp hfor).2 (m.val * s + j) hpos
      (hfor.length_eq ▸ hpos)
    simp only [List.get_eq_getElem] at hct_pos
    exact ⟨r, hr, by
      rw [← show (multiOneHotBits idx)[m.val * s + j]'hpos =
          (oneHotBits s (idx m))[j]'(by simp [hj]) by
        simp [getElem_multiOneHotBits idx m ⟨j, hj⟩ hpos, getElem_oneHotBits, Fin.ext_iff]]
      simp [cts, frames_encList, hct_pos]⟩

/-- **Perfect correctness of `gmRecursiveCPIR` under `GoldwasserMicali.keyGen`**. -/
theorem isCorrect_gmRecursiveCPIR_keyGen (gen : ℕ → ProbComp GoldwasserMicali.KeyDesc)
    (d s : ℕ) :
    (gmRecursiveCPIR (GoldwasserMicali.keyGen gen) d s).IsCorrect :=
  eval_run_eq_pure_of_keyGen (fun _ _ => rfl) fun n x idx k _ hct =>
    gmRecursiveCPIR_reconstruct_answer_of_keyDesc _ d s n x idx k hct

/-- **Perfect correctness of `gmRecursiveCPIR` under `GoldwasserMicali.blumKeyGen`** whenever
`gen` draws Blum moduli. -/
theorem isCorrect_gmRecursiveCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q) (d s : ℕ) :
    (gmRecursiveCPIR (GoldwasserMicali.blumKeyGen gen) d s).IsCorrect :=
  eval_run_eq_pure_of_blumKeyGen hblum (fun _ _ => rfl) fun n x idx k _ hct =>
    gmRecursiveCPIR_reconstruct_answer_of_keyDesc _ d s n x idx k hct

/-- **`1 / 2 ^ n`-statistical correctness of `gmRecursiveCPIR` under
`GoldwasserMicali.textbookKeyGen`** (no Blum restriction required). -/
theorem isStatCorrect_gmRecursiveCPIR_textbook (gen : ℕ → ProbComp ModulusDesc) (d s : ℕ) :
    (gmRecursiveCPIR (GoldwasserMicali.textbookKeyGen gen) d s).IsStatCorrect
      (fun n => 1 / 2 ^ n) :=
  isStatCorrect_of_textbookKeyGen (fun _ _ => rfl) fun n x idx k _ hct =>
    gmRecursiveCPIR_reconstruct_answer_of_keyDesc _ d s n x idx k hct

/-- The server query of `gmRecursiveCPIR` is the public-key ciphertext query on the encrypted
indicator vector. -/
theorem eval_serverQuery_gmRecursiveCPIR
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (d s n : ℕ) (idx : Fin d → Fin s) :
    ProbComp.eval ((gmRecursiveCPIR keyGen d s).serverQuery n idx) =
      ProbComp.eval (pkCiphertextQuery keyGen GoldwasserMicali.encryptWord n
        (multiOneHotBits idx)) := by
  simp [SingleServerCPIR.serverQuery_eq, gmRecursiveCPIR, pkCiphertextQuery_eq, pmf_norm]

/-- Fixed-shape adaptive chosen-index computational privacy step toward #12909 for
`gmRecursiveCPIR` under `blumKeyGen` (after [KushilevitzOstrovsky1997], Section 3.2; parameterized
by a modulus generator `gen` under `QuadraticResiduosityHard` with no prime-size bounds,
#5293 §3 / #5578; no honest-party efficiency certificate). -/
theorem isChosenIndexPrivate_gmRecursiveCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (d s : ℕ)
    (encIdx : (Fin d → Fin s) ↪ List Bool) :
    (gmRecursiveCPIR (GoldwasserMicali.blumKeyGen gen) d s).IsChosenIndexPrivate encIdx :=
  indcpaOn_chosenIndexPrivate_of_finite encIdx
    (GoldwasserMicali.indcpaOn_validBoundedWords_blumGoldwasserMicali hblum hQR
      (.const (d * s)))
    (fun _ _ _ _ => by simp [Encryption.validBoundedWords])
    (eval_serverQuery_gmRecursiveCPIR (GoldwasserMicali.blumKeyGen gen) d s)

/-- Fixed-shape adaptive chosen-index computational privacy step toward #12909 for
`gmRecursiveCPIR` under `textbookKeyGen` (after [KushilevitzOstrovsky1997], Section 3.2;
parameterized by a modulus generator `gen` under `QuadraticResiduosityHard` with no Blum
restriction or prime-size bounds, #5293 §3 / #5578; no honest-party efficiency certificate).
-/
theorem isChosenIndexPrivate_gmRecursiveCPIR_textbook {gen : ℕ → ProbComp ModulusDesc}
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (d s : ℕ)
    (encIdx : (Fin d → Fin s) ↪ List Bool) :
    (gmRecursiveCPIR (GoldwasserMicali.textbookKeyGen gen) d s).IsChosenIndexPrivate encIdx :=
  indcpaOn_chosenIndexPrivate_of_finite encIdx
    (GoldwasserMicali.indcpaOn_validBoundedWords_textbookGoldwasserMicali hQR
      (.const (d * s)))
    (fun _ _ _ _ => by simp [Encryption.validBoundedWords])
    (eval_serverQuery_gmRecursiveCPIR (GoldwasserMicali.textbookKeyGen gen) d s)

private theorem gmRecursiveCPIR_wire_le_of_pk
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (d s n B N z : ℕ)
    (hN_lt : N < 2 ^ (2 * B))
    (hvalid : GoldwasserMicali.validPublicKey (encProd encNat encNat (N, z)) = true)
    (x : (Fin d → Fin s) → Bool) (idx : Fin d → Fin s) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encProd encNat encNat (N, z))
        (multiOneHotBits idx))).support) :
    let q := encProd encBits encBits (encProd encNat encNat (N, z), ct)
    q.length + ((gmRecursiveCPIR keyGen d s).answer n x q).length ≤ gmRecursiveWireBound d s B := by
  have hvalid' := decide_eq_true_eq.mp (GoldwasserMicali.validPublicKey_encProd N z ▸ hvalid)
  have hpk_len : (encProd encNat encNat (N, z)).length ≤ 6 * B + 1 := by
    rw [length_encProd]
    dsimp only
    have hN_len := length_encNat_le_of_lt_two_pow hN_lt
    have hz_len := length_encNat_le_of_lt_two_pow (lt_trans hvalid'.2.1 hN_lt)
    omega
  have hct_len : ct.length ≤ d * s * (4 * B + 1) :=
    length_multiOneHotBits idx ▸ length_encryptWord_le hN_lt hvalid hct
  have hans_len :
      ((gmRecursiveCPIR keyGen d s).answer n x
        (encProd encBits encBits (encProd encNat encNat (N, z), ct))).length ≤ (2 * B) ^ d := by
    rw [gmRecursiveCPIR_answer_eq]
    simpa only [undelimit_encProd, encBits_apply, ofBits_encNat,
      length_flattenAnswer] using Nat.pow_le_pow_left (Nat.size_le.mpr hN_lt) d
  dsimp only
  rw [length_encProd, encBits_apply, encBits_apply, gmRecursiveWireBound]
  dsimp only
  omega

private theorem gmRecursiveCPIR_wire_le_nil
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (d s n B : ℕ)
    (x : (Fin d → Fin s) → Bool) (idx : Fin d → Fin s) :
    let q := encProd encBits encBits
      ([], encList encBits (List.replicate (multiOneHotBits idx).length []))
    q.length + ((gmRecursiveCPIR keyGen d s).answer n x q).length ≤
      gmRecursiveWireBound d s B := by
  have hct_len : (encList encBits (List.replicate (multiOneHotBits idx).length [])).length ≤
      d * s := by
    simp [length_multiOneHotBits]
  have hans_len :
      ((gmRecursiveCPIR keyGen d s).answer n x
        (encProd encBits encBits
          ([], encList encBits (List.replicate (multiOneHotBits idx).length [])))).length ≤
        (2 * B) ^ d := by
    have hzero : ofBits (undelimit []) = 0 := rfl
    rw [gmRecursiveCPIR_answer_eq]
    simpa only [undelimit_encProd, encBits_apply, hzero, Nat.size_zero,
      length_flattenAnswer] using Nat.pow_le_pow_left (Nat.zero_le (2 * B)) d
  dsimp only
  rw [length_encProd, encBits_apply, encBits_apply, List.length_nil, gmRecursiveWireBound]
  nlinarith

/-- **Explicit wire-length communication bound for `gmRecursiveCPIR` under `blumKeyGen`**: when
prime sizes are at most `sizeBound n`, total wire length is at most
`gmRecursiveWireBound d s (sizeBound n) = (12 * B + 3) + d * s * (4 * B + 1) + (2 * B) ^ d`. -/
theorem hasCommBound_gmRecursiveCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (d s : ℕ) :
    (gmRecursiveCPIR (GoldwasserMicali.blumKeyGen gen) d s).HasCommBound
      (fun n => gmRecursiveWireBound d s (sizeBound n)) :=
  hasCommBound_of_blumKeyGen hupper (fun _ _ => rfl) fun n x idx N z _ hlt hv hct =>
    gmRecursiveCPIR_wire_le_of_pk _ d s n (sizeBound n) N z hlt hv x idx hct

/-- **Explicit wire-length communication bound for `gmRecursiveCPIR` under `textbookKeyGen`**:
holds for every supported transcript whenever prime sizes are at most `sizeBound n`. -/
theorem hasCommBound_gmRecursiveCPIR_textbook {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (d s : ℕ) :
    (gmRecursiveCPIR (GoldwasserMicali.textbookKeyGen gen) d s).HasCommBound
      (fun n => gmRecursiveWireBound d s (sizeBound n)) :=
  hasCommBound_of_textbookKeyGen hupper (fun _ _ => rfl)
    (fun n x idx N z _ hlt hv hct =>
      gmRecursiveCPIR_wire_le_of_pk _ d s n (sizeBound n) N z hlt hv x idx hct)
    (fun n x idx _ => gmRecursiveCPIR_wire_le_nil _ d s n (sizeBound n) x idx)

/-- Sublinearity of the `d`-dimensional recursive wire bound: for `d ≥ 2` and
`(12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d < s ^ (d - 1)`, the total wire length
`gmRecursiveWireBound d s B` is strictly less than the hypercube database size `s ^ d`. -/
theorem gmRecursiveWireBound_lt_pow {d s B : ℕ} (hd : 2 ≤ d)
    (hs : (12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d < s ^ (d - 1)) :
    gmRecursiveWireBound d s B < s ^ d := by
  have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_pow (by omega)] at hs
    omega
  rw [show s ^ d = s ^ (d - 1) * s by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
    gmRecursiveWireBound]
  nlinarith [Nat.mul_lt_mul_of_pos_right hs hs_pos, Nat.le_mul_of_pos_right (12 * B + 3) hs_pos,
    Nat.le_mul_of_pos_right ((2 * B) ^ d) hs_pos]

/-- Explicit threshold for sublinear `O(d * B * s)` recursive wire bounds (step toward #12909):
for every `d ≥ 2` and prime bit-length cap `B`, there exists `S₀` such that for all `s ≥ S₀`,
`gmRecursiveWireBound d s B < s ^ d` and `gmRecursiveWireBound d s B ≤ (d * (4 * B + 1) + 1) * s`.
-/
theorem exists_gmRecursiveWireBound_lt {d : ℕ} (hd : 2 ≤ d) (B : ℕ) :
    ∃ S₀ : ℕ, ∀ s ≥ S₀, gmRecursiveWireBound d s B < s ^ d ∧
      gmRecursiveWireBound d s B ≤ (d * (4 * B + 1) + 1) * s :=
  ⟨(12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d + 1, fun s hs =>
    ⟨gmRecursiveWireBound_lt_pow hd (lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) s)), by
      rw [gmRecursiveWireBound]
      nlinarith⟩⟩

/-- Pointwise framed wire-bound comparison against single-server IT-PIR (fixed-shape
`d`-dimensional recursive GM step toward #12909): for `d ≥ 2` and
`(12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d < s ^ (d - 1)`, the wire bound
`gmRecursiveWireBound d s B` is strictly less than `Protocols.PIR.communication S Q A` for every
perfectly correct and perfectly private single-server IT-PIR scheme over `Fin d → Fin s`. -/
theorem gmRecursiveWireBound_lt_itpir_communication {d s B : ℕ} {S R Q A : Type}
    [Fintype S] [Unique S] [Fintype Q] [Fintype A]
    {P : Protocols.PIR.Scheme (Fin d → Fin s) S R Q A}
    (hcorr : P.IsCorrect) (hpriv : P.IsPrivate)
    (hd : 2 ≤ d)
    (hs : (12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d < s ^ (d - 1)) :
    gmRecursiveWireBound d s B < Protocols.PIR.communication S Q A :=
  (gmRecursiveWireBound_lt_pow hd hs).trans_le
    (by simpa [Fintype.card_fin] using P.card_le_communication hcorr hpriv)

end Cslib.Crypto.Protocols.PIR.Computational
