/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BCS.HeapMerkle.ROM
public import CslibFrontier.Crypto.Quantum.QROM.BcsQrom
import CslibFrontier.Crypto.Protocols.BCS.HeapMerkle.QromBase
import CslibFrontier.Foundations.Data.BitString.List
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Adaptive QROM soundness and deterministic-RBR knowledge soundness for unpadded heap-BCS

Proves original explicit-constant adaptive QROM soundness and straight-line (zero-rewinding) online
deterministic-extraction round-by-round QROM knowledge soundness bounds for `heapBcsVerifyFixedLen`
over arbitrary per-round leaf counts `sizes j ≤ 2 ^ d` (no power-of-two requirement), adapting the
fixed-depth `2 ^ d` BCS QROM bounds of [CMS2019] and [Zhandry2019] (locators not verified).

Rather than duplicating the coherent verifier augmentation, this module applies
`Cslib.Crypto.QROM.bcsVerifyAugment` (and `bcsQromExtractorState`) directly to the query-remapped
IOP `heapRemapIOP iop sizes hsz`, which replaces each in-range query `idx` with
`heapPos (sizes j) idx.val` so accumulator slots `0 .. heapDepth (sizes j) idx.val ≤ d` record the
exact unpadded heap authentication path. `heapBcsVerifyFixedLen` and `heapBcsVerifyFromAcc` enforce
the per-round root length `(prf.roots j).length = if sizes j = 0 then 0 else σ` across all `r`
rounds (queried or unqueried), preventing malformed unqueried roots from colliding outside the
finite Fiat-Shamir domain `ι_FS` while admitting `heapMerkleRoot ... 0 ... = []` on empty rounds
`sizes j = 0`.

Inline private examples at the end of the file check non-vacuity (`0 < LHS ≤ RHS < 1`) of
`heapBcs_qrom_soundness` for a two-round IOP with distinct non-power-of-two round sizes `![3, 5]`
(`d = 3`, querying leaf `0` at depth `1` and leaf `3` at depth `3`), non-vacuity of
`heapBcs_qrom_deterministic_rbr_knowledge_soundness` on `x = true` exercising
`heapBcsExtractWitness` (`pAcc = 1`, `0 < pExtractOk`, `pFail ≤ rhs < 1`), rejection of an
unqueried wrong-length root (`sizes = ![1, 1]`), and the empty-round boundary (`sizes = ![1, 0]`).

## Scope

* **Original adaptation:** [CMS2019] and [Zhandry2019] treat fixed-depth `2 ^ d` BCS; the unpadded
  `2 * n` heap-BCS QROM bounds here are original adaptations with explicit constants (exact
  theorem-number and constant correspondence is not verified).
* **Channel schedule:** `TwoChannelQromAlg` fixes a deterministic channel-interleaving schedule
  `sched : List Bool` between the Merkle and Fiat-Shamir oracles; query inputs within each channel
  are arbitrary quantum superpositions and `(stmt, prf)` is fully adaptive (see
  `CslibFrontier.Crypto.Quantum.QROM.BcsQrom`).
* **Knowledge-soundness hypothesis:** `heapBcs_qrom_deterministic_rbr_knowledge_soundness` assumes
  `IOPDeterministicRoundByRoundKnowledgeSoundness`, a strictly stronger deterministic-extraction
  special case than general probabilistic or state-restoration knowledge soundness (which remains
  open in #6042 and #5293).
* **Verifier query budget:** coherent augmentation allocates `K * (d + 1)` Merkle slots (using the
  common ceiling `d` with `sizes j ≤ 2 ^ d`), so the bound depends on `d` rather than the exact
  per-query `heapDepth`.
* **Root-length enforcement and `sizes j = 0` boundary:** `heapBcsVerify` checks opening paths only
  on queried rounds and never inspects `(prf.roots j).length` on unqueried rounds. Moreover,
  `heapMerkleRoot H key 0 leaves` returns `[]` (length `0`) whereas every nonempty round
  (`sizes j > 0`) hashes to a `σ`-bit digest. Accordingly, `heapBcsVerifyFixedLen` and
  `heapBcsVerifyFromAcc` enforce `(prf.roots j).length = if sizes j = 0 then 0 else σ` across all
  `j : Fin r` (matching `bcsVerifyFixedLen` at uniform power-of-two sizes `sizes = fun _ => 2 ^ d`
  via `heapBcsVerifyFixedLen_two_pow_eq`).
* **Finite oracle domains and adversary-independent `hfs_inv`:** `ι_MT` and `ι_FS` are finite
  oracle domains fixed prior to the adversary and equipped with adversary-independent partial
  left-inverse encodings (`hmt_leaf`, `hmt_node`, and `hfs_inv` over all `x : Stmt` and well-formed
  root vectors satisfying `∀ i, (roots i).length = if sizes i = 0 then 0 else σ`, applied only on
  accepting states). When `r ≥ 1`, `hfs_inv` requires `Stmt` to embed into finite `ι_FS`, so `Stmt`
  must be finite in any instantiation with `r ≥ 1`.

## Main definitions

* `heapRemapIOP`: query-offset remapping feeding `bcsVerifyAugment`.
* `heapBcsVerifyFromAcc`: pure-register heap-BCS verifier predicate enforcing per-round root
  lengths and reading slot `i * (d + 1) + heapDepth (sizes j) idx.val`.
* `heapBcsQromExtractorState`: straight-line compressed-oracle extractor state reusing
  `bcsQromExtractorState` on `heapRemapIOP`.

## Main results

* `heapBcsVerifyFromAcc_eq_heapBcsVerifyFixedLen`: exact Boolean agreement with
  `heapBcsVerifyFixedLen`.
* `heapBcsQrom_joint_accept_marginal`: exact joint `(P a ∧ accept)` marginal for any decidable `P`.
* `heapBcs_qrom_soundness`, `heapBcs_qrom_soundness_expanded`: original adaptive QROM soundness
  bounds for `heapBcsVerifyFixedLen` (tight and expanded polynomial forms).
* `heapBcs_qrom_deterministic_rbr_knowledge_soundness`: original deterministic-extraction
  round-by-round specialization of adaptive straight-line online QROM knowledge soundness with
  exact output and acceptance marginals.

## References

* [A. Chiesa, P. Manohar, N. Spooner, *Succinct Arguments in the Quantum Random Oracle
  Model*][CMS2019], TCC 2019 (fixed-depth `2 ^ d` comparator; locator not verified).
* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.BCS.HeapMerkle

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.BCS
open Cslib.Crypto.QROM Turing.MultiTapeTM
open scoped BigOperators

/-! ### Query-remapped coherent augmentation and readout equivalence -/

section HeapAugment

variable {r d σ K : ℕ} {Stmt Wit Sym Chal : Type} {ι_MT ι_FS W : Type*}

private theorem heapDepth_le_of_le_two_pow {n idx d : ℕ} (hi : idx < n) (hn : n ≤ 2 ^ d) :
    heapDepth n idx ≤ d :=
  (heapDepth_le_clog hi).trans ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hn)

/-- Remap each in-range query `(j, idx)` to its level offset `heapPos (sizes j) idx.val` so
`bcsVerifyAugment` computes the exact unpadded heap path in slots `0 .. heapDepth`. -/
@[expose] def heapRemapIOP (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ)
    (hsz : ∀ j, sizes j ≤ 2 ^ d) : PublicCoinIOP r d Stmt Wit Sym Chal where
  proveRound := iop.proveRound
  queries x cs := (iop.queries x cs).map fun (j, idx) =>
    (j, if h : idx.val < sizes j then
      ⟨heapPos (sizes j) idx.val, (heapPos_lt_two_pow _ _).trans_le
        (Nat.pow_le_pow_right (by decide)
          ((heapDepth_le_clog h).trans ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (hsz j))))⟩
    else idx)
  decide := iop.decide

/-- Pure-register heap-BCS verifier predicate enforcing per-round root lengths
`(if sizes j = 0 then 0 else σ)` across all rounds and reading slot
`i * (d + 1) + heapDepth (sizes j) idx` from the `K * (d + 1)` Merkle digest accumulator of
`bcsVerifyAugment` (matching `heapBcsVerifyFixedLen`). -/
@[expose] def heapBcsVerifyFromAcc (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W) (chals_acc : Fin r → Chal)
    (mt_acc : Fin (K * (d + 1)) → BitString σ) : Bool :=
  let qs := iop.queries (stmt a) chals_acc
  let pairs := qs.zip (prf a).openings
  (List.finRange r).all (fun j => ((prf a).roots j).length == if sizes j = 0 then 0 else σ) &&
    ((prf a).openings.length == qs.length &&
      (List.finRange pairs.length).all (fun t =>
        let ((j, idx), o) := pairs[t]
        let dp := heapDepth (sizes j) idx.val
        if hm : t.val * (d + 1) + dp < K * (d + 1) then
          decide (idx.val < sizes j) && o.path.length == dp &&
            o.path.all (fun s => s.length == ((prf a).roots j).length) &&
            List.ofFn (mt_acc ⟨t.val * (d + 1) + dp, hm⟩) == (prf a).roots j
        else false) &&
      iop.decide (stmt a) chals_acc ((prf a).openings.map MerkleOpening.leaf))

/-- Straight-line compressed-oracle extractor state for `heapBcsVerifyFixedLen`, defined as
`bcsQromExtractorState` applied to `heapRemapIOP iop sizes hsz`. -/
@[expose] noncomputable def heapBcsQromExtractorState
    [Fintype ι_MT] [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS]
    [Fintype Chal] [DecidableEq Chal] [AddCommGroup Chal] [Fintype W]
    (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W) (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (sizes : Fin r → ℕ) (hsz : ∀ j, sizes j ≤ 2 ^ d) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) :
    TwoJointState ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W) :=
  bcsQromExtractorState (K := K) x₁₀ x₂₀ w₀ (heapRemapIOP iop sizes hsz)
    encSym stmt prf mtEnc fsEnc A

private theorem remap_zip_getElem? (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ)
    (hsz : ∀ j, sizes j ≤ 2 ^ d) (x : Stmt) (cs : Fin r → Chal) (ops : List (MerkleOpening Sym))
    {i : ℕ} (hi : i < ((iop.queries x cs).zip ops).length)
    {j : Fin r} {idx : Fin (2 ^ d)} {o : MerkleOpening Sym}
    (hp : ((iop.queries x cs).zip ops)[i] = ((j, idx), o)) (hlt : idx.val < sizes j) :
    (((heapRemapIOP iop sizes hsz).queries x cs).zip ops)[i]? =
      some ((j, ⟨heapPos (sizes j) idx.val, (heapPos_lt_two_pow _ _).trans_le
        (Nat.pow_le_pow_right (by decide) (heapDepth_le_of_le_two_pow hlt (hsz j)))⟩), o) := by
  have hi' : i < (((heapRemapIOP iop sizes hsz).queries x cs).zip ops).length := by
    simpa only [heapRemapIOP, List.length_zip, List.length_map] using hi
  rw [List.getElem?_eq_getElem hi', List.getElem_zip]
  rw [List.getElem_zip, Prod.mk.injEq] at hp
  simp only [heapRemapIOP, List.getElem_map, hp.1, hp.2, hlt, ↓reduceDIte]

/-- Exact Boolean agreement between `heapBcsVerifyFromAcc` (on `bcsTrueChals` and `bcsTrueMt` for
`heapRemapIOP`) and `heapBcsVerifyFixedLen`. -/
theorem heapBcsVerifyFromAcc_eq_heapBcsVerifyFixedLen (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (sizes : Fin r → ℕ) (hsz : ∀ j, sizes j ≤ 2 ^ d) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (H₁ : ι_MT → BitString σ) (H₂ : ι_FS → Chal) (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W)
    (hK : (iop.queries (stmt a) (bcsTrueChals stmt prf fsEnc H₂ a)).length ≤ K) :
    heapBcsVerifyFromAcc iop sizes stmt prf a (bcsTrueChals stmt prf fsEnc H₂ a)
        (bcsTrueMt (K := K) (heapRemapIOP iop sizes hsz) encSym stmt prf mtEnc fsEnc H₁ H₂ a) =
      heapBcsVerifyFixedLen iop sizes (fun _ b => List.ofFn (H₁ (mtEnc b))) [] σ encSym
        (chainedFS (H₂ ∘ fsEnc)) (stmt a) (prf a) := by
  unfold heapBcsVerifyFromAcc heapBcsVerifyFixedLen heapBcsVerify bcsTrueChals
  dsimp only
  congr 1
  congr 1
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  set cs := bcsChallenge (chainedFS (H₂ ∘ fsEnc)) (stmt a) (prf a).roots
  set pairs := (iop.queries (stmt a) cs).zip (prf a).openings
  have hleK : pairs.length ≤ K := (List.length_zip ▸ Nat.min_le_left _ _).trans hK
  have hdigOf : ∀ {i : ℕ} (hi : i < pairs.length) {j : Fin r} {idx : Fin (2 ^ d)}
      {val : Sym} {path : List (List Bool)},
      pairs[i] = ((j, idx), ⟨val, path⟩) → ∀ (hlt : idx.val < sizes j),
      let dp := heapDepth (sizes j) idx.val
      List.ofFn (bcsTrueMt (K := K) (heapRemapIOP iop sizes hsz) encSym stmt prf mtEnc fsEnc
          H₁ H₂ a ⟨i * (d + 1) + dp, bcsMtIdx_lt (hi.trans_le hleK)
            (Nat.lt_succ_of_le (heapDepth_le_of_le_two_pow hlt (hsz j)))⟩) =
        List.ofFn (H₁ (mtEnc (merkleInputAt (fun b => List.ofFn (H₁ (mtEnc b)))
          (encSym val) (heapPos (sizes j) idx.val) path dp))) :=
    fun {i} hi {j idx val path} hpair hlt =>
      (bcsMtStepInput_eq_merkleInputAt (K := K) (heapRemapIOP iop sizes hsz) encSym stmt prf a
        (bcsTrueChals stmt prf fsEnc H₂ a) (bcsTrueMt _ encSym stmt prf mtEnc fsEnc H₁ H₂ a)
        (fun b => List.ofFn (H₁ (mtEnc b))) (hi.trans_le hleK)
        (remap_zip_getElem? iop sizes hsz _ _ _ hi hpair hlt)
        (fun _ _ => by rw [bcsTrueMt_apply]) _
        (Nat.lt_succ_of_le (heapDepth_le_of_le_two_pow hlt (hsz j)))).2
  constructor
  · intro hall p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hit := hall ⟨i, hi⟩ (List.mem_finRange _)
    rcases hpair : pairs[i] with ⟨⟨j, idx⟩, ⟨val, path⟩⟩
    simp only [show ((iop.queries (stmt a) cs).zip (prf a).openings)[(⟨i, hi⟩ : Fin _)] =
      ((j, idx), ⟨val, path⟩) from hpair] at hit
    split_ifs at hit with hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hit
    rcases hit with ⟨⟨⟨hlt, hplen⟩, hsibs⟩, hrt⟩
    rw [heapMerkleVerify_eq_true_iff, merkleVerify_eq_true_iff]
    exact ⟨hlt, hplen, heapPos_lt_two_pow _ _, hsibs, by
      rw [merkleRootOfPath_eq_merkleInputAt _ _ _ hplen]
      exact (hdigOf hi hpair hlt).symm.trans hrt⟩
  · intro hall ⟨i, hi⟩ _
    rcases hpair : pairs[i] with ⟨⟨j, idx⟩, ⟨val, path⟩⟩
    have hit := hall _ (hpair ▸ List.getElem_mem hi)
    rw [heapMerkleVerify_eq_true_iff, merkleVerify_eq_true_iff] at hit
    rcases hit with ⟨hlt, hplen, -, hsibs, hrt⟩
    have hm := bcsMtIdx_lt (hi.trans_le hleK)
      (Nat.lt_succ_of_le (heapDepth_le_of_le_two_pow hlt (hsz j)))
    simp only [hm, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
    exact ⟨⟨⟨hlt, hplen⟩, hsibs⟩, by
      rw [← hrt, merkleRootOfPath_eq_merkleInputAt _ _ _ hplen]
      exact hdigOf hi hpair hlt⟩

private theorem heapAug_haccept_iop [Fintype ι_MT]
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ) (hsz : ∀ j, sizes j ≤ 2 ^ d)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (toBits : ι_MT → List Bool) (mtEnc : List Bool → ι_MT)
    (hmt_leaf : ∀ v : Sym, toBits (mtEnc (encSym v)) = encSym v)
    (hmt_node : d ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = σ → l₂.length = σ →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂))
    (hK : ∀ a cs, (iop.queries (stmt a) cs).length ≤ K)
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W) (cs : Fin r → Chal)
    (mt_acc : Fin (K * (d + 1)) → BitString σ) (D_MT : OracleDB ι_MT (BitString σ))
    (hacc : heapBcsVerifyFromAcc iop sizes stmt prf a cs mt_acc = true)
    (hfree : TraceCollisionFree (dbToTrace toBits D_MT))
    (hmt : ∀ m, bcsMtStepActive (heapRemapIOP iop sizes hsz) stmt prf a cs m →
      D_MT (mtEnc (bcsMtStepInput (heapRemapIOP iop sizes hsz) encSym stmt prf a cs mt_acc m)) =
        some (mt_acc m)) :
    iopVerify iop (stmt a) cs
      (heapBcsExtractOracles sizes decSym defaultSym (dbToTrace toBits D_MT) d (prf a).roots) =
        true := by
  let hLoc : List Bool → List Bool := fun b =>
    match D_MT (mtEnc b) with | some y => List.ofFn y | none => []
  simp only [heapBcsVerifyFromAcc, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hacc
  rcases hacc with ⟨_, ⟨hlen, hall⟩, hdecOk⟩
  refine iopVerify_heapBcsExtractOracles_of_openings (H := fun _ => hLoc) (key := [])
    hdec defaultSym hfree hlen (fun j idx ⟨val, path⟩ hmem => ?_) hdecOk
  obtain ⟨i, hi, hpair⟩ := List.mem_iff_getElem.mp hmem
  have hit := hall ⟨i, hi⟩ (List.mem_finRange _)
  simp only [show ((iop.queries (stmt a) cs).zip (prf a).openings)[(⟨i, hi⟩ : Fin _)] =
    ((j, idx), ⟨val, path⟩) from hpair] at hit
  split_ifs at hit with hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hit
  rcases hit with ⟨⟨⟨hlt, hplen⟩, hsibs⟩, hrt⟩
  have hiK : i < K := hi.trans_le ((List.length_zip ▸ Nat.min_le_left _ _).trans (hK a cs))
  have hdp := heapDepth_le_of_le_two_pow hlt (hsz j)
  obtain ⟨hver, hpath⟩ := bcsAug_opening_valid (heapRemapIOP iop sizes hsz) encSym stmt prf toBits
    mtEnc hmt_leaf (fun h0 => hmt_node (Nat.ne_of_gt ((Nat.pos_of_ne_zero h0).trans_le hdp)))
    a cs mt_acc D_MT hmt hiK hdp
    (remap_zip_getElem? iop sizes hsz _ _ _ hi hpair hlt) (heapPos_lt_two_pow _ _) hplen hsibs hrt
  exact ⟨heapMerkleVerify_eq_true_iff.mpr ⟨hlt, hver⟩, hpath⟩

end HeapAugment

/-! ### Adaptive QROM soundness and deterministic-RBR knowledge soundness -/

section HeapQromMain

variable {r d σ K : ℕ} {Stmt Wit Sym Chal : Type} {ι_MT ι_FS W : Type*}
variable [Fintype ι_MT] [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS]
variable [Fintype Chal] [AddCommGroup Chal] [Fintype W]

private theorem heap_aug_target_le [DecidableEq Chal]
    (R_FS : QromRange Chal) (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ) (hsz : ∀ j, sizes j ≤ 2 ^ d)
    (encSym : Sym → List Bool) (decSym : List Bool → Sym) (defaultSym : Sym)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (toBits : ι_MT → List Bool) (mtEnc : List Bool → ι_MT)
    (fsDecode : ι_FS → BCSFSQuery Stmt Chal) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    [∀ x pref π, DecidablePred (goodStep x pref π)]
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x pref π, doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref π c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (hinit : ‖A.init‖ ≤ 1)
    (Target : TwoAdvReg ι_MT (BitString σ) ι_FS Chal (BcsAugWork r d σ K ι_MT ι_FS Chal W) ×
      (OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal) → Prop) [DecidablePred Target]
    (hnoWin : ∀ e D_MT D_FS, Target (e, (D_MT, D_FS)) →
      ¬ heapBcsBadDB sizes decSym defaultSym toBits fsDecode doomed goodStep (D_MT, D_FS) →
      (∀ j : Fin r, D_FS (bcsFsQuerySlot stmt prf fsEnc (bcsAugOrig e) (bcsAugChals e) j) =
        some (bcsAugChals e j)) →
      (∀ m : Fin (K * (d + 1)),
        bcsMtStepActive (heapRemapIOP iop sizes hsz) stmt prf (bcsAugOrig e) (bcsAugChals e) m →
        D_MT (mtEnc (bcsMtStepInput (heapRemapIOP iop sizes hsz) encSym stmt prf (bcsAugOrig e)
          (bcsAugChals e) (bcsAugMt e) m)) = some (bcsAugMt e m)) → False) :
    let A_aug := bcsVerifyAugment (K := K) x₁₀ x₂₀ w₀ (heapRemapIOP iop sizes hsz)
      encSym stmt prf mtEnc fsEnc A
    let Q_MT' : ℝ := ((schedCountChan1 A.sched A.sched.length + K * (d + 1) : ℕ) : ℝ)
    let Q_FS' : ℝ := ((schedCountChan2 A.sched A.sched.length + r : ℕ) : ℝ)
    measureProb (compTwoRun A_aug A_aug.sched.length) (univ.filter Target) ≤
      (Q_MT' * Real.sqrt (6 * (3 * Q_MT' + (r : ℝ) * Q_FS') / (2 : ℝ) ^ σ) +
        Q_FS' * Real.sqrt (6 * ε)) ^ 2 +
        2 * (r : ℝ) / (Fintype.card Chal : ℝ) + 2 * ((K * (d + 1) : ℕ) : ℝ) / (2 : ℝ) ^ σ := by
  classical
  intro A_aug Q_MT' Q_FS'
  let iop' := heapRemapIOP iop sizes hsz
  have hinitA : ‖A_aug.init‖ ≤ 1 := by rwa [norm_bcsVerifyAugment_init]
  have hcnt := bcsVerifyAugment_schedCounts (K := K) x₁₀ x₂₀ w₀ iop' encSym stmt prf mtEnc fsEnc A
  have hbad := (norm_projTwoDB_heapBcsBadDB_le R_FS sizes decSym defaultSym toBits fsDecode
    doomed goodStep hε0 hε A_aug A_aug.sched.length).trans
    (mul_le_of_le_one_right (by positivity) hinitA)
  rw [hcnt.1, hcnt.2] at hbad
  exact twoChannel_readout_measureProb_le
    (heapBcsBadDB (σ := σ) sizes decSym defaultSym toBits fsDecode doomed goodStep)
    (fun _ => True)
    (fun e j => bcsFsQuerySlot stmt prf fsEnc (bcsAugOrig e) (bcsAugChals e) j)
    (fun e j => bcsAugChals e j)
    (fun e m => bcsMtStepActive iop' stmt prf (bcsAugOrig e) (bcsAugChals e) m)
    (fun e m => mtEnc (bcsMtStepInput iop' encSym stmt prf (bcsAugOrig e) (bcsAugChals e)
      (bcsAugMt e) m))
    (fun e m => bcsAugMt e m)
    A_aug hinitA A_aug.sched.length hbad
    (fun H₁ H₂ e hnz _ =>
      let hs := bcsVerifyAugment_hsupp K x₁₀ x₂₀ w₀ iop' encSym stmt prf mtEnc fsEnc A H₁ H₂ e hnz
      ⟨hs.1, fun m _ => hs.2 m⟩)
    Target (fun _ _ _ => trivial) hnoWin

/-- Joint output-and-acceptance marginal of `heapBcsQromExtractorState`: for every decidable
predicate `P` on the adversary's output register, measuring `heapBcsQromExtractorState` yields the
exact same joint probability of `P (bcsAugOrig e)` and `heapBcsVerifyFixedLen` acceptance as the
real two-channel QROM game. -/
theorem heapBcsQrom_joint_accept_marginal [DecidableEq Chal]
    (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ) (hsz : ∀ j, sizes j ≤ 2 ^ d)
    (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (hK : ∀ a cs, (iop.queries (stmt a) cs).length ≤ K)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W)
    (P : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Prop) [DecidablePred P] :
    measureProb (heapBcsQromExtractorState (K := K) x₁₀ x₂₀ w₀ iop sizes hsz encSym stmt prf
        mtEnc fsEnc A)
      (univ.filter fun p => P (bcsAugOrig p.1) ∧
        heapBcsVerifyFromAcc iop sizes stmt prf (bcsAugOrig p.1) (bcsAugChals p.1)
          (bcsAugMt p.1) = true) =
      𝔼 H : (ι_MT → BitString σ) × (ι_FS → Chal),
        measureProb (A.runAt H.1 H.2 A.sched.length)
          (univ.filter fun a => P a ∧
            heapBcsVerifyFixedLen iop sizes (fun _ b => List.ofFn (H.1 (mtEnc b))) [] σ encSym
              (chainedFS (H.2 ∘ fsEnc)) (stmt a) (prf a) = true) := by
  let iop' := heapRemapIOP iop sizes hsz
  let A_aug := bcsVerifyAugment (K := K) x₁₀ x₂₀ w₀ iop' encSym stmt prf mtEnc fsEnc A
  have hm := measureProb_compTwoRun_adv_eq_expect A_aug A_aug.sched.length (fun e =>
    P (bcsAugOrig e) ∧ heapBcsVerifyFromAcc iop sizes stmt prf (bcsAugOrig e) (bcsAugChals e)
      (bcsAugMt e) = true)
  rw [heapBcsQromExtractorState, bcsQromExtractorState]
  refine hm.trans (Finset.expect_congr rfl fun H _ => ?_)
  rw [bcsVerifyAugment_runAt_eq]
  refine (measureProb_pushState
    (bcsFinalEmbed_injective (K := K) x₁₀ x₂₀ w₀ iop' encSym stmt prf mtEnc fsEnc H.1 H.2)
    (A.runAt H.1 H.2 A.sched.length) _).trans (congrArg _ (Finset.ext fun a => ?_))
  simp only [mem_filter, mem_univ, true_and]
  exact and_congr_right fun _ => by
    change heapBcsVerifyFromAcc iop sizes stmt prf a (bcsTrueChals stmt prf fsEnc H.2 a)
      (bcsTrueMt (K := K) iop' encSym stmt prf mtEnc fsEnc H.1 H.2 a) = true ↔ _
    rw [heapBcsVerifyFromAcc_eq_heapBcsVerifyFixedLen iop sizes hsz encSym stmt prf mtEnc fsEnc
      H.1 H.2 a (hK a _)]

/-- Original explicit-constant adaptive QROM soundness bound (tight form) for
`heapBcsVerifyFixedLen` over arbitrary per-round heap sizes `sizes j ≤ 2 ^ d` (no power-of-two
requirement), adapting [CMS2019] (locator not verified) from `IOPRoundByRoundSoundness` for
sub-normalized two-channel adversaries (`‖A.init‖ ≤ 1`) with a fixed deterministic channel
schedule. Uses an adversary-independent `hfs_inv` over well-formed root lengths
`if sizes i = 0 then 0 else σ`. -/
theorem heapBcs_qrom_soundness (R_FS : QromRange Chal)
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} (sizes : Fin r → ℕ) (hsz : ∀ j, sizes j ≤ 2 ^ d)
    {lang : Set Stmt} [DecidablePred (· ∈ lang)]
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    [∀ x pref π, DecidablePred (goodStep x pref π)]
    (hrbr : IOPRoundByRoundSoundness iop lang doomed goodStep) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x ∉ lang, ∀ (pref : List (OracleTable d Sym × Chal)) (π : OracleTable d Sym),
      doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref π c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    (encSym : Sym → List Bool) (decSym : List Bool → Sym)
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (toBits : ι_MT → List Bool) (mtEnc : List Bool → ι_MT)
    (fsDecode : ι_FS → BCSFSQuery Stmt Chal) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (hfs_inv : ∀ (x : Stmt) (roots : Fin r → List Bool) (j : Fin r) (cs : Fin r → Chal),
      (∀ i, (roots i).length = if sizes i = 0 then 0 else σ) →
      fsDecode (fsEnc (x, rootPrefix roots j, List.ofFn (prefixChallenges cs j))) =
        (x, rootPrefix roots j, List.ofFn (prefixChallenges cs j)))
    (hmt_leaf : ∀ v : Sym, toBits (mtEnc (encSym v)) = encSym v)
    (hmt_node : d ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = σ → l₂.length = σ →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂))
    (hK : ∀ a cs, (iop.queries (stmt a) cs).length ≤ K)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (hinit : ‖A.init‖ ≤ 1) :
    let Q_MT' : ℝ := ((schedCountChan1 A.sched A.sched.length + K * (d + 1) : ℕ) : ℝ)
    let Q_FS' : ℝ := ((schedCountChan2 A.sched A.sched.length + r : ℕ) : ℝ)
    (𝔼 H : (ι_MT → BitString σ) × (ι_FS → Chal),
      measureProb (A.runAt H.1 H.2 A.sched.length)
        (univ.filter fun a => stmt a ∉ lang ∧
          heapBcsVerifyFixedLen iop sizes (fun _ b => List.ofFn (H.1 (mtEnc b))) [] σ encSym
            (chainedFS (H.2 ∘ fsEnc)) (stmt a) (prf a) = true)) ≤
      (Q_MT' * Real.sqrt (6 * (3 * Q_MT' + (r : ℝ) * Q_FS') / (2 : ℝ) ^ σ) +
        Q_FS' * Real.sqrt (6 * ε)) ^ 2 +
        2 * (r : ℝ) / (Fintype.card Chal : ℝ) + 2 * ((K * (d + 1) : ℕ) : ℝ) / (2 : ℝ) ^ σ := by
  classical
  by_cases hne : Nonempty (TwoAdvReg ι_MT (BitString σ) ι_FS Chal W)
  · obtain ⟨⟨⟨x₁₀, _⟩, ⟨x₂₀, _⟩, w₀⟩⟩ := hne
    dsimp only
    refine le_trans (le_of_eq ?_) (heap_aug_target_le R_FS x₁₀ x₂₀ w₀ iop sizes hsz encSym decSym
      defaultSym stmt prf toBits mtEnc fsDecode fsEnc
      (doomed := fun x pref => x ∉ lang ∧ doomed x pref) (goodStep := goodStep)
      hε0 (fun x pref π h => hε x h.1 pref π h.2) A hinit
      (fun p => stmt (bcsAugOrig p.1) ∉ lang ∧
        heapBcsVerifyFromAcc iop sizes stmt prf (bcsAugOrig p.1) (bcsAugChals p.1)
          (bcsAugMt p.1) = true)
      fun e D_MT D_FS ⟨hx, hacc⟩ hno hfs hmt => ?_)
    · have hj := heapBcsQrom_joint_accept_marginal (K := K) x₁₀ x₂₀ w₀ iop sizes hsz encSym stmt
        prf mtEnc fsEnc hK A (fun a => stmt a ∉ lang)
      rw [heapBcsQromExtractorState, bcsQromExtractorState] at hj
      exact hj.symm
    · have hrootLen : ∀ i : Fin r,
          ((prf (bcsAugOrig e)).roots i).length = if sizes i = 0 then 0 else σ := by
        simp only [heapBcsVerifyFromAcc, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hacc
        exact fun i => hacc.1 i (List.mem_finRange i)
      have hfree := traceCollisionFree_dbToTrace_of_not_bcsBadColl toBits
        (fun hc => hno (Or.inl hc))
      have hiop := heapAug_haccept_iop iop sizes hsz hdec defaultSym stmt prf toBits mtEnc hmt_leaf
        hmt_node hK (bcsAugOrig e) (bcsAugChals e) (bcsAugMt e) D_MT hacc hfree hmt
      have hdm := heapBcs_doomed_of_not_badDB hno (prf (bcsAugOrig e)).roots (bcsAugChals e)
        (bcsFsQuerySlot stmt prf fsEnc (bcsAugOrig e) (bcsAugChals e)) hfs
        (fun j => hfs_inv (stmt (bcsAugOrig e)) (prf (bcsAugOrig e)).roots j (bcsAugChals e)
          hrootLen)
        ⟨hx, hrbr.init_doomed _ hx⟩
        (fun x' pref π c hd hg => ⟨hd.1, hrbr.step_doomed x' pref π c hd.2 hg⟩)
      exact Bool.false_ne_true ((hrbr.reject_of_doomed _ _ _ hdm.2).symm.trans hiop)
  · rw [not_nonempty_iff] at hne
    have hzero : ∀ H : (ι_MT → BitString σ) × (ι_FS → Chal),
        measureProb (A.runAt H.1 H.2 A.sched.length)
          (univ.filter fun a => stmt a ∉ lang ∧
            heapBcsVerifyFixedLen iop sizes (fun _ b => List.ofFn (H.1 (mtEnc b))) [] σ encSym
              (chainedFS (H.2 ∘ fsEnc)) (stmt a) (prf a) = true) = 0 := fun _ => by
      simp [measureProb, Finset.univ_eq_empty]
    simp only [hzero, Finset.expect_const_zero]
    positivity

/-- Expanded polynomial form of `heapBcs_qrom_soundness` (via `cms_sq_expand`): original
explicit-constant adaptive QROM soundness bound for `heapBcsVerifyFixedLen` over arbitrary
per-round heap sizes `sizes j ≤ 2 ^ d`, adapting [CMS2019] (locator not verified). -/
theorem heapBcs_qrom_soundness_expanded (R_FS : QromRange Chal)
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} (sizes : Fin r → ℕ) (hsz : ∀ j, sizes j ≤ 2 ^ d)
    {lang : Set Stmt} [DecidablePred (· ∈ lang)]
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    [∀ x pref π, DecidablePred (goodStep x pref π)]
    (hrbr : IOPRoundByRoundSoundness iop lang doomed goodStep) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x ∉ lang, ∀ (pref : List (OracleTable d Sym × Chal)) (π : OracleTable d Sym),
      doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref π c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    (encSym : Sym → List Bool) (decSym : List Bool → Sym)
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (toBits : ι_MT → List Bool) (mtEnc : List Bool → ι_MT)
    (fsDecode : ι_FS → BCSFSQuery Stmt Chal) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (hfs_inv : ∀ (x : Stmt) (roots : Fin r → List Bool) (j : Fin r) (cs : Fin r → Chal),
      (∀ i, (roots i).length = if sizes i = 0 then 0 else σ) →
      fsDecode (fsEnc (x, rootPrefix roots j, List.ofFn (prefixChallenges cs j))) =
        (x, rootPrefix roots j, List.ofFn (prefixChallenges cs j)))
    (hmt_leaf : ∀ v : Sym, toBits (mtEnc (encSym v)) = encSym v)
    (hmt_node : d ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = σ → l₂.length = σ →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂))
    (hK : ∀ a cs, (iop.queries (stmt a) cs).length ≤ K)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (hinit : ‖A.init‖ ≤ 1) :
    let Q_MT' : ℝ := ((schedCountChan1 A.sched A.sched.length + K * (d + 1) : ℕ) : ℝ)
    let Q_FS' : ℝ := ((schedCountChan2 A.sched A.sched.length + r : ℕ) : ℝ)
    (𝔼 H : (ι_MT → BitString σ) × (ι_FS → Chal),
      measureProb (A.runAt H.1 H.2 A.sched.length)
        (univ.filter fun a => stmt a ∉ lang ∧
          heapBcsVerifyFixedLen iop sizes (fun _ b => List.ofFn (H.1 (mtEnc b))) [] σ encSym
            (chainedFS (H.2 ∘ fsEnc)) (stmt a) (prf a) = true)) ≤
      12 * Q_FS' ^ 2 * ε + 12 * Q_MT' ^ 2 * (3 * Q_MT' + (r : ℝ) * Q_FS') / (2 : ℝ) ^ σ +
        2 * (r : ℝ) / (Fintype.card Chal : ℝ) + 2 * ((K * (d + 1) : ℕ) : ℝ) / (2 : ℝ) ^ σ := by
  have ht := heapBcs_qrom_soundness (K := K) R_FS sizes hsz hrbr hε0 hε encSym decSym hdec
    defaultSym stmt prf toBits mtEnc fsDecode fsEnc hfs_inv hmt_leaf hmt_node hK A hinit
  dsimp only at ht ⊢
  linarith [cms_sq_expand (σ := σ) (schedCountChan1 A.sched A.sched.length + K * (d + 1))
    (schedCountChan2 A.sched A.sched.length + r) r hε0]

/-- Original deterministic-extraction round-by-round specialization of adaptive straight-line
online QROM knowledge soundness (tight form) for `heapBcsVerifyFixedLen` over arbitrary per-round
heap sizes `sizes j ≤ 2 ^ d` (zero rewinding), adapting [CMS2019] (locator not verified). Assumes
`IOPDeterministicRoundByRoundKnowledgeSoundness` (general probabilistic and state-restoration
knowledge soundness remain open in #6042 and #5293), a fixed deterministic channel schedule, and
an adversary-independent `hfs_inv` over well-formed root lengths `if sizes i = 0 then 0 else σ`,
yielding exact adversary output marginal, exact acceptance marginal, and the tight
extraction-failure bound for `heapBcsExtractWitness`. -/
theorem heapBcs_qrom_deterministic_rbr_knowledge_soundness [DecidableEq Chal]
    (R_FS : QromRange Chal) (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} (sizes : Fin r → ℕ) (hsz : ∀ j, sizes j ≤ 2 ^ d)
    {rel : Stmt → Wit → Prop} [∀ x, DecidablePred (rel x)]
    {iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    [∀ x pref π, DecidablePred (goodStep x pref π)]
    (hks : IOPDeterministicRoundByRoundKnowledgeSoundness iop rel iopExtract doomed goodStep)
    {ε : ℝ}
    (hε : ∀ (x : Stmt) (pref : List (OracleTable d Sym × Chal)) (π : OracleTable d Sym),
      doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref π c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    (encSym : Sym → List Bool) (decSym : List Bool → Sym)
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (toBits : ι_MT → List Bool) (mtEnc : List Bool → ι_MT)
    (fsDecode : ι_FS → BCSFSQuery Stmt Chal) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (hfs_inv : ∀ (x : Stmt) (roots : Fin r → List Bool) (j : Fin r) (cs : Fin r → Chal),
      (∀ i, (roots i).length = if sizes i = 0 then 0 else σ) →
      fsDecode (fsEnc (x, rootPrefix roots j, List.ofFn (prefixChallenges cs j))) =
        (x, rootPrefix roots j, List.ofFn (prefixChallenges cs j)))
    (hmt_leaf : ∀ v : Sym, toBits (mtEnc (encSym v)) = encSym v)
    (hmt_node : d ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = σ → l₂.length = σ →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂))
    (hK : ∀ a cs, (iop.queries (stmt a) cs).length ≤ K)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (hinit : ‖A.init‖ ≤ 1) :
    let ψ_ext := heapBcsQromExtractorState (K := K) x₁₀ x₂₀ w₀ iop sizes hsz encSym stmt prf
      mtEnc fsEnc A
    let Q_MT' : ℝ := ((schedCountChan1 A.sched A.sched.length + K * (d + 1) : ℕ) : ℝ)
    let Q_FS' : ℝ := ((schedCountChan2 A.sched A.sched.length + r : ℕ) : ℝ)
    (∀ (P : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Prop) [DecidablePred P],
      measureProb ψ_ext (univ.filter fun p => P (bcsAugOrig p.1)) =
        𝔼 H : (ι_MT → BitString σ) × (ι_FS → Chal),
          measureProb (A.runAt H.1 H.2 A.sched.length) (univ.filter P)) ∧
    measureProb ψ_ext (univ.filter fun p =>
        heapBcsVerifyFromAcc iop sizes stmt prf (bcsAugOrig p.1) (bcsAugChals p.1)
          (bcsAugMt p.1) = true) =
      (𝔼 H : (ι_MT → BitString σ) × (ι_FS → Chal),
        measureProb (A.runAt H.1 H.2 A.sched.length) (univ.filter fun a =>
          heapBcsVerifyFixedLen iop sizes (fun _ b => List.ofFn (H.1 (mtEnc b))) [] σ encSym
            (chainedFS (H.2 ∘ fsEnc)) (stmt a) (prf a) = true)) ∧
    measureProb ψ_ext (univ.filter (Function.uncurry fun e => Function.uncurry fun D_MT _ =>
        heapBcsVerifyFromAcc iop sizes stmt prf (bcsAugOrig e) (bcsAugChals e)
          (bcsAugMt e) = true ∧
        ¬ rel (stmt (bcsAugOrig e))
          (heapBcsExtractWitness sizes iopExtract decSym defaultSym (dbToTrace toBits D_MT)
            (stmt (bcsAugOrig e)) (prf (bcsAugOrig e)).roots))) ≤
      (Q_MT' * Real.sqrt (6 * (3 * Q_MT' + (r : ℝ) * Q_FS') / (2 : ℝ) ^ σ) +
        Q_FS' * Real.sqrt (6 * ε)) ^ 2 +
        2 * (r : ℝ) / (Fintype.card Chal : ℝ) + 2 * ((K * (d + 1) : ℕ) : ℝ) / (2 : ℝ) ^ σ := by
  have hε0 : 0 ≤ ε := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans
    (hε (stmt ((x₁₀, 0), (x₂₀, 0), w₀)) [] (fun _ => defaultSym) (hks.init_doomed _)))
    (Nat.cast_pos.mpr Fintype.card_pos)
  let iop' := heapRemapIOP iop sizes hsz
  let A_aug := bcsVerifyAugment (K := K) x₁₀ x₂₀ w₀ iop' encSym stmt prf mtEnc fsEnc A
  refine ⟨fun P _ => ?_, ?_, ?_⟩
  · rw [heapBcsQromExtractorState, bcsQromExtractorState]
    refine (measureProb_compTwoRun_adv_eq_expect A_aug A_aug.sched.length
      (fun e => P (bcsAugOrig e))).trans (Finset.expect_congr rfl fun H _ => ?_)
    rw [bcsVerifyAugment_runAt_eq]
    exact measureProb_pushState
      (bcsFinalEmbed_injective (K := K) x₁₀ x₂₀ w₀ iop' encSym stmt prf mtEnc fsEnc H.1 H.2)
      (A.runAt H.1 H.2 A.sched.length) (fun e => P (bcsAugOrig e))
  · simpa only [true_and] using heapBcsQrom_joint_accept_marginal (K := K) x₁₀ x₂₀ w₀ iop sizes hsz
      encSym stmt prf mtEnc fsEnc hK A (fun _ => True)
  · rw [heapBcsQromExtractorState, bcsQromExtractorState]
    exact heap_aug_target_le (K := K) R_FS x₁₀ x₂₀ w₀ iop sizes hsz encSym decSym defaultSym
      stmt prf toBits mtEnc fsDecode fsEnc hε0 hε A hinit
      (Function.uncurry fun e => Function.uncurry fun D_MT _ =>
        heapBcsVerifyFromAcc iop sizes stmt prf (bcsAugOrig e) (bcsAugChals e)
            (bcsAugMt e) = true ∧
          ¬ rel (stmt (bcsAugOrig e))
            (heapBcsExtractWitness sizes iopExtract decSym defaultSym (dbToTrace toBits D_MT)
              (stmt (bcsAugOrig e)) (prf (bcsAugOrig e)).roots))
      fun e D_MT D_FS ⟨hacc, hnrel⟩ hno hfs hmt => by
        have hrootLen : ∀ i : Fin r,
            ((prf (bcsAugOrig e)).roots i).length = if sizes i = 0 then 0 else σ := by
          simp only [heapBcsVerifyFromAcc, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hacc
          exact fun i => hacc.1 i (List.mem_finRange i)
        have hfree := traceCollisionFree_dbToTrace_of_not_bcsBadColl toBits
          (fun hc => hno (Or.inl hc))
        have hiop := heapAug_haccept_iop iop sizes hsz hdec defaultSym stmt prf toBits mtEnc
          hmt_leaf hmt_node hK (bcsAugOrig e) (bcsAugChals e) (bcsAugMt e) D_MT hacc hfree hmt
        have hdm := heapBcs_doomed_of_not_badDB hno (prf (bcsAugOrig e)).roots (bcsAugChals e)
          (bcsFsQuerySlot stmt prf fsEnc (bcsAugOrig e) (bcsAugChals e)) hfs
          (fun j => hfs_inv (stmt (bcsAugOrig e)) (prf (bcsAugOrig e)).roots j (bcsAugChals e)
            hrootLen)
          (hks.init_doomed _) hks.step_doomed
        exact hnrel (hks.extract_of_doomed _ _ _ hdm hiop)

end HeapQromMain

/-! ### Inline non-vacuity witnesses (`r = 2`, `sizes = ![3, 5]`, `d = 3`, `Q_MT = Q_FS = 1`) -/

section NonVacuity

private abbrev HeapWitMT : Type := Bool ⊕ (BitString 16 × BitString 16)
private abbrev HeapWitFS : Type :=
  (Bool × BitString 16) ⊕ (Bool × BitString 16 × BitString 16 × BitString 12)

private def heapWitSizes : Fin 2 → ℕ := ![3, 5]

private theorem heapWit_hsz : ∀ j : Fin 2, heapWitSizes j ≤ 2 ^ 3 := by
  intro j; fin_cases j <;> decide

private def heapWitToBits : HeapWitMT → List Bool
  | .inl b => [b]
  | .inr (x, y) => encProd encBits encBits (List.ofFn x, List.ofFn y)

private theorem heapWitToBits_injective : Function.Injective heapWitToBits := by
  have hlen (x y : BitString 16) :
      (encProd encBits encBits (List.ofFn x, List.ofFn y)).length ≠ 1 := by
    have hge : 16 ≤ (encProd encBits encBits (List.ofFn x, List.ofFn y)).length := by
      simp only [encProd, Function.Embedding.coeFn_mk, encBits, id_eq, List.length_append,
        List.length_ofFn]
      omega
    omega
  intro a b h
  rcases a with b₁ | ⟨x₁, y₁⟩ <;> rcases b with b₂ | ⟨x₂, y₂⟩
  · exact congrArg Sum.inl (List.cons.inj h).1
  · exact absurd (congrArg List.length h).symm (hlen x₂ y₂)
  · exact absurd (congrArg List.length h) (hlen x₁ y₁)
  · obtain ⟨hx, hy⟩ := Prod.mk.inj ((encProd encBits encBits).injective h)
    exact congrArg Sum.inr (Prod.ext
      (by rw [← BitString.ofList_ofFn x₁, hx, BitString.ofList_ofFn])
      (by rw [← BitString.ofList_ofFn y₁, hy, BitString.ofList_ofFn]))

private noncomputable def heapWitMtEnc : List Bool → HeapWitMT :=
  Function.invFun heapWitToBits

private theorem heapWitMtEnc_toBits (z : HeapWitMT) : heapWitMtEnc (heapWitToBits z) = z :=
  Function.leftInverse_invFun heapWitToBits_injective z

private theorem heapWit_hmt_leaf (b : Bool) : heapWitToBits (heapWitMtEnc [b]) = [b] :=
  Function.invFun_eq ⟨.inl b, rfl⟩

private theorem heapWit_hmt_node (_ : (3 : ℕ) ≠ 0) (l₁ l₂ : List Bool)
    (h1 : l₁.length = 16) (h2 : l₂.length = 16) :
    heapWitToBits (heapWitMtEnc (encProd encBits encBits (l₁, l₂))) =
      encProd encBits encBits (l₁, l₂) :=
  Function.invFun_eq ⟨.inr (BitString.ofList 16 l₁, BitString.ofList 16 l₂), by
    simp only [heapWitToBits, BitString.ofFn_ofList h1, BitString.ofFn_ofList h2]⟩

private def heapWitRel (x w : Bool) : Prop := x = true ∧ w = true

private local instance (x : Bool) : DecidablePred (heapWitRel x) :=
  fun w => inferInstanceAs (Decidable (x = true ∧ w = true))

private local instance : DecidablePred (· ∈ ({x : Bool | ∃ w, heapWitRel x w} : Set Bool)) :=
  fun x => inferInstanceAs (Decidable (∃ w, heapWitRel x w))

private def heapWitIopOf (qs : List (Fin 2 × Fin (2 ^ 3))) :
    PublicCoinIOP 2 3 Bool Bool Bool (BitString 12) where
  proveRound _ _ _ _ _ := true
  queries _ _ := qs
  decide x chals ans := (x && ans.headD false) || decide (chals 0 = 0 ∧ chals 1 = 0)

private def heapWitIop : PublicCoinIOP 2 3 Bool Bool Bool (BitString 12) :=
  heapWitIopOf [(0, 0), (1, 3)]

private def heapWitKsIop : PublicCoinIOP 2 3 Bool Bool Bool (BitString 12) :=
  heapWitIopOf [(0, 0)]

private def heapWitExtract (_ : Bool) (oracles : Fin 2 → OracleTable 3 Bool) : Bool :=
  oracles 0 0

private theorem heapWit_rbr_ks_of (qs : List (Fin 2 × Fin (2 ^ 3))) (h0 : qs.head? = some (0, 0)) :
    IOPDeterministicRoundByRoundKnowledgeSoundness (heapWitIopOf qs)
      heapWitRel heapWitExtract
      (fun _ pref => ∀ p ∈ pref, p.2 ≠ 0) (fun _ _ _ c => c ≠ 0) where
  init_doomed _ _ h := by cases h
  step_doomed _ _ _ _ hd hg p hp :=
    (List.mem_append.mp hp).elim (hd p) fun h => (List.mem_singleton.mp h) ▸ hg
  extract_of_doomed _ oracles chals hd hacc := by
    have hc0 : chals 0 ≠ 0 := hd (oracles 0, chals 0) (List.mem_ofFn.mpr ⟨0, rfl⟩)
    rcases qs with _ | ⟨q, rest⟩
    · cases h0
    · cases Option.some.inj h0
      simp only [iopVerify, iopAnswers, heapWitIopOf, List.map_cons, List.headD_cons,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hacc
      exact hacc.elim id fun ⟨h, _⟩ => absurd h hc0

private def heapWitFsDecode : HeapWitFS → BCSFSQuery Bool (BitString 12)
  | .inl (x, r₀) => (x, [List.ofFn r₀], [])
  | .inr (x, r₀, r₁, c₀) => (x, [List.ofFn r₀, List.ofFn r₁], [c₀])

private def heapWitFsEnc : BCSFSQuery Bool (BitString 12) → HeapWitFS
  | (x, [l₀], []) => .inl (x, BitString.ofList 16 l₀)
  | (x, [l₀, l₁], [c₀]) => .inr (x, BitString.ofList 16 l₀, BitString.ofList 16 l₁, c₀)
  | _ => .inl (false, 0)

private theorem heapWit_hfs_inv (x : Bool) (roots : Fin 2 → List Bool)
    (j : Fin 2) (cs : Fin 2 → BitString 12)
    (hroots : ∀ i : Fin 2, (roots i).length = if heapWitSizes i = 0 then 0 else 16) :
    heapWitFsDecode (heapWitFsEnc (x, rootPrefix roots j, List.ofFn (prefixChallenges cs j))) =
      (x, rootPrefix roots j, List.ofFn (prefixChallenges cs j)) := by
  have h0 : (roots 0).length = 16 := hroots 0
  have h1 : (roots 1).length = 16 := hroots 1
  fin_cases j
  · change heapWitFsDecode (heapWitFsEnc (x, [roots 0], [])) = (x, [roots 0], [])
    simp only [heapWitFsEnc, heapWitFsDecode, BitString.ofFn_ofList h0]
  · change heapWitFsDecode (heapWitFsEnc (x, [roots 0, roots 1], [cs 0])) =
      (x, [roots 0, roots 1], [cs 0])
    simp only [heapWitFsEnc, heapWitFsDecode, BitString.ofFn_ofList h0, BitString.ofFn_ofList h1]

private def heapWitPrf :
    TwoAdvReg HeapWitMT (BitString 16) HeapWitFS (BitString 12) Unit → BCSProof 2 Bool
  | ((x₁, _), _, _) =>
      let d0 := List.ofFn (0 : BitString 16)
      { roots := fun j => if j = 0 then d0 else if x₁ = .inl true then [] else d0
        openings := [⟨false, [d0]⟩, ⟨false, [d0, d0, d0]⟩] }

private noncomputable def heapWitAlg :
    TwoChannelQromAlg HeapWitMT (BitString 16) HeapWitFS (BitString 12) Unit where
  sched := [false, true]
  init := ket ((.inl false, 0), (.inl (false, 0), 0), ())
  unitary _ := LinearIsometry.id

private theorem heapWitAlg_runAt_zero :
    heapWitAlg.runAt (fun _ => 0) (fun _ => 0) heapWitAlg.sched.length =
      ket ((Sum.inl false, 0), (Sum.inl (false, 0), 0), ()) := by
  ext ⟨⟨_, _⟩, ⟨_, _⟩, _⟩
  change (advOracleChan2 (fun _ => 0) (advOracleChan1 (fun _ => 0) (ket _))).ofLp _ = _
  simp [advOracleChan2_apply, advOracleChan1_apply]

private theorem heapWit_verify_zero :
    heapBcsVerifyFixedLen heapWitIop heapWitSizes (fun _ _ => List.ofFn (0 : BitString 16)) [] 16
      (fun b => [b]) (chainedFS ((fun _ : HeapWitFS => (0 : BitString 12)) ∘ heapWitFsEnc))
      false (heapWitPrf ((.inl false, 0), (.inl (false, 0), 0), ())) = true := by
  have hch : bcsChallenge (chainedFS ((fun _ : HeapWitFS => (0 : BitString 12)) ∘ heapWitFsEnc))
      false (heapWitPrf ((.inl false, 0), (.inl (false, 0), 0), ())).roots = fun _ => 0 := rfl
  dsimp only [heapBcsVerifyFixedLen, heapBcsVerify]
  rw [hch]
  simp only [heapWitIop, heapWitIopOf, heapWitPrf, heapWitSizes, List.zip_cons_cons,
    List.zip_nil_right, List.all_cons, List.all_nil, List.length_cons, List.length_nil,
    beq_self_eq_true, Bool.and_eq_true, Bool.and_true, true_and, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.val_zero, show (3 : Fin (2 ^ 3)).val = 3 from rfl,
    heapMerkleVerify_eq_true_iff, merkleVerify_eq_true_iff, ↓reduceIte,
    show heapDepth 3 0 = 1 from by decide, show heapPos 3 0 = 1 from by decide,
    show heapDepth 5 3 = 3 from by decide, show heapPos 5 3 = 0 from by decide,
    and_self, decide_true, Bool.or_true, List.all_eq_true, List.mem_finRange, true_implies]
  refine ⟨fun j => by fin_cases j <;> decide,
    ⟨by decide, by decide, fun _ hs => by simp [List.mem_singleton.mp hs], rfl⟩,
    ⟨by decide, by decide, fun _ hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> simp, rfl⟩⟩

private theorem heapWit_card_chal : (Fintype.card (BitString 12) : ℝ) = 4096 := by
  rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat]
  norm_num

private theorem heapWit_escape_le {s : Finset (BitString 12)} (hs : ∀ c, c ∈ s ↔ c = 0) :
    (s.card : ℝ) ≤ ((1 : ℝ) / 4096) * (Fintype.card (BitString 12) : ℝ) := by
  have heq : s = {0} := Finset.ext fun c => by simp only [hs, mem_singleton]
  rw [heq, card_singleton, Nat.cast_one, heapWit_card_chal]
  norm_num

private theorem heapWit_rhs_lt_one :
    (((1 + 2 * (3 + 1) : ℕ) : ℝ) *
        Real.sqrt (6 * (3 * ((1 + 2 * (3 + 1) : ℕ) : ℝ) +
          (2 : ℝ) * ((1 + 2 : ℕ) : ℝ)) / (2 : ℝ) ^ (16 : ℕ)) +
      ((1 + 2 : ℕ) : ℝ) * Real.sqrt (6 * ((1 : ℝ) / 4096))) ^ 2 +
      2 * (2 : ℝ) / 4096 + 2 * ((2 * (3 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (16 : ℕ) < 1 := by
  have hexp := cms_sq_expand (σ := 16) 9 3 2 (ε := 1 / 4096) (by norm_num)
  norm_num at hexp ⊢
  linarith

-- Non-vacuity witness for `heapBcs_qrom_soundness` (`r = 2`, `sizes = ![3, 5]`, `d = 3`,
-- `K = 2`, `σ = 16`, `Q_MT = Q_FS = 1`, `ε = 1 / 4096`) with adversary-independent `hfs_inv` and
-- `heapWitPrf` emitting `roots 1 = []` on an unreachable basis state: mixed depths `1` and `3`,
-- and `0 < LHS ≤ RHS < 1`.
private example :
    let lang : Set Bool := {x | ∃ w, heapWitRel x w}
    let lhs := 𝔼 H : (HeapWitMT → BitString 16) × (HeapWitFS → BitString 12),
      measureProb (heapWitAlg.runAt H.1 H.2 heapWitAlg.sched.length)
        (univ.filter fun a => false ∉ lang ∧
          heapBcsVerifyFixedLen heapWitIop heapWitSizes
            (fun _ b => List.ofFn (H.1 (heapWitMtEnc b))) [] 16 (fun b => [b])
            (chainedFS (H.2 ∘ heapWitFsEnc)) false (heapWitPrf a) = true)
    let rhs :=
      (((1 + 2 * (3 + 1) : ℕ) : ℝ) *
          Real.sqrt (6 * (3 * ((1 + 2 * (3 + 1) : ℕ) : ℝ) +
            (2 : ℝ) * ((1 + 2 : ℕ) : ℝ)) / (2 : ℝ) ^ (16 : ℕ)) +
        ((1 + 2 : ℕ) : ℝ) * Real.sqrt (6 * ((1 : ℝ) / 4096))) ^ 2 +
        2 * (2 : ℝ) / (Fintype.card (BitString 12) : ℝ) +
        2 * ((2 * (3 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (16 : ℕ)
    (heapWitPrf ((.inl true, 0), (.inl (false, 0), 0), ())).roots 1 = [] ∧
      heapDepth 3 0 = 1 ∧ heapDepth 5 3 = 3 ∧ 0 < lhs ∧ lhs ≤ rhs ∧ rhs < 1 := by
  have hnotlang : false ∉ ({x : Bool | ∃ w, heapWitRel x w} : Set Bool) :=
    fun ⟨_, h, _⟩ => Bool.noConfusion h
  have hrbr : IOPRoundByRoundSoundness heapWitIop {x : Bool | ∃ w, heapWitRel x w}
      (fun x pref => x ∉ {x : Bool | ∃ w, heapWitRel x w} ∧ ∀ p ∈ pref, p.2 ≠ 0)
      (fun _ _ _ c => c ≠ 0) :=
    (heapWit_rbr_ks_of [(0, 0), (1, 3)] rfl).toRoundByRoundSoundness
  have hb := heapBcs_qrom_soundness (K := 2) (bitStringQromRange 12) heapWitSizes heapWit_hsz
    hrbr (ε := (1 : ℝ) / 4096) (by norm_num)
    (fun _ _ _ _ _ => heapWit_escape_le fun _ => by
      simp only [mem_filter, mem_univ, true_and, not_not])
    (fun b => [b]) (fun l => l.headD false) (fun _ => rfl) false
    (fun _ => false) heapWitPrf heapWitToBits heapWitMtEnc
    heapWitFsDecode heapWitFsEnc heapWit_hfs_inv heapWit_hmt_leaf heapWit_hmt_node
    (fun _ _ => le_rfl) heapWitAlg (norm_ket _).le
  refine ⟨rfl, by decide, by decide, ?_, ?_, ?_⟩
  · refine Finset.expect_pos' (fun _ _ => measureProb_nonneg _ _)
      ⟨(fun _ => 0, fun _ => 0), @Finset.mem_univ _ _ _, ?_⟩
    dsimp only
    rw [heapWitAlg_runAt_zero, measureProb_ket, ite_eq_left]
    · exact zero_lt_one
    · simp only [mem_filter, mem_univ, true_and]
      exact ⟨hnotlang, heapWit_verify_zero⟩
  · dsimp only at hb ⊢
    simp only [show schedCountChan1 heapWitAlg.sched heapWitAlg.sched.length = 1 from rfl,
      show schedCountChan2 heapWitAlg.sched heapWitAlg.sched.length = 1 from rfl,
      Nat.cast_ofNat] at hb
    exact hb
  · rw [heapWit_card_chal]
    exact heapWit_rhs_lt_one

private def heapWitKsSwapFun :
    TwoAdvReg HeapWitMT (BitString 16) HeapWitFS (BitString 12) (BitString 16) →
      TwoAdvReg HeapWitMT (BitString 16) HeapWitFS (BitString 12) (BitString 16)
  | ((.inl true, y₁), c, w) => ((.inr (0, y₁), w), c, y₁)
  | ((.inr (a, z), y₁), c, w) =>
      if a = 0 ∧ z = w then ((.inl true, w), c, y₁) else ((.inr (a, z), y₁), c, w)
  | s => s

private theorem heapWitKsSwapFun_invol : Function.Involutive heapWitKsSwapFun := fun s => by
  rcases s with ⟨⟨x₁, y₁⟩, c, w⟩
  rcases x₁ with b | ⟨a, z⟩
  · cases b <;> simp [heapWitKsSwapFun]
  · by_cases h : a = 0 ∧ z = w
    · rcases h with ⟨rfl, rfl⟩
      simp [heapWitKsSwapFun]
    · simp [heapWitKsSwapFun, h]

private def heapWitKsSwap :
    Equiv.Perm (TwoAdvReg HeapWitMT (BitString 16) HeapWitFS (BitString 12) (BitString 16)) where
  toFun := heapWitKsSwapFun
  invFun := heapWitKsSwapFun
  left_inv := heapWitKsSwapFun_invol
  right_inv := heapWitKsSwapFun_invol

private noncomputable def heapWitKsAlg :
    TwoChannelQromAlg HeapWitMT (BitString 16) HeapWitFS (BitString 12) (BitString 16) where
  sched := [false, false, true]
  init := ket ((.inl true, 0), (.inl (false, 0), 0), 0)
  unitary
    | 1 => (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ heapWitKsSwap).toLinearIsometry
    | _ => LinearIsometry.id

private def heapWitKsPrf :
    TwoAdvReg HeapWitMT (BitString 16) HeapWitFS (BitString 12) (BitString 16) → BCSProof 2 Bool
  | ((_, y₁), _, _) =>
      let d0 := List.ofFn (0 : BitString 16)
      { roots := ![List.ofFn y₁, d0], openings := [⟨true, [d0]⟩] }

private theorem heapWitKsAlg_runAt (H₁ : HeapWitMT → BitString 16)
    (H₂ : HeapWitFS → BitString 12) :
    heapWitKsAlg.runAt H₁ H₂ heapWitKsAlg.sched.length =
      ket ((.inr (0, H₁ (.inl true)), H₁ (.inr (0, H₁ (.inl true)))),
        (.inl (false, 0), H₂ (.inl (false, 0))), H₁ (.inl true)) := by
  let c0 : HeapWitFS := .inl (false, 0)
  let x1 : HeapWitMT := .inr (0, H₁ (.inl true))
  have hstep1 :
      advOracleChan1 H₁ (ket (((.inl true : HeapWitMT), (0 : BitString 16)),
          (c0, (0 : BitString 12)), (0 : BitString 16))) =
        ket (((.inl true : HeapWitMT), H₁ (.inl true)), (c0, 0), 0) := by
    ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, w⟩
    simp only [advOracleChan1_apply, ket_apply, Prod.mk.injEq, sub_eq_zero]
    split_ifs with h1 h2 <;> simp_all
  have hswap :
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ heapWitKsSwap).toLinearIsometry
          (ket (((.inl true : HeapWitMT), H₁ (.inl true)), (c0, 0), 0)) =
        ket ((x1, 0), (c0, 0), H₁ (.inl true)) := by
    ext s
    change (ket _).ofLp (heapWitKsSwapFun s) = _
    rw [ket_apply, ket_apply]
    have hiff : heapWitKsSwapFun s = (((.inl true : HeapWitMT), H₁ (.inl true)), (c0, 0), 0) ↔
        s = ((x1, 0), (c0, 0), H₁ (.inl true)) :=
      ⟨fun h => (heapWitKsSwapFun_invol s).symm.trans (by
          rw [h]
          rfl),
       fun h => by
         rw [h]
         simp [heapWitKsSwapFun, x1]⟩
    simp only [hiff]
    rfl
  have hstep2 :
      advOracleChan1 H₁ (ket ((x1, (0 : BitString 16)), (c0, (0 : BitString 12)), H₁ (.inl true))) =
        ket ((x1, H₁ x1), (c0, 0), H₁ (.inl true)) := by
    ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, w⟩
    simp only [advOracleChan1_apply, ket_apply, Prod.mk.injEq, sub_eq_zero]
    split_ifs with h1 h2 <;> simp_all
  have hstep3 :
      advOracleChan2 H₂ (ket ((x1, H₁ x1), (c0, (0 : BitString 12)), H₁ (.inl true))) =
        ket ((x1, H₁ x1), (c0, H₂ c0), H₁ (.inl true)) := by
    ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, w⟩
    simp only [advOracleChan2_apply, ket_apply, Prod.mk.injEq, sub_eq_zero]
    split_ifs with h1 h2 <;> simp_all
  change advOracleChan2 H₂ (advOracleChan1 H₁
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ heapWitKsSwap).toLinearIsometry
      (advOracleChan1 H₁ (ket (((.inl true : HeapWitMT), (0 : BitString 16)),
        (c0, (0 : BitString 12)), (0 : BitString 16)))))) = _
  rw [hstep1, hswap, hstep2, hstep3]

private theorem heapWitKs_verify_true (H₁ : HeapWitMT → BitString 16)
    (H₂ : HeapWitFS → BitString 12) :
    heapBcsVerifyFixedLen heapWitKsIop heapWitSizes
      (fun _ b => List.ofFn (H₁ (heapWitMtEnc b))) [] 16 (fun b => [b])
      (chainedFS (H₂ ∘ heapWitFsEnc)) true
      (heapWitKsPrf ((.inr (0, H₁ (.inl true)), H₁ (.inr (0, H₁ (.inl true)))),
        (.inl (false, 0), H₂ (.inl (false, 0))), H₁ (.inl true))) = true := by
  have hleaf : heapWitMtEnc [true] = .inl true := heapWitMtEnc_toBits (.inl true)
  have hnode : heapWitMtEnc (encProd encBits encBits
      (List.ofFn (0 : BitString 16), List.ofFn (H₁ (.inl true)))) = .inr (0, H₁ (.inl true)) :=
    heapWitMtEnc_toBits (.inr (0, H₁ (.inl true)))
  simp only [heapBcsVerifyFixedLen, heapBcsVerify, heapWitKsIop, heapWitIopOf, heapWitKsPrf,
    heapWitSizes, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    List.length_cons, List.length_nil, beq_self_eq_true, Bool.and_eq_true, Bool.and_true,
    true_and, Matrix.cons_val_zero, Fin.val_zero, List.map_cons, List.map_nil, List.headD_cons,
    Bool.true_or, heapMerkleVerify_eq_true_iff, merkleVerify_eq_true_iff,
    show heapDepth 3 0 = 1 from by decide, show heapPos 3 0 = 1 from by decide,
    List.all_eq_true, List.mem_finRange, true_implies]
  refine ⟨fun j => by fin_cases j <;> simp, by decide, by decide,
    fun _ hs => by simp [List.mem_singleton.mp hs], ?_⟩
  simp only [merkleRootOfPath, merkleInputs, List.foldl_cons, List.foldl_nil, merkleInputsStep,
    List.headD_cons, show ¬ (1 % 2 = 0) from by decide, ↓reduceIte, hleaf, hnode]

private theorem heapWitKs_rhs_lt_one :
    (((2 + 1 * (3 + 1) : ℕ) : ℝ) *
        Real.sqrt (6 * (3 * ((2 + 1 * (3 + 1) : ℕ) : ℝ) +
          (2 : ℝ) * ((1 + 2 : ℕ) : ℝ)) / (2 : ℝ) ^ (16 : ℕ)) +
      ((1 + 2 : ℕ) : ℝ) * Real.sqrt (6 * ((1 : ℝ) / 4096))) ^ 2 +
      2 * (2 : ℝ) / 4096 + 2 * ((1 * (3 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (16 : ℕ) < 1 := by
  have hexp := cms_sq_expand (σ := 16) 6 3 2 (ε := 1 / 4096) (by norm_num)
  norm_num at hexp ⊢
  linarith

@[instance_reducible]
private noncomputable def heapWitKsExtFintype :
    Fintype (TwoAdvReg HeapWitMT (BitString 16) HeapWitFS (BitString 12)
        (BcsAugWork 2 3 16 1 HeapWitMT HeapWitFS (BitString 12) (BitString 16)) ×
      (OracleDB HeapWitMT (BitString 16) × OracleDB HeapWitFS (BitString 12))) :=
  @instFintypeProd _ _
    (@instFintypeProd _ _ inferInstance (@instFintypeProd _ _ inferInstance
      (inferInstanceAs (Fintype (BitString 16 ×
        TwoAdvReg HeapWitMT (BitString 16) HeapWitFS (BitString 12) (BitString 16) ×
        (Fin 2 → BitString 12) × (Fin (1 * (3 + 1)) → BitString 16))))))
    (@instFintypeProd _ _ Pi.instFintype Pi.instFintype)

attribute [local instance] heapWitKsExtFintype

-- Non-vacuity witness for `heapBcs_qrom_deterministic_rbr_knowledge_soundness` on the valid
-- statement `x = true` (`r = 2`, `sizes = ![3, 5]`, `d = 3`, `K = 1`, `σ = 16`, `Q_MT = 2`,
-- `Q_FS = 1`): genuinely exercises `heapBcsExtractWitness` with `pAcc = 1`, `0 < pExtractOk`,
-- `pFail ≤ rhs < 1`.
open Classical in
private example :
    let ψ_ext := heapBcsQromExtractorState (K := 1) (Sum.inl false : HeapWitMT)
      (Sum.inl (false, 0) : HeapWitFS) (0 : BitString 16) heapWitKsIop heapWitSizes heapWit_hsz
      (fun b => [b]) (fun _ => true) heapWitKsPrf heapWitMtEnc heapWitFsEnc heapWitKsAlg
    let pAcc := measureProb ψ_ext (univ.filter fun p =>
      heapBcsVerifyFromAcc heapWitKsIop heapWitSizes (fun _ => true) heapWitKsPrf
        (bcsAugOrig p.1) (bcsAugChals p.1) (bcsAugMt p.1) = true)
    let pExtractOk := measureProb ψ_ext (univ.filter (Function.uncurry fun e =>
      Function.uncurry fun D_MT _ =>
        heapBcsVerifyFromAcc heapWitKsIop heapWitSizes (fun _ => true) heapWitKsPrf
            (bcsAugOrig e) (bcsAugChals e) (bcsAugMt e) = true ∧
          heapWitRel true
            (heapBcsExtractWitness heapWitSizes heapWitExtract (fun l => l.headD false) false
              (dbToTrace heapWitToBits D_MT) true (heapWitKsPrf (bcsAugOrig e)).roots)))
    let pFail := measureProb ψ_ext (univ.filter (Function.uncurry fun e =>
      Function.uncurry fun D_MT _ =>
        heapBcsVerifyFromAcc heapWitKsIop heapWitSizes (fun _ => true) heapWitKsPrf
            (bcsAugOrig e) (bcsAugChals e) (bcsAugMt e) = true ∧
          ¬ heapWitRel true
            (heapBcsExtractWitness heapWitSizes heapWitExtract (fun l => l.headD false) false
              (dbToTrace heapWitToBits D_MT) true (heapWitKsPrf (bcsAugOrig e)).roots)))
    let rhs :=
      (((2 + 1 * (3 + 1) : ℕ) : ℝ) *
          Real.sqrt (6 * (3 * ((2 + 1 * (3 + 1) : ℕ) : ℝ) +
            (2 : ℝ) * ((1 + 2 : ℕ) : ℝ)) / (2 : ℝ) ^ (16 : ℕ)) +
        ((1 + 2 : ℕ) : ℝ) * Real.sqrt (6 * ((1 : ℝ) / 4096))) ^ 2 +
        2 * (2 : ℝ) / (Fintype.card (BitString 12) : ℝ) +
        2 * ((1 * (3 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (16 : ℕ)
    (∃ x w, heapWitRel x w) ∧ pAcc = 1 ∧ 0 < pExtractOk ∧ pFail ≤ rhs ∧ rhs < 1 := by
  have hks : IOPDeterministicRoundByRoundKnowledgeSoundness heapWitKsIop heapWitRel heapWitExtract
      (fun _ pref => ∀ p ∈ pref, p.2 ≠ 0) (fun _ _ _ c => c ≠ 0) :=
    heapWit_rbr_ks_of [(0, 0)] rfl
  obtain ⟨_, hacc_eq, hfail_le⟩ :=
    heapBcs_qrom_deterministic_rbr_knowledge_soundness (K := 1) (bitStringQromRange 12)
      (Sum.inl false) (Sum.inl (false, 0)) (0 : BitString 16) heapWitSizes heapWit_hsz
      hks (ε := (1 : ℝ) / 4096)
      (fun _ _ _ _ => heapWit_escape_le fun _ => by
        simp only [mem_filter, mem_univ, true_and, not_not])
      (fun b => [b]) (fun l => l.headD false) (fun _ => rfl) false
      (fun _ => true) heapWitKsPrf heapWitToBits heapWitMtEnc
      heapWitFsDecode heapWitFsEnc heapWit_hfs_inv heapWit_hmt_leaf heapWit_hmt_node
      (fun _ _ => le_rfl) heapWitKsAlg (norm_ket _).le
  intro ψ_ext pAcc pExtractOk pFail rhs
  have hpAcc : pAcc = 1 := by
    dsimp only [pAcc]
    rw [hacc_eq]
    have h1 : ∀ H : (HeapWitMT → BitString 16) × (HeapWitFS → BitString 12),
        measureProb (heapWitKsAlg.runAt H.1 H.2 heapWitKsAlg.sched.length)
          (univ.filter fun a =>
            heapBcsVerifyFixedLen heapWitKsIop heapWitSizes
              (fun _ b => List.ofFn (H.1 (heapWitMtEnc b))) [] 16 (fun b => [b])
              (chainedFS (H.2 ∘ heapWitFsEnc)) true (heapWitKsPrf a) = true) = 1 := fun H => by
      rw [heapWitKsAlg_runAt, measureProb_ket, ite_eq_left]
      simp only [mem_filter, mem_univ, true_and]
      exact heapWitKs_verify_true H.1 H.2
    have hne : (univ : Finset ((HeapWitMT → BitString 16) × (HeapWitFS → BitString 12))).Nonempty :=
      Finset.univ_nonempty
    simpa only [h1] using Finset.expect_const (s := univ) hne (1 : ℝ)
  have hfail_rhs : pFail ≤ rhs := by
    dsimp only [pFail, rhs] at hfail_le ⊢
    simpa only [show schedCountChan1 heapWitKsAlg.sched heapWitKsAlg.sched.length = 2 from rfl,
      show schedCountChan2 heapWitKsAlg.sched heapWitKsAlg.sched.length = 1 from rfl,
      Nat.cast_ofNat] using hfail_le
  have hrhs : rhs < 1 := by
    dsimp only [rhs]
    rw [heapWit_card_chal]
    exact heapWitKs_rhs_lt_one
  have hsplit : pExtractOk + pFail = pAcc := by
    dsimp only [pExtractOk, pFail, pAcc, measureProb]
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2)]
    refine Finset.sum_congr (Finset.ext fun ⟨e, D_MT, D_FS⟩ => ?_) fun _ _ => rfl
    simp only [mem_union, mem_filter, mem_univ, true_and, Function.uncurry_apply_pair,
      ← and_or_left, Classical.em, and_true]
  exact ⟨⟨true, true, rfl, rfl⟩, hpAcc, by linarith, hfail_rhs, hrhs⟩

-- Negative witness (`r = 2`, `d = 0`, `sizes = ![1, 1]`, `σ = 16`): against a lossless 16-bit-root
-- codec collapsing out-of-range lengths to `.inl (false, 0)`, an unqueried empty round-1 root
-- (`roots 1 = []`) forces `chals 1 = H₂ (.inl (false, 0))` and passes unguarded `heapBcsVerify`
-- on `x = false` for every oracle `(H₁, H₂)`, whereas `heapBcsVerifyFixedLen` and
-- `heapBcsVerifyFromAcc` both reject it.
private example (H₁ : HeapWitMT → BitString 16) (H₂ : HeapWitFS → BitString 12)
    (a : TwoAdvReg HeapWitMT (BitString 16) HeapWitFS (BitString 12) Unit)
    (chals : Fin 2 → BitString 12) (mt : Fin (1 * (0 + 1)) → BitString 16) :
    let sizes : Fin 2 → ℕ := ![1, 1]
    let iop : PublicCoinIOP 2 0 Bool Unit Bool (BitString 12) :=
      { proveRound := fun _ _ _ _ _ => false
        queries := fun _ _ => [(0, 0)]
        decide := fun x cs ans => x || (ans == [decide (cs 1 = H₂ (.inl (false, 0)))]) }
    let fsEncLen : BCSFSQuery Bool (BitString 12) → HeapWitFS
      | (x, [l₀], []) =>
          if l₀.length == 16 then .inl (x, BitString.ofList 16 l₀) else .inl (false, 0)
      | (x, [l₀, l₁], [c₀]) =>
          if l₀.length == 16 && l₁.length == 16 then
            .inr (x, BitString.ofList 16 l₀, BitString.ofList 16 l₁, c₀)
          else .inl (false, 0)
      | _ => .inl (false, 0)
    let rt₀ := List.ofFn (H₁ (heapWitMtEnc [true]))
    let badPrf : BCSProof 2 Bool := { roots := ![rt₀, []], openings := [⟨true, []⟩] }
    (∀ (x : Bool) (roots : Fin 2 → List Bool) (j : Fin 2) (cs : Fin 2 → BitString 12),
      (∀ i, (roots i).length = if sizes i = 0 then 0 else 16) →
      heapWitFsDecode (fsEncLen (x, rootPrefix roots j, List.ofFn (prefixChallenges cs j))) =
        (x, rootPrefix roots j, List.ofFn (prefixChallenges cs j))) ∧
    heapBcsVerify iop sizes (fun _ b => List.ofFn (H₁ (heapWitMtEnc b))) [] (fun b => [b])
      (chainedFS (H₂ ∘ fsEncLen)) false badPrf = true ∧
    heapBcsVerifyFixedLen iop sizes (fun _ b => List.ofFn (H₁ (heapWitMtEnc b))) [] 16
      (fun b => [b]) (chainedFS (H₂ ∘ fsEncLen)) false badPrf = false ∧
    heapBcsVerifyFromAcc iop sizes (fun _ => false) (fun _ => badPrf) a chals mt = false := by
  intro sizes iop fsEncLen rt₀ badPrf
  refine ⟨fun x roots j cs hroots => ?_, ?_, ?_, ?_⟩
  · have h0 : (roots 0).length = 16 := hroots 0
    have h1 : (roots 1).length = 16 := hroots 1
    fin_cases j
    · change heapWitFsDecode (fsEncLen (x, [roots 0], [])) = (x, [roots 0], [])
      simp only [fsEncLen, heapWitFsDecode, h0, beq_self_eq_true, ↓reduceIte,
        BitString.ofFn_ofList h0]
    · change heapWitFsDecode (fsEncLen (x, [roots 0, roots 1], [cs 0])) =
        (x, [roots 0, roots 1], [cs 0])
      simp only [fsEncLen, heapWitFsDecode, h0, h1, beq_self_eq_true, Bool.and_self, ↓reduceIte,
        BitString.ofFn_ofList h0, BitString.ofFn_ofList h1]
  · have hc1 : bcsChallenge (chainedFS (H₂ ∘ fsEncLen)) false badPrf.roots 1 =
        H₂ (.inl (false, 0)) := by
      have hrp : rootPrefix badPrf.roots 1 = [rt₀, []] := rfl
      rw [bcsChallenge, hrp, chainedFS]
      change H₂ (fsEncLen (false, [rt₀, []], [H₂ (fsEncLen (false, [rt₀], []))])) = _
      simp [fsEncLen]
    simp only [heapBcsVerify, iop, badPrf, sizes, rt₀, List.zip_cons_cons, List.zip_nil_right,
      List.all_cons, List.all_nil, List.length_cons, List.length_nil, beq_self_eq_true,
      Bool.and_eq_true, Bool.and_true, true_and, Matrix.cons_val_zero, Fin.val_zero,
      List.map_cons, List.map_nil, Bool.false_or, heapMerkleVerify_eq_true_iff,
      merkleVerify_eq_true_iff, show heapDepth 1 0 = 0 from by decide,
      show heapPos 1 0 = 0 from by decide, List.not_mem_nil, false_implies, implies_true,
      merkleRootOfPath, merkleInputs, List.foldl_nil, List.headD_cons, true_and]
    refine ⟨by decide, ?_⟩
    rw [show bcsChallenge (chainedFS (H₂ ∘ fsEncLen)) false
      ![List.ofFn (H₁ (heapWitMtEnc [true])), []] 1 = H₂ (.inl (false, 0)) from hc1]
    simp
  · simp [heapBcsVerifyFixedLen, badPrf, sizes]
  · simp [heapBcsVerifyFromAcc, badPrf, sizes]

-- Boundary witness (`r = 2`, `d = 0`, `sizes = ![1, 0]`, `σ = 16`): on an empty round
-- (`sizes 1 = 0`, where honest `heapMerkleRoot` returns `[]`), `heapBcsVerifyFixedLen` and
-- `heapBcsVerifyFromAcc` accept `roots 1 = []` and reject a nonempty `16`-bit root on round `1`
-- (whereas unguarded `heapBcsVerify` accepts the malformed nonempty root).
private example (H₁ : HeapWitMT → BitString 16) (H₂ : HeapWitFS → BitString 12)
    (a : TwoAdvReg HeapWitMT (BitString 16) HeapWitFS (BitString 12) Unit)
    (chals : Fin 2 → BitString 12) :
    let sizes : Fin 2 → ℕ := ![1, 0]
    let iop : PublicCoinIOP 2 0 Bool Unit Bool (BitString 12) :=
      { proveRound := fun _ _ _ _ _ => true
        queries := fun _ _ => [(0, 0)]
        decide := fun _ _ ans => ans == [true] }
    let rt₀ := List.ofFn (H₁ (heapWitMtEnc [true]))
    let goodPrf : BCSProof 2 Bool := { roots := ![rt₀, []], openings := [⟨true, []⟩] }
    let badPrf : BCSProof 2 Bool :=
      { roots := ![rt₀, List.ofFn (0 : BitString 16)], openings := [⟨true, []⟩] }
    let mt : Fin (1 * (0 + 1)) → BitString 16 := fun _ => H₁ (heapWitMtEnc [true])
    heapBcsVerifyFixedLen iop sizes (fun _ b => List.ofFn (H₁ (heapWitMtEnc b))) [] 16
      (fun b => [b]) (chainedFS (H₂ ∘ heapWitFsEnc)) true goodPrf = true ∧
    heapBcsVerifyFromAcc iop sizes (fun _ => true) (fun _ => goodPrf) a chals mt = true ∧
    heapBcsVerify iop sizes (fun _ b => List.ofFn (H₁ (heapWitMtEnc b))) [] (fun b => [b])
      (chainedFS (H₂ ∘ heapWitFsEnc)) true badPrf = true ∧
    heapBcsVerifyFixedLen iop sizes (fun _ b => List.ofFn (H₁ (heapWitMtEnc b))) [] 16
      (fun b => [b]) (chainedFS (H₂ ∘ heapWitFsEnc)) true badPrf = false ∧
    heapBcsVerifyFromAcc iop sizes (fun _ => true) (fun _ => badPrf) a chals mt = false := by
  intro sizes iop rt₀ goodPrf badPrf mt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [heapBcsVerifyFixedLen, heapBcsVerify, iop, goodPrf, sizes, rt₀,
      heapMerkleVerify_eq_true_iff, merkleVerify_eq_true_iff,
      show heapDepth 1 0 = 0 from by decide, show heapPos 1 0 = 0 from by decide,
      merkleRootOfPath, merkleInputs]
  · simp [heapBcsVerifyFromAcc, iop, goodPrf, sizes, rt₀, mt,
      show heapDepth 1 0 = 0 from by decide]
  · simp [heapBcsVerify, iop, badPrf, sizes, rt₀,
      heapMerkleVerify_eq_true_iff, merkleVerify_eq_true_iff,
      show heapDepth 1 0 = 0 from by decide, show heapPos 1 0 = 0 from by decide,
      merkleRootOfPath, merkleInputs]
  · simp [heapBcsVerifyFixedLen, badPrf, sizes]
  · simp [heapBcsVerifyFromAcc, badPrf, sizes]

end NonVacuity

end Cslib.Crypto.Protocols.BCS.HeapMerkle
