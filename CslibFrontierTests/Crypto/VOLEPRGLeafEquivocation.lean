/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.VOLE.Concrete
import CslibFrontier.Crypto.Protocols.VOLE.PRGLeafEquivocation
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField

/-!
# VOLE PRG leaf equivocation, separation, and higher-degree soundness tests
-/

set_option linter.privateModule false

/-! ## Finite eight-leaf games separating exact identification from relation soundness -/
namespace CslibFrontierTests.Crypto.VOLEPRGLeafEquivocation

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.VOLE
open scoped ENNReal NNReal

private abbrev I := Fin (2 ^ 3)
private abbrev W := BitString 2
private abbrev Msg := Fin 3 → Bool
private abbrev R := FSQuery 3 2 2 Bool Bool Msg
private abbrev Proof := VOLEITHProof 3 2 2 Bool Bool Msg
private abbrev Trace := VOLEITHTraceState 3 2 2 2 Bool Bool Bool Msg Unit

private def tag (b : Bool) : W := fun j => decide (j = 1) && b

/-- The many-to-one branch merges exactly the two keys at index 0 and IV `true`.
All other locations and the disabled mode preserve the key in the second digest bit. -/
private def leaf (enabled : Bool) (k iv : Bool) (i : I) : LeafOutput 2 2 :=
  ⟨tag k, tag (if enabled && iv && decide (i = 0) then false else k)⟩

private def keys (b : Bool) (i : I) := decide (i = 0) && b
private def rel (stmt : Bool) (w : W) := decide (w 0 = stmt)
private def pre (cols : Fin 3 → W) (_ _ : W) : Msg := fun j => cols j 0

/-- The verifier checks a linear VOLE MAC for the first witness bit on all three columns. -/
private def check (stmt : Bool) (cols : Fin 3 → W) (corr : W) (m : Msg) (z : I) :=
  decide (∀ j, xor (cols j 0) ((BitString.equivFin 3).symm z j && corr 0) =
    xor (m j) ((BitString.equivFin 3).symm z j && stmt))

private def proofAt (b : Bool) (hidden : I) : Proof :=
  prgLeafProofOfDelta id (leaf true) id id pre false true (keys b) (tag b) hidden

-- Same statement has two different valid witnesses; the third displayed witness is not valid.
example : tag false ≠ tag true ∧ rel false (tag false) ∧ rel false (tag true) ∧
    rel false (fun _ => true) = false := by decide

-- Whole proof, including dCorr, pre-message and all disclosed keys: equal at 0, unequal at 1.
private theorem same_proof : proofAt false 0 = proofAt true 0 := by
  apply prgLeafProofOfDelta_eq_of <;> decide

example : proofAt false 1 ≠ proofAt true 1 := fun he =>
  Bool.noConfusion (congrArg (fun (p : Proof) => p.openKeys 0) he)

-- For either chosen witness the fixed-index experiment opens seven actual leaves and accepts.
example (b : Bool) :
    prgVerifyAt id (leaf true) id check ((proofAt b 0).fsQuery false) 0 (proofAt b 0).openKeys := by
  cases b <;> decide

private noncomputable def fixedView (b : Bool) : PMF (Trace × Proof) :=
  prgProverView (leaf true) id id (fun _ : Unit => (0 : I)) pre false true false (keys b) (tag b)

-- An extractor receives the full FS cache; the hidden index is fixed, not uniform.
example (ext : Trace → Bool → Proof → Option W) :
    exactOpeningGame false tag fixedView ext true ≤ (2 : ℝ≥0∞)⁻¹ ∧
      (2 : ℝ≥0∞)⁻¹ ≤ exactOpeningGame false tag fixedView ext false :=
  prgExactOpening_half_bounds (leaf true) id id (fun _ : Unit => 0) pre false true false
    keys tag (by decide) (fun _ => same_proof) ext

-- One constant extractor always returns a relation witness at this fixed statement.
example : rel false (tag false) = true := by decide

private noncomputable def randomView (b : Bool) :=
  prgProverView (leaf true) id id (id : I → I) pre false true false (keys b) (tag b)

-- In the *other* experiment, the hidden index is uniform on eight positions. Reading the
-- disclosed key at position 0 fails exactly when the true branch was chosen and 0 was hidden.
example : exactOpeningGame false tag randomView (fun _ _ p => some (tag (p.openKeys 0))) false =
    (2 : ℝ≥0∞)⁻¹ * (8 : ℝ≥0∞)⁻¹ := by
  have hbit (b : Bool) (z : I) :
      decide (some (tag ((proofAt b z).openKeys 0)) = some (tag b)) = !(b && decide (z = 0)) := by
    cases b <;> fin_cases z <;> decide
  simp only [exactOpeningGame, randomView, prgProverView_eq, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_map]
  change ((PMF.uniformOfFintype Bool).bind fun b => (PMF.uniformOfFintype I).bind fun z =>
    PMF.pure (decide (some (tag ((proofAt b z).openKeys 0)) = some (tag b)))) false = _
  simp_rw [hbit]
  rw [PMF.bind_apply, tsum_bool]
  simp [PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply, I]

private def request (iv : Bool) : R := ⟨true, iv, fun _ => tag false, 0, fun _ => false⟩
private def noKey : W := fun j => decide (j = 0)
private def missing : R :=
  { request false with
    stmt := false
    coms := fun i => if i = 0 then noKey else tag false }

-- No preimage exists; hiding the fabricated digest can still pass the verifier. Opening it rejects.
example : prgPreimage (fun k iv i => (leaf false k iv i).com) false (0 : I) noKey = none ∧
    prgVerifyAt id (leaf false) id check missing 0 (fun _ => false) = true ∧
    prgVerifyAt id (leaf false) id check missing 1 (fun _ => false) = false := by
  refine ⟨(prgPreimage_none_iff ..).mpr ?_, by decide⟩
  intro k
  cases k <;> decide

-- Under a recorded FS challenge, `prgLeafVerify` matches `prgVerifyAt` (accepting when the
-- fabricated index 0 is hidden, rejecting when opened) and leaves both oracle logs unchanged.
example (tr : LeafTrace 3 2 2 Bool Bool) :
    ProbOracleComp.runWith voleithMemoize
        (prgLeafVerify id (leaf false) id check missing.stmt
          (prgResponseProof missing (fun _ => false))) (tr, [(missing, (0 : I))]) =
      PMF.pure (true, tr, [(missing, (0 : I))]) ∧
    ProbOracleComp.runWith voleithMemoize
        (prgLeafVerify id (leaf false) id check missing.stmt
          (prgResponseProof missing (fun _ => false))) (tr, [(missing, (1 : I))]) =
      PMF.pure (false, tr, [(missing, (1 : I))]) := by
  constructor
  · rw [prgLeafVerify_at_recorded_challenge]
    have h0 : prgVerifyAt id (leaf false) id check missing 0 (fun _ => false) = true := by decide
    rw [h0]
  · rw [prgLeafVerify_at_recorded_challenge]
    have h1 : prgVerifyAt id (leaf false) id check missing 1 (fun _ => false) = false := by decide
    rw [h1]

-- Checking ambiguity only at the hidden index 1 would miss the two accepted openings at index 0.
example : ¬prgAmbiguous (fun k iv i => (leaf true k iv i).com) true (1 : I) (tag false) ∧
    (prgLeafOpenRows id (leaf true) true (keys false) (request true).coms 1).isSome ∧
    (prgLeafOpenRows id (leaf true) true (keys true) (request true).coms 1).isSome ∧
    prgLeafOpenRows id (leaf true) true (keys false) (request true).coms 1 ≠
      prgLeafOpenRows id (leaf true) true (keys true) (request true).coms 1 := by
  unfold prgAmbiguous
  decide

/-- As in the sibling RO regression, an invalid first bit pins down each challenge bit. -/
private theorem check_sound : VOLEITHSoundnessError id id rel check ((1 : ℝ≥0) / 8) := by
  intro stmt rows corr m hbad
  let v := FAEST.convertExpandedRows 3 rows
  let z₀ := BitString.equivFin 3 fun j => xor (m j) (v.columns j 0)
  have hs : {z : I | check stmt (FAEST.convertExpandedRows 3
      (FAEST.verifierRows rows z)).columns corr m z = true} ⊆ {z₀} := by
    intro z hz
    apply (BitString.equivFin 3).symm.injective
    funext j
    simp only [z₀, Equiv.symm_apply_apply]
    have h := (of_decide_eq_true (show decide _ = true from hz)) j
    have e := congrFun (FAEST.convertExpandedRows_correlation rows z j) 0
    change (FAEST.convertExpandedRows 3 (FAEST.verifierRows rows z)).columns j 0 =
      xor (v.columns j 0) ((BitString.equivFin 3).symm z j && v.u 0) at e
    rw [e] at h
    have hneq : xor (corr 0) (v.u 0) ≠ stmt := of_decide_eq_false hbad
    generalize m j = a at *
    generalize v.columns j 0 = p at *
    generalize (BitString.equivFin 3).symm z j = b at *
    generalize corr 0 = c at *
    generalize v.u 0 = u at *
    cases a <;> cases p <;> cases b <;> cases c <;> cases u <;> cases stmt <;> simp_all
  exact (MeasureTheory.OuterMeasure.mono _ hs).trans_eq (by simp [I, PMF.uniformOfFintype_apply])

private def dg (mode : Bool) (k iv : Bool) (j : I) := (leaf mode k iv j).com
private noncomputable def law := (PMF.uniformOfFintype Bool).map (prgTargetsOfFS ∘ request)

private theorem ambiguous_iff (mode iv : Bool) :
    prgBatchAmbiguous (dg mode) (prgTargetsOfFS (request iv)) ↔ (mode && iv) = true := by
  unfold prgBatchAmbiguous prgAmbiguous
  cases mode <;> cases iv <;> decide

private theorem mixed_adv : almostInjectiveBadProb (dg true) law = (2 : ℝ≥0∞)⁻¹ := by
  rw [almostInjectiveBadProb, law, PMF.toOuterMeasure_map_apply]
  have h : (prgTargetsOfFS ∘ request) ⁻¹' {o | prgBatchAmbiguous (dg true) o} = {true} := by
    ext iv
    simpa using ambiguous_iff true iv
  rw [h]
  simp [PMF.uniformOfFintype_apply]

private theorem injective_adv : almostInjectiveBadProb (dg false) law = 0 := by
  rw [almostInjectiveBadProb, law, PMF.toOuterMeasure_map_apply]
  have h : (prgTargetsOfFS ∘ request) ⁻¹' {o | prgBatchAmbiguous (dg false) o} = ∅ := by
    ext iv
    simpa using ambiguous_iff false iv
  rw [h]
  simp

-- Even challenge-dependent randomized openings obey the proved 1/8 and 1/2 + 1/8 bounds.
example (respond : Bool → I → PMF (I → Bool)) :
    (prgUnboundedFailureGame (leaf false) id id check id rel (PMF.uniformOfFintype Bool)
      request respond).toOuterMeasure {true} ≤ (8 : ℝ≥0∞)⁻¹ := by
  have h := prgUnboundedFailure_le (leaf false) id id check id rel check_sound
    (PMF.uniformOfFintype Bool) request respond
  change _ ≤ almostInjectiveBadProb (dg false) law + _ at h
  simpa [injective_adv] using h

example (respond : Bool → I → PMF (I → Bool)) :
    (prgUnboundedFailureGame (leaf true) id id check id rel (PMF.uniformOfFintype Bool)
      request respond).toOuterMeasure {true} ≤ (2 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ := by
  have h := prgUnboundedFailure_le (leaf true) id id check id rel check_sound
    (PMF.uniformOfFintype Bool) request respond
  change _ ≤ almostInjectiveBadProb (dg true) law + _ at h
  simpa [mixed_adv] using h

private theorem injective_dg (iv : Bool) (i : I) : Function.Injective (fun k => dg false k iv i) :=
  fun _ _ h => by simpa [dg, leaf, tag] using congrFun h (1 : Fin 2)

private theorem clean_rows (iv : Bool) : prgCanonicalRows (leaf false) id (request iv) =
    fun _ => tag false := by
  funext i
  have h : prgPreimage (dg false) iv i (tag false) = some false :=
    prgPreimage_eq_of_open _ (k := false) rfl fun ⟨k, k', hne, hk, hk'⟩ =>
      hne (injective_dg iv i (hk.trans hk'.symm))
  change (prgPreimage (dg false) iv i (tag false)).elim 0 _ = _
  rw [h]
  rfl

-- The injective bound is attained: wrong corrected bit, zero pre-message, only challenge 0 accepts.
example : (prgUnboundedFailureGame (leaf false) id id check id rel (PMF.uniformOfFintype Bool)
    request (fun _ _ => PMF.pure (fun _ => false))).toOuterMeasure {true} = (8 : ℝ≥0∞)⁻¹ := by
  have hb (iv : Bool) : rel (request iv).stmt
      (prgUnboundedWitness (leaf false) id id (request iv)) = false := by
    rw [prgUnboundedWitness, clean_rows]
    cases iv <;> decide
  have hv (iv : Bool) (z : I) : prgVerifyAt id (leaf false) id check (request iv) z
      (fun _ => false) = decide (z = 0) := by cases iv <;> fin_cases z <;> decide
  simp only [prgUnboundedFailureGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.pure_bind, hb, Bool.not_false, Bool.and_true, hv, PMF.bind_const]
  change ((PMF.uniformOfFintype I).map (fun z => decide (z = 0))).toOuterMeasure {true} = _
  rw [PMF.toOuterMeasure_map_apply]
  have hset : (fun z : I => decide (z = 0)) ⁻¹' {true} = {0} := by ext; simp
  rw [hset]
  simp [I, PMF.uniformOfFintype_apply]

end CslibFrontierTests.Crypto.VOLEPRGLeafEquivocation

/-!
## Non-degenerate `d = 3` separations for PRG leaf commitments (`leaf_hash::aes_ctr`)

Exercises `CslibFrontier.Crypto.Protocols.VOLE.PRGLeafSeparation` via an ordinary `module` import
using a concrete `d = 3` (`2 ^ 3 = 8` leaves) colliding PRG fixture (`prgLeafD3`):
- Zero `H_leaf` query budget and completeness: `prgLeafProver_leafCost_zero`,
  `prgLeafGame_leafTrace_eq_nil`, `prgLeafGame_eq_pure_true`, `extractWitnessFromTrace_nil`.
- Disjoint-statement query-log separation (`exists_valid_prgLeaf_queryLog_fails_Rel_eq_one`).
- Deterministic preimage-table separation under `Function.Injective id`
  (`prgLeaf_preimage_extractor_fails`).
- Unbounded proof-only separation omitting `stmt`
  (`exists_valid_prgLeaf_proofOnly_extract_fails_ge`, bound `≥ 1 / 8`).
-/

-- This regression module checks ordinary imports and exports no test fixtures.
namespace CslibFrontierTests.Crypto.VOLEPRGLeafSeparation

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.VOLE
open Cslib.Probability
open Cslib.OracleComp (IsCostBounded)
open scoped ENNReal NNReal

/-- Projection relation `w 0 = stmt` on 2-bit witnesses. -/
private def toyRel (stmt : Bool) (w : BitString 2) : Bool :=
  decide (w 0 = stmt)

/-- Linear MAC pre-message: prover's bit-0 keys `pCols j 0` per VOLE tree depth `j : Fin d`. -/
private def toyMkPreMsg {d rowLen : ℕ} [NeZero rowLen] (pCols : Fin d → BitString rowLen)
    (_ _ : BitString rowLen) : Fin d → Bool :=
  fun j => pCols j 0

/-- Linear VOLE check: verifies `qCols j 0 ^^ (Δ_j && dCorr 0) = preMsg j ^^ (Δ_j && stmt)` for
every `j : Fin d`. -/
private def toyCheckRel {d rowLen : ℕ} [NeZero rowLen] (stmt : Bool)
    (qCols : Fin d → BitString rowLen) (dCorr : BitString rowLen)
    (preMsg : Fin d → Bool) (delta : Fin (2 ^ d)) : Bool :=
  decide (∀ j : Fin d,
    xor (qCols j 0) ((BitString.equivFin d).symm delta j && dCorr 0) =
      xor (preMsg j) ((BitString.equivFin d).symm delta j && stmt))

private theorem xor_mac_bit_eq (p b u s : Bool) :
    xor (xor p (b && u)) (b && xor s u) = xor p (b && s) := by
  cases p <;> cases b <;> cases u <;> cases s <;> decide

private theorem bit_eq_of_xor_mac_neq {p q b u d0 s : Bool}
    (hneq : xor d0 u ≠ s)
    (heq : xor (xor q (b && u)) (b && d0) = xor p (b && s)) :
    b = xor p q := by
  cases p <;> cases q <;> cases b <;> cases u <;> cases d0 <;> cases s <;> simp_all

private theorem toyCheckRel_complete {d rowLen : ℕ} [NeZero rowLen] (stmt : Bool)
    (w : BitString rowLen) (hw : w 0 = stmt) (pCols : Fin d → BitString rowLen)
    (u : BitString rowLen) (delta : Fin (2 ^ d)) :
    toyCheckRel stmt
      (fun j => pCols j + fun k => (BitString.equivFin d).symm delta j * u k)
      (w + u) (toyMkPreMsg pCols u (w + u)) delta = true := by
  unfold toyCheckRel toyMkPreMsg
  refine decide_eq_true fun j => ?_
  simpa [Pi.add_apply, Bool.add_eq_xor, Bool.mul_eq_and, hw] using
    xor_mac_bit_eq (pCols j 0) ((BitString.equivFin d).symm delta j) (u 0) stmt


/-! ## 3. Non-degenerate `d = 3` separations for PRG leaf commitments (`leaf_hash::aes_ctr`) -/

/-- Colliding deterministic `d = 3` leaf PRG (`com = 0` regardless of seed, while parity of seed
determines the expanded row). -/
private def prgLeafD3 (s : Fin (2 ^ 3)) (_ : ℕ) (_ : Fin (2 ^ 3)) : LeafOutput 2 128 :=
  ⟨fun _ => decide (s.val % 2 = 1), 0⟩

/-- Honest `d = 3` PRG prover makes zero `H_leaf` queries, leaves `st.1 = []`, and passes
`prgLeafVerify` with probability `1`. -/
example :
    IsCostBounded
      (Sum.elim (fun _ => 0) (voleithLeafCost (d := 3) (Seed := Fin (2 ^ 3)) (IV := ℕ)
        (comLen := 128) (rowLen := 2) (Stmt := Bool) (PreMsg := Fin 3 → Bool)))
      (prgLeafProver (d := 3) (sdLen := 2) (comLen := 128) (rowLen := 2) (Chal := Fin (2 ^ 3))
        id prgLeafD3 id id toyMkPreMsg 0 7 (fun _ => 0) true (fun _ => true)) 0 :=
  prgLeafProver_leafCost_zero id prgLeafD3 id id toyMkPreMsg 0 7 (fun _ => 0) true (fun _ => true)

example {b : Bool} {st : VOLEITHTraceState 3 2 128 2 Bool (Fin (2 ^ 3)) ℕ (Fin 3 → Bool)
    (Fin (2 ^ 3))}
    (hmem : (b, st) ∈ (ProbOracleComp.runWith
      (voleithMemoize (d := 3) (sdLen := 2) (comLen := 128) (rowLen := 2)
        (Stmt := Bool) (Seed := Fin (2 ^ 3)) (IV := ℕ) (PreMsg := Fin 3 → Bool)
        (Chal := Fin (2 ^ 3)))
      (prgLeafGame (d := 3) (sdLen := 2) (comLen := 128) (rowLen := 2) (Chal := Fin (2 ^ 3))
        id prgLeafD3 id id toyMkPreMsg toyCheckRel 0 7 (fun _ => 0) true (fun _ => true))
      ([], [])).support) :
    st.1 = [] :=
  prgLeafGame_leafTrace_eq_nil id prgLeafD3 id id toyMkPreMsg toyCheckRel 0 7 (fun _ => 0) true
    (fun _ => true) (fun pCols u delta => toyCheckRel_complete true _ rfl pCols u delta) hmem

example :
    ((ProbOracleComp.runWith
      (voleithMemoize (d := 3) (sdLen := 2) (comLen := 128) (rowLen := 2)
        (Stmt := Bool) (Seed := Fin (2 ^ 3)) (IV := ℕ) (PreMsg := Fin 3 → Bool)
        (Chal := Fin (2 ^ 3)))
      (prgLeafGame (d := 3) (sdLen := 2) (comLen := 128) (rowLen := 2) (Chal := Fin (2 ^ 3))
        id prgLeafD3 id id toyMkPreMsg toyCheckRel 0 7 (fun _ => 0) true (fun _ => true))
      ([], [])).map Prod.fst) = PMF.pure true :=
  prgLeafGame_eq_pure_true id prgLeafD3 id id toyMkPreMsg toyCheckRel 0 7 (fun _ => 0) true
    (fun _ => true) (fun pCols u delta => toyCheckRel_complete true _ rfl pCols u delta)

/-- On an empty `H_leaf` trace, `extractWitnessFromTrace` recovers only `decWit prf.dCorr`. -/
example (prf : VOLEITHProof 3 128 2 (Fin (2 ^ 3)) ℕ (Fin 3 → Bool)) :
    extractWitnessFromTrace (id : BitString 2 → BitString 2) (id : BitString 2 → BitString 2)
      ([] : LeafTrace 3 2 128 (Fin (2 ^ 3)) ℕ) prf = prf.dCorr :=
  extractWitnessFromTrace_nil id id prf

/-- **Disjoint-statement query-log separation (`d = 3`, `1 / 8`-sound `toyCheckRel`)**: **every**
query-log extractor `extLog : LeafTrace → Option Wit` (seeing neither statement nor proof) fails
`toyRel` with probability `1` on at least one of `(false, 0)` or `(true, fun _ => true)`. -/
example (extLog : LeafTrace 3 2 128 (Fin (2 ^ 3)) ℕ → Option (BitString 2)) :
    ∃ stmt : Bool, ∃ w : BitString 2, toyRel stmt w = true ∧
      ((ProbOracleComp.runWith
        (voleithMemoize (d := 3) (sdLen := 2) (comLen := 128) (rowLen := 2)
          (Stmt := Bool) (Seed := Fin (2 ^ 3)) (IV := ℕ) (PreMsg := Fin 3 → Bool)
          (Chal := Fin (2 ^ 3)))
        (prgLeafGame (d := 3) (sdLen := 2) (comLen := 128) (rowLen := 2) (Chal := Fin (2 ^ 3))
          id prgLeafD3 id id toyMkPreMsg toyCheckRel 0 7 (fun _ => 0) stmt w)
        ([], [])).map fun (b, st) =>
          decide (b = true ∧ (extLog st.1).elim false (toyRel stmt) = false)).toOuterMeasure
            {true} = 1 := by
  refine exists_valid_prgLeaf_queryLog_fails_Rel_eq_one id prgLeafD3 id id toyMkPreMsg toyRel
    toyCheckRel 0 7 (fun _ => 0) false true (0 : BitString 2) (fun _ => true)
    (by decide) (by decide) ?_
    (fun pCols u delta => toyCheckRel_complete false _ rfl pCols u delta)
    (fun pCols u delta => toyCheckRel_complete true _ rfl pCols u delta)
    extLog
  intro w' ⟨h0, h1⟩
  simp only [toyRel, decide_eq_true_eq] at h0 h1
  exact absurd (h0.symm.trans h1) (by decide)

/-- **Preimage-table separation at `d = 3` under colliding `prgLeafD3`**: `(false, 0, fun _ => 0)`
and `(true, fun _ => true, fun idx => if idx = 0 then 1 else 0)` produce identical commitments `0`,
differing expanded masks `u`, and identical `dCorr = 0`, so **every** deterministic preimage-table
extractor `extPre` fails `toyRel` with probability `1` on one of them. -/
example :
    (fun _ : Fin (2 ^ 3) => (0 : Fin (2 ^ 3))) ≠ (fun idx => if idx = 0 then 1 else 0) ∧
    ∀ extPre : (Fin (2 ^ 3) → BitString 128) → ℕ → Fin (2 ^ 3) → Fin (2 ^ 3),
      ∃ stmt : Bool, ∃ w : BitString 2, ∃ keys : Fin (2 ^ 3) → Fin (2 ^ 3),
        toyRel stmt w = true ∧
        ((ProbOracleComp.runWith
          (voleithMemoize (d := 3) (sdLen := 2) (comLen := 128) (rowLen := 2)
            (Stmt := Bool) (Seed := Fin (2 ^ 3)) (IV := ℕ) (PreMsg := Fin 3 → Bool)
            (Chal := Fin (2 ^ 3)))
          (do
            let prf ← prgLeafProver (d := 3) (sdLen := 2) (comLen := 128) (rowLen := 2)
              (Stmt := Bool) (Seed := Fin (2 ^ 3)) (IV := ℕ) (PreMsg := Fin 3 → Bool)
              (Chal := Fin (2 ^ 3)) id prgLeafD3 id id toyMkPreMsg 0 7 keys stmt w
            let ok ← prgLeafVerify id prgLeafD3 id toyCheckRel stmt prf
            return (ok, prf)) ([], [])).map fun ((ok, prf), _) =>
              let wExt := (id : BitString 2 → BitString 2) (prf.dCorr +
                (FAEST.convertExpandedRows 3
                  (fun idx => (id : BitString 2 → BitString 2)
                    (prgLeafD3 (extPre prf.coms prf.iv idx) prf.iv idx).seedOut)).u)
              decide (ok = true ∧ toyRel stmt wExt = false)).toOuterMeasure {true} = 1 := by
  refine prgLeaf_preimage_extractor_fails id prgLeafD3 id id id toyMkPreMsg toyRel toyCheckRel
    0 7 (fun _ => 0) (fun idx => if idx = 0 then 1 else 0)
    false true (0 : BitString 2) (fun _ => true) (by decide) (by decide) ?_ Function.injective_id
    (fun pCols u delta => toyCheckRel_complete false _ rfl pCols u delta)
    (fun pCols u delta => toyCheckRel_complete true _ rfl pCols u delta)
    (fun _ => rfl) (by decide)
  intro w' ⟨h0, h1⟩
  simp only [toyRel, decide_eq_true_eq] at h0 h1
  exact absurd (h0.symm.trans h1) (by decide)

/-- **Proof-only separation at `d = 3`**: hiding leaf `deltaStar = 0`, `(false, 0, fun _ => 0)`
and `(true, fun _ => true, fun idx => if idx = 0 then 1 else 0)` emit the exact same proof at
`deltaStar = 0`, so **every** proof-only extractor `ext : LeafTrace → VOLEITHProof → Option Wit`
fails `toyRel` with probability at least `1 / 8`. -/
example (ext : LeafTrace 3 2 128 (Fin (2 ^ 3)) ℕ →
    VOLEITHProof 3 128 2 (Fin (2 ^ 3)) ℕ (Fin 3 → Bool) → Option (BitString 2)) :
    ∃ stmt : Bool, ∃ w : BitString 2, ∃ keys : Fin (2 ^ 3) → Fin (2 ^ 3),
      toyRel stmt w = true ∧
      (((Fintype.card (Fin (2 ^ 3)) : ℝ≥0∞)⁻¹) ≤
        ((ProbOracleComp.runWith
          (voleithMemoize (d := 3) (sdLen := 2) (comLen := 128) (rowLen := 2)
            (Stmt := Bool) (Seed := Fin (2 ^ 3)) (IV := ℕ) (PreMsg := Fin 3 → Bool)
            (Chal := Fin (2 ^ 3)))
          (do
            let prf ← prgLeafProver (d := 3) (sdLen := 2) (comLen := 128) (rowLen := 2)
              (Stmt := Bool) (Seed := Fin (2 ^ 3)) (IV := ℕ) (PreMsg := Fin 3 → Bool)
              (Chal := Fin (2 ^ 3)) id prgLeafD3 id id toyMkPreMsg 0 7 keys stmt w
            let ok ← prgLeafVerify id prgLeafD3 id toyCheckRel stmt prf
            return (ok, prf)) ([], [])).map fun ((ok, prf), st) =>
              decide (ok = true ∧ (ext st.1 prf).elim false (toyRel stmt) = false)).toOuterMeasure
            {true}) := by
  refine exists_valid_prgLeaf_proofOnly_extract_fails_ge id prgLeafD3 id id toyMkPreMsg toyRel
    toyCheckRel 0 7 (fun _ => 0) (fun idx => if idx = 0 then 1 else 0)
    false true (0 : BitString 2) (fun _ => true) (by decide) (by decide) ?_
    (fun pCols u delta => toyCheckRel_complete false _ rfl pCols u delta)
    (fun pCols u delta => toyCheckRel_complete true _ rfl pCols u delta)
    0 ?_ ext
  · intro w' ⟨h0, h1⟩
    simp only [toyRel, decide_eq_true_eq] at h0 h1
    exact absurd (h0.symm.trans h1) (by decide)
  · apply prgLeafProofOfDelta_eq_of
    · intro idx; rfl
    · decide
    · decide
    · intro idx hne
      by_cases h : idx = 0
      · exact absurd h hne
      · simp [h]


end CslibFrontierTests.Crypto.VOLEPRGLeafSeparation

/-!
## Clients and boundary regressions for `VOLE.Concrete`

Exercises `CslibFrontier.Crypto.Protocols.VOLE.Concrete` through ordinary `module` imports:
* discharges challenge-embedding injectivity `hinj` for `BinaryField 4` directly from
  `faestChallengeF_injective_of_linearIndependent` and `(BinaryField.basis ...).linearIndependent`;
* verifies honest completeness (`qsScalarBatchCheckRel_complete`) at degree `d_zk = 9` over
  `BinaryField 4`;
* instantiates `qsScalarBatchCheckRel_voleithSoundnessError` at `d_zk = 9` and composes it with
  `voleithMultiVerifyROM_sound_bound` to obtain a non-vacuous `< 1` multi-verify failure bound;
* tests boundary regressions (over `BinaryField 1`, degree `9` already yields a vacuous bound `≥ 1`;
  a constant-zero basis fails injectivity).

Note: `deg9Selector` and `twoBitConstraints` form a finite 2-bit truth-table selector witness
constructed solely to establish non-vacuity of the `hdeg`/`hEncode` hypotheses, not a full
cryptographic constraint system. Likewise, the `14 / 16 < 1` bound over `BinaryField 4` uses
toy single-repetition counts (`d = 4`, `m = 1`, `Q_leaf = 8`, `Q_FS = 0`, `t = 4`, `d_zk = 9`)
for numerical non-vacuity rather than cryptographic parameter sizing.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
namespace CslibFrontierTests.Crypto.VOLEHigherDegreeSoundness

open Cslib Cslib.Crypto.FAEST Cslib.Crypto.Protocols.VOLE
open Cslib.OracleComp (IsCostBounded)
open Cslib.Probability
open scoped ENNReal NNReal

private noncomputable def beta4 : Fin 4 → BinaryField 4 :=
  BinaryField.basis (w := 4) (by decide)

private theorem faestChallengeF_beta4_injective :
    Function.Injective (faestChallengeF beta4) :=
  faestChallengeF_injective_of_linearIndependent
    (BinaryField.basis (w := 4) (by decide)).linearIndependent

private noncomputable def betaW1 : Fin 1 → BinaryField 4 :=
  fun _ => 1

private def wirePos2 : Fin 2 → Fin 1 → Fin 4 :=
  fun i _ => ⟨i.val, by omega⟩

private theorem liftBitBlocks_betaW1_apply (bs : BitString 4) (i : Fin 2) :
    liftBitBlocks betaW1 wirePos2 bs i =
      BitString.bitVal (BinaryField 4) (bs ⟨i.val, by omega⟩) := by
  simp [liftBitBlocks, betaW1, wirePos2]

private theorem liftBitBlocks_betaW1_eq (bs : BitString 4) :
    liftBitBlocks betaW1 wirePos2 bs =
      fun i : Fin 2 =>
        BitString.bitVal (BinaryField 4)
          (if i = 0 then bs ⟨0, by decide⟩ else bs ⟨1, by decide⟩) := by
  funext i
  rw [liftBitBlocks_betaW1_apply]
  fin_cases i <;> rfl

private noncomputable def bitMatch (i : Fin 2) (b : Bool) : MvPolynomial (Fin 2) (BinaryField 4) :=
  if b then MvPolynomial.X i else 1 + MvPolynomial.X i

private theorem totalDegree_bitMatch_le (i : Fin 2) (b : Bool) :
    (bitMatch i b).totalDegree ≤ 1 := by
  cases b with
  | false =>
    simp only [bitMatch, Bool.false_eq_true, ↓reduceIte]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (by simp) (MvPolynomial.totalDegree_X i).le)
  | true =>
    simp [bitMatch, MvPolynomial.totalDegree_X]

private noncomputable def deg9Selector (b0 b1 : Bool) : MvPolynomial (Fin 2) (BinaryField 4) :=
  bitMatch 0 b0 * bitMatch 1 b1 * (1 + MvPolynomial.X 0 + MvPolynomial.X 0 ^ 7)

private theorem totalDegree_deg9Selector_le (b0 b1 : Bool) :
    (deg9Selector b0 b1).totalDegree ≤ 9 := by
  have h1 : (bitMatch 0 b0 * bitMatch 1 b1).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_bitMatch_le 0 b0) (totalDegree_bitMatch_le 1 b1))
  have hpow : (MvPolynomial.X (R := BinaryField 4) (0 : Fin 2) ^ 7).totalDegree ≤ 7 := by
    have hp := MvPolynomial.totalDegree_pow (MvPolynomial.X (R := BinaryField 4) (0 : Fin 2)) 7
    exact hp.trans (by rw [MvPolynomial.totalDegree_X])
  have h2 : ((1 : MvPolynomial (Fin 2) (BinaryField 4)) +
      MvPolynomial.X 0 + MvPolynomial.X 0 ^ 7).totalDegree ≤ 7 :=
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le
        ((MvPolynomial.totalDegree_add _ _).trans
          (max_le (by simp) ((MvPolynomial.totalDegree_X (0 : Fin 2)).le.trans (by decide))))
        hpow)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)

private theorem eval_deg9Selector (x0 x1 b0 b1 : Bool) :
    MvPolynomial.eval
        (fun i : Fin 2 => BitString.bitVal (BinaryField 4) (if i = 0 then x0 else x1))
        (deg9Selector b0 b1) =
      if x0 = b0 ∧ x1 = b1 then 1 else 0 := by
  have h2 : (1 : BinaryField 4) + 1 = 0 := one_add_one_eq_two.trans CharTwo.two_eq_zero
  have hx01 :
      1 + BitString.bitVal (BinaryField 4) x0 + BitString.bitVal (BinaryField 4) x0 ^ 7 = 1 := by
    cases x0 <;> simp [h2]
  have hm0 :
      MvPolynomial.eval
          (fun i : Fin 2 => BitString.bitVal (BinaryField 4) (if i = 0 then x0 else x1))
          (bitMatch 0 b0) = if x0 = b0 then 1 else 0 := by
    cases x0 <;> cases b0 <;> simp [bitMatch, h2]
  have hm1 :
      MvPolynomial.eval
          (fun i : Fin 2 => BitString.bitVal (BinaryField 4) (if i = 0 then x0 else x1))
          (bitMatch 1 b1) = if x1 = b1 then 1 else 0 := by
    cases x1 <;> cases b1 <;> simp [bitMatch, h2]
  simp only [deg9Selector, map_mul, map_add, map_pow, map_one, MvPolynomial.eval_X, Fin.isValue]
  rw [hm0, hm1]
  simp only [ite_true, hx01, mul_one]
  cases x0 <;> cases b0 <;> cases x1 <;> cases b1 <;> simp

private def bitPairOfIdx4 : Fin 4 → Bool × Bool
  | 0 => (false, false)
  | 1 => (false, true)
  | 2 => (true, false)
  | 3 => (true, true)

private def idx4OfBitPair (b0 b1 : Bool) : Fin 4 :=
  match b0, b1 with
  | false, false => 0
  | false, true => 1
  | true, false => 2
  | true, true => 3

private theorem bitPairOfIdx4_idx4OfBitPair (b0 b1 : Bool) :
    bitPairOfIdx4 (idx4OfBitPair b0 b1) = (b0, b1) := by
  cases b0 <;> cases b1 <;> rfl

-- Toy 2-bit relation and selector polynomial family (`deg9Selector`) used strictly as a finite
-- non-vacuity witness for `hdeg` and `hEncode`.
private def twoBitRel : Unit → Bool × Bool → Bool
  | (), p => p.1 && p.2

private def decTwoBit (bs : BitString 4) : Bool × Bool :=
  (bs ⟨0, by decide⟩, bs ⟨1, by decide⟩)

private noncomputable def twoBitConstraints (_ : Unit) (j : Fin 4) :
    MvPolynomial (Fin 2) (BinaryField 4) :=
  let p := bitPairOfIdx4 j
  if twoBitRel () p = false then deg9Selector p.1 p.2 else 0

private theorem twoBitConstraints_deg : ∀ stmt j, (twoBitConstraints stmt j).totalDegree ≤ 9 := by
  intro stmt j
  dsimp only [twoBitConstraints]
  split_ifs
  · exact totalDegree_deg9Selector_le _ _
  · simp

private theorem twoBitConstraints_encode :
    ∀ stmt raw, twoBitRel stmt (decTwoBit raw) = false →
      ∃ j : Fin 4,
        MvPolynomial.eval (liftBitBlocks betaW1 wirePos2 raw) (twoBitConstraints stmt j) ≠ 0 := by
  intro stmt raw hfalse
  let j := idx4OfBitPair (raw ⟨0, by decide⟩) (raw ⟨1, by decide⟩)
  refine ⟨j, ?_⟩
  have hrel : twoBitRel () (bitPairOfIdx4 j) = false := by
    simpa [j, bitPairOfIdx4_idx4OfBitPair, twoBitRel, decTwoBit] using hfalse
  simp only [twoBitConstraints, hrel, ↓reduceIte, liftBitBlocks_betaW1_eq, eval_deg9Selector]
  rw [bitPairOfIdx4_idx4OfBitPair]
  simp

-- Positive degree-`9` completeness witness on `BinaryField 4`: when `dCorr + u` opens to
-- `(true, true)`, `twoBitConstraints ()` vanishes and `qsScalarBatchCheckRel_complete` accepts
-- every challenge `delta : BinaryField 4 × BinaryField 4`.
example (rows : Fin (2 ^ 4) → BitString 4) (dCorr : BitString 4)
    (h11 :
      ((dCorr + (convertExpandedRows 4 rows).u) ⟨0, by decide⟩) = true ∧
      ((dCorr + (convertExpandedRows 4 rows).u) ⟨1, by decide⟩) = true)
    (delta : BinaryField 4 × BinaryField 4) :
    qsScalarBatchCheckRel 9 (BinaryField.equivFin (w := 4) (by decide)) beta4 betaW1 wirePos2
        twoBitConstraints ()
        (convertExpandedRows 4
          (verifierRows rows (BinaryField.equivFin (w := 4) (by decide) delta.1))).columns
        dCorr
        (honestQSPreMsg 9 beta4 betaW1 wirePos2 twoBitConstraints () rows dCorr)
        delta = true := by
  refine qsScalarBatchCheckRel_complete 9 (BinaryField.equivFin (w := 4) (by decide)) beta4 betaW1
    wirePos2 twoBitConstraints twoBitConstraints_deg () rows dCorr (fun j => ?_) delta
  dsimp only [twoBitConstraints]
  split_ifs with hfalse
  · rw [liftBitBlocks_betaW1_eq, eval_deg9Selector, h11.1, h11.2]
    rcases hp : bitPairOfIdx4 j with ⟨b0, b1⟩
    cases b0 <;> cases b1 <;> simp_all [twoBitRel]
  · simp

private theorem voleithKSBound_binary4_lt_one :
    (voleithKSBound 4 128 (8 + 1 * (2 ^ 4 - 1)) (0 + 1)
      ((4 : ℝ≥0) / (Fintype.card (BinaryField 4) : ℝ≥0) +
        (9 : ℝ≥0) / (Fintype.card (BinaryField 4) : ℝ≥0)) : ℝ≥0∞) < 1 := by
  rw [ENNReal.coe_lt_one_iff, BinaryField.card (w := 4) (by decide)]
  unfold voleithKSBound
  have hnum_le : ((8 + 1 * (2 ^ 4 - 1) : ℕ) : ℝ≥0) *
      (((8 + 1 * (2 ^ 4 - 1) : ℕ) : ℝ≥0) + (2 ^ 4 : ℝ≥0) * ((0 + 1 : ℕ) : ℝ≥0)) ≤ 2 ^ 10 := by
    norm_num
  have hdiv : (((8 + 1 * (2 ^ 4 - 1) : ℕ) : ℝ≥0) *
      (((8 + 1 * (2 ^ 4 - 1) : ℕ) : ℝ≥0) + (2 ^ 4 : ℝ≥0) * ((0 + 1 : ℕ) : ℝ≥0))) /
        (2 ^ 128 : ℝ≥0) ≤ 1 / 16 := by
    have hpow2 : (2 ^ 128 : ℝ≥0) = (2 ^ 10 : ℝ≥0) * 16 * (2 ^ 114 : ℝ≥0) := by
      have : (16 : ℝ≥0) = 2 ^ 4 := by norm_num
      rw [this, ← pow_add, ← pow_add]
    have hden_pos : (0 : ℝ≥0) < (2 ^ 128 : ℝ≥0) := pow_pos (by norm_num) 128
    rw [div_le_iff₀ hden_pos]
    calc
      ((8 + 1 * (2 ^ 4 - 1) : ℕ) : ℝ≥0) *
          (((8 + 1 * (2 ^ 4 - 1) : ℕ) : ℝ≥0) + (2 ^ 4 : ℝ≥0) * ((0 + 1 : ℕ) : ℝ≥0))
        ≤ (2 ^ 10 : ℝ≥0) := hnum_le
      _ ≤ (2 ^ 10 : ℝ≥0) * (2 ^ 114 : ℝ≥0) :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      _ = (1 / 16 : ℝ≥0) * ((2 ^ 10 : ℝ≥0) * 16 * (2 ^ 114 : ℝ≥0)) := by ring
      _ = (1 / 16 : ℝ≥0) * (2 ^ 128 : ℝ≥0) := by rw [← hpow2]
  calc
    (((8 + 1 * (2 ^ 4 - 1) : ℕ) : ℝ≥0) *
        (((8 + 1 * (2 ^ 4 - 1) : ℕ) : ℝ≥0) + (2 ^ 4 : ℝ≥0) * ((0 + 1 : ℕ) : ℝ≥0))) /
          (2 ^ 128 : ℝ≥0) +
      ((0 + 1 : ℕ) : ℝ≥0) * ((4 : ℝ≥0) / ((2 ^ 4 : ℕ) : ℝ≥0) + (9 : ℝ≥0) / ((2 ^ 4 : ℕ) : ℝ≥0))
      ≤ 1 / 16 + 1 * (4 / 16 + 9 / 16) := by
          gcongr
          · norm_num
          · norm_num
          · norm_num
    _ = 14 / 16 := by norm_num
    _ < 1 := by norm_num

-- Instantiates `qsScalarBatchCheckRel_voleithSoundnessError` at `d_zk = 9` over `BinaryField 4`
-- and composes with `voleithMultiVerifyROM_sound_bound` to obtain a strict `< 1` failure bound
-- on toy counts (`d = 4`, `m = 1`, `Q_leaf = 8`, `Q_FS = 0`).
example {α : Type}
    (expand : BitString 4 → BitString 4)
    (A : ProbOracleComp
      (VOLEITHMultiVerifySpec 4 4 128 4 Unit ℕ ℕ (Fin 4 → Fin 9 → BinaryField 4)
        (BinaryField 4 × BinaryField 4)) α)
    (hm : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) A 1)
    (hleaf : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithLeafCost)) A 8)
    (hfs : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithFSCost)) A 0) :
    let idxOfC := BinaryField.equivFin (w := 4) (by decide)
    let checkRel := qsScalarBatchCheckRel 9 idxOfC beta4 betaW1 wirePos2 twoBitConstraints
    ((ProbOracleComp.runWith
        (voleithMultiVerifyHandler expand decTwoBit
          (fun delta : BinaryField 4 × BinaryField 4 => idxOfC delta.1) twoBitRel checkRel)
        A (([], []), false)).map fun (_, _, bad) => bad) true < 1 := by
  let idxOfC := BinaryField.equivFin (w := 4) (by decide)
  let checkRel := qsScalarBatchCheckRel 9 idxOfC beta4 betaW1 wirePos2 twoBitConstraints
  have hinj : Function.Injective (fun c : BinaryField 4 => faestChallengeF beta4 (idxOfC c)) :=
    faestChallengeF_beta4_injective.comp idxOfC.injective
  have hSound :
      VOLEITHSoundnessError decTwoBit (fun delta : BinaryField 4 × BinaryField 4 => idxOfC delta.1)
        twoBitRel checkRel
        ((4 : ℝ≥0) / (Fintype.card (BinaryField 4) : ℝ≥0) +
          (9 : ℝ≥0) / (Fintype.card (BinaryField 4) : ℝ≥0)) :=
    qsScalarBatchCheckRel_voleithSoundnessError 9 decTwoBit twoBitRel idxOfC beta4 hinj betaW1
      wirePos2 twoBitConstraints twoBitConstraints_deg twoBitConstraints_encode
  have hle := voleithMultiVerifyROM_sound_bound expand decTwoBit
    (fun delta : BinaryField 4 × BinaryField 4 => idxOfC delta.1) twoBitRel checkRel hSound A
    hm hleaf hfs
  exact lt_of_le_of_lt hle voleithKSBound_binary4_lt_one

-- Boundary regression: with `|F| = |C_qs| = 2`, the bound `t / |F| + 9 / |C_qs|` is at least `1`
-- for every `t`, so `qsScalarBatchCheckRel_voleithSoundnessError` gives a vacuous bound there.
example (t : ℕ) :
    1 ≤ (t : ℝ≥0) / (Fintype.card (BinaryField 1) : ℝ≥0) +
      (9 : ℝ≥0) / (Fintype.card (BinaryField 1) : ℝ≥0) := by
  rw [BinaryField.card (w := 1) (by decide)]
  have h9 : (1 : ℝ≥0) ≤ (9 : ℝ≥0) / ((2 ^ 1 : ℕ) : ℝ≥0) := by
    rw [le_div_iff₀ (by positivity)]
    norm_num
  exact le_add_of_nonneg_of_le (by positivity) h9

-- Boundary regression: a degenerate zero basis `beta = 0` collapses `faestChallengeF` and fails
-- injectivity (`LinearIndependent (ZMod 2) beta` in
-- `faestChallengeF_injective_of_linearIndependent` cannot be dropped).
example :
    ¬ Function.Injective (faestChallengeF (fun _ : Fin 4 => (0 : BinaryField 4))) := by
  intro hinj
  have h01 : (0 : Fin (2 ^ 4)) = (1 : Fin (2 ^ 4)) := hinj (by simp [faestChallengeF])
  exact absurd h01 (by decide)

-- Concrete `BinaryField 4` (`|F| = |C_qs| = 16`, `t = 4`, `d_zk = 9`) instantiation of
-- `qsScalarBatchCheck_succWithin` on a randomized adversary mixing valid and invalid witnesses
-- (strict `< 1` soundness bound `4 / 16 + 9 / 16 = 13 / 16 < 1`, no external `hfalse` hypothesis).
example :
    let idxOfC := BinaryField.equivFin (w := 4) (by decide)
    let mixAdv : QSScalarBatchAdv (BinaryField 4) Unit Bool 4 4 9 4 :=
      ⟨PMF.uniformOfFintype Bool, fun _ => (), fun _ _ _ => false,
        fun b i => if i = 0 then b else false, fun _ _ _ => 0⟩
    Cslib.Crypto.Game.succProbability
        (qsScalarBatchCheckGame 9 decTwoBit twoBitRel idxOfC beta4 betaW1 wirePos2
          twoBitConstraints mixAdv) ≤
      (4 : ℝ≥0) / (Fintype.card (BinaryField 4) : ℝ≥0) +
        (9 : ℝ≥0) / (Fintype.card (BinaryField 4) : ℝ≥0) ∧
    (4 : ℝ≥0) / (Fintype.card (BinaryField 4) : ℝ≥0) +
      (9 : ℝ≥0) / (Fintype.card (BinaryField 4) : ℝ≥0) < 1 := by
  intro idxOfC mixAdv
  have hinj : Function.Injective (fun c : BinaryField 4 => faestChallengeF beta4 (idxOfC c)) :=
    faestChallengeF_beta4_injective.comp idxOfC.injective
  refine ⟨qsScalarBatchCheck_succWithin (Adversary := Unit) (Resource := Unit)
      (F := fun _ => BinaryField 4) (C_qs := fun _ => BinaryField 4) (S := fun _ => Bool)
      (d := fun _ => 4) (rowLen := fun _ => 4) (n := fun _ => 2) (wBits := fun _ => 1)
      (t := fun _ => 4) (fun _ => 9) (fun _ => decTwoBit) twoBitRel (fun _ => idxOfC)
      (fun _ => beta4) (fun _ => hinj) (fun _ => betaW1) (fun _ => wirePos2)
      (fun _ => twoBitConstraints) (fun _ => twoBitConstraints_deg)
      (fun _ => twoBitConstraints_encode) (fun _ _ => mixAdv) (fun _ _ _ => True)
      0 () () trivial, ?_⟩
  rw [BinaryField.card (w := 4) (by decide)]
  exact NNReal.coe_lt_coe.mp (by norm_num)

end CslibFrontierTests.Crypto.VOLEHigherDegreeSoundness
