/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.NondetTuring.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.WordRAM.Native

/-!
# Unified `CoreQuery` complexity calculus (`coreT`) and trace-checking bounds

Packages the unified query type `CoreQuery` covering both scalar-output (`Sum.inl`) and
list-output (`Sum.inr`) additive Word-RAM verification, its quasilinear budget `coreT`, generic
`CoreComp` combinators (`core_streamMap_inO`, `core_streamFold`, `core_foldl_finish` via
`ComputableInOWithOutput.streamFold_pair_final`, `core_memBlock_inO`), and the prefilter,
snapshot-decoding, and trace-checking bounds (`core_pre_snaps_halt`).

## Main definitions

* `Cslib.WordRAM.CoreQuery`, `Cslib.WordRAM.encCoreQuery`, `Cslib.WordRAM.CoreIn`: unified
  verification query and paired certificate input.
* `Cslib.WordRAM.coreN`, `Cslib.WordRAM.coreW`, `Cslib.WordRAM.coreT`, `Cslib.WordRAM.CoreComp`:
  unified quasilinear budget and `ComputableInOWithOutput` predicate.
* `Cslib.WordRAM.corePrePred`, `Cslib.WordRAM.coreSafeSnaps`, `Cslib.WordRAM.coreHaltFn`:
  guarded prefilter, decoded snapshots, and trace-checking stages.

## Main results

* `Cslib.WordRAM.core_foldl_finish`: single-pass streaming fold with finalizer in `CoreComp`.
* `Cslib.WordRAM.core_memBlock_inO`: quasilinear emission of contiguous memory-block events.
* `Cslib.WordRAM.core_pre_snaps_halt`: combined quasilinear bounds for prefiltering, snapshot
  decoding, and trace checking.
-/

namespace Cslib.WordRAM

open Turing
open Turing.MultiTapeTM (encBits encBool encNat encUnary encProd encList encOption encSum encFinFn
  encFinFn_apply length_encFinFn_le undelimit dropDelimited frames ofBits listMax streamState
  streamRun streamRun_streamEmit streamState_inv_exact ComputableInDegree length_encProd
  length_encList_le length_encNat_eq_size length_undelimit_le computableInDegree_frames
  computableInPolyTime_frames computableInO_streamMapWith encBool_length_le_two le_listMax
  listMax_le encList_append encBits_apply encUnary_apply encOption_some pow_scale_le_of_pos)

private abbrev TMPoly {α β : Type*} (f : α → β) (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    Prop := MultiTapeTM.ComputableInPolyTime f encA encB

/-- Encoded length upper bound for `MemEvent`. -/
public theorem length_encMemEvent_le (e : MemEvent) : (encMemEvent e).length ≤
    4 * ((encNat e.addr).length + (encNat e.time).length + (encNat e.val).length + 4) := by
  rw [encMemEvent_apply, encMemEventFields, length_encProd, length_encProd, length_encProd]
  have := encBool_length_le_two e.isWrite
  dsimp only
  omega

private structure BlockEvState where
  base : ℕ
  time : ℕ
  isWrite : Bool
  idx : ℕ
  deriving DecidableEq

private enc_structure encBlockEvState : BlockEvState where
  base : encNat, time : encNat, isWrite : encBool, idx : encNat

/-- Encoded length upper bound for `zeroSnap r`. -/
public theorem length_encTraceSnap_zero (r : ℕ) :
    (encTraceSnap r (zeroSnap r)).length ≤ r + 4 := by
  rw [encTraceSnap_apply, encTraceSnapFields, length_encProd]
  have h0 : (encNat 0).length = 0 := by decide
  have hregs :=
    length_encFinFn_le r encNat (zeroSnap r).regs (bound := 0) fun _ => by simp [zeroSnap]
  dsimp only [zeroSnap] at hregs ⊢
  rw [h0]
  omega

private theorem length_haltOutputRegAt_le {r : ℕ} (p : Program .additive r) (s : TraceSnap r) :
    (encOption encNat (haltOutputRegAt s 0 p)).length ≤ (encTraceSnap r s).length + 2 := by
  rw [haltOutputRegAt_eq]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  cases p[s.pc]? with
  | none => simp
  | some ins =>
    cases ins with
    | halt i =>
      simp only [encOption_some, List.length_cons]
      have : (encNat (s.regs i)).length ≤ (encFinFn r encNat s.regs).length := by
        rw [encFinFn_apply]
        exact MultiTapeTM.length_le_encList_of_mem encNat (List.mem_ofFn.mpr ⟨i, rfl⟩)
      have := encTraceSnap_regs_length_le r s
      omega
    | _ => simp

/-- Length and field-size bounds on memory events emitted by `traceMemEventsAux`. -/
public theorem traceMemEventsAux_bounds {r : ℕ} (p : Program .additive r)
    (started : Bool) (idx : ℕ) (prev : TraceSnap r) (snaps : List (TraceSnap r)) :
    (traceMemEventsAux p started idx prev snaps).length ≤ snaps.length ∧
    ∀ e ∈ traceMemEventsAux p started idx prev snaps, e.time ≤ idx + snaps.length ∧
      (encNat e.addr).length ≤ max (encTraceSnap r prev).length
        (listMax (fun s => (encTraceSnap r s).length) snaps) ∧
      (encNat e.val).length ≤ max (encTraceSnap r prev).length
        (listMax (fun s => (encTraceSnap r s).length) snaps) := by
  induction snaps generalizing started idx prev with
  | nil => exact ⟨by simp [traceMemEventsAux], fun _ h => by simp [traceMemEventsAux] at h⟩
  | cons cur rest ih =>
    have hcur_le := le_listMax (f := fun s => (encTraceSnap r s).length)
      (List.mem_cons_self (a := cur) (l := rest))
    have hrest_max : listMax (fun s => (encTraceSnap r s).length) rest ≤
        listMax (fun s => (encTraceSnap r s).length) (cur :: rest) :=
      listMax_le fun s hs =>
        le_listMax (f := fun s => (encTraceSnap r s).length) (List.mem_cons_of_mem cur hs)
    cases started
    · obtain ⟨hl, hm⟩ := ih true 0 cur
      exact ⟨by simp only [traceMemEventsAux, List.length_cons]; omega, fun e he => by
        obtain ⟨h1, h2, h3⟩ := hm e he
        exact ⟨by simp only [List.length_cons]; omega, by omega, by omega⟩⟩
    · obtain ⟨hl, hm⟩ := ih true (idx + 1) cur
      have hstep_len : (stepMemEventsAt (idx + 1) prev cur 0 p).length ≤ 1 := by
        rw [stepMemEventsAt_eq]
        simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
        cases p[prev.pc]? with
        | none => simp
        | some ins =>
          cases ins with
          | op o => cases o <;> simp
          | _ => simp
      refine ⟨by simp only [traceMemEventsAux, List.length_append, List.length_cons]; omega,
        fun e he => ?_⟩
      rcases List.mem_append.mp he with he | he
      · rw [stepMemEventsAt_eq] at he
        simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at he
        cases hp : p[prev.pc]? with
        | none => simp [hp] at he
        | some ins =>
          rw [hp] at he
          have hreg : ∀ (s : TraceSnap r) (i : Fin r),
              (encNat (s.regs i)).length ≤ (encTraceSnap r s).length := fun s i =>
            (MultiTapeTM.length_le_encList_of_mem encNat (List.mem_ofFn.mpr ⟨i, rfl⟩)).trans
              (encTraceSnap_regs_length_le r s)
          cases ins with
          | op o =>
            cases o with
            | load d a =>
              simp only [stepMemEvents_load, List.mem_singleton] at he
              subst he
              exact ⟨by simp only [List.length_cons]; omega, (hreg prev a).trans (le_max_left _ _),
                ((hreg cur d).trans hcur_le).trans (le_max_right _ _)⟩
            | store a s =>
              simp only [stepMemEvents_store, List.mem_singleton] at he
              subst he
              exact ⟨by simp only [List.length_cons]; omega, (hreg prev a).trans (le_max_left _ _),
                (hreg prev s).trans (le_max_left _ _)⟩
            | _ => simp at he
          | _ => simp at he
      · obtain ⟨h1, h2, h3⟩ := hm e he
        exact ⟨by simp only [List.length_cons]; omega, by omega, by omega⟩

/-! ### Unified `CoreQuery` complexity calculus (`coreT`) -/

/-- Unified query record for `verifyAdditiveCore`, supporting both word output (`Sum.inl`) and
list output (`Sum.inr`). -/
public structure CoreQuery where
  /-- Word bit-width of the simulated Word-RAM. -/
  w : ℕ
  /-- Input word list loaded into memory. -/
  input : List ℕ
  /-- Upper bound on the number of execution steps. -/
  stepBound : ℕ
  /-- Expected output specification: scalar (`Sum.inl`) or output word list (`Sum.inr`). -/
  outSpec : ℕ ⊕ List ℕ

/-- Framed tuple encoding of `CoreQuery`. -/
public enc_structure encCoreQuery : CoreQuery where
  w : encNat, input : (encList encNat), stepBound : encNat,
  outSpec : (encSum encNat (encList encNat))

/-- Paired input `(query, cert)` to `verifyAdditiveCore`. -/
public abbrev CoreIn := CoreQuery × List Bool

/-- Encoding of `CoreIn`. -/
public abbrev encCoreIn : CoreIn ↪ List Bool := encProd encCoreQuery encBits

/-- Length of the expected output list (`0` for scalar output specifications). -/
@[expose] public def outSpecLen : ℕ ⊕ List ℕ → ℕ
  | .inl _ => 0
  | .inr l => l.length

/-- Maximum encoded bit-length of expected output words in `outSpec`. -/
@[expose] public def outSpecMaxBits : ℕ ⊕ List ℕ → ℕ
  | .inl v => (encNat v).length
  | .inr l => listMax (fun x => (encNat x).length) l

/-- Combined linear problem-size parameter `|input| + outSpecLen + stepBound + 1`. -/
@[expose] public def coreN (qc : CoreQuery × List Bool) : ℕ :=
  qc.1.input.length + outSpecLen qc.1.outSpec + qc.1.stepBound + 1

/-- Per-element width/logarithmic factor for `CoreIn`. -/
@[expose] public def coreW (qc : CoreQuery × List Bool) : ℕ :=
  qc.1.w + listMax (fun x => (encNat x).length) qc.1.input + outSpecMaxBits qc.1.outSpec +
    Nat.size (coreN qc) + 1

/-- Unified quasilinear time/space budget `coreT d qc` at polylog/width exponent `d`. -/
@[expose] public def coreT (d : ℕ) (qc : CoreQuery × List Bool) : ℕ :=
  qc.2.length * (Nat.size (qc.1.w + qc.1.stepBound + 1) + 1) ^ d + coreN qc * (coreW qc) ^ d

/-- Quasilinear `ComputableInOWithOutput` predicate on `CoreIn` at polylog/width exponent `D`. -/
public abbrev CoreComp {α : Type} (f : CoreIn → α) (encA : α ↪ List Bool) (D : ℕ) : Prop :=
  MultiTapeTM.ComputableInOWithOutput f encCoreIn encA (coreT D) (coreT D)

public theorem length_encCoreIn_le (qc : CoreIn) :
    (encProd encCoreQuery encBits qc).length ≤ 64 * coreT 2 qc := by
  rcases qc with ⟨⟨w, inp, sb, os⟩, cert⟩
  rw [length_encProd, encCoreQuery_apply, encCoreQueryFields, length_encProd, length_encProd,
    length_encProd, encBits_apply]
  dsimp only [coreT, coreN, coreW]
  set N := inp.length + outSpecLen os + sb + 1
  set W := w + listMax (fun x => (encNat x).length) inp + outSpecMaxBits os + Nat.size N + 1
  have hW_sq : W ≤ W ^ 2 := Nat.le_self_pow (by decide) W
  have h1N : 1 ≤ N := by
    dsimp only [N]
    omega
  have h1W : 1 ≤ W := by
    dsimp only [W]
    omega
  have hw_len : (encNat w).length ≤ W := by
    rw [length_encNat_eq_size]
    exact (Nat.size_le_self w).trans (by dsimp only [W]; omega)
  have hsb_len : (encNat sb).length ≤ W := by
    rw [length_encNat_eq_size]
    exact (Nat.size_le_size (by omega : sb ≤ N)).trans (by dsimp only [W]; omega)
  have hinp_len : (encList encNat inp).length ≤ 2 * (N * W ^ 2) :=
    (length_encList_le encNat inp fun _ hx =>
      le_listMax (f := fun a => (encNat a).length) hx).trans
      ((Nat.mul_le_mul (by dsimp only [N]; omega : inp.length ≤ N)
        (by dsimp only [W] at hW_sq ⊢; omega :
          2 * listMax (fun x => (encNat x).length) inp + 1 ≤ 2 * W ^ 2)).trans_eq (by ring))
  have hos_len : (encSum encNat (encList encNat) os).length ≤ 2 * (N * W ^ 2) + 1 := by
    have hmul : (outSpecLen os + 1) * (2 * outSpecMaxBits os + 1) ≤ 2 * (N * W ^ 2) :=
      (Nat.mul_le_mul (by dsimp only [N]; omega : outSpecLen os + 1 ≤ N)
        (by dsimp only [W] at hW_sq ⊢; omega : 2 * outSpecMaxBits os + 1 ≤ 2 * W ^ 2)).trans_eq
        (by ring)
    cases os with
    | inl v =>
      simp [outSpecLen, outSpecMaxBits] at hmul ⊢
      omega
    | inr l =>
      have hl := length_encList_le encNat l fun _ hx =>
        le_listMax (f := fun a => (encNat a).length) hx
      rw [MultiTapeTM.encSum_inr, List.length_cons]
      dsimp only [outSpecLen, outSpecMaxBits] at hmul ⊢
      nlinarith
  have hW_NW : W ≤ N * W ^ 2 := hW_sq.trans (Nat.le_mul_of_pos_left _ h1N)
  have hcert_le : cert.length ≤ cert.length * (Nat.size (w + sb + 1) + 1) ^ 2 :=
    Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have : 1 ≤ N * W ^ 2 := Nat.mul_pos h1N (Nat.pow_pos h1W)
  omega

public theorem coreT_mono_exp {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (qc : CoreIn) :
    coreT d₁ qc ≤ coreT d₂ qc :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) h))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by dsimp only [coreW]; omega) h))

public theorem coreW_pow_le {c d D x : ℕ} (hc : 1 ≤ c) (hd : d ≤ D)
    {qc : CoreIn} (hx : x ≤ c * coreW qc) : x ^ d ≤ c ^ D * (coreW qc) ^ D :=
  pow_scale_le_of_pos hc (Nat.succ_pos _) hd hx

public theorem core_mul_pow_T {cN c d D a x : ℕ} (hc : 1 ≤ c) (hd : d ≤ D)
    {qc : CoreIn} (ha : a ≤ cN * coreN qc) (hx : x ≤ c * coreW qc) :
    a * x ^ d ≤ cN * c ^ D * coreT D qc :=
  ((Nat.mul_le_mul ha (coreW_pow_le hc hd hx)).trans_eq (by ring)).trans
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

public theorem coreW_pow_le_coreT {D : ℕ} (qc : CoreIn) : (coreW qc) ^ D ≤ coreT D qc :=
  (Nat.le_mul_of_pos_left _ (by dsimp only [coreN]; omega)).trans (Nat.le_add_left _ _)

public theorem coreNW_le_coreT {D : ℕ} (hD : 1 ≤ D) (qc : CoreIn) :
    coreN qc * coreW qc ≤ coreT D qc :=
  (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)).trans (Nat.le_add_left _ _)

public theorem core_encList_le {α : Type} (encA : α ↪ List Bool) {D cN K : ℕ}
    (hD : 1 ≤ D) (hK : 1 ≤ K) {L : List α} {qc : CoreIn}
    (hl : L.length ≤ cN * coreN qc) (he : ∀ a ∈ L, (encA a).length ≤ K * coreW qc) :
    (encList encA L).length ≤ 3 * cN * K * coreT D qc := by
  have h1W : 1 ≤ coreW qc := by
    dsimp only [coreW]
    omega
  exact (((length_encList_le encA L he).trans (Nat.mul_le_mul hl
    (by nlinarith : 2 * (K * coreW qc) + 1 ≤ 3 * K * coreW qc))).trans_eq (by ring)).trans
    (Nat.mul_le_mul_left _ (coreNW_le_coreT hD qc))

public theorem coreW_pos (qc : CoreIn) : 1 ≤ coreW qc := by
  dsimp only [coreW]
  omega

public theorem coreN_pos (qc : CoreIn) : 1 ≤ coreN qc := by
  dsimp only [coreN]
  omega

public theorem core_in_le {D : ℕ} (hD : 2 ≤ D) (qc : CoreIn) :
    (encCoreIn qc).length ≤ 64 * coreT D qc :=
  (length_encCoreIn_le qc).trans (Nat.mul_le_mul_left 64 (coreT_mono_exp hD qc))

public theorem core_lift {α : Type} {encA : α ↪ List Bool} {f : CoreIn → α} {d D : ℕ} (hd : d ≤ D)
    (hf : CoreComp f encA d) : CoreComp f encA D :=
  hf.weaken_same 1 fun qc => (coreT_mono_exp hd qc).trans (by omega)

public theorem core_of_linear {α : Type} {encA : α ↪ List Bool} {f : CoreIn → α}
    (hf : MultiTapeTM.ComputableInOWithOutput f encCoreIn encA (fun qc => (encCoreIn qc).length)
      (fun qc => (encCoreIn qc).length)) {D : ℕ} (hD : 2 ≤ D) : CoreComp f encA D :=
  hf.weaken_same 64 fun qc => (core_in_le hD qc).trans (by omega)

public theorem core_const {α : Type} {encA : α ↪ List Bool} (v : α) {D : ℕ} (hD : 2 ≤ D) :
    CoreComp (fun _ : CoreIn => v) encA D :=
  core_of_linear ((MultiTapeTM.ComputableInOWithOutput.const v).weaken_same 1 fun _ => by omega) hD

public theorem core_ite {α : Type} {encA : α ↪ List Bool} {b : CoreIn → Bool}
    {f g : CoreIn → α} {D : ℕ} (hD : 2 ≤ D) (hb : CoreComp b encBool D) (hf : CoreComp f encA D)
    (hg : CoreComp g encA D) : CoreComp (fun qc => if b qc then f qc else g qc) encA D :=
  (hb.ite hf hg).weaken_same 128 fun qc => by
    have := core_in_le hD qc
    cases b qc <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private theorem core_prod {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : CoreIn → α} {g : CoreIn → β} {D₁ D₂ : ℕ} (hD₁ : 2 ≤ D₁) (hf : CoreComp f encA D₁)
    (hg : CoreComp g encB D₂) :
    CoreComp (fun qc => (f qc, g qc)) (encProd encA encB) (max D₁ D₂) :=
  (hf.prod hg).weaken_same 128 fun qc => by
    have := coreT_mono_exp (le_max_left D₁ D₂) qc
    have := coreT_mono_exp (le_max_right D₁ D₂) qc
    have := core_in_le (hD₁.trans (le_max_left D₁ D₂)) qc
    omega

public theorem core_prod_same {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : CoreIn → α} {g : CoreIn → β} {D : ℕ} (hD : 2 ≤ D) (hf : CoreComp f encA D)
    (hg : CoreComp g encB D) : CoreComp (fun qc => (f qc, g qc)) (encProd encA encB) D := by
  simpa only [max_self] using core_prod hD hf hg

public theorem core_natLen_le_W {k : ℕ} {qc : CoreIn} (hk : k ≤ coreN qc) :
    (encNat k).length ≤ coreW qc := by
  rw [length_encNat_eq_size]
  exact (Nat.size_le_size hk).trans (by dsimp only [coreW]; omega)

public theorem core_wLen_le_W (qc : CoreIn) : (encNat qc.1.w).length ≤ coreW qc := by
  rw [length_encNat_eq_size]
  exact (Nat.size_le_self _).trans (by dsimp only [coreW]; omega)

public theorem memBlockEvents_encLen_le {base time : ℕ} {isW : Bool} {xs : List ℕ} {K : ℕ}
    {qc : CoreIn} (hb : (encNat base).length ≤ K * coreW qc)
    (ht : (encNat time).length ≤ coreW qc) (hxl : xs.length + 1 ≤ coreN qc)
    (hxm : listMax (fun a => (encNat a).length) xs ≤ coreW qc) :
    (memBlockEvents base time isW xs).length ≤ coreN qc ∧
    ∀ e ∈ memBlockEvents base time isW xs, (encMemEvent e).length ≤ (4 * K + 40) * coreW qc := by
  refine ⟨by simp [memBlockEvents]; omega, fun e he => ?_⟩
  have hlen := length_encMemEvent_le e
  unfold memBlockEvents at he
  rw [List.mem_append, List.mem_map, List.mem_singleton] at he
  have := coreW_pos qc
  have : (4 * K + 40) * coreW qc = 4 * (K * coreW qc) + 40 * coreW qc := by ring
  rcases he with ⟨⟨x, idx⟩, hzip, rfl⟩ | rfl
  · have hxm' := (le_listMax (f := fun a => (encNat a).length)
      (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hzip))).trans hxm
    have := core_natLen_le_W (k := idx) (qc := qc)
      (by have := List.snd_lt_of_mem_zipIdx hzip; omega)
    have : (encNat (base + 1 + idx)).length ≤ (encNat base).length + (encNat idx).length + 3 := by
      simp only [length_encNat_eq_size]
      have ha1 := Nat.size_add_le (base + 1) idx
      have ha2 := Nat.size_add_le base 1
      rw [show (1 : ℕ).size = 1 by decide] at ha2
      omega
    dsimp only at hxm' hlen ⊢
    omega
  · have := core_natLen_le_W (k := xs.length) (qc := qc) (by omega)
    dsimp only at hlen ⊢
    omega

public theorem core_poly_of_coreW {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {g : α → β} (hg : MultiTapeTM.ComputableInPolyTime g encA encB) :
    ∃ dg, ∀ {f : CoreIn → α} {D K : ℕ}, CoreComp f encA D →
      (∀ qc, (encA (f qc)).length ≤ K * coreW qc) →
      CoreComp (fun qc => g (f qc)) encB (max D dg) := by
  obtain ⟨dg, _, hgDeg⟩ := hg.exists_degree
  refine ⟨dg, fun {f D K} hf hlen =>
    (hgDeg.inO.comp hf).weaken_same ((K + 1) ^ max D dg + 2) fun qc => ?_⟩
  have h1W := coreW_pos qc
  have hD := coreT_mono_exp (le_max_left D dg) qc
  have hpow := (coreW_pow_le (c := K + 1) (D := max D dg) (by omega) (le_max_right D dg)
    (by have := hlen qc; nlinarith : (encA (f qc)).length + 1 ≤ (K + 1) * coreW qc)).trans
    (Nat.mul_le_mul_left _ (coreW_pow_le_coreT qc))
  have := Nat.one_le_pow (max D dg) (K + 1) (by omega)
  nlinarith

public theorem core_streamMap_inO {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (f : α → β) (hf : MultiTapeTM.ComputableInPolyTime f encA encB) :
    ∃ dm, ∀ {elems : CoreIn → List α} {D cN K : ℕ},
      CoreComp elems (encList encA) D →
      (∀ qc, (elems qc).length + 1 ≤ cN * coreN qc) →
      (∀ qc a, a ∈ elems qc → (encA a).length ≤ K * coreW qc) →
      CoreComp (fun qc => (elems qc).map f) (encList encB) (max D dm) := by
  obtain ⟨dm, hm⟩ := MultiTapeTM.ComputableInOWithOutput.streamMap hf
  refine ⟨max dm 1, fun {elems D cN K} hA hlen hel => ?_⟩
  let D1 := max D (max dm 1)
  have h1D1 : 1 ≤ D1 := (le_max_right dm 1).trans (le_max_right D _)
  have hdm : dm ≤ D1 := (le_max_left dm 1).trans (le_max_right D _)
  refine (hm.comp hA).weaken_same (cN * (K + 1) ^ D1 + 3 * cN * (K + 1) + 4) fun qc => ?_
  have hT : coreT D qc ≤ coreT D1 qc := coreT_mono_exp (le_max_left D _) qc
  have h1W := coreW_pos qc
  have hmax := listMax_le (hel qc)
  have hmul := core_mul_pow_T (cN := cN) (c := K + 1) (D := D1) (by omega) hdm
    (hlen qc) (by nlinarith : listMax (fun a => (encA a).length) (elems qc) + 1 ≤
      (K + 1) * coreW qc)
  have henc := core_encList_le encA (D := D1) (cN := cN) (K := K + 1) h1D1 (Nat.succ_pos K)
    (by have := hlen qc; omega)
    fun a ha => (hel qc a ha).trans (Nat.mul_le_mul_right _ (Nat.le_succ K))
  have hsp : (cN * (K + 1) ^ D1 + 3 * cN * (K + 1) + 4) * (coreT D1 qc + 1) =
      cN * (K + 1) ^ D1 * coreT D1 qc + 3 * cN * (K + 1) * coreT D1 qc + 4 * coreT D1 qc +
        (cN * (K + 1) ^ D1 + 3 * cN * (K + 1) + 4) := by ring
  dsimp only [D1] at hT hmul henc hsp ⊢
  omega

private theorem core_stream_pow_bounds {qc : CoreIn} {cN c D df m x : ℕ}
    (hcN : 1 ≤ cN) (hc : 1 ≤ c) (hdf : df ≤ D)
    (hm : m ≤ cN * coreN qc) (hx : x ≤ c * coreW qc) :
    m * x ^ df ≤ cN * c ^ D * coreT D qc ∧ x ^ df ≤ cN * c ^ D * coreT D qc :=
  ⟨core_mul_pow_T hc hdf hm hx,
   ((coreW_pow_le hc hdf hx).trans (Nat.mul_le_mul_left _ (coreW_pow_le_coreT qc))).trans
     (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hcN))⟩

public theorem core_streamFold {α σ β : Type} {encA : α ↪ List Bool} {encS : σ ↪ List Bool}
    {encB : β ↪ List Bool} (next : σ × α → σ) (emit : σ × α → List β)
    (hnext : MultiTapeTM.ComputableInPolyTime next (encProd encS encA) encS)
    (hemit : MultiTapeTM.ComputableInPolyTime emit (encProd encS encA) (encList encB)) :
    ∃ df, ∀ {init : CoreIn → σ} {elems : CoreIn → List α} {D cN K cB : ℕ},
      2 ≤ D → CoreComp init encS D → CoreComp elems (encList encA) D →
      ∀ (g : CoreIn → List β),
      (∀ qc, g qc = streamRun next emit (init qc) (elems qc)) →
      (∀ qc, (elems qc).length + 1 ≤ cN * coreN qc) →
      (∀ qc j, j ≤ (elems qc).length →
        (encS (streamState (init qc) next (elems qc) j)).length ≤ K * coreW qc) →
      (∀ qc a, a ∈ elems qc → (encA a).length ≤ K * coreW qc) →
      (∀ qc, (encList encB (g qc)).length ≤ cB * (coreN qc * coreW qc)) →
      CoreComp g (encList encB) (max D df) := by
  obtain ⟨df, hsf⟩ := MultiTapeTM.ComputableInOWithOutput.streamFold (encA := encA) (encS := encS)
    (encB := encB) (encIn := encProd encS (encList encA)) Prod.fst Prod.snd (fun _ => rfl)
    hnext hemit
    (g := fun r : σ × List α => streamRun next emit r.1 r.2)
    (fun r => streamRun_streamEmit encB next emit r.1 r.2)
    (lMax := fun r => (encS r.1).length + listMax (fun a => (encA a).length) r.2 +
      listMax (fun j => (encS (streamState r.1 next r.2 j)).length) (List.range (r.2.length + 1)))
    (B := fun r => (encList encB (streamRun next emit r.1 r.2)).length) 1
    (fun r j hj => (le_listMax (f := fun k => (encS (streamState r.1 next r.2 k)).length)
      (List.mem_range.mpr (by omega : j < r.2.length + 1))).trans (by omega))
    (fun r j hj => by
      have := le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj)
      omega)
    ⟨1, fun _ => by omega⟩
  refine ⟨df, fun {init elems D cN K cB} hD hS hA g hg hlen hst hel hout => ?_⟩
  have hcN : 1 ≤ cN := by
    have h0 := hlen (⟨0, [], 0, .inl 0⟩, [])
    rcases Nat.eq_zero_or_pos cN with rfl | h
    · simp at h0
    · exact h
  let D' := max D df
  let M := cN * (3 * K + 1) ^ D' + 3 * cN * (K + 1) + 3 * K + cB + 8
  suffices hbd : ∀ qc, _ ∧ _ from
    (((hsf.comp (core_prod_same hD hS hA)).of_enc_eq (g := g)
      fun qc => congrArg (encList encB) (hg qc)).weaken
      ⟨M, fun qc => (hbd qc).1⟩ ⟨M, fun qc => (hbd qc).2⟩)
  intro qc
  dsimp only [Function.comp_apply, D', M]
  have hD' : 2 ≤ max D df := hD.trans (le_max_left _ _)
  have hT := coreT_mono_exp (le_max_left D df) qc
  have h1W := coreW_pos qc
  have h1N := coreN_pos qc
  have hs0 : (encS (init qc)).length ≤ K * coreW qc := by
    simpa only [streamState, List.take_zero, List.foldl_nil] using hst qc 0 (Nat.zero_le _)
  have hmaxA := listMax_le (hel qc)
  have hmaxS : listMax (fun j => (encS (streamState (init qc) next (elems qc) j)).length)
      (List.range ((elems qc).length + 1)) ≤ K * coreW qc :=
    listMax_le fun j hj => hst qc j (by have := List.mem_range.mp hj; omega)
  have hsum : (encS (init qc)).length + listMax (fun a => (encA a).length) (elems qc) +
      listMax (fun j => (encS (streamState (init qc) next (elems qc) j)).length)
        (List.range ((elems qc).length + 1)) + 1 ≤ (3 * K + 1) * coreW qc := by nlinarith
  have hNW := coreNW_le_coreT (D := max D df) (by omega) qc
  obtain ⟨hmul, hpow_cN⟩ := core_stream_pow_bounds hcN (by omega) (le_max_right D df)
    (hlen qc) hsum
  have hpair : (encProd encS (encList encA) (init qc, elems qc)).length ≤
      (3 * cN * (K + 1) + 3 * K + 2) * coreT (max D df) qc := by
    rw [length_encProd]
    dsimp only
    have h1 := core_encList_le encA (D := max D df) (cN := cN) (K := K + 1) (by omega)
      (Nat.succ_pos K) (by have := hlen qc; omega)
      fun a ha => (hel qc a ha).trans (Nat.mul_le_mul_right _ (Nat.le_succ K))
    have h2 := (by nlinarith : 2 * (K * coreW qc) + 1 ≤ (3 * K + 2) * (coreN qc * coreW qc)).trans
      (Nat.mul_le_mul_left _ hNW)
    have : (3 * cN * (K + 1) + 3 * K + 2) * coreT (max D df) qc =
        3 * cN * (K + 1) * coreT (max D df) qc + (3 * K + 2) * coreT (max D df) qc := by ring
    omega
  have hB : (encList encB (streamRun next emit (init qc) (elems qc))).length ≤
      cB * coreT (max D df) qc := by
    rw [← hg qc]
    exact (hout qc).trans (Nat.mul_le_mul_left cB hNW)
  have hsp : (cN * (3 * K + 1) ^ max D df + 3 * cN * (K + 1) + 3 * K + cB + 8) *
      (coreT (max D df) qc + 1) =
      cN * (3 * K + 1) ^ max D df * coreT (max D df) qc +
        (3 * cN * (K + 1) + 3 * K + 2) * coreT (max D df) qc + cB * coreT (max D df) qc +
        6 * coreT (max D df) qc +
        (cN * (3 * K + 1) ^ max D df + 3 * cN * (K + 1) + 3 * K + cB + 8) := by ring
  exact ⟨by omega, by omega⟩

/-- Single-pass `foldl` + `finish` in `CoreComp`, derived directly from
`ComputableInOWithOutput.streamFold_pair_final` without sentinel wrapping. -/
public theorem core_foldl_finish {α σ β : Type} {encA : α ↪ List Bool} {encS : σ ↪ List Bool}
    {encB : β ↪ List Bool} (step : σ × α → σ) (finish : σ → β)
    (hstep : MultiTapeTM.ComputableInPolyTime step (encProd encS encA) encS)
    (hfin : MultiTapeTM.ComputableInPolyTime finish encS encB) :
    ∃ df, ∀ {init : CoreIn → σ} {elems : CoreIn → List α} {D cN K : ℕ},
      2 ≤ D → CoreComp init encS D → CoreComp elems (encList encA) D →
      (∀ qc, (elems qc).length + 1 ≤ cN * coreN qc) →
      (∀ qc j, j ≤ (elems qc).length →
        (encS (streamState (init qc) step (elems qc) j)).length ≤ K * coreW qc) →
      (∀ qc a, a ∈ elems qc → (encA a).length ≤ K * coreW qc) →
      CoreComp (fun qc => finish ((elems qc).foldl (fun s a => step (s, a)) (init qc)))
        encB (max D df) := by
  obtain ⟨df, hsf⟩ := MultiTapeTM.ComputableInOWithOutput.streamFold_pair_final
    (lMax := fun p : σ × List α =>
      listMax (fun j => (encS (streamState p.1 step p.2 j)).length) (List.range (p.2.length + 1)) +
        listMax (fun a => (encA a).length) p.2)
    hstep hfin
    (fun p j hj => (le_listMax (f := fun k => (encS (streamState p.1 step p.2 k)).length)
      (List.mem_range.mpr (by omega : j < p.2.length + 1))).trans (Nat.le_add_right _ _))
    (fun p j hj => (le_listMax (f := fun a => (encA a).length)
      (List.getElem_mem hj)).trans (Nat.le_add_left _ _))
  refine ⟨df, fun {init elems D cN K} hD hS hA hlen hst hel => ?_⟩
  have hcN : 1 ≤ cN := by
    have h0 := hlen (⟨0, [], 0, .inl 0⟩, [])
    rcases Nat.eq_zero_or_pos cN with rfl | h
    · simp at h0
    · exact h
  let D' := max D df
  let M := cN * (2 * K + 1) ^ D' + 4
  suffices hbd : ∀ qc, _ ∧ _ from
    (hsf.comp (core_prod_same hD hS hA)).weaken
      ⟨M, fun qc => (hbd qc).1⟩ ⟨M, fun qc => (hbd qc).2⟩
  intro qc
  dsimp only [Function.comp_apply, D', M]
  have hT := coreT_mono_exp (le_max_left D df) qc
  have h1W := coreW_pos qc
  have hmaxA := listMax_le (hel qc)
  have hmaxS : listMax (fun j => (encS (streamState (init qc) step (elems qc) j)).length)
      (List.range ((elems qc).length + 1)) ≤ K * coreW qc :=
    listMax_le fun j hj => hst qc j (by have := List.mem_range.mp hj; omega)
  have hsum : listMax (fun j => (encS (streamState (init qc) step (elems qc) j)).length)
      (List.range ((elems qc).length + 1)) +
      listMax (fun a => (encA a).length) (elems qc) + 1 ≤ (2 * K + 1) * coreW qc := by nlinarith
  obtain ⟨hmul, hpow⟩ := core_stream_pow_bounds hcN (by omega)
    (le_max_right D df) (hlen qc) hsum
  have hsp : (cN * (2 * K + 1) ^ max D df + 4) * (coreT (max D df) qc + 1) =
      cN * (2 * K + 1) ^ max D df * coreT (max D df) qc + 4 * coreT (max D df) qc +
        (cN * (2 * K + 1) ^ max D df + 4) := by ring
  exact ⟨by omega, by omega⟩

public theorem core_memBlock_inO (isW : Bool) :
    ∃ dmb, ∀ {base time : CoreIn → ℕ} {xs : CoreIn → List ℕ} {D K : ℕ},
      2 ≤ D → CoreComp base encNat D → CoreComp time encNat D →
      CoreComp xs (encList encNat) D →
      (∀ qc, (encNat (base qc)).length ≤ K * coreW qc) →
      (∀ qc, (encNat (time qc)).length ≤ coreW qc) →
      (∀ qc, (xs qc).length + 1 ≤ coreN qc) →
      (∀ qc, listMax (fun a => (encNat a).length) (xs qc) ≤ coreW qc) →
      CoreComp (fun qc => memBlockEvents (base qc) (time qc) isW (xs qc))
        (encList encMemEvent) (max D dmb) := by
  let next : BlockEvState × ℕ → BlockEvState := fun q => { q.1 with idx := q.1.idx + 1 }
  let emit : BlockEvState × ℕ → List MemEvent := fun q =>
    [⟨q.1.base + 1 + q.1.idx, q.1.time, q.1.isWrite, q.2⟩]
  have hnext : TMPoly next (encProd encBlockEvState encNat) encBlockEvState := by
    open MultiTapeTM.ComputableInPolyTime in
    have hst := fst encBlockEvState encNat
    exact encBlockEvState_mk_polyTime (encBlockEvState_base_polyTime hst)
      (encBlockEvState_time_polyTime hst) (encBlockEvState_isWrite_polyTime hst)
      (binary_add' (encBlockEvState_idx_polyTime hst) (const 1))
  have hemit : TMPoly emit (encProd encBlockEvState encNat) (encList encMemEvent) := by
    open MultiTapeTM.ComputableInPolyTime in
    have hst := fst encBlockEvState encNat
    exact (encMemEvent_mk_polyTime (binary_add' (binary_add' (encBlockEvState_base_polyTime hst)
      (const 1)) (encBlockEvState_idx_polyTime hst)) (encBlockEvState_time_polyTime hst)
      (encBlockEvState_isWrite_polyTime hst) (snd encBlockEvState encNat)).cons' (const [])
  have hg : ∀ (st : BlockEvState) (L : List ℕ),
      (L.zipIdx st.idx).map (fun p => ⟨st.base + 1 + p.2, st.time, st.isWrite, p.1⟩) =
        streamRun next emit st L := by
    intro st L
    induction L generalizing st with
    | nil => rfl
    | cons x t ih =>
      simp only [List.zipIdx_cons, List.map_cons, streamRun, emit, next, List.singleton_append]
      exact congrArg _ (ih { st with idx := st.idx + 1 })
  obtain ⟨dmb, hfold⟩ := core_streamFold next emit hnext hemit
  obtain ⟨dhd, hhdP⟩ := core_poly_of_coreW (encA := encMemEvent) (encB := encList encMemEvent)
    (MultiTapeTM.ComputableInPolyTime.id'.cons' (MultiTapeTM.ComputableInPolyTime.const []))
  refine ⟨max dmb dhd, fun {base time xs D K} hD hbase htime hxs hb_len ht_len hx_len
      hx_max => ?_⟩
  have hinit : CoreComp (fun qc => (⟨base qc, time qc, isW, 0⟩ : BlockEvState)) encBlockEvState D :=
    (encBlockEvState_mk_inO hbase htime (core_const isW hD) (core_const 0 hD)).weaken_same 128
      fun qc => by have := core_in_le hD qc; omega
  have hbody := hfold (cN := 1) (K := 4 * K + 24) (cB := 16 * K + 128) hD hinit hxs
    (fun qc => ((xs qc).zipIdx 0).map fun p => ⟨base qc + 1 + p.2, time qc, isW, p.1⟩)
    (fun qc => hg ⟨base qc, time qc, isW, 0⟩ (xs qc)) (fun qc => by simpa using hx_len qc)
    (fun qc j _ => by
      let s0 : BlockEvState := ⟨base qc, time qc, isW, 0⟩
      obtain ⟨hb, ht, hw, hi⟩ := streamState_inv_exact
        (P := fun s k => s.base = base qc ∧ s.time = time qc ∧ s.isWrite = isW ∧ s.idx ≤ k)
        (Q := fun _ => True) (next := next) (s := s0) (xs := xs qc)
        ⟨rfl, rfl, rfl, le_rfl⟩ (fun _ _ => trivial)
        (fun s _ _ ⟨h1, h2, h3, h4⟩ _ => by dsimp only [next]; exact ⟨h1, h2, h3, by omega⟩) j
      rw [encBlockEvState_apply, encBlockEvStateFields, length_encProd, length_encProd,
        length_encProd, hb, ht, hw]
      have := encBool_length_le_two isW
      have := hb_len qc
      have := ht_len qc
      have := core_natLen_le_W (qc := qc)
        ((hi.trans (Nat.min_le_right _ _)).trans ((Nat.le_succ _).trans (hx_len qc)))
      have := coreW_pos qc
      dsimp only
      nlinarith)
    (fun qc a ha => ((le_listMax (f := fun x => (encNat x).length) ha).trans (hx_max qc)).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
    (fun qc => by
      obtain ⟨_, he⟩ := memBlockEvents_encLen_le (isW := isW) (hb_len qc) (ht_len qc)
        (hx_len qc) (hx_max qc)
      have := coreW_pos qc
      exact ((length_encList_le encMemEvent _ fun e hm => he e (List.mem_append_left _ hm)).trans
        (Nat.mul_le_mul (by simp; have := hx_len qc; omega :
            (((xs qc).zipIdx 0).map fun p =>
              (⟨base qc + 1 + p.2, time qc, isW, p.1⟩ : MemEvent)).length ≤ coreN qc)
          (by nlinarith : 2 * ((4 * K + 40) * coreW qc) + 1 ≤ (16 * K + 128) * coreW qc))).trans_eq
        (by ring))
  have hhdEv : CoreComp (fun qc => (⟨base qc, time qc, isW, (xs qc).length⟩ : MemEvent))
      encMemEvent D :=
    (encMemEvent_mk_inO hbase htime (core_const isW hD)
      ((MultiTapeTM.ComputableInOWithOutput.listLengthBin encNat).comp_linear hxs)).weaken_same 256
      fun qc => by have := core_in_le hD qc; omega
  have hhd := hhdP hhdEv (K := 4 * K + 40)
    fun qc => (memBlockEvents_encLen_le (isW := isW) (hb_len qc) (ht_len qc) (hx_len qc)
      (hx_max qc)).2 _ (List.mem_append_right _ (List.mem_singleton_self _))
  exact ((core_lift (D := max D (max dmb dhd)) (by omega) hbody).append
    (core_lift (D := max D (max dmb dhd)) (by omega) hhd) fun _ => encList_append _ _ _).weaken_same
    4 fun _ => by omega

/-! ### Prefilter, safe snapshot decoding, and trace checking in `CoreComp` -/

/-- Prefilter predicate applied to the undelimited certificate payload of `qc`. -/
@[expose] public def corePrePred {r : ℕ} (p : Program .additive r) (qc : CoreIn) : Bool :=
  prefilterFrames (additiveTraceSnapBound p.length r qc.1.w) qc.1.stepBound (undelimit qc.2)

/-- Decoded snapshot list when `corePrePred p qc` holds, and `[]` otherwise. -/
@[expose] public def coreSafeSnaps {r : ℕ} (p : Program .additive r) (qc : CoreIn) :
    List (TraceSnap r) :=
  if corePrePred p qc then (frames (undelimit qc.2)).map (decodeTraceSnap r) else []

/-- Halting output register value computed by `checkTraceAndHalt` on `coreSafeSnaps p qc`. -/
@[expose] public def coreHaltFn {r : ℕ} (p : Program .additive r) (qc : CoreIn) : Option ℕ :=
  checkTraceAndHalt p qc.1.w qc.1.stepBound (coreSafeSnaps p qc)

/-- Constant factor bounding encoded decoded-snapshot lengths in multiples of `coreW`. -/
@[expose] public def coreKsnap (pLen r : ℕ) : ℕ :=
  (2 * r + 2) * (2 * Nat.size pLen + 2 * r + 8) + r + 1

private theorem decodeRawSnap_polyTime :
    TMPoly (fun ⟨r, bs⟩ => decodeRawSnap r bs) (encProd encUnary encBits) encRawSnap := by
  open MultiTapeTM.ComputableInPolyTime in
  let encQ := encProd encUnary encBits
  have hbs := snd encUnary encBits
  have hpc := bitsToNat.comp ((ComputableInDegree.of_undelimit (encIn := encBits)
    (encMid := encBits) fun _ => rfl).computableInPolyTime.comp hbs)
  have hfr := (computableInPolyTime_frames.comp (ComputableInDegree.of_dropDelimited
    (encIn := encBits) (encMid := encBits) fun _ => rfl).computableInPolyTime).comp hbs
  have hbody := (bitsToNat.comp (listGetDWithInput (hfr.comp (fst encQ encUnary))
    (snd encQ encUnary) [])).of_enc_eq
    (g := fun ⟨⟨_, bs⟩, i⟩ => ofBits ((frames (dropDelimited bs)).getD i []))
    fun _ => rfl
  exact encRawSnap_mk_polyTime hpc (listTabulate (fst encUnary encBits) hbody)

private structure RawStepCheckState where
  prog : List RawAddInstr
  r : ℕ
  w : ℕ
  stepBound : ℕ
  ok : Bool
  started : Bool
  stepIdx : ℕ
  prev : RawSnap

private enc_structure encRawStepCheckState : RawStepCheckState where
  prog : (encList encRawAddInstr), r : encUnary, w : encNat, stepBound : encNat,
  ok : encBool, started : encBool, stepIdx : encNat, prev : encRawSnap

private def toRawStepCheckState {r : ℕ} (p : Program .additive r) (st : StepCheckState r) :
    RawStepCheckState :=
  ⟨p.map toRawInstr, r, st.w, st.stepBound, st.ok, st.started, st.stepIdx, toRawSnap st.prev⟩

private def rawStepCheckNext (q : RawStepCheckState × RawSnap) : RawStepCheckState :=
  let st := q.1
  let cur := q.2
  if !st.started then
    let isInit := decide (cur.pc = 0) && decide (cur.regs = List.replicate st.r 0) &&
      decide (0 < st.stepBound)
    { st with ok := st.ok && isInit, started := true, stepIdx := 0, prev := cur }
  else if st.stepIdx + 1 < st.stepBound then
    let stepOk := rawCheckInstr st.w (rawProgLookup st.prog st.prev.pc) st.prev cur
    { st with ok := st.ok && stepOk, stepIdx := st.stepIdx + 1, prev := cur }
  else { st with ok := false, prev := cur }

private def rawStepCheckFinish (st : RawStepCheckState) : Option ℕ :=
  if st.started && st.ok then rawHaltOutputReg (rawProgLookup st.prog st.prev.pc) st.prev
  else none

private theorem rawStepCheckNext_toRaw {r : ℕ} (p : Program .additive r)
    (st : StepCheckState r) (cur : TraceSnap r) :
    rawStepCheckNext (toRawStepCheckState p st, toRawSnap cur) =
      toRawStepCheckState p (stepCheckStep p st cur) := by
  have hrep : decide ((toRawSnap cur).regs = List.replicate r 0) =
      decide (cur.regs = fun _ => 0) := by
    rw [toRawSnap, ← List.ofFn_const]
    exact decide_eq_decide.mpr List.ofFn_inj
  dsimp only [rawStepCheckNext, stepCheckStep, toRawStepCheckState]
  cases st.started
  · simp only [Bool.not_false, ↓reduceIte, hrep]
    rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hpc : (toRawSnap st.prev).pc = st.prev.pc := rfl
    rw [hpc, rawCheckInstr_eq_checkInstrAt]
    split_ifs <;> rfl

private theorem foldl_rawStepCheckNext {r : ℕ} (p : Program .additive r) :
    ∀ (snaps : List (TraceSnap r)) (st : StepCheckState r),
      (snaps.map toRawSnap).foldl (fun s a => rawStepCheckNext (s, a))
        (toRawStepCheckState p st) = toRawStepCheckState p (snaps.foldl (stepCheckStep p) st)
  | [], _ => rfl
  | cur :: rest, st => by
    simp only [List.map_cons, List.foldl_cons, rawStepCheckNext_toRaw,
      foldl_rawStepCheckNext p rest]

private abbrev RawStepIn := (ℕ × RawAddInstr) × (RawSnap × RawSnap)
private abbrev encRawStepL : (ℕ × RawAddInstr) ↪ List Bool := encProd encNat encRawAddInstr
private abbrev encRawStepR : (RawSnap × RawSnap) ↪ List Bool := encProd encRawSnap encRawSnap
private abbrev encRawStepIn : RawStepIn ↪ List Bool := encProd encRawStepL encRawStepR

private theorem rawStep_projs_polyTime :
    TMPoly (fun q : RawStepIn => q.1.1) encRawStepIn encNat ∧
    TMPoly (fun q : RawStepIn => q.1.2.tag) encRawStepIn encNat ∧
    TMPoly (fun q : RawStepIn => q.1.2.reg1) encRawStepIn encUnary ∧
    TMPoly (fun q : RawStepIn => q.1.2.imm) encRawStepIn encNat ∧
    TMPoly (fun q : RawStepIn => q.2.1.pc) encRawStepIn encNat ∧
    TMPoly (fun q : RawStepIn => q.2.2.pc) encRawStepIn encNat ∧
    TMPoly (fun q : RawStepIn => q.2.1.regs) encRawStepIn (encList encNat) ∧
    TMPoly (fun q : RawStepIn => q.2.2.regs) encRawStepIn (encList encNat) ∧
    TMPoly (fun q : RawStepIn => q.2.1.regs.getD q.1.2.reg1 0) encRawStepIn encNat ∧
    TMPoly (fun q : RawStepIn => q.2.1.regs.getD q.1.2.reg2 0) encRawStepIn encNat ∧
    TMPoly (fun q : RawStepIn => q.2.1.regs.getD q.1.2.reg3 0) encRawStepIn encNat := by
  open MultiTapeTM.ComputableInPolyTime in
  have h1 := fst encRawStepL encRawStepR
  have h2 := snd encRawStepL encRawStepR
  have hins := (snd encNat encRawAddInstr).comp h1
  have hprev := (fst encRawSnap encRawSnap).comp h2
  have hcur := (snd encRawSnap encRawSnap).comp h2
  have hpregs := encRawSnap_regs_polyTime hprev
  have hr1 := encRawAddInstr_reg1_polyTime hins
  exact ⟨(fst encNat encRawAddInstr).comp h1, encRawAddInstr_tag_polyTime hins, hr1,
    encRawAddInstr_imm_polyTime hins, encRawSnap_pc_polyTime hprev, encRawSnap_pc_polyTime hcur,
    hpregs, encRawSnap_regs_polyTime hcur, listGetDWithInput hpregs hr1 0,
    listGetDWithInput hpregs (encRawAddInstr_reg2_polyTime hins) 0,
    listGetDWithInput hpregs (encRawAddInstr_reg3_polyTime hins) 0⟩

private theorem rawCheckWrite_polyTime :
    TMPoly (fun ⟨⟨w, ins⟩, ⟨prev, cur⟩⟩ => rawCheckWrite w ins prev cur) encRawStepIn encBool := by
  open MultiTapeTM.ComputableInPolyTime in
  obtain ⟨hw, htag, hr1, himm, hppc, hcpc, hpregs, hcregs, _, hv2, hv3⟩ := rawStep_projs_polyTime
  have hnv := ite_decide (decide_eq' htag (const 0)) himm (ite_decide (decide_eq' htag (const 1))
    hv2 (ite_decide (decide_eq' htag (const 2)) (binary_add' hv2 hv3) (ite_decide
      (decide_eq' htag (const 3)) (binary_sub' hv2 hv3) (listGetDWithInput hcregs hr1 0))))
  have hfo := ite_decide (decide_eq' htag (const 0)) (nat_fits_polyTime hw himm) (ite_decide
    (decide_eq' htag (const 1)) (const true) (ite_decide (decide_eq' htag (const 2))
      (nat_fits_polyTime hw (binary_add' hv2 hv3)) (ite_decide (decide_eq' htag (const 3))
        (nat_fits_polyTime hw (binary_sub' hv2 hv3)) (nat_fits_polyTime hw hv2))))
  exact bool_and' (bool_and' hfo (decide_eq' hcpc (binary_add' hppc (const 1))))
    (decide_eq' hcregs (listSetWithInput encNat hpregs hr1 hnv))

private theorem rawCheckCtrl_polyTime :
    TMPoly (fun ⟨⟨w, ins⟩, ⟨prev, cur⟩⟩ => rawCheckCtrl w ins prev cur) encRawStepIn encBool := by
  open MultiTapeTM.ComputableInPolyTime in
  obtain ⟨hw, htag, _, himm, hppc, hcpc, hpregs, hcregs, hv1, hv2, _⟩ := rawStep_projs_polyTime
  have hpc1 := binary_add' hppc (const 1)
  have hso := ite_decide (decide_eq' htag (const 5)) (bool_and' (nat_fits_polyTime hw hv1)
    (decide_eq' hcpc hpc1)) (ite_decide (decide_eq' htag (const 6)) (decide_eq' hcpc himm)
      (ite_decide (decide_eq' htag (const 7))
        (decide_eq' hcpc (ite_decide (decide_eq' hv1 hv2) himm hpc1))
        (ite_decide (decide_eq' htag (const 8))
          (decide_eq' hcpc (ite_decide (binary_lt' hv1 hv2) himm hpc1)) (const false))))
  exact bool_and' hso (decide_eq' hcregs hpregs)

private theorem rawCheckInstr_polyTime :
    TMPoly (fun ⟨⟨w, ins⟩, ⟨prev, cur⟩⟩ => rawCheckInstr w ins prev cur) encRawStepIn encBool := by
  open MultiTapeTM.ComputableInPolyTime in
  obtain ⟨_, htag, _⟩ := rawStep_projs_polyTime
  exact ite_decide (binary_lt' htag (const 5)) rawCheckWrite_polyTime rawCheckCtrl_polyTime

private theorem rawStepCheckState_projs_polyTime {α : Type} {encA : α ↪ List Bool}
    {f : α → RawStepCheckState} (hf : TMPoly f encA encRawStepCheckState) :
    TMPoly (fun a => (f a).prog) encA (encList encRawAddInstr) ∧
    TMPoly (fun a => (f a).r) encA encUnary ∧
    TMPoly (fun a => (f a).w) encA encNat ∧
    TMPoly (fun a => (f a).stepBound) encA encNat ∧
    TMPoly (fun a => (f a).ok) encA encBool ∧
    TMPoly (fun a => (f a).started) encA encBool ∧
    TMPoly (fun a => (f a).stepIdx) encA encNat ∧
    TMPoly (fun a => (f a).prev) encA encRawSnap ∧
    TMPoly (fun a => rawProgLookup (f a).prog (f a).prev.pc) encA encRawAddInstr := by
  open MultiTapeTM.ComputableInPolyTime in
  have hprog := encRawStepCheckState_prog_polyTime hf
  have hprev := encRawStepCheckState_prev_polyTime hf
  exact ⟨hprog, encRawStepCheckState_r_polyTime hf, encRawStepCheckState_w_polyTime hf,
    encRawStepCheckState_stepBound_polyTime hf, encRawStepCheckState_ok_polyTime hf,
    encRawStepCheckState_started_polyTime hf, encRawStepCheckState_stepIdx_polyTime hf, hprev,
    (listGetD_binary (encA := encRawAddInstr) ⟨10, 0, 0, 0, 0⟩ hprog
      (encRawSnap_pc_polyTime hprev)).of_enc_eq fun _ => rfl⟩

private theorem rawStepCheckNext_polyTime :
    TMPoly rawStepCheckNext (encProd encRawStepCheckState encRawSnap) encRawStepCheckState := by
  open MultiTapeTM.ComputableInPolyTime in
  have hcur := snd encRawStepCheckState encRawSnap
  obtain ⟨hprog, hr, hw, hsb, hok, hstart, hidx, hprev, hins⟩ :=
    rawStepCheckState_projs_polyTime (fst _ _)
  exact (hstart.ite' (ite_decide (binary_lt' (binary_add' hidx (const 1)) hsb)
    (encRawStepCheckState_mk_polyTime hprog hr hw hsb (bool_and' hok
      (rawCheckInstr_polyTime.comp ((hw.prod hins).prod (hprev.prod hcur))))
      hstart (binary_add' hidx (const 1)) hcur)
    (encRawStepCheckState_mk_polyTime hprog hr hw hsb (const false) hstart hidx hcur))
    (encRawStepCheckState_mk_polyTime hprog hr hw hsb (bool_and' hok (bool_and' (bool_and'
      (decide_eq' (encRawSnap_pc_polyTime hcur) (const 0)) (decide_eq'
        (encRawSnap_regs_polyTime hcur) (replicate hr (const 0))))
      (binary_lt' (const 0) hsb))) (const true) (const 0) hcur)).of_enc_eq fun ⟨st, _⟩ =>
    congrArg encRawStepCheckState (by cases h : st.started <;> simp [rawStepCheckNext, h])

private theorem rawStepCheckFinish_polyTime :
    TMPoly rawStepCheckFinish encRawStepCheckState (encOption encNat) := by
  open MultiTapeTM.ComputableInPolyTime in
  obtain ⟨_, _, _, _, hok, hstart, _, hprev, hins⟩ := rawStepCheckState_projs_polyTime id'
  have hval := (optionSome encNat).comp
    (listGetDWithInput (encRawSnap_regs_polyTime hprev) (encRawAddInstr_reg1_polyTime hins) 0)
  have hhalt := ite_decide (decide_eq' (encRawAddInstr_tag_polyTime hins) (const 9))
    hval (const none)
  exact ((bool_and' hstart hok).ite' hhalt (const none)).of_enc_eq
    fun st => congrArg (encOption encNat) (by
      dsimp only [rawStepCheckFinish, rawHaltOutputReg]
      cases st.started <;> cases st.ok <;> simp)

private theorem stepBound_succ_le_coreN (qc : CoreIn) : qc.1.stepBound + 1 ≤ coreN qc := by
  dsimp only [coreN]
  omega

private theorem core_prePred_inO :
    ∃ Dpf : ℕ, 2 ≤ Dpf ∧ ∀ {r : ℕ} (p : Program .additive r),
      CoreComp (corePrePred p) encBool Dpf := by
  obtain ⟨dmsb, _, hmsbDeg⟩ := additiveTraceSnapBoundOfSize_polyTime.exists_degree
  obtain ⟨dpf, hpf⟩ := computableInO_prefilterFrames
  let Dpf := max (max dmsb dpf) 2
  have hDpf2 : 2 ≤ Dpf := le_max_right _ _
  refine ⟨Dpf, hDpf2, fun {r} p => ?_⟩
  have hq := MultiTapeTM.ComputableInOWithOutput.fst encCoreQuery encBits
  have hraw := (ComputableInDegree.of_undelimit (encIn := encBits) (encMid := encBits)
    fun _ => rfl).inO_one.comp_linear (MultiTapeTM.ComputableInOWithOutput.snd encCoreQuery encBits)
  let Cmsb := 2 * Nat.size p.length + 2 * r + 8
  let Kh := 2 * (Nat.size Cmsb + 4 * (Nat.size p.length + r + 4) + 4)
  let Kpf := 2 * Kh
  refine (((hpf.comp (((hmsbDeg.inO.comp ((MultiTapeTM.ComputableInOWithOutput.const
    (encIn := encCoreIn) (encMid := encProd encNat encNat) (Nat.size p.length, r)).prod
    (encCoreQuery_w_inO.comp_linear hq))).prod (encCoreQuery_stepBound_inO.comp_linear hq)).prod
    hraw)).of_enc_eq fun _ => rfl).weaken_same (32 * Kpf ^ Dpf + 512) fun qc => ?_)
  dsimp only [Function.comp_apply]
  set S := Nat.size (qc.1.w + qc.1.stepBound + 1)
  set mb := additiveTraceSnapBoundOfSize p.length.size r qc.1.w
  have hmsz : mb.size ≤ S + Nat.size Cmsb + 2 := by
    have := (Nat.size_le_size (by
      dsimp only [mb, additiveTraceSnapBoundOfSize, Cmsb]
      nlinarith : mb ≤ Cmsb * (qc.1.w + 1))).trans (Nat.size_mul_le _ _)
    have : Nat.size (qc.1.w + 1) ≤ S := Nat.size_le_size (by omega)
    omega
  have hsbsz : qc.1.stepBound.size ≤ S := Nat.size_le_size (by omega)
  have hlen_prw : (encProd (encProd encNat encNat) encNat
      ((Nat.size p.length, r), qc.1.w)).length + 1 ≤ Kh * (S + 1) := by
    rw [length_encProd, length_encProd, length_encNat_eq_size, length_encNat_eq_size,
      length_encNat_eq_size]
    have : qc.1.w.size ≤ S := Nat.size_le_size (by omega)
    dsimp only [Kh]
    nlinarith [Nat.size_le_self p.length.size, Nat.size_le_self r]
  have hpart : (S + 1) ^ Dpf ≤ 2 ^ Dpf * coreT Dpf qc :=
    (coreW_pow_le (c := 2) (D := Dpf) (by decide) le_rfl (by
      have h1 := Nat.size_add_le qc.1.w (qc.1.stepBound + 1)
      rw [← Nat.add_assoc] at h1
      dsimp only [S, coreW]
      linarith [Nat.size_le_self qc.1.w, Nat.size_le_size (stepBound_succ_le_coreN qc)])).trans
      (Nat.mul_le_mul_left _ (coreW_pow_le_coreT qc))
  have hKhT : Kh ^ Dpf * (S + 1) ^ Dpf ≤ Kpf ^ Dpf * coreT Dpf qc :=
    (Nat.mul_le_mul_left _ hpart).trans_eq (by
      rw [← Nat.mul_assoc, ← Nat.mul_pow, Nat.mul_comm Kh 2])
  have hpow_le : ∀ {x d}, d ≤ Dpf → x ≤ Kh * (S + 1) → x ^ d ≤ Kh ^ Dpf * (S + 1) ^ Dpf :=
    fun hd hx => pow_scale_le_of_pos (by dsimp only [Kh]; omega) (Nat.succ_pos S) hd hx
  have hpf_mul : ((undelimit qc.2).length + 1) * (mb.size + qc.1.stepBound.size + 1) ^ dpf ≤
      2 * (Kpf ^ Dpf * coreT Dpf qc) := by
    have h1 := (Nat.mul_le_mul (Nat.add_le_add_right (length_undelimit_le qc.2) 1)
      (hpow_le (x := mb.size + qc.1.stepBound.size + 1)
        ((le_max_right dmsb dpf).trans (le_max_left _ _))
        (by dsimp only [Kh]; nlinarith))).trans_eq
      (by ring : (qc.2.length + 1) * (Kh ^ Dpf * (S + 1) ^ Dpf) =
        Kh ^ Dpf * (qc.2.length * (S + 1) ^ Dpf) + Kh ^ Dpf * (S + 1) ^ Dpf)
    have h2 : Kh ^ Dpf * (qc.2.length * (S + 1) ^ Dpf) ≤ Kpf ^ Dpf * coreT Dpf qc :=
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by dsimp only [Kpf]; omega) Dpf))
    exact h1.trans ((Nat.add_le_add h2 hKhT).trans_eq (by ring))
  have hmsb_t := (hpow_le ((le_max_left dmsb dpf).trans (le_max_left _ _)) hlen_prw).trans hKhT
  have hpair_len : (encProd (encProd encNat encNat) encBits
      ((mb, qc.1.stepBound), undelimit qc.2)).length ≤
      8 * (Kpf ^ Dpf * coreT Dpf qc) + 128 * coreT Dpf qc := by
    rw [length_encProd, length_encProd, encBits_apply, length_encNat_eq_size, length_encNat_eq_size]
    have h1 : mb.size + qc.1.stepBound.size + 1 ≤ Kpf ^ Dpf * coreT Dpf qc := by
      simpa only [pow_one] using (hpow_le (x := mb.size + qc.1.stepBound.size + 1) (d := 1)
        (by omega) (by dsimp only [Kh]; nlinarith)).trans hKhT
    have hin := core_in_le hDpf2 qc
    rw [encCoreIn, length_encProd, encBits_apply] at hin
    dsimp only at hin ⊢
    linarith [length_undelimit_le qc.2]
  have hin_le := core_in_le hDpf2 qc
  have hsp : (32 * Kpf ^ Dpf + 512) * (coreT Dpf qc + 1) =
      32 * (Kpf ^ Dpf * coreT Dpf qc) + 512 * coreT Dpf qc + 32 * Kpf ^ Dpf + 512 := by ring
  dsimp only [encCoreIn] at hin_le ⊢
  rw [encBits_apply]
  omega

private theorem core_safeSnaps_inO :
    ∃ Dsn : ℕ, 2 ≤ Dsn ∧ ∀ {r : ℕ} (p : Program .additive r),
      CoreComp (corePrePred p) encBool Dsn ∧
      CoreComp (coreSafeSnaps p) (encList (encTraceSnap r)) Dsn ∧
      (∀ qc, (coreSafeSnaps p qc).length ≤ qc.1.stepBound) ∧
      (∀ qc, ∀ s ∈ coreSafeSnaps p qc,
        (encTraceSnap r s).length ≤ coreKsnap p.length r * coreW qc) := by
  obtain ⟨Dpf, _, hpfAll⟩ := core_prePred_inO
  obtain ⟨ddec, hdecMap⟩ :=
    computableInO_streamMapWith (fun ⟨r, bs⟩ => decodeRawSnap r bs) decodeRawSnap_polyTime
  let Dsn := max Dpf (max ddec 2)
  have hDsn2 : 2 ≤ Dsn := le_trans (le_max_right ddec 2) (le_max_right _ _)
  refine ⟨Dsn, hDsn2, fun {r} p => ?_⟩
  have hpfW := hpfAll p
  have hraw := (ComputableInDegree.of_undelimit (encIn := encBits) (encMid := encBits)
    fun _ => rfl).inO_one.comp_linear (MultiTapeTM.ComputableInOWithOutput.snd encCoreQuery encBits)
  let Cmsb := 2 * Nat.size p.length + 2 * r + 8
  have hab : ∀ qc, additiveTraceSnapBound p.length r qc.1.w ≤ Cmsb * coreW qc := fun qc => by
    dsimp only [additiveTraceSnapBound, additiveTraceSnapBoundOfSize, Cmsb, coreW]
    nlinarith
  have hsafeSnaps_len : ∀ qc, (coreSafeSnaps p qc).length ≤ qc.1.stepBound := fun qc => by
    unfold coreSafeSnaps
    split_ifs with h
    · simpa using (prefilterFrames_sound h).1
    · exact Nat.zero_le _
  have hsafeSnaps_elem : ∀ qc, ∀ s ∈ coreSafeSnaps p qc,
      (encTraceSnap r s).length ≤ coreKsnap p.length r * coreW qc := fun qc s hs => by
    unfold coreSafeSnaps at hs
    split_ifs at hs with h
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
      dsimp only [coreKsnap, Cmsb] at *
      nlinarith [(prefilterFrames_sound h).2 u hu, length_encTraceSnap_decode_le r u, hab qc,
        coreW_pos qc]
    · simp at hs
  refine ⟨core_lift (le_max_left Dpf _) hpfW, ?_, hsafeSnaps_len, hsafeSnaps_elem⟩
  refine (((hpfW.ite (hdecMap.comp ((MultiTapeTM.ComputableInOWithOutput.const
    (encIn := encCoreIn) (encMid := encUnary) r).prod
    (computableInDegree_frames.inO_one.comp_linear hraw)))
    (MultiTapeTM.ComputableInOWithOutput.const ([] : List RawSnap))).of_enc_eq
    (encC := encList (encTraceSnap r)) (g := coreSafeSnaps p) fun qc => by
      unfold coreSafeSnaps
      split_ifs with h
      · rw [← encList_toRawSnap, List.map_map]
        congr 2
        exact funext (toRawSnap_decodeTraceSnap r)
      · rfl).weaken_same (128 * (Cmsb + r + 2) ^ Dsn + 256) fun qc => ?_)
  have hin_le := core_in_le hDsn2 qc
  have hpf_le : coreT Dpf qc ≤ coreT Dsn qc := coreT_mono_exp (le_max_left Dpf (max ddec 2)) qc
  have hsp : (128 * (Cmsb + r + 2) ^ Dsn + 256) * (coreT Dsn qc + 1) =
      128 * ((Cmsb + r + 2) ^ Dsn * coreT Dsn qc) + 256 * coreT Dsn qc +
        128 * (Cmsb + r + 2) ^ Dsn + 256 := by ring
  dsimp only [encCoreIn] at hin_le ⊢
  split_ifs with h
  · obtain ⟨hfr_len, hfr_el⟩ := prefilterFrames_sound h
    have h1W := coreW_pos qc
    have hfrN : (frames (undelimit qc.2)).length + 1 ≤ 1 * coreN qc := by
      simpa only [one_mul] using
        (Nat.add_le_add_right hfr_len 1).trans (stepBound_succ_le_coreN qc)
    have hmul_dec := core_mul_pow_T (cN := 1) (c := Cmsb + r + 2) (D := Dsn) (by omega)
      ((le_max_left ddec 2).trans (le_max_right _ _)) hfrN
      (show (encUnary r).length + listMax (fun a : List Bool => (encBits a).length)
          (frames (undelimit qc.2)) + 1 ≤ (Cmsb + r + 2) * coreW qc by
        rw [encUnary_apply, List.length_replicate]
        nlinarith [listMax_le (f := fun a : List Bool => (encBits a).length)
          fun u hu => (hfr_el u hu).trans (hab qc)])
    have hfr_enc : (encProd encUnary (encList encBits) (r, frames (undelimit qc.2))).length ≤
        6 * ((Cmsb + r + 2) ^ Dsn * coreT Dsn qc) := by
      rw [length_encProd, encUnary_apply, List.length_replicate]
      have hTpos : 1 ≤ coreT Dsn qc := (Nat.one_le_pow Dsn _ h1W).trans (coreW_pow_le_coreT qc)
      dsimp only
      nlinarith [core_encList_le encBits (D := Dsn) (cN := 1) (K := Cmsb) (by omega)
        (by dsimp only [Cmsb]; omega) (by omega : (frames (undelimit qc.2)).length ≤ 1 * coreN qc)
        fun u hu => (hfr_el u hu).trans (hab qc),
        Nat.mul_le_mul_right (coreT Dsn qc) (Nat.le_self_pow (by omega : Dsn ≠ 0) (Cmsb + r + 2))]
    simp only [encBits_apply, one_mul, Function.comp_apply] at hmul_dec hfr_enc ⊢
    omega
  · omega

private theorem encTraceSnap_zero_or_mem_le {r : ℕ} (p : Program .additive r) (qc : CoreIn)
    (hsafe : ∀ s ∈ coreSafeSnaps p qc,
      (encTraceSnap r s).length ≤ coreKsnap p.length r * coreW qc)
    {s : TraceSnap r} (hs : s = zeroSnap r ∨ s ∈ coreSafeSnaps p qc) :
    (encTraceSnap r s).length ≤ (coreKsnap p.length r + r + 4) * coreW qc := by
  have := coreW_pos qc
  exact hs.elim (fun h => by rw [h]; have := length_encTraceSnap_zero r; nlinarith)
    (fun h => by have := hsafe s h; nlinarith)

private theorem length_encRawStepCheckState_le {r : ℕ} (p : Program .additive r)
    (qc : CoreIn) (res : StepCheckState r) (Kprev : ℕ)
    (hw : res.w = qc.1.w) (hsb : res.stepBound = qc.1.stepBound) (hi : res.stepIdx ≤ qc.1.stepBound)
    (hprev : (encTraceSnap r res.prev).length ≤ Kprev * coreW qc) :
    (encRawStepCheckState (toRawStepCheckState p res)).length ≤
      (2 * (encList encRawAddInstr (p.map toRawInstr)).length + 4 * Kprev + 2 * r + 48) *
        coreW qc := by
  rw [encRawStepCheckState_apply, encRawStepCheckStateFields, length_encProd, length_encProd,
    length_encProd, length_encProd, length_encProd, length_encProd, length_encProd]
  dsimp only [toRawStepCheckState]
  rw [encUnary_apply, List.length_replicate, encRawSnap_toRawSnap, hw, hsb]
  have := encBool_length_le_two res.ok
  have := encBool_length_le_two res.started
  have := core_wLen_le_W qc
  have := coreW_pos qc
  have hsbN := (Nat.le_succ _).trans (stepBound_succ_le_coreN qc)
  have := core_natLen_le_W hsbN
  have := core_natLen_le_W (hi.trans hsbN)
  nlinarith

/-- Combined quasilinear bounds for prefilter, decoded snapshot list, and trace checking,
with a uniform degree `Dct` independent of `r` and `p`. -/
public theorem core_pre_snaps_halt :
    ∃ Dct : ℕ, 2 ≤ Dct ∧ ∀ {r : ℕ} (p : Program .additive r),
      CoreComp (corePrePred p) encBool Dct ∧
      CoreComp (coreSafeSnaps p) (encList (encTraceSnap r)) Dct ∧
      CoreComp (coreHaltFn p) (encOption encNat) Dct ∧
      (∀ qc, (coreSafeSnaps p qc).length ≤ qc.1.stepBound) ∧
      (∀ qc, ∀ s ∈ coreSafeSnaps p qc,
        (encTraceSnap r s).length ≤ coreKsnap p.length r * coreW qc) ∧
      (∀ qc, (encNat ((coreHaltFn p qc).getD 0)).length ≤
        (coreKsnap p.length r + 1) * coreW qc) := by
  obtain ⟨Dsn, hDsn2, hsnAll⟩ := core_safeSnaps_inO
  obtain ⟨dct, hfold⟩ := core_foldl_finish rawStepCheckNext rawStepCheckFinish
    rawStepCheckNext_polyTime rawStepCheckFinish_polyTime
  refine ⟨max Dsn dct, hDsn2.trans (le_max_left _ _), fun {r} p => ?_⟩
  obtain ⟨hpfW, hsafeSnapsW, hsafeSnaps_len, hsafeSnaps_elem⟩ := hsnAll p
  have hq := MultiTapeTM.ComputableInOWithOutput.fst encCoreQuery encBits
  have hst_inv := fun (qc : CoreIn) (j : ℕ) => streamState_inv_exact
    (P := fun (s : StepCheckState r) (_ : ℕ) => s.w = qc.1.w ∧ s.stepBound = qc.1.stepBound ∧
      s.stepIdx ≤ qc.1.stepBound ∧ (s.prev = zeroSnap r ∨ s.prev ∈ coreSafeSnaps p qc))
    (Q := fun a => a ∈ coreSafeSnaps p qc) (next := fun q => stepCheckStep p q.1 q.2)
    (s := ⟨qc.1.w, qc.1.stepBound, true, false, 0, zeroSnap r⟩) (xs := coreSafeSnaps p qc)
    ⟨rfl, rfl, Nat.zero_le _, Or.inl rfl⟩ (fun _ ha => ha)
    (fun s cur _ ⟨hw, hsb, hi, _⟩ hcur => by
      simp only [stepCheckStep]
      split_ifs with _ h2
      · exact ⟨hw, hsb, Nat.zero_le _, Or.inr hcur⟩
      · exact ⟨hw, hsb, hsb ▸ h2.le, Or.inr hcur⟩
      · exact ⟨hw, hsb, hi, Or.inr hcur⟩) j
  have hstInit : CoreComp
      (fun qc => toRawStepCheckState p ⟨qc.1.w, qc.1.stepBound, true, false, 0, zeroSnap r⟩)
      encRawStepCheckState Dsn :=
    (encRawStepCheckState_mk_inO (core_const (p.map toRawInstr) hDsn2) (core_const r hDsn2)
      (core_of_linear (encCoreQuery_w_inO.comp_linear hq) hDsn2)
      (core_of_linear (encCoreQuery_stepBound_inO.comp_linear hq) hDsn2) (core_const true hDsn2)
      (core_const false hDsn2) (core_const 0 hDsn2)
      (core_const (toRawSnap (zeroSnap r)) hDsn2)).weaken_same 256 fun qc => by
        have := core_in_le hDsn2 qc
        omega
  have hhalt0 := hfold (cN := 1)
    (K := 2 * (encList encRawAddInstr (p.map toRawInstr)).length +
      4 * coreKsnap p.length r + 6 * r + 64) hDsn2
    hstInit (hsafeSnapsW.of_enc_eq fun qc => encList_toRawSnap (coreSafeSnaps p qc))
    (fun qc => by
      simpa only [List.length_map, one_mul] using
        (Nat.add_le_add_right (hsafeSnaps_len qc) 1).trans (stepBound_succ_le_coreN qc))
    (fun qc j _ => by
      rw [streamState, ← List.map_take, foldl_rawStepCheckNext]
      obtain ⟨hw, hsb, hi, hp⟩ := hst_inv qc j
      exact (length_encRawStepCheckState_le p qc _ _ hw hsb hi
        (encTraceSnap_zero_or_mem_le p qc (hsafeSnaps_elem qc) hp)).trans
        (Nat.mul_le_mul_right _ (by omega)))
    (fun qc a ha => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      rw [encRawSnap_toRawSnap]
      exact (hsafeSnaps_elem qc s hs).trans (Nat.mul_le_mul_right _ (by omega)))
  have hhaltW : CoreComp (coreHaltFn p) (encOption encNat) (max Dsn dct) :=
    hhalt0.of_enc_eq fun qc => congrArg (encOption encNat) (by
      rw [foldl_rawStepCheckNext]
      dsimp only [rawStepCheckFinish, toRawStepCheckState, coreHaltFn, checkTraceAndHalt]
      set fin := (coreSafeSnaps p qc).foldl (stepCheckStep p)
        ⟨qc.1.w, qc.1.stepBound, true, false, 0, zeroSnap r⟩
      have hpc : (toRawSnap fin.prev).pc = fin.prev.pc := rfl
      rw [hpc, rawHaltOutputReg_eq])
  have hv_len : ∀ qc, (encNat ((coreHaltFn p qc).getD 0)).length ≤
      (coreKsnap p.length r + 1) * coreW qc := fun qc => by
    cases h : coreHaltFn p qc with
    | none => simp
    | some v =>
      obtain ⟨hne, _, _, _, _, hhalt⟩ :=
        (checkTraceAndHalt_eq_some_iff p qc.1.w qc.1.stepBound (coreSafeSnaps p qc) v).mp h
      have hl := length_haltOutputRegAt_le p ((coreSafeSnaps p qc).getLast hne)
      rw [hhalt, encOption_some, List.length_cons] at hl
      simp only [Option.getD_some]
      nlinarith [hsafeSnaps_elem qc _ (List.getLast_mem hne), coreW_pos qc]
  exact ⟨core_lift (le_max_left Dsn dct) hpfW, core_lift (le_max_left Dsn dct) hsafeSnapsW, hhaltW,
    hsafeSnaps_len, hsafeSnaps_elem, hv_len⟩

private structure RawTraceEvState where
  prog : List RawAddInstr
  started : Bool
  idx : ℕ
  prev : RawSnap

private enc_structure encRawTraceEvState : RawTraceEvState where
  prog : (encList encRawAddInstr), started : encBool, idx : encNat, prev : encRawSnap

private def rawTrNext (q : RawTraceEvState × RawSnap) : RawTraceEvState :=
  if q.1.started then ⟨q.1.prog, true, q.1.idx + 1, q.2⟩ else ⟨q.1.prog, true, 0, q.2⟩

private def rawTrEmit (q : RawTraceEvState × RawSnap) : List MemEvent :=
  if q.1.started then
    rawStepMemEvents (q.1.idx + 1) (rawProgLookup q.1.prog q.1.prev.pc) q.1.prev q.2
  else []

private theorem rawTrNext_polyTime :
    TMPoly rawTrNext (encProd encRawTraceEvState encRawSnap) encRawTraceEvState := by
  open MultiTapeTM.ComputableInPolyTime in
  have hst := fst encRawTraceEvState encRawSnap
  have hcur := snd encRawTraceEvState encRawSnap
  have hprog := encRawTraceEvState_prog_polyTime hst
  exact ite_decide (encRawTraceEvState_started_polyTime hst)
    (encRawTraceEvState_mk_polyTime hprog (const true)
      (binary_add' (encRawTraceEvState_idx_polyTime hst) (const 1)) hcur)
    (encRawTraceEvState_mk_polyTime hprog (const true) (const 0) hcur)

private theorem rawStepMemEvents_polyTime :
    TMPoly (fun ⟨⟨t, ins⟩, ⟨prev, cur⟩⟩ => rawStepMemEvents t ins prev cur)
      encRawStepIn (encList encMemEvent) := by
  open MultiTapeTM.ComputableInPolyTime in
  obtain ⟨ht, htag, hr1, _, _, _, _, hcregs, hv1, hv2, _⟩ := rawStep_projs_polyTime
  exact ite_decide (decide_eq' htag (const 4))
    ((encMemEvent_mk_polyTime hv2 ht (const false) (listGetDWithInput hcregs hr1 0)).cons'
      (const []))
    (ite_decide (decide_eq' htag (const 5))
      ((encMemEvent_mk_polyTime hv1 ht (const true) hv2).cons' (const [])) (const []))

private theorem rawTrEmit_polyTime :
    TMPoly rawTrEmit (encProd encRawTraceEvState encRawSnap) (encList encMemEvent) := by
  open MultiTapeTM.ComputableInPolyTime in
  have hst := fst encRawTraceEvState encRawSnap
  have hcur := snd encRawTraceEvState encRawSnap
  have hprev := encRawTraceEvState_prev_polyTime hst
  have htime := binary_add' (encRawTraceEvState_idx_polyTime hst) (const 1)
  have hins := listGetD_binary (encA := encRawAddInstr) ⟨10, 0, 0, 0, 0⟩
    (encRawTraceEvState_prog_polyTime hst) (encRawSnap_pc_polyTime hprev)
  exact ((encRawTraceEvState_started_polyTime hst).ite'
    (rawStepMemEvents_polyTime.comp ((htime.prod hins).prod (hprev.prod hcur)))
    (const [])).of_enc_eq fun ⟨st, _⟩ => congrArg (encList encMemEvent) (by
      dsimp only [rawTrEmit]
      cases st.started <;> simp [rawProgLookup])

/-- Uniform-degree quasilinear emission of memory events along `coreSafeSnaps p qc`. -/
public theorem core_traceMemEvents_inO :
    ∃ dtr, ∀ {r Dct : ℕ} (p : Program .additive r), 2 ≤ Dct →
      CoreComp (coreSafeSnaps p) (encList (encTraceSnap r)) Dct →
      (∀ qc, (coreSafeSnaps p qc).length ≤ qc.1.stepBound) →
      (∀ qc s, s ∈ coreSafeSnaps p qc →
        (encTraceSnap r s).length ≤ coreKsnap p.length r * coreW qc) →
      let Kev := 16 * coreKsnap p.length r + 64
      (∀ qc, (traceMemEvents p (coreSafeSnaps p qc)).length ≤ coreN qc ∧
        ∀ e ∈ traceMemEvents p (coreSafeSnaps p qc), (encMemEvent e).length ≤ Kev * coreW qc) ∧
      CoreComp (fun qc => traceMemEvents p (coreSafeSnaps p qc))
        (encList encMemEvent) (max Dct dtr) := by
  obtain ⟨dtr, hfold⟩ := core_streamFold rawTrNext rawTrEmit rawTrNext_polyTime rawTrEmit_polyTime
  refine ⟨dtr, fun {r Dct} p hDct2 hsafeSnapsW hsafeSnaps_len hsafeSnaps_elem => ?_⟩
  intro Kev
  let rawP := p.map toRawInstr
  let Cprog := (encList encRawAddInstr rawP).length
  have htrRun : ∀ (started : Bool) (idx : ℕ) (prev : TraceSnap r) (snaps : List (TraceSnap r)),
      traceMemEventsAux p started idx prev snaps =
        streamRun rawTrNext rawTrEmit ⟨rawP, started, idx, toRawSnap prev⟩
          (snaps.map toRawSnap) := by
    intro started idx prev snaps
    induction snaps generalizing started idx prev with
    | nil => rfl
    | cons cur _ ih =>
      cases started
      · simp only [traceMemEventsAux, List.map_cons, streamRun, rawTrEmit, rawTrNext,
          Bool.false_eq_true, ↓reduceIte, List.nil_append]
        exact ih true 0 cur
      · simp only [traceMemEventsAux, List.map_cons, streamRun, rawTrEmit, rawTrNext, ↓reduceIte]
        have hpc : (toRawSnap prev).pc = prev.pc := rfl
        dsimp only [rawP]
        rw [hpc, rawStepMemEvents_eq, ih true (idx + 1) cur]
  have htrace_bd : ∀ qc, (traceMemEvents p (coreSafeSnaps p qc)).length ≤ coreN qc ∧
      ∀ e ∈ traceMemEvents p (coreSafeSnaps p qc), (encMemEvent e).length ≤ Kev * coreW qc := by
    intro qc
    obtain ⟨hl, hm⟩ := traceMemEventsAux_bounds p false 0 (zeroSnap r) (coreSafeSnaps p qc)
    refine ⟨hl.trans ((hsafeSnaps_len qc).trans (by dsimp only [coreN]; omega)), fun e he => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hm e he
    have := length_encMemEvent_le e
    have := core_natLen_le_W (k := e.time) (qc := qc)
      (by have := hsafeSnaps_len qc; dsimp only [coreN]; omega)
    have := listMax_le (hsafeSnaps_elem qc)
    have := length_encTraceSnap_zero r
    have h1W := coreW_pos qc
    have : Kev * coreW qc = 16 * (coreKsnap p.length r * coreW qc) + 64 * coreW qc := by
      dsimp only [Kev]
      ring
    have : r + 4 ≤ coreKsnap p.length r * coreW qc :=
      (by dsimp only [coreKsnap]; nlinarith : r + 4 ≤ coreKsnap p.length r).trans
        (Nat.le_mul_of_pos_right _ h1W)
    omega
  have hrawSnapsW : CoreComp (fun qc => (coreSafeSnaps p qc).map toRawSnap)
      (encList encRawSnap) Dct :=
    hsafeSnapsW.of_enc_eq fun qc => encList_toRawSnap (coreSafeSnaps p qc)
  refine ⟨htrace_bd, hfold (cN := 1) (K := 2 * Cprog + coreKsnap p.length r + r + 16)
    (cB := 3 * Kev) hDct2
    (core_const (⟨rawP, false, 0, toRawSnap (zeroSnap r)⟩ : RawTraceEvState) hDct2) hrawSnapsW
    (fun qc => traceMemEvents p (coreSafeSnaps p qc))
    (fun qc => htrRun false 0 (zeroSnap r) (coreSafeSnaps p qc))
    (fun qc => by rw [List.length_map]; have := hsafeSnaps_len qc; dsimp only [coreN]; omega)
    (fun qc j _ => by
      let s0 : RawTraceEvState := ⟨rawP, false, 0, toRawSnap (zeroSnap r)⟩
      obtain ⟨hp0, hi, hp⟩ := streamState_inv_exact (P := fun (s : RawTraceEvState) (k : ℕ) =>
          s.prog = rawP ∧ s.idx ≤ k ∧
          (s.prev = toRawSnap (zeroSnap r) ∨ s.prev ∈ (coreSafeSnaps p qc).map toRawSnap))
        (Q := fun a => a ∈ (coreSafeSnaps p qc).map toRawSnap) (next := rawTrNext) (s := s0)
        (xs := (coreSafeSnaps p qc).map toRawSnap) ⟨rfl, le_rfl, Or.inl rfl⟩ (fun _ ha => ha)
        (fun s a _ ⟨hp0, hi, _⟩ ha => by
          dsimp only [rawTrNext]
          split_ifs
          · exact ⟨hp0, by dsimp only; omega, Or.inr ha⟩
          · exact ⟨hp0, Nat.zero_le _, Or.inr ha⟩) j
      rw [encRawTraceEvState_apply, encRawTraceEvStateFields, length_encProd, length_encProd,
        length_encProd, hp0]
      have hb := encBool_length_le_two
        (streamState s0 rawTrNext ((coreSafeSnaps p qc).map toRawSnap) j).started
      have hidx := core_natLen_le_W
        (k := (streamState s0 rawTrNext ((coreSafeSnaps p qc).map toRawSnap) j).idx)
        (qc := qc) ((hi.trans (Nat.min_le_right _ _)).trans
          (by rw [List.length_map]; have := hsafeSnaps_len qc; dsimp only [coreN]; omega))
      have h1W := coreW_pos qc
      have hplen : (encRawSnap
          (streamState s0 rawTrNext ((coreSafeSnaps p qc).map toRawSnap) j).prev).length ≤
          (coreKsnap p.length r + r + 4) * coreW qc := by
        rcases hp with h | h
        · rw [h, encRawSnap_toRawSnap]
          exact encTraceSnap_zero_or_mem_le p qc (hsafeSnaps_elem qc) (Or.inl rfl)
        · obtain ⟨s', hs', heq⟩ := List.mem_map.mp h
          rw [← heq, encRawSnap_toRawSnap]
          exact encTraceSnap_zero_or_mem_le p qc (hsafeSnaps_elem qc) (Or.inr hs')
      dsimp only [s0, Cprog] at hb hidx hplen ⊢
      nlinarith)
    (fun qc a ha => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      rw [encRawSnap_toRawSnap]
      exact (hsafeSnaps_elem qc s hs).trans (Nat.mul_le_mul_right _ (by omega)))
    (fun qc => by
      have := coreW_pos qc
      have : 1 ≤ Kev := by dsimp only [Kev]; omega
      exact ((length_encList_le encMemEvent _ (htrace_bd qc).2).trans
        (Nat.mul_le_mul (htrace_bd qc).1
          (by nlinarith : 2 * (Kev * coreW qc) + 1 ≤ 3 * Kev * coreW qc))).trans_eq (by ring))⟩

end Cslib.WordRAM
