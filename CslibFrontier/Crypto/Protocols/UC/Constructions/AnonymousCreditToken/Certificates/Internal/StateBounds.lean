/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Certificates.Internal.StateCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases

/-!
# Internal Reachable-State Invariant for `voleACTHybrid`

Data-only numeric bound envelope `BoundParams`, validity predicate `BoundParamsOK` (parameterized by
an arbitrary `AnonState n → ℕ` size measure so reply-cap proofs need no `fanon` PPT certificate and
no computability hypotheses on any `VOLEACTConfig` admission bound), embedded `fanon` growth and
reply-length bounds (`AnonRepOK`, `AnonInputOK`, `AnonDomOK`, `AnonBounded`), step-indexed
`VOLEACTState n` invariant `StateBounded` (tracking `B + k` bit-length growth of note credits and
`B` bit-length of refunds without `maxCredit`), total bit-size bound `voleACTStateBits_le`, and
shared deterministic state-transition preservation lemmas for `voleACTHybrid`.

Lives under `Cslib.Crypto.Protocols.UC.VOLEACT.Internal` (privately imported by `StepBounds.lean`,
which is privately imported by `Certificates.lean`; not part of the public `VOLEACT` API). Uses no
`Prop`-valued structures.

## Main definitions

* `BoundParams`, `BoundParamsOK`: data-only per-run bound envelope and `Prop` validity `def`.
* `ListBounded`, `AnonRepOK`, `AnonInputOK`, `AnonDomOK`, `AnonBounded`, `StateBounded`:
  step-indexed length and field bounds.
* `ciOK`, `iiOK`, `csOK`, `isdOK`, `isOK`, `noteOK`, `srOK`: per-entry field-length predicates.

## Main results

* `anonRepOK_none`, `anonRepOK_of_le_B`, `anonRepOK_spentReply`, `fanonOnInput_anonBounded`,
  `fanonOnBackdoor_anonBounded`, `anon_routed_reply_len_le`: `fanon` preservation, per-step size
  growth, and direct routed reply-length bounds.
* `stateBounded_init`, `voleACTStateBits_le`, `StateBounded.succ`, `party_read_reply_len_le`:
  initialization, monotonicity, bit-size upper bound, and read-only party-reply length bounds.
* `replaySpent_bounded`, `rejectSpend_bounded`, `acceptSpend_bounded`, `settleClientIssue_bounded`,
  `settleClientSpend_bounded`: shared transition preservation lemmas.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOLEACT.Internal

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.Unlinkability
open Turing.MultiTapeTM

/-! ### 1. Numeric bound envelope and list helpers -/

/-- Data-only numeric envelope of per-run field-length bounds for `VOLEACTState n`. -/
structure BoundParams : Type where
  /-- Security parameter. -/
  κ : ℕ
  /-- Maximum activation count and canonical outer request length. -/
  B : ℕ
  /-- Imported `fnizk` reply truncation bound. -/
  rb : ℕ
  /-- Maximum re-encoded length of an `rb`-truncated `fnizk` party-port reply. -/
  rbDec : ℕ
  /-- Maximum commitment-key length. -/
  ckB : ℕ
  /-- Maximum issuer key length (`pk` and `sk` from `keyGen`). -/
  keyB : ℕ
  /-- Maximum sampled nullifier length. -/
  nfB : ℕ
  /-- Maximum sampled opening-randomness length. -/
  openB : ℕ
  /-- Maximum honest `actCom` output length (on balances of binary length at most `2 * B`). -/
  comB : ℕ
  /-- Maximum honest `sig.sign` output length (commitments at most `reqB`, refunds at most `B`). -/
  sigB : ℕ
  /-- Upper bound on initial `fanon` state size under `anonSz`. -/
  anon0 : ℕ
  /-- Upper bound on per-call `fanon` state-size growth for queries up to `anonQB n`. -/
  anonG : ℕ

/-- Upper bound on any reachable `fanon` request payload (and any commitment passed to `sig.sign`),
derived strictly from `B`, `nfB`, `comB`, and `rbDec` without `cfg.anonReqBound`. -/
abbrev BoundParams.reqB (bp : BoundParams) : ℕ :=
  4 * bp.B + 2 * bp.nfB + 2 * bp.comB + bp.rbDec + 4

/-- Upper bound on any reachable `fanon` reply payload, derived strictly from `B` and `sigB` without
`cfg.anonRepBound`. -/
abbrev BoundParams.repB (bp : BoundParams) : ℕ :=
  2 * bp.B + bp.sigB + 2

/-- Uniform upper bound on every individual stored word and binary `encNat` field (for `k ≤ B`). -/
abbrev BoundParams.W (bp : BoundParams) : ℕ :=
  bp.ckB + bp.keyB + bp.nfB + bp.openB + bp.comB + bp.sigB + bp.rbDec +
    2 * bp.B + bp.reqB + bp.repB + 2

/-- Per-activation upper bound on `anonSz` growth (at most `B + 1` `fanon` steps). -/
abbrev BoundParams.anonStep (bp : BoundParams) : ℕ :=
  (bp.B + 1) * bp.anonG

/-- Upper bound on the encoded query length of any state-changing `fanon` call. -/
abbrev BoundParams.anonQB (n : ℕ) (bp : BoundParams) : ℕ :=
  2 * n + 2 * bp.B + bp.reqB + bp.repB + 5

/-- Uniform per-activation upper bound on outgoing `fnizk` party-port queries and non-forwarded
routed outer replies of `voleACTHybrid` (including `Sum` routing tag bits). -/
abbrev BoundParams.actBound (n : ℕ) (bp : BoundParams) : ℕ :=
  3 * (bp.B * (2 * (3 * bp.W + 4) + 1)) + 48 * bp.W + 2 * n + 48

/-- Validity predicate for `BoundParams` against `cfg` and a `fanon` size measure `anonSz` (a `def`,
not a structure). Imposes no computability or upper-bound assumption on `cfg`'s admission bounds. -/
@[expose] def BoundParamsOK (cfg : VOLEACTConfig) {n : ℕ} (anonSz : AnonState n → ℕ)
    (bp : BoundParams) : Prop :=
  (∀ u : List Bool, u.length ≤ bp.rb →
    ((nizkPartyPort n).reply ((nizkPartyPort n).replyDecoder.decode u)).length ≤ bp.rbDec) ∧
  (∀ ck ∈ (cfg.com.keyGen bp.κ).eval.support, ck.length ≤ bp.ckB) ∧
  (∀ ks ∈ (cfg.sig.keyGen bp.κ).eval.support, ks.1.length ≤ bp.keyB ∧ ks.2.length ≤ bp.keyB) ∧
  (∀ nf ∈ (cfg.nullifierSample bp.κ).eval.support, nf.length ≤ bp.nfB) ∧
  (∀ r ∈ (cfg.com.openSample bp.κ).eval.support, r.length ≤ bp.openB) ∧
  (∀ ck nf ctx bal r, ck.length ≤ bp.ckB → nf.length ≤ bp.nfB → ctx.length ≤ bp.B →
    (encNat bal).length ≤ 2 * bp.B → r.length ≤ bp.openB →
    (actCom cfg.toVOLEACTRelConfig bp.κ ck nf ctx bal r).length ≤ bp.comB) ∧
  (∀ sk c r σ, sk.length ≤ bp.keyB → c.length ≤ bp.reqB → (encNat r).length ≤ bp.B →
    σ ∈ (cfg.sig.sign sk (Conservation.wordTag c r)).eval.support → σ.length ≤ bp.sigB) ∧
  anonSz ({ secParam := bp.κ } : AnonState n) ≤ bp.anon0 ∧
  (∀ (i : Fin (n + 1)) (x : AnonInput) (a : AnonState n),
    ((anonPartyPort n).query (i, x)).length ≤ bp.anonQB n →
    anonSz (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) i x a).2 ≤ anonSz a + bp.anonG) ∧
  (∀ (q : AnonBackQ) (a : AnonState n),
    (anonBackPort.query q).length ≤ bp.anonQB n →
    anonSz (fanonOnBackdoor q a).2 ≤ anonSz a + bp.anonG)

/-- `bp.B ≤ bp.W`. -/
theorem BoundParams.B_le_W (bp : BoundParams) : bp.B ≤ bp.W := by
  dsimp only [BoundParams.W]
  omega

/-- `bp.rbDec ≤ bp.W`. -/
theorem BoundParams.rbDec_le_W (bp : BoundParams) : bp.rbDec ≤ bp.W := by
  dsimp only [BoundParams.W]
  omega

/-- `bp.sigB ≤ bp.W`. -/
theorem BoundParams.sigB_le_W (bp : BoundParams) : bp.sigB ≤ bp.W := by
  dsimp only [BoundParams.W]
  omega

/-- `bp.repB ≤ bp.W`. -/
theorem BoundParams.repB_le_W (bp : BoundParams) : bp.repB ≤ bp.W := by
  dsimp only [BoundParams.W]
  omega

/-- `bp.reqB ≤ bp.W`. -/
theorem BoundParams.reqB_le_W (bp : BoundParams) : bp.reqB ≤ bp.W := by
  dsimp only [BoundParams.W]
  omega

/-- `bp.comB ≤ bp.W`. -/
theorem BoundParams.comB_le_W (bp : BoundParams) : bp.comB ≤ bp.W := by
  dsimp only [BoundParams.W]
  omega

/-- `bp.ckB ≤ bp.W`. -/
theorem BoundParams.ckB_le_W (bp : BoundParams) : bp.ckB ≤ bp.W := by
  dsimp only [BoundParams.W]
  omega

/-- `bp.B ≤ bp.reqB`. -/
theorem BoundParams.B_le_reqB (bp : BoundParams) : bp.B ≤ bp.reqB := by
  dsimp only [BoundParams.reqB]
  omega

/-- `bp.comB ≤ bp.reqB`. -/
theorem BoundParams.comB_le_reqB (bp : BoundParams) : bp.comB ≤ bp.reqB := by
  dsimp only [BoundParams.reqB]
  omega

private theorem BoundParams.keyB_le_W (bp : BoundParams) : bp.keyB ≤ bp.W := by
  dsimp only [BoundParams.W]
  omega

/-- Any natural number at most `2 * bp.B + 1` has binary encoding length at most `bp.W`. -/
theorem BoundParams.encNat_le_W (bp : BoundParams) {m : ℕ} (hm : m ≤ 2 * bp.B + 1) :
    (encNat m).length ≤ bp.W := by
  have h := length_encNat_le_self m
  dsimp only [BoundParams.W]
  omega

/-- Lift a bound on `a` to `∀ x ∈ some a, P x`. -/
theorem forall_mem_some {α : Type} {P : α → Prop} {a : α} (ha : P a) : ∀ x ∈ some a, P x := by
  intro x hx
  cases hx
  exact ha

/-- Vacuous `∀ x ∈ none, P x`. -/
theorem forall_mem_none {α : Type} {P : α → Prop} : ∀ x ∈ (none : Option α), P x := by
  intro _ hx
  cases hx

/-- Extract `rbDec` bound from `BoundParamsOK`. -/
theorem BoundParamsOK.rbDec_le {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} (h : BoundParamsOK cfg anonSz bp) {u : List Bool} (hu : u.length ≤ bp.rb) :
    ((nizkPartyPort n).reply ((nizkPartyPort n).replyDecoder.decode u)).length ≤ bp.rbDec :=
  h.1 u hu

/-- Extract `sig.sign` output-length bound from `BoundParamsOK`. -/
theorem BoundParamsOK.sign_le {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} (h : BoundParamsOK cfg anonSz bp) {sk c σ : List Bool} {r : ℕ}
    (hsk : sk.length ≤ bp.keyB) (hc : c.length ≤ bp.reqB) (hr : (encNat r).length ≤ bp.B)
    (hσ : σ ∈ (cfg.sig.sign sk (Conservation.wordTag c r)).eval.support) :
    σ.length ≤ bp.sigB := by
  rcases h with ⟨_, _, _, _, _, _, hsg, _, _, _⟩
  exact hsg sk c r σ hsk hc hr hσ

/-- Length-and-element bound on a list. -/
@[expose] def ListBounded {α : Type} (P : α → Prop) (k : ℕ) (l : List α) : Prop :=
  l.length ≤ k ∧ ∀ x ∈ l, P x

private theorem ListBounded.nil {α : Type} {P : α → Prop} : ListBounded P 0 [] :=
  ⟨le_rfl, fun _ h => by cases h⟩

/-- Monotonicity of `ListBounded` in the element predicate. -/
theorem ListBounded.mono {α : Type} {P Q : α → Prop} {k : ℕ} {l : List α}
    (h : ListBounded P k l) (hPQ : ∀ x, P x → Q x) : ListBounded Q k l :=
  ⟨h.1, fun x hx => hPQ x (h.2 x hx)⟩

/-- Monotonicity of `ListBounded` from `k` to `k + 1`. -/
theorem ListBounded.succ {α : Type} {P : α → Prop} {k : ℕ} {l : List α}
    (h : ListBounded P k l) : ListBounded P (k + 1) l :=
  ⟨Nat.le_succ_of_le h.1, h.2⟩

/-- Prepending a valid element advances `ListBounded` from `k` to `k + 1`. -/
theorem ListBounded.cons {α : Type} {P : α → Prop} {k : ℕ} {l : List α} {a : α}
    (h : ListBounded P k l) (ha : P a) : ListBounded P (k + 1) (a :: l) :=
  ⟨Nat.succ_le_succ h.1, fun _ hx => (List.mem_cons.mp hx).elim (· ▸ ha) (h.2 _)⟩

/-- Appending a valid element advances `ListBounded` from `k` to `k + 1`. -/
theorem ListBounded.snoc {α : Type} {P : α → Prop} {k : ℕ} {l : List α} {a : α}
    (h : ListBounded P k l) (ha : P a) : ListBounded P (k + 1) (l ++ [a]) :=
  ⟨by simpa using Nat.succ_le_succ h.1, fun _ hx => by
    rcases List.mem_append.mp hx with hl | hr
    · exact h.2 _ hl
    · exact (List.mem_singleton.mp hr) ▸ ha⟩

/-- In-place replacement with a valid element preserves `ListBounded`. -/
theorem ListBounded.set {α : Type} {P : α → Prop} {k i : ℕ} {l : List α} {a : α}
    (h : ListBounded P k l) (ha : P a) : ListBounded P k (l.set i a) :=
  ⟨by simpa using h.1, fun _ hx => (List.mem_or_eq_of_mem_set hx).elim (h.2 _) (· ▸ ha)⟩

private theorem ListBounded.sum_le {α : Type} {P : α → Prop} {k M : ℕ} {l : List α}
    (f : α → ℕ) (h : ListBounded P k l) (hf : ∀ x, P x → f x ≤ M) :
    (l.map f).sum ≤ k * M := by
  have h1 : (l.map f).sum ≤ l.length * M := by
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      have ha := hf a (h.2 a List.mem_cons_self)
      have hr := ih ⟨(Nat.le_succ _).trans h.1, fun x hx => h.2 x (List.mem_cons_of_mem a hx)⟩
      omega
  exact h1.trans (Nat.mul_le_mul_right M h.1)

/-! ### 2. Embedded `fanon` invariant, growth, and reply-length bounds -/

/-- Reachable `fanon` reply-word bound: total length at most `bp.repB`, and any canonically encoded
accepted refund `r` has binary length at most `bp.B` (breaking any dependency on `bp.sigB`). -/
@[expose] def AnonRepOK (bp : BoundParams) (rep : List Bool) : Prop :=
  rep.length ≤ bp.repB ∧ ∀ r σ, rep = encSpendRepWire (some (r, σ)) → (encNat r).length ≤ bp.B

/-- Admissible payload bound on a `fanon` party input. -/
@[expose] def AnonInputOK (bp : BoundParams) : AnonInput → Prop
  | .sendReq pl => pl.length ≤ bp.reqB
  | .sendReply _ rep => AnonRepOK bp rep
  | .pollReq | .pollReply _ => True

/-- The empty rejection wire `encSpendRepWire none` satisfies `AnonRepOK`. -/
theorem anonRepOK_none (bp : BoundParams) : AnonRepOK bp (encSpendRepWire none) :=
  ⟨by enc_len [encSpendRepWire, BoundParams.repB], fun _ _ h => by
    cases encSpendRepWire.injective h⟩

private theorem anonRepOK_some {bp : BoundParams} {r : ℕ} {σ : List Bool}
    (hr : (encNat r).length ≤ bp.B) (hσ : σ.length ≤ bp.sigB) :
    AnonRepOK bp (encSpendRepWire (some (r, σ))) :=
  ⟨by enc_len [encSpendRepWire, BoundParams.repB], fun _ _ h => by
    have heq := encSpendRepWire.injective h
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    exact heq.1 ▸ hr⟩

/-- Any reply word of length at most `bp.B` (e.g., from a corrupt-issuer outer query) satisfies
`AnonRepOK`. -/
theorem anonRepOK_of_le_B {bp : BoundParams} {rep : List Bool} (h : rep.length ≤ bp.B) :
    AnonRepOK bp rep :=
  ⟨by
      dsimp only [BoundParams.repB]
      omega,
    fun _ _ heq => by
    subst heq
    enc_len [encSpendRepWire] at h⟩

/-- Domain and security-parameter invariant on `AnonState n`. -/
@[expose] def AnonDomOK {n : ℕ} (bp : BoundParams) (a : AnonState n) : Prop :=
  a.secParam = bp.κ ∧
    ∀ e ∈ a.entries, e.req.length ≤ bp.reqB ∧ ∀ r ∈ e.reply, AnonRepOK bp r

/-- Step-indexed invariant on the embedded `AnonState n` relative to `anonSz`. -/
@[expose] def AnonBounded {n : ℕ} (anonSz : AnonState n → ℕ)
    (bp : BoundParams) (k : ℕ) (a : AnonState n) : Prop :=
  AnonDomOK bp a ∧ a.entries.length ≤ k ∧ anonSz a ≤ bp.anon0 + k * bp.anonStep

/-- Monotonicity of `AnonBounded` from `k` to `k + 1`. -/
theorem AnonBounded.succ {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} {k : ℕ} {a : AnonState n} (h : AnonBounded anonSz bp k a) :
    AnonBounded anonSz bp (k + 1) a := by
  rcases h with ⟨hd, hl, he⟩
  refine ⟨hd, Nat.le_succ_of_le hl, he.trans ?_⟩
  simp only [Nat.add_mul, one_mul]
  omega

private theorem anonSendReply_bounds {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp) {a : AnonState n}
    (hd : AnonDomOK bp a) (hl : a.entries.length ≤ bp.B) (hAnon : ℕ) {repWord : List Bool}
    (hrep : AnonRepOK bp repWord) :
    AnonDomOK bp (anonSendReply cfg hAnon repWord a) ∧
      (anonSendReply cfg hAnon repWord a).entries.length = a.entries.length ∧
      anonSz (anonSendReply cfg hAnon repWord a) ≤ anonSz a + bp.anonG := by
  rcases hbp with ⟨_, _, _, _, _, _, _, _, hInG, _⟩
  by_cases hdom : actAnonRepDom cfg a.secParam repWord = true
  · cases hget : a.entries[hAnon]? with
    | none =>
      have heq : anonSendReply cfg hAnon repWord a = a := by
        simp [anonSendReply, fanonOnInput, hdom, hget]
      rw [heq]
      exact ⟨hd, rfl, Nat.le_add_right _ _⟩
    | some e =>
      have hlt : hAnon < a.entries.length := (List.getElem?_eq_some_iff.mp hget).1
      have hrL : repWord.length ≤ bp.repB := hrep.1
      have hhL : (encNat hAnon).length ≤ bp.B := (length_encNat_le_self hAnon).trans (by omega)
      have hqL : ((anonPartyPort n).query (0, .sendReply hAnon repWord)).length ≤ bp.anonQB n :=
        (length_anonPartyPort_sendReply_le n hAnon repWord).trans (by
          dsimp only [BoundParams.anonQB]
          omega)
      have henc := hInG 0 (.sendReply hAnon repWord) a hqL
      dsimp only [anonSendReply, fanonOnInput] at henc ⊢
      simp only [↓reduceIte, hdom, hget] at henc ⊢
      split_ifs at henc ⊢
      · refine ⟨⟨hd.1, fun e' he' => ?_⟩, by simp, henc⟩
        rcases List.mem_or_eq_of_mem_set he' with hm | rfl
        · exact hd.2 e' hm
        · exact ⟨(hd.2 e (List.mem_of_getElem? hget)).1, forall_mem_some hrep⟩
      · exact ⟨hd, rfl, Nat.le_add_right _ _⟩
  · have heq : anonSendReply cfg hAnon repWord a = a := by
      simp [anonSendReply, fanonOnInput, hdom]
    rw [heq]
    exact ⟨hd, rfl, Nat.le_add_right _ _⟩

/-- Every `fanonOnInput` step with `AnonInputOK bp x` advances `AnonBounded` from `k` to `k + 1`
(for `k ≤ bp.B`), regardless of `cfg.anonReqBound` or `cfg.anonRepBound`. -/
theorem fanonOnInput_anonBounded {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp) {k : ℕ} (hk : k ≤ bp.B)
    {a : AnonState n} (ha : AnonBounded anonSz bp k a) (i : Fin (n + 1)) {x : AnonInput}
    (hx : AnonInputOK bp x) :
    AnonBounded anonSz bp (k + 1)
      (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) i x a).2 := by
  have hG_le : bp.anonG ≤ bp.anonStep := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  by_cases hi : i = 0
  · subst hi
    cases x with
    | sendReply h rep =>
      rcases ha with ⟨hd, hlen, he0⟩
      obtain ⟨hd', hl', he'⟩ := anonSendReply_bounds hbp hd (hlen.trans hk) h hx
      refine ⟨hd', ?_, ?_⟩
      · change (anonSendReply cfg h rep a).entries.length ≤ k + 1
        omega
      · change anonSz (anonSendReply cfg h rep a) ≤ _
        rw [Nat.add_mul k 1, one_mul]
        omega
    | pollReq | sendReq _ | pollReply _ => simpa [fanonOnInput] using ha.succ
  · cases x with
    | sendReq pl =>
      by_cases hdom : actAnonReqDom cfg a.secParam pl = true
      · rcases hbp with ⟨_, _, _, _, _, _, _, _, hInG, _⟩
        rcases ha with ⟨⟨hsec, hent⟩, hlen, he0⟩
        have hpl : pl.length ≤ bp.reqB := hx
        have hiL : (encFinEnum (Fin (n + 1)) i).length ≤ n :=
          Nat.lt_succ_iff.mp (by simpa [Nat.card_fin] using length_encFinEnum_lt i)
        have hqL : ((anonPartyPort n).query (i, .sendReq pl)).length ≤ bp.anonQB n := by
          enc_len [anonPartyPort, WordPort.party, anonInputPort, WordPort.ofEquiv,
            WordPort.ofDecoder, anonInputEquiv, BoundParams.anonQB,
            Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
        have henc := hInG i (.sendReq pl) a hqL
        refine ⟨⟨?_, fun e he => ?_⟩, ?_, ?_⟩
        · simp only [fanonOnInput, hi, ↓reduceIte, hdom]
          exact hsec
        · simp only [fanonOnInput, hi, ↓reduceIte, hdom, List.mem_append,
            List.mem_singleton] at he
          exact he.elim (hent e) (fun hr => hr ▸ ⟨hpl, forall_mem_none⟩)
        · simp only [fanonOnInput, hi, ↓reduceIte, hdom, List.length_append, List.length_singleton]
          omega
        · rw [Nat.add_mul k 1, one_mul]
          omega
      · simpa [fanonOnInput, hi, hdom] using ha.succ
    | pollReply h =>
      have heq : (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) i (.pollReply h) a).2 = a :=
        by
          simp only [fanonOnInput, hi, ↓reduceIte]
          cases a.entries[h]? with
          | none => rfl
          | some _ =>
            dsimp only
            split_ifs <;> rfl
      rw [heq]
      exact ha.succ
    | pollReq | sendReply _ _ => simpa [fanonOnInput, hi] using ha.succ

/-- Every `fanonOnBackdoor` step of encoded query length at most `bp.B` advances `AnonBounded`
from `k` to `k + 1`. -/
theorem fanonOnBackdoor_anonBounded {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp) {k : ℕ} {a : AnonState n}
    (ha : AnonBounded anonSz bp k a) (q : AnonBackQ) (hq : (anonBackPort.query q).length ≤ bp.B) :
    AnonBounded anonSz bp (k + 1) (fanonOnBackdoor q a).2 := by
  rcases hbp with ⟨_, _, _, _, _, _, _, _, _, hBkG⟩
  rcases ha with ⟨⟨hsec, hent⟩, hlen, he0⟩
  have hqB : (anonBackPort.query q).length ≤ bp.anonQB n := by
    dsimp only [BoundParams.anonQB]
    omega
  have henc := hBkG q a hqB
  have hG_le : bp.anonG ≤ bp.anonStep := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hset : ∀ (h : ℕ) (e e' : AnonEntry n), a.entries[h]? = some e →
      e'.req = e.req → e'.reply = e.reply →
      AnonDomOK bp { a with entries := a.entries.set h e' } := fun _ e e' hg hr hp' =>
    ⟨hsec, fun x hx => (List.mem_or_eq_of_mem_set hx).elim (hent x) fun hx' => by
      subst hx'
      rw [hr, hp']
      exact hent e (List.mem_of_getElem? hg)⟩
  refine ⟨?_, ?_, ?_⟩
  · cases q with
    | poll => exact ⟨hsec, hent⟩
    | deliverReq h | deliverReply h =>
      dsimp only [fanonOnBackdoor]
      cases hg : a.entries[h]? with
      | none => exact ⟨hsec, hent⟩
      | some e =>
        dsimp only
        split_ifs
        · exact hset h e _ hg rfl rfl
        · exact ⟨hsec, hent⟩
  · cases q with
    | poll => exact Nat.le_succ_of_le hlen
    | deliverReq h | deliverReply h =>
      dsimp only [fanonOnBackdoor]
      cases a.entries[h]? with
      | none => exact Nat.le_succ_of_le hlen
      | some _ =>
        dsimp only
        split_ifs <;> simp only [List.length_set] <;> omega
  · rw [Nat.add_mul k 1, one_mul]
    omega

private theorem anon_party_reply_len_le {cfg : VOLEACTConfig} {n : ℕ} {bp : BoundParams}
    {a : AnonState n} (hd : AnonDomOK bp a) (hl : a.entries.length ≤ bp.B)
    (i : Fin (n + 1)) (x : AnonInput) :
    ((anonPartyPort n).reply
      (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) i x a).1).length ≤
      3 * bp.W + 6 := by
  have hnone : ((anonPartyPort n).reply none).length ≤ 3 * bp.W + 6 := by
    enc_len [anonPartyPort, WordPort.party]
  have hBW := bp.B_le_W
  have hrqW := bp.reqB_le_W
  have hrpW := bp.repB_le_W
  by_cases hi : i = 0 <;> simp only [fanonOnInput, hi, ↓reduceIte] <;> cases x <;> dsimp only
  case pos.pollReq =>
    cases hf : a.nextDeliveredReq with
    | none => exact hnone
    | some p =>
      simp only [AnonState.nextDeliveredReq, Option.map_eq_some_iff] at hf
      rcases hf with ⟨⟨e, h⟩, hfind, rfl⟩
      have hmem := List.mem_of_find?_eq_some hfind
      have hlt := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)).1
      have hh : (encNat h).length ≤ bp.B := (length_encNat_le_self h).trans (by omega)
      have hreq := (hd.2 e (List.fst_mem_of_mem_zipIdx hmem)).1
      enc_len [anonPartyPort, WordPort.party, anonInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
        anonOutputEquiv, Option.map_some, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        Equiv.coe_fn_mk]
  case pos.sendReply h rep =>
    split_ifs <;> try exact hnone
    cases a.entries[h]? with
    | none => exact hnone
    | some _ =>
      dsimp only
      split_ifs <;> exact hnone
  case neg.sendReq pl =>
    split_ifs <;> try exact hnone
    have hh : (encNat a.entries.length).length ≤ bp.B :=
      (length_encNat_le_self _).trans hl
    enc_len [anonPartyPort, WordPort.party, anonInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
      anonOutputEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  case neg.pollReply h =>
    cases hg : a.entries[h]? with
    | none => exact hnone
    | some e =>
      dsimp only
      split_ifs <;> try exact hnone
      cases hr : e.reply with
      | none => exact hnone
      | some rep =>
        have hrep := ((hd.2 e (List.mem_of_getElem? hg)).2 rep hr).1
        enc_len [anonPartyPort, WordPort.party, anonInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
          anonOutputEquiv, Option.map_some, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          Equiv.coe_fn_mk]
  all_goals exact hnone

/-- Direct encoded-length bound on any statically routed `fanon` reply from `AnonBounded`
(`k ≤ bp.B`), with no computability assumptions on `cfg`. -/
theorem anon_routed_reply_len_le {cfg : VOLEACTConfig} {n k : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} (hk : k ≤ bp.B) {a : AnonState n} (ha : AnonBounded anonSz bp k a)
    (C : Finset (Fin (n + 1))) (qA : RoutedNetQ (n + 1) AnonInput AnonBackQ) :
    ((anonRoutedNetPort n).reply (routedPure C
      (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg)) fanonOnBackdoor qA a).1).length ≤
      3 * (bp.B * (2 * (3 * bp.W + 4) + 1)) + 3 * bp.W + 10 := by
  rcases ha with ⟨hd, hlen, _⟩
  have hl : a.entries.length ≤ bp.B := hlen.trans hk
  rcases qA with ⟨i, x⟩ | b
  · dsimp only [routedPure, routeNet]
    split_ifs
    · have hp := anon_party_reply_len_le (cfg := cfg) hd hl i x
      change ((anonRoutedNetPort n).reply
        (.inl (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) i x a).1)).length ≤ _
      enc_len [anonRoutedNetPort, WordPort.sum] at hp ⊢
    · change ((anonRoutedNetPort n).reply (.inl none)).length ≤ _
      enc_len [anonRoutedNetPort, WordPort.sum, anonPartyPort, WordPort.party]
  · change ((anonRoutedNetPort n).reply (.inr (fanonOnBackdoor b a).1)).length ≤ _
    have hack : ((anonRoutedNetPort n).reply (.inr .ack)).length ≤
        3 * (bp.B * (2 * (3 * bp.W + 4) + 1)) + 3 * bp.W + 10 := by
      enc_len [anonRoutedNetPort, WordPort.sum, anonBackPort, WordPort.ofEquiv, WordPort.ofDecoder,
        anonBackREquiv, encUnit_apply, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        Equiv.coe_fn_mk]
    have hBW := bp.B_le_W
    have hrqW := bp.reqB_le_W
    have hrpW := bp.repB_le_W
    have hlist : ∀ (p : AnonEntry n × ℕ → Bool) (f : AnonEntry n → List Bool),
        (∀ e ∈ a.entries, (f e).length ≤ bp.W) →
        (encList (encProd encNat encBits)
          ((a.entries.zipIdx.filter p).map fun z => (z.2, f z.1))).length ≤
          bp.B * (2 * (3 * bp.W + 4) + 1) := fun p f hf => by
      refine length_encList_le_mul _ (by
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans (by simpa using hl)) fun v hv => ?_
      obtain ⟨⟨e, h⟩, hmf, rfl⟩ := List.mem_map.mp hv
      have hmem := List.mem_of_mem_filter hmf
      have hlt := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)).1
      have hh : (encNat h).length ≤ bp.B := (length_encNat_le_self h).trans (by omega)
      have hfe := hf e (List.fst_mem_of_mem_zipIdx hmem)
      enc_len
    cases b with
    | poll =>
      have h1 := hlist (fun z => !z.1.reqDelivered) AnonEntry.req
        fun e he => (hd.2 e he).1.trans hrqW
      have h2 := hlist (fun z => z.1.reply.isSome && !z.1.replyDelivered)
        (fun e => e.reply.getD []) fun e he => by
          cases hr : e.reply with
          | none => exact Nat.zero_le _
          | some r => exact ((hd.2 e he).2 r hr).1.trans hrpW
      dsimp only [fanonOnBackdoor, AnonState.pendingReqs, AnonState.pendingReplies]
      enc_len [anonRoutedNetPort, WordPort.sum, anonBackPort, WordPort.ofEquiv, WordPort.ofDecoder,
        anonBackREquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
    | deliverReq h | deliverReply h =>
      dsimp only [fanonOnBackdoor]
      cases a.entries[h]? with
      | none => exact hack
      | some _ =>
        dsimp only
        split_ifs <;> exact hack

private theorem resolveOpenFold_bounds {cfg : VOLEACTConfig} {n : ℕ} {π : Type}
    {anonSz : AnonState n → ℕ} {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp)
    (m : π → IssuerSpendData → Option (Option (ℕ × List Bool))) (par : π)
    (hm : ∀ d rep?, m par d = some rep? → AnonRepOK bp (encSpendRepWire rep?))
    (l : List IssuerSpendPhase) :
    ∀ {a : AnonState n}, AnonDomOK bp a → a.entries.length ≤ bp.B →
      AnonDomOK bp (l.foldl (resolveOpenFold cfg m par) a) ∧
        (l.foldl (resolveOpenFold cfg m par) a).entries.length = a.entries.length ∧
        anonSz (l.foldl (resolveOpenFold cfg m par) a) ≤ anonSz a + l.length * bp.anonG := by
  induction l with
  | nil => exact fun hd _ => ⟨hd, rfl, by simp⟩
  | cons ph rest ih =>
    intro a hd hl
    have hstep : AnonDomOK bp (resolveOpenFold cfg m par a ph) ∧
        (resolveOpenFold cfg m par a ph).entries.length = a.entries.length ∧
        anonSz (resolveOpenFold cfg m par a ph) ≤ anonSz a + bp.anonG := by
      dsimp only [resolveOpenFold]
      cases ph.openData? with
      | none => exact ⟨hd, rfl, Nat.le_add_right _ _⟩
      | some d =>
        dsimp only [Option.elim_some]
        cases hmd : m par d with
        | none => exact ⟨hd, rfl, Nat.le_add_right _ _⟩
        | some rep? => exact anonSendReply_bounds hbp hd hl d.hAnon (hm d rep? hmd)
    rcases hstep with ⟨hsd, hsl, hse⟩
    obtain ⟨hd', hl', he'⟩ := ih hsd (hsl ▸ hl)
    refine ⟨hd', hl'.trans hsl, ?_⟩
    simp only [List.foldl_cons, List.length_cons, Nat.add_mul, one_mul]
    omega

/-! ### 3. Per-entry and full `VOLEACTState` invariants -/

/-- Field-length predicate for `ClientIssueEntry n`. -/
@[expose] def ciOK (bp : BoundParams) {n : ℕ} (e : ClientIssueEntry n) : Prop :=
  match e.phase with
  | .awaitProof h ctx amt nf op com =>
    (encNat h).length ≤ bp.W ∧ ctx.length ≤ bp.B ∧ (encNat amt).length ≤ bp.B ∧
      nf.length ≤ bp.nfB ∧ op.length ≤ bp.W ∧ com.length ≤ bp.comB
  | .sentWire ctx amt nf op com pf =>
    ctx.length ≤ bp.B ∧ (encNat amt).length ≤ bp.B ∧ nf.length ≤ bp.nfB ∧
      op.length ≤ bp.W ∧ com.length ≤ bp.comB ∧ pf.length ≤ bp.W
  | .deliveredWire ctx amt nf op com =>
    ctx.length ≤ bp.B ∧ (encNat amt).length ≤ bp.B ∧ nf.length ≤ bp.nfB ∧
      op.length ≤ bp.W ∧ com.length ≤ bp.comB
  | .finalized nid? => ∀ m ∈ nid?, (encNat m).length ≤ bp.W

/-- Field-length predicate for `IssuerIssueEntry n`. -/
@[expose] def iiOK (bp : BoundParams) {n : ℕ} (e : IssuerIssueEntry n) : Prop :=
  (∀ m ∈ e.clientReqId, (encNat m).length ≤ bp.W) ∧ e.ctx.length ≤ bp.W ∧
    (encNat e.amt).length ≤ bp.W ∧ e.com.length ≤ bp.reqB ∧
    match e.phase with
    | .verifying h => (encNat h).length ≤ bp.W
    | .pending => True
    | .decided sig? => ∀ σ ∈ sig?, σ.length ≤ bp.W

/-- Step-indexed field-length predicate for `ClientSpendEntry n` (change credit has binary length
at most `bp.B + k`). -/
@[expose] def csOK (bp : BoundParams) (k : ℕ) {n : ℕ} (e : ClientSpendEntry n) : Prop :=
  match e.phase with
  | .awaitProof h nid ctx d onf nnf nc no ncom =>
    (encNat h).length ≤ bp.W ∧ (encNat nid).length ≤ bp.W ∧ ctx.length ≤ bp.B ∧
      (encNat d).length ≤ bp.B ∧ onf.length ≤ bp.nfB ∧ nnf.length ≤ bp.nfB ∧
      (encNat nc).length ≤ bp.B + k ∧ no.length ≤ bp.W ∧ ncom.length ≤ bp.comB
  | .awaitReply h nid ctx d nnf nc no ncom =>
    (encNat h).length ≤ bp.W ∧ (encNat nid).length ≤ bp.W ∧ ctx.length ≤ bp.B ∧
      (encNat d).length ≤ bp.B ∧ nnf.length ≤ bp.nfB ∧
      (encNat nc).length ≤ bp.B + k ∧ no.length ≤ bp.W ∧ ncom.length ≤ bp.comB
  | .finalized res? =>
    ∀ r ∈ res?, (encNat r.noteId).length ≤ bp.W ∧ (encNat r.refund).length ≤ bp.W

/-- Field-length predicate for `IssuerSpendData`. -/
@[expose] def isdOK (bp : BoundParams) (d : IssuerSpendData) : Prop :=
  (encNat d.hAnon).length ≤ bp.W ∧ d.ctx.length ≤ bp.W ∧ d.nf.length ≤ bp.W ∧
    (encNat d.debit).length ≤ bp.W ∧ d.changeCom.length ≤ bp.reqB

/-- Field-length predicate for `IssuerSpendPhase`. -/
@[expose] def isOK (bp : BoundParams) (ph : IssuerSpendPhase) : Prop :=
  match ph with
  | .verifying h d => (encNat h).length ≤ bp.W ∧ isdOK bp d
  | .queued d | .pending d => isdOK bp d
  | .decided r? => ∀ r ∈ r?, (encNat r).length ≤ bp.W

/-- Step-indexed field-length predicate for `VOLEACTNote` (credit has binary length at most
`bp.B + k` and refund at most `bp.B`). -/
@[expose] def noteOK (bp : BoundParams) (k : ℕ) (x : VOLEACTNote) : Prop :=
  (encNat x.id).length ≤ bp.W ∧ x.nf.length ≤ bp.nfB ∧ x.ctx.length ≤ bp.W ∧
    (encNat x.credit).length ≤ bp.B + k ∧ (encNat x.refund).length ≤ bp.B ∧
    x.opening.length ≤ bp.W ∧ x.com.length ≤ bp.W ∧ x.sig.length ≤ bp.W

/-- Field-length predicate for `SpentRecord`. -/
@[expose] def srOK (bp : BoundParams) (r : SpentRecord) : Prop :=
  r.ctx.length ≤ bp.W ∧ r.nf.length ≤ bp.W ∧ (encNat r.debit).length ≤ bp.W ∧
    r.changeCom.length ≤ bp.W ∧ (encNat r.refund).length ≤ bp.B ∧ r.sig.length ≤ bp.sigB

/-- Any cached `spentReplyFor` wire from an `srOK` record satisfies `AnonRepOK`. -/
theorem anonRepOK_spentReply {bp : BoundParams} {rec : SpentRecord} (hrec : srOK bp rec)
    (d : ℕ) (cc : List Bool) : AnonRepOK bp (encSpendRepWire (spentReplyFor rec d cc)) := by
  rcases hrec with ⟨_, _, _, _, hr, hσ⟩
  dsimp only [spentReplyFor]
  split_ifs
  · exact anonRepOK_some hr hσ
  · exact anonRepOK_none bp

/-- Monotonicity of `csOK` from `k` to `k + 1`. -/
theorem csOK_succ {bp : BoundParams} {n k : ℕ} (e : ClientSpendEntry n)
    (h : csOK bp k e) : csOK bp (k + 1) e := by
  rcases e with ⟨_, _ | _ | _⟩ <;> dsimp only [csOK] at h ⊢ <;> first | exact h | omega

private theorem noteOK_succ {bp : BoundParams} {k : ℕ} (x : VOLEACTNote)
    (h : noteOK bp k x) : noteOK bp (k + 1) x := by
  dsimp only [noteOK] at h ⊢
  omega

/-- Advance a `csOK`-bounded list from `k` to `k + 1`. -/
theorem ListBounded.succ_cs {bp : BoundParams} {n k : ℕ} {l : List (ClientSpendEntry n)}
    (h : ListBounded (csOK bp k) k l) : ListBounded (csOK bp (k + 1)) (k + 1) l :=
  (h.mono csOK_succ).succ

/-- Advance a `noteOK`-bounded list from `k` to `k + 1`. -/
theorem ListBounded.succ_note {bp : BoundParams} {k : ℕ} {l : List VOLEACTNote}
    (h : ListBounded (noteOK bp k) k l) : ListBounded (noteOK bp (k + 1)) (k + 1) l :=
  (h.mono noteOK_succ).succ

/-- Step-indexed reachable-state bound on `VOLEACTState n` (a `def`, not a structure). -/
@[expose] def StateBounded {n : ℕ} (anonSz : AnonState n → ℕ)
    (bp : BoundParams) (k : ℕ) (s : VOLEACTState n) : Prop :=
  s.secParam = bp.κ ∧
  s.ck.length ≤ bp.ckB ∧
  (∀ pk ∈ s.issuerPK, pk.length ≤ bp.W) ∧
  (∀ sk ∈ s.issuerSK, sk.length ≤ bp.keyB) ∧
  AnonBounded anonSz bp k s.anon ∧
  ListBounded (ciOK bp) k s.clientIssues ∧
  ListBounded (iiOK bp) k s.issuerIssues ∧
  ListBounded (csOK bp k) k s.clientSpends ∧
  ListBounded (isOK bp) k s.issuerSpends ∧
  ListBounded (fun h => (encNat h).length ≤ bp.W) k s.seenAnonHandles ∧
  (∀ i, ListBounded (noteOK bp k) k (s.wallets i)) ∧
  ListBounded (srOK bp) k s.spentLedger ∧
  ListBounded (fun r => rsBits r ≤ 5 * bp.W) k s.rejectedSpends

/-- `StateBounded` is monotone from `k` to `k + 1`. -/
theorem StateBounded.succ {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} {k : ℕ} {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) :
    StateBounded anonSz bp (k + 1) s := by
  rcases hs with ⟨hsec, hck, hpk, hsk, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
  exact ⟨hsec, hck, hpk, hsk, ha.succ, hci.succ, hii.succ, hcs.succ_cs, his.succ, hsn.succ,
    fun i => (hw i).succ_note, hsr.succ, hrs.succ⟩

/-- Extract `AnonBounded` from `StateBounded`. -/
theorem StateBounded.anon {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} {k : ℕ} {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) :
    AnonBounded anonSz bp k s.anon := by
  rcases hs with ⟨_, _, _, _, ha, _⟩
  exact ha

/-- Extract `clientIssues` bound from `StateBounded`. -/
theorem StateBounded.ci {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} {k : ℕ} {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) :
    ListBounded (ciOK bp) k s.clientIssues := by
  rcases hs with ⟨_, _, _, _, _, hci, _⟩
  exact hci

/-- Extract `issuerIssues` bound from `StateBounded`. -/
theorem StateBounded.ii {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} {k : ℕ} {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) :
    ListBounded (iiOK bp) k s.issuerIssues := by
  rcases hs with ⟨_, _, _, _, _, _, hii, _⟩
  exact hii

/-- Extract `clientSpends` bound from `StateBounded`. -/
theorem StateBounded.cs {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} {k : ℕ} {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) :
    ListBounded (csOK bp k) k s.clientSpends := by
  rcases hs with ⟨_, _, _, _, _, _, _, hcs, _⟩
  exact hcs

/-- Extract `issuerSpends` bound from `StateBounded`. -/
theorem StateBounded.isp {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} {k : ℕ} {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) :
    ListBounded (isOK bp) k s.issuerSpends := by
  rcases hs with ⟨_, _, _, _, _, _, _, _, his, _⟩
  exact his

/-- Extract `spentLedger` bound from `StateBounded`. -/
theorem StateBounded.sr {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} {k : ℕ} {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) :
    ListBounded (srOK bp) k s.spentLedger := by
  rcases hs with ⟨_, _, _, _, _, _, _, _, _, _, _, hsr, _⟩
  exact hsr

/-- `voleACTInit` produces a state satisfying `StateBounded anonSz bp 0`. -/
theorem stateBounded_init {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp) (C : Finset (Fin (n + 1)))
    {s : VOLEACTState n} (hs : s ∈ (voleACTInit cfg n bp.κ C).eval.support) :
    StateBounded anonSz bp 0 s := by
  rcases hbp with ⟨_, hckB, hkgB, _, _, _, _, ha0, _, _⟩
  dsimp only [voleACTInit] at hs
  supp_cases hs with ⟨ck, hck, hs⟩
  have han : AnonBounded anonSz bp 0 ({ secParam := bp.κ } : AnonState n) :=
    ⟨⟨rfl, fun _ h => by cases h⟩, le_rfl, by simpa using ha0⟩
  split_ifs at hs
  · supp_cases hs
    exact ⟨rfl, hckB ck hck, forall_mem_none, forall_mem_none, han,
      .nil, .nil, .nil, .nil, .nil, fun _ => .nil, .nil, .nil⟩
  · supp_cases hs with ⟨⟨pk, sk⟩, hks, hs⟩
    subst hs
    obtain ⟨hpk, hsk⟩ := hkgB (pk, sk) hks
    exact ⟨rfl, hckB ck hck,
      forall_mem_some (P := fun x : List Bool => x.length ≤ bp.W) (hpk.trans bp.keyB_le_W),
      forall_mem_some (P := fun x : List Bool => x.length ≤ bp.keyB) hsk, han,
      .nil, .nil, .nil, .nil, .nil, fun _ => .nil, .nil, .nil⟩

/-- Upper bound on `voleACTStateBits s` from `StateBounded anonSz bp k s` (`k ≤ bp.B`). -/
theorem voleACTStateBits_le {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} {k : ℕ} {s : VOLEACTState n} (hk : k ≤ bp.B)
    (hs : StateBounded anonSz bp k s) :
    voleACTStateBits s ≤ bp.κ + 3 * bp.W + (n + 8) * (bp.B * (10 * bp.W)) := by
  rcases hs with ⟨hsec, hck, hpk, hsk, _, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
  have hW : bp.ckB ≤ bp.W ∧ bp.nfB ≤ bp.W ∧ bp.comB ≤ bp.W ∧ bp.sigB ≤ bp.W ∧
      bp.reqB ≤ bp.W ∧ bp.B + k ≤ bp.W ∧ 1 ≤ bp.W := by
    dsimp only [BoundParams.W]
    omega
  have hpkL : s.issuerPK.elim 0 List.length ≤ bp.W := by
    cases ho : s.issuerPK with
    | none => exact Nat.zero_le _
    | some p => exact hpk p ho
  have hskL : s.issuerSK.elim 0 List.length ≤ bp.W := by
    cases ho : s.issuerSK with
    | none => exact Nat.zero_le _
    | some p => exact (hsk p ho).trans bp.keyB_le_W
  have b1 := hci.sum_le ciBits (M := 10 * bp.W) fun e he => by
    rcases e with ⟨_, _ | _ | _ | (_ | m)⟩ <;>
      dsimp only [ciBits, ciOK, Option.elim_none, Option.elim_some] at he ⊢ <;>
      (try have := he m rfl) <;> omega
  have b2 := hii.sum_le iiBits (M := 10 * bp.W) fun e he => by
    rcases e with ⟨_ | m, _, _, _, _, _ | _ | (_ | σ)⟩ <;>
      rcases he with ⟨hr, hc, ha, hcm, hp⟩ <;>
      dsimp only [iiBits, Option.elim_none, Option.elim_some] at hr hc ha hcm hp ⊢ <;>
      (try have := hr m rfl) <;> (try have := hp σ rfl) <;> omega
  have b3 := hcs.sum_le csBits (M := 10 * bp.W) fun e he => by
    rcases e with ⟨_, _ | _ | (_ | res)⟩ <;>
      dsimp only [csBits, csOK, Option.elim_none, Option.elim_some] at he ⊢ <;>
      (try have := he res rfl) <;> omega
  have b4 := his.sum_le isBits (M := 10 * bp.W) fun ph hp => by
    rcases ph with ⟨_, _⟩ | _ | _ | (_ | r) <;>
      dsimp only [isBits, isOK, isdOK, Option.elim_none, Option.elim_some] at hp ⊢ <;>
      (try have := hp r rfl) <;> omega
  have b5 := hsn.sum_le (fun h => 1 + (encNat h).length) (M := 10 * bp.W) fun _ _ => by omega
  have b6 := hsr.sum_le srBits (M := 10 * bp.W) fun _ hr => by
    dsimp only [srBits, srOK] at hr ⊢
    omega
  have b7 := hrs.sum_le rsBits (M := 10 * bp.W) fun _ _ => by omega
  have b8 : ∑ i : Fin (n + 1), ((s.wallets i).map noteBits).sum ≤ (n + 1) * (k * (10 * bp.W)) := by
    calc _ ≤ ∑ _i : Fin (n + 1), k * (10 * bp.W) := Finset.sum_le_sum fun i _ =>
          (hw i).sum_le noteBits fun _ hx => by
            dsimp only [noteBits, noteOK] at hx ⊢
            omega
      _ = (n + 1) * (k * (10 * bp.W)) := by simp
  have hkM : k * (10 * bp.W) ≤ bp.B * (10 * bp.W) := Nat.mul_le_mul_right _ hk
  have hnM := Nat.mul_le_mul_left (n + 1) hkM
  have hsplit : (n + 8) * (bp.B * (10 * bp.W)) =
      (n + 1) * (bp.B * (10 * bp.W)) + 7 * (bp.B * (10 * bp.W)) := by
    rw [← Nat.add_mul]
  dsimp only [voleACTStateBits]
  omega

/-- Encoded-length bounds on the four read-only `VOLEACTState` party-port replies
(`nextPendingIssue`, `nextPendingSpend`, `pollIssue`, and `pollSpend`). -/
theorem party_read_reply_len_le {n k : ℕ} {anonSz : AnonState n → ℕ} {bp : BoundParams}
    (hk : k ≤ bp.B) {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) :
    ((actPartyPort n).reply s.nextPendingIssue).length + 2 ≤ bp.actBound n ∧
      ((actPartyPort n).reply s.nextPendingSpend).length + 2 ≤ bp.actBound n ∧
      (∀ (i : Fin (n + 1)) (rid : ℕ),
        ((actPartyPort n).reply (match s.clientIssues[rid]? with
          | some { client, phase := .finalized nid? } =>
            if client == i then some (.issueResult nid?) else none
          | _ => none)).length + 2 ≤ bp.actBound n) ∧
      (∀ (i : Fin (n + 1)) (sid : ℕ),
        ((actPartyPort n).reply (match s.clientSpends[sid]? with
          | some { client, phase := .finalized res? } =>
            if client == i then some (.spendResult res?) else none
          | _ => none)).length + 2 ≤ bp.actBound n) := by
  have hnone : ((actPartyPort n).reply none).length + 2 ≤ bp.actBound n := by
    enc_len [actPartyPort, WordPort.party, BoundParams.actBound]
  refine ⟨?_, ?_, fun i rid => ?_, fun i sid => ?_⟩
  · cases hf : s.nextPendingIssue with
    | none => exact hnone
    | some out =>
      obtain ⟨⟨e, idx⟩, hmem, hout⟩ := List.exists_of_findSome?_eq_some hf
      rcases e with ⟨_, cl, ctx, amt, _, _ | _ | _⟩ <;>
        simp only [Option.some.injEq, reduceCtorEq] at hout
      subst hout
      have hlt := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)).1
      have hiiL := hs.ii.1
      have hidx := bp.encNat_le_W (m := idx) (by omega)
      have hcl : (encFinEnum (Fin (n + 1)) cl).length < n + 1 := by
        simpa only [Nat.card_fin] using length_encFinEnum_lt cl
      rcases hs.ii.2 _ (List.fst_mem_of_mem_zipIdx hmem) with ⟨_, hctx, hamt, _, _⟩
      dsimp only at hctx hamt
      enc_len [actPartyPort, WordPort.party, actInputPort, actOutputEquiv, encACTOutSum,
        BoundParams.actBound, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        Equiv.coe_fn_mk]
  · cases hf : s.nextPendingSpend with
    | none => exact hnone
    | some out =>
      obtain ⟨⟨ph, sid⟩, hmem, hout⟩ := List.exists_of_findSome?_eq_some hf
      rcases ph with _ | _ | d | _ <;> simp only [Option.some.injEq, reduceCtorEq] at hout
      subst hout
      have hlt := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)).1
      have hisL := hs.isp.1
      have hsid := bp.encNat_le_W (m := sid) (by omega)
      rcases hs.isp.2 _ (List.fst_mem_of_mem_zipIdx hmem) with ⟨_, hctx, _, hd, _⟩
      enc_len [actPartyPort, WordPort.party, actInputPort, actOutputEquiv, encACTOutSum,
        BoundParams.actBound, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        Equiv.coe_fn_mk]
  · rcases hg : s.clientIssues[rid]? with _ | ⟨_, _ | _ | _ | nid?⟩ <;> try exact hnone
    dsimp only
    split_ifs <;> try exact hnone
    have hn := hs.ci.2 _ (List.mem_of_getElem? hg)
    rcases nid? with _ | m <;> (try have hm := hn m rfl) <;>
      enc_len [actPartyPort, WordPort.party, actInputPort, actOutputEquiv, encACTOutSum,
        BoundParams.actBound, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        Equiv.coe_fn_mk]
  · rcases hg : s.clientSpends[sid]? with _ | ⟨_, _ | _ | res?⟩ <;> try exact hnone
    dsimp only
    split_ifs <;> try exact hnone
    have hr := hs.cs.2 _ (List.mem_of_getElem? hg)
    rcases res? with _ | r <;> (try obtain ⟨hnid, href⟩ := hr r rfl) <;>
      enc_len [actPartyPort, WordPort.party, actInputPort, actOutputEquiv, encACTOutSum,
        encACTSpendResult_apply, BoundParams.actBound, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, Equiv.coe_fn_mk]

/-! ### 4. Shared state-transition preservation lemmas -/

private theorem resolveOpen_state_bounds {cfg : VOLEACTConfig} {n : ℕ} {π : Type}
    {anonSz : AnonState n → ℕ} {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp)
    {k : ℕ} (hk : k ≤ bp.B) {a : AnonState n} (ha : AnonBounded anonSz bp k a)
    (hAnon : ℕ) {repW : List Bool} (hrepW : AnonRepOK bp repW)
    {l : List IssuerSpendPhase} (hl : ListBounded (isOK bp) k l)
    (m : π → IssuerSpendData → Option (Option (ℕ × List Bool))) (par : π)
    (hm : ∀ d rep?, m par d = some rep? → AnonRepOK bp (encSpendRepWire rep?)) :
    AnonBounded anonSz bp (k + 1)
        (l.foldl (resolveOpenFold cfg m par) (anonSendReply cfg hAnon repW a)) ∧
      ListBounded (isOK bp) (k + 1) (l.map (resolveOpenMap m par)) := by
  rcases ha with ⟨had, hal, hae⟩
  obtain ⟨hd1, hl1, he1⟩ := anonSendReply_bounds hbp had (hal.trans hk) hAnon hrepW
  obtain ⟨hd2, hl2, he2⟩ := resolveOpenFold_bounds hbp m par hm l hd1 (by omega)
  have hmul : l.length * bp.anonG ≤ bp.B * bp.anonG := Nat.mul_le_mul_right _ (hl.1.trans hk)
  refine ⟨⟨hd2, by omega, ?_⟩, ⟨by simpa using Nat.le_succ_of_le hl.1, fun ph' hph' => ?_⟩⟩
  · dsimp only [BoundParams.anonStep] at hae ⊢
    simp only [Nat.add_mul, one_mul] at hae ⊢
    omega
  · obtain ⟨ph, hph, rfl⟩ := List.mem_map.mp hph'
    dsimp only [resolveOpenMap]
    cases ph.openData? with
    | none => exact hl.2 ph hph
    | some d =>
      dsimp only [Option.elim_some]
      cases hmd : m par d with
      | none => exact hl.2 ph hph
      | some rep? =>
        rcases rep? with _ | ⟨r0, σ0⟩
        · exact forall_mem_none
        · exact forall_mem_some (((hm d _ hmd).2 r0 σ0 rfl).trans bp.B_le_W)

private theorem promoteQueued_bounded {bp : BoundParams} {k : ℕ} (ctx nf : List Bool)
    {l : List IssuerSpendPhase} (hl : ListBounded (isOK bp) k l) :
    ListBounded (isOK bp) k (promoteQueuedNullifier ctx nf l) := by
  have hlen : ∀ xs, (promoteQueuedNullifier ctx nf xs).length = xs.length := fun xs => by
    induction xs with
    | nil => rfl
    | cons ph rest ih =>
      cases ph <;> dsimp only [promoteQueuedNullifier] <;>
        first | (split_ifs <;> simp [ih]) | simp [ih]
  have hmem : ∀ xs, (∀ x ∈ xs, isOK bp x) → ∀ x ∈ promoteQueuedNullifier ctx nf xs, isOK bp x :=
    fun xs => by
      induction xs with
      | nil => exact fun _ _ h => by cases h
      | cons ph rest ih =>
        intro hall x hx
        have h0 := hall ph List.mem_cons_self
        have hr : ∀ y ∈ rest, isOK bp y := fun y hy => hall y (List.mem_cons_of_mem _ hy)
        cases ph with
        | queued d =>
          dsimp only [promoteQueuedNullifier] at hx
          split_ifs at hx <;> rcases List.mem_cons.mp hx with rfl | hm
          exacts [h0, hr x hm, h0, ih hr x hm]
        | verifying _ _ | pending _ | decided _ =>
          exact (List.mem_cons.mp hx).elim (· ▸ h0) (ih hr x)
  exact ⟨hlen l ▸ hl.1, hmem l hl.2⟩

/-- `StateBounded` preservation for `replaySpentState`. -/
theorem replaySpent_bounded {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp) {k : ℕ} (hk : k ≤ bp.B)
    {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) (sid : ℕ) (d : IssuerSpendData)
    {rec : SpentRecord} (hrec : srOK bp rec) :
    StateBounded anonSz bp (k + 1) (replaySpentState cfg s sid d rec) := by
  rcases hs with ⟨hsec, hck, hpk, hsk, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
  have hrepOK := anonRepOK_spentReply hrec d.debit d.changeCom
  rcases hrec with ⟨_, _, _, _, href, _⟩
  have hdec : isOK bp (.decided
      ((spentReplyFor rec d.debit d.changeCom).elim none fun p => some p.1)) := by
    dsimp only [spentReplyFor]
    split_ifs
    · exact forall_mem_some (href.trans bp.B_le_W)
    · exact forall_mem_none
  exact ⟨hsec, hck, hpk, hsk, fanonOnInput_anonBounded hbp hk ha 0 hrepOK, hci.succ, hii.succ,
    hcs.succ_cs, (his.set hdec).succ, hsn.succ, fun i => (hw i).succ_note, hsr.succ, hrs.succ⟩

/-- `StateBounded` preservation for `rejectSpendState`. -/
theorem rejectSpend_bounded {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp) {k : ℕ} (hk : k ≤ bp.B)
    {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) (sid : ℕ) {d : IssuerSpendData}
    (hd : isdOK bp d) (flag : Bool) :
    StateBounded anonSz bp (k + 1) (rejectSpendState cfg s sid d flag) := by
  rcases hs with ⟨hsec, hck, hpk, hsk, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
  let rej : RejectedSpend := ⟨d.ctx, d.nf, d.debit, d.changeCom⟩
  let sp₁ := s.issuerSpends.set sid (.decided none)
  obtain ⟨ha', his'⟩ := resolveOpen_state_bounds hbp hk ha d.hAnon (anonRepOK_none bp)
    (his.set (show isOK bp (.decided none) from forall_mem_none))
    (fun (r : RejectedSpend) d' =>
      if d'.ctx == r.ctx && d'.nf == r.nf && d'.debit == r.debit && d'.changeCom == r.changeCom
      then some none else none) rej (fun _ _ h1 => by
        split_ifs at h1
        cases Option.some.inj h1
        exact anonRepOK_none bp)
  have hreq := resolveRejectedEntries_eq cfg rej
    (anonSendReply cfg d.hAnon (encSpendRepWire none) s.anon) sp₁
  have hrej : rsBits rej ≤ 5 * bp.W := by
    dsimp only [rsBits, rej, isdOK, BoundParams.W] at hd ⊢
    omega
  change StateBounded anonSz bp (k + 1)
    { s with
      anon := (resolveRejectedEntries cfg rej _ sp₁).1
      issuerSpends := promoteQueuedNullifier d.ctx d.nf (resolveRejectedEntries cfg rej _ sp₁).2
      rejectedSpends := if flag then rej :: s.rejectedSpends else s.rejectedSpends }
  rw [hreq]
  refine ⟨hsec, hck, hpk, hsk, ha', hci.succ, hii.succ, hcs.succ_cs,
    promoteQueued_bounded d.ctx d.nf his', hsn.succ, fun i => (hw i).succ_note, hsr.succ, ?_⟩
  cases flag
  · exact hrs.succ
  · exact hrs.cons hrej

/-- `StateBounded` preservation for the accepting branch of issuer `spendRefund`. -/
theorem acceptSpend_bounded {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp) {k : ℕ} (hk : k ≤ bp.B)
    {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) (sid : ℕ) {d : IssuerSpendData}
    (hd : isdOK bp d) {r : ℕ} {σ' : List Bool}
    (hrB : (encNat r).length ≤ bp.B) (hσB : σ'.length ≤ bp.sigB) :
    let rc : SpentRecord := ⟨d.ctx, d.nf, d.debit, d.changeCom, r, σ'⟩
    let res := resolveSpentEntries cfg rc
      (anonSendReply cfg d.hAnon (encSpendRepWire (some (r, σ'))) s.anon)
      (s.issuerSpends.set sid (.decided (some r)))
    StateBounded anonSz bp (k + 1)
      { s with anon := res.1, issuerSpends := res.2, spentLedger := rc :: s.spentLedger } := by
  intro rc res
  rcases hs with ⟨hsec, hck, hpk, hskB, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
  rcases hd with ⟨_, hctx, hnf, hdeb, hcc⟩
  have hrc : srOK bp rc := ⟨hctx, hnf, hdeb, hcc.trans bp.reqB_le_W, hrB, hσB⟩
  obtain ⟨ha', his'⟩ := resolveOpen_state_bounds hbp hk ha d.hAnon (anonRepOK_some hrB hσB)
    (his.set (show isOK bp (.decided (some r)) from
      forall_mem_some (P := fun x : ℕ => (encNat x).length ≤ bp.W) (hrB.trans bp.B_le_W)))
    (fun (x : SpentRecord) d' => if d'.ctx == x.ctx && d'.nf == x.nf then
      some (spentReplyFor x d'.debit d'.changeCom) else none) rc
    (fun d' _ h1 => by
      split_ifs at h1
      cases Option.some.inj h1
      exact anonRepOK_spentReply hrc d'.debit d'.changeCom)
  have hreq := resolveSpentEntries_eq cfg rc
    (anonSendReply cfg d.hAnon (encSpendRepWire (some (r, σ'))) s.anon)
    (s.issuerSpends.set sid (.decided (some r)))
  dsimp only [res]
  rw [hreq]
  exact ⟨hsec, hck, hpk, hskB, ha', hci.succ, hii.succ, hcs.succ_cs, his', hsn.succ,
    fun i => (hw i).succ_note, hsr.cons hrc, hrs.succ⟩

/-- `StateBounded` preservation for `settleClientIssue`. -/
theorem settleClientIssue_bounded {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} {k : ℕ} (hk : k < bp.B) {s : VOLEACTState n}
    (hs : StateBounded anonSz bp k s) {rid : ℕ} (hrid : rid < s.clientIssues.length)
    (cl : Fin (n + 1)) {ctx nf op com : List Bool} {amt : ℕ} {sig? : Option (List Bool)}
    (hc : ctx.length ≤ bp.B ∧ (encNat amt).length ≤ bp.B ∧ nf.length ≤ bp.nfB ∧
      op.length ≤ bp.W ∧ com.length ≤ bp.comB)
    (hsig : ∀ σ ∈ sig?, σ.length ≤ bp.W) :
    StateBounded anonSz bp (k + 1) (settleClientIssue cfg s rid cl ctx amt nf op com sig?) := by
  rcases hs with ⟨hsec, hck, hpk, hsk, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
  rcases hc with ⟨hctx, hamt, hnf, hop, hcom⟩
  have hfail : StateBounded anonSz bp (k + 1)
      { s with clientIssues := s.clientIssues.set rid ⟨cl, .finalized none⟩ } :=
    ⟨hsec, hck, hpk, hsk, ha.succ,
      (hci.set (show ciOK bp ⟨cl, .finalized none⟩ from forall_mem_none)).succ,
      hii.succ, hcs.succ_cs, his.succ, hsn.succ, fun i => (hw i).succ_note, hsr.succ, hrs.succ⟩
  dsimp only [settleClientIssue]
  split
  · rename_i pk σ _
    split_ifs
    · have hciL := hci.1
      have hnid : (encNat (2 * rid)).length ≤ bp.W := bp.encNat_le_W (by omega)
      have h0 : (encNat 0).length ≤ bp.B := (length_encNat_le_self 0).trans (Nat.zero_le _)
      refine ⟨hsec, hck, hpk, hsk, ha.succ,
        (hci.set (show ciOK bp ⟨cl, .finalized (some (2 * rid))⟩ from
          forall_mem_some (P := fun x : ℕ => (encNat x).length ≤ bp.W) hnid)).succ,
        hii.succ, hcs.succ_cs, his.succ, hsn.succ, fun i => ?_, hsr.succ, hrs.succ⟩
      dsimp only
      by_cases hi : i = cl
      · subst hi
        rw [Function.update_self]
        exact ((hw i).mono noteOK_succ).cons ⟨hnid, hnf, hctx.trans bp.B_le_W,
          hamt.trans (Nat.le_add_right _ _), h0, hop, hcom.trans bp.comB_le_W, hsig σ rfl⟩
      · rw [Function.update_of_ne hi]
        exact (hw i).succ_note
    · exact hfail
  · exact hfail

/-- `StateBounded` preservation for `settleClientSpend`. -/
theorem settleClientSpend_bounded {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} {k : ℕ} (hk : k < bp.B) {s : VOLEACTState n}
    (hs : StateBounded anonSz bp k s) {sid : ℕ} (hsid : sid < s.clientSpends.length)
    (cl : Fin (n + 1)) (nid0 : ℕ) {ctx nnf no ncom : List Bool} {nc : ℕ}
    {rep? : Option (ℕ × List Bool)}
    (hc : ctx.length ≤ bp.B ∧ nnf.length ≤ bp.nfB ∧ (encNat nc).length ≤ bp.B + k ∧
      no.length ≤ bp.W ∧ ncom.length ≤ bp.comB)
    (hrep : ∀ r σ, rep? = some (r, σ) → (encNat r).length ≤ bp.B ∧ σ.length ≤ bp.W) :
    StateBounded anonSz bp (k + 1)
      (settleClientSpend cfg s sid cl nid0 ctx nnf nc no ncom rep?) := by
  rcases hs with ⟨hsec, hck, hpk, hsk, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
  rcases hc with ⟨hctx, hnnf, hnc, hno, hncom⟩
  have hfail : StateBounded anonSz bp (k + 1)
      { s with clientSpends := s.clientSpends.set sid ⟨cl, .finalized none⟩ } :=
    ⟨hsec, hck, hpk, hsk, ha.succ, hci.succ, hii.succ,
      (hcs.set (show csOK bp k ⟨cl, .finalized none⟩ from forall_mem_none)).succ_cs,
      his.succ, hsn.succ, fun i => (hw i).succ_note, hsr.succ, hrs.succ⟩
  dsimp only [settleClientSpend]
  split
  · rename_i pk r σ' _ idx _ _
    split_ifs
    · obtain ⟨hrL, hσL⟩ := hrep r σ' rfl
      have hcsL := hcs.1
      have hnid : (encNat (2 * sid + 1)).length ≤ bp.W := bp.encNat_le_W (by omega)
      refine ⟨hsec, hck, hpk, hsk, ha.succ, hci.succ, hii.succ,
        (hcs.set (show csOK bp k ⟨cl, .finalized (some ⟨2 * sid + 1, r⟩)⟩ from
          forall_mem_some (P := fun x : ACTSpendResult => (encNat x.noteId).length ≤ bp.W ∧
            (encNat x.refund).length ≤ bp.W) ⟨hnid, hrL.trans bp.B_le_W⟩)).succ_cs,
        his.succ, hsn.succ, fun i => ?_, hsr.succ, hrs.succ⟩
      dsimp only
      by_cases hi : i = cl
      · subst hi
        rw [Function.update_self]
        exact ((hw i).set ⟨hnid, hnnf, hctx.trans bp.B_le_W, hnc, hrL, hno,
          hncom.trans bp.comB_le_W, hσL⟩).succ_note
      · rw [Function.update_of_ne hi]
        exact (hw i).succ_note
    · exact hfail
  · exact hfail

end Cslib.Crypto.Protocols.UC.VOLEACT.Internal
