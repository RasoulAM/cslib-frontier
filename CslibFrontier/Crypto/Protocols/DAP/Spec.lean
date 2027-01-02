/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.HPKE.Spec
public import CslibFrontier.Crypto.Protocols.VDAF.Basic
public import CslibFrontier.Init
import CslibFrontier.Crypto.Primitives.ByteString.Format
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Distributed Aggregation Protocol (DAP): Report Framing, HPKE Encryption, and Anti-Replay Flow

Formalization of the core byte-level report framing, HPKE input-share encryption, Leader/Helper
aggregation flow, batch-selection predicates, and anti-replay / disjoint-batch enforcement for the
IETF Distributed Aggregation Protocol (DAP, `draft-ietf-ppm-dap-15`, Sections 2.1, 2.3, 4.1-4.2,
4.5.2-4.5.3, and 5.1-5.2; cf. `draft-ietf-ppm-dap-21`, Sections 2.1, 2.3, 4.1-4.2, 4.4.2-4.4.3, and
5.1-5.2; tracking issue `#18410`):

1. **DAP roles and domain-separated HPKE context (`Role`, `dapInputShareInfo`, `InputShareAad`):**
   - `Role` encodes the four DAP protocol roles (`collector = 0x00`, `client = 0x01`,
     `leader = 0x02`, `helper = 0x03`) with exact injectivity (`Role.toByte_injective`).
   - `dapInputShareInfo label sender receiver` forms the domain-separated HPKE `info` string
     `label || sender_role || receiver_role` (defaulting to `dapInputShareLabel "dap-15"` =
     `"dap-15 input share"`), separating Leader and Helper encryption contexts
     (`dapInputShareInfo_injective`, `dap_keyScheduleContext_leader_ne_helper`).
   - `ReportExtension`, `ReportMetadata` (16-byte `reportId`, 64-bit `time`, 2-byte
     octet-length-prefixed extensions), and `InputShareAad` (32-byte `taskId`, `metadata`, 4-byte
     length-prefixed `publicShare`) serialize via big-endian `Cslib.Crypto.i2osp` with
     unconditional prefix-free injectivity (`encode_injective` on `ReportExtension`,
     `encodeExtensions_injective`, `ReportMetadata.encode_injective`, and
     `InputShareAad.encode_injective`).
2. **Client upload and Aggregator HPKE decryption (`DAPReport`, `uploadReport`, `openLeaderShare`,
   `openHelperShare`):**
   - Directly composes RFC 9180 single-shot Base-mode HPKE (`Cslib.Crypto.Protocols.HPKE.sealBase`
     and `openBase`) to encrypt and decrypt Leader and Helper input shares bound to `InputShareAad`,
     verifying `HpkeCiphertext.configId` against the recipient aggregator's expected `configId`
     (`openLeaderShare_eq_none_of_configId_ne`, `openHelperShare_eq_none_of_configId_ne`) and
     proving end-to-end decryption correctness (`dap_open_upload_correct`).
3. **Batch selection, anti-replay `report_id` tracking, and 2-aggregator VDAF collection:**
   - `BatchSelector` supports both DAP time-interval queries (`timeInterval start duration`) and
     leader-selected report-ID batches (`selected reportIds`).
   - `BatchPolicy` and `AggregatorState` enforce unified per-report `report_id` anti-replay and
     cross-batch disjointness across `seenReportIds` and `collectedBatches`
     (`AggregatorState.acceptReport`, `AggregatorState.acceptBatch`, `BatchCollectionValid`),
     including mutual rejection between `acceptReport` and `acceptBatch`
     (`acceptReport_rejects_replay`, `acceptReport_rejects_collected`, `acceptBatch_rejects_seen`,
     `acceptBatch_seenReportIds_eq`), within-batch deduplication, and minimum batch size
     (`minBatchSize`).
   - `runDAPBatch` enforces `BatchPolicy` and `AggregatorState.acceptBatch` over selected plaintext
     client inputs and delegates sharding, preparation, aggregation, and unsharding to any
     2-aggregator `VDAF` (`s = 2`) from `CslibFrontier.Crypto.Protocols.VDAF.Basic` (separate from
     the byte-level HPKE upload/decryption functions `uploadReport`, `openLeaderShare`, and
     `openHelperShare`), proving exact honest-run collection correctness (`dap_batch_correct`).

## Scope

This module formalizes deterministic byte-level DAP report framing, RFC 9180 Base-mode HPKE
share encryption/decryption, batch-selection and anti-replay state transitions, and functional
correctness when composed with a 2-aggregator `VDAF`; `draft-ietf-ppm-dap-15` (Sections 2.1, 2.3,
4.1-4.2, 4.5.2-4.5.3, and 5.1-5.2) is cited as background context and no HTTP/TLS transport layer,
taskprov negotiation, or `CslibFrontierResults/` entries are claimed here.

## Main definitions

* `Cslib.Crypto.Protocols.DAP.Role`, `Cslib.Crypto.Protocols.DAP.Role.toByte`,
  `Cslib.Crypto.Protocols.DAP.ReportExtension`, `Cslib.Crypto.Protocols.DAP.ReportMetadata`,
  `Cslib.Crypto.Protocols.DAP.HpkeCiphertext`, `Cslib.Crypto.Protocols.DAP.InputShareAad`,
  `Cslib.Crypto.Protocols.DAP.DAPReport`: DAP wire-level protocol records and encodings.
* `Cslib.Crypto.Protocols.DAP.dapInputShareLabel`,
  `Cslib.Crypto.Protocols.DAP.dapInputShareInfo`: DAP `"dap-XX input share"` HPKE `info` builder.
* `Cslib.Crypto.Protocols.DAP.uploadReport`, `Cslib.Crypto.Protocols.DAP.openLeaderShare`,
  `Cslib.Crypto.Protocols.DAP.openHelperShare`: HPKE Base-mode client upload and aggregator share
  decryption.
* `Cslib.Crypto.Protocols.DAP.BatchSelector`, `Cslib.Crypto.Protocols.DAP.BatchPolicy`,
  `Cslib.Crypto.Protocols.DAP.AggregatorState`, `Cslib.Crypto.Protocols.DAP.BatchCollectionValid`,
  `Cslib.Crypto.Protocols.DAP.runDAPBatch`: batch selection, anti-replay state machine, and
  end-to-end 2-aggregator VDAF batch execution.

## Main results

* `Cslib.Crypto.Protocols.DAP.Role.toByte_injective`,
  `Cslib.Crypto.Protocols.DAP.dapInputShareInfo_injective`,
  `Cslib.Crypto.Protocols.DAP.dap_keyScheduleContext_leader_ne_helper`: role and HPKE key-schedule
  domain separation.
* `Cslib.Crypto.Protocols.DAP.ReportExtension.encode_injective`,
  `Cslib.Crypto.Protocols.DAP.encodeExtensions_injective`,
  `Cslib.Crypto.Protocols.DAP.ReportMetadata.encode_injective`,
  `Cslib.Crypto.Protocols.DAP.InputShareAad.encode_injective`: unconditional framing injectivity
  for DAP extensions, metadata, and HPKE AAD binding.
* `Cslib.Crypto.Protocols.DAP.openLeaderShare_eq_none_of_configId_ne`,
  `Cslib.Crypto.Protocols.DAP.openHelperShare_eq_none_of_configId_ne`,
  `Cslib.Crypto.Protocols.DAP.dap_open_upload_correct`: HPKE `configId` rejection and end-to-end
  report encryption and Leader/Helper decryption correctness.
* `Cslib.Crypto.Protocols.DAP.acceptReport_rejects_replay`,
  `Cslib.Crypto.Protocols.DAP.acceptReport_rejects_collected`,
  `Cslib.Crypto.Protocols.DAP.acceptBatch_rejects_seen`,
  `Cslib.Crypto.Protocols.DAP.acceptBatch_seenReportIds_eq`,
  `Cslib.Crypto.Protocols.DAP.acceptBatch_implies_valid`,
  `Cslib.Crypto.Protocols.DAP.dap_batch_correct`: unified anti-replay rejection across
  `seenReportIds` and `collectedBatches`, batch-policy soundness, and honest 2-aggregator DAP
  collection correctness.

## References

* T. Geoghegan, C. Patton, B. Pitman, E. Rescorla, C. Wood,
  *Distributed Aggregation Protocol for Privacy Preserving Measurement*, IETF Internet-Draft
  `draft-ietf-ppm-dap-15` (April 29, 2025), Section 2.1 (System Architecture, pp. 14-15),
  Section 2.3 (Replay Protection and Double Collection, p. 16), Section 4.1 (`ReportID`, `Role`,
  `HpkeCiphertext`, pp. 25-26), Section 4.2 (`TaskID`, `min_batch_size`, pp. 27-28), Section 4.5.2
  (`ReportMetadata`, `Report`, `PlaintextInputShare`, `"dap-15 input share" || 0x01 || server_role`,
  `InputShareAad`, pp. 32-36), Section 4.5.3 (`Extension`, pp. 36-37), and Sections 5.1-5.2 (Time
  Interval and Leader-selected Batch Mode, pp. 74-77); cf. `draft-ietf-ppm-dap-21` (December 3,
  2026), Sections 2.1, 2.3, 4.1-4.2, 4.4.2-4.4.3, and 5.1-5.2 (which adds `TaskConfiguration` to
  `InputShareAad`, p. 44).
* R. Barnes, K. Bhargavan, B. Lipp, C. Wood, *Hybrid Public Key Encryption*, IRTF RFC 9180,
  February 2022, Section 5.1.1 (`SetupBaseS` and `SetupBaseR`) and Section 6.1 (single-shot
  `Seal<MODE>` and `Open<MODE>` templates for `Base` mode).
* E. Rescorla, *The Transport Layer Security (TLS) Protocol Version 1.3*, IETF RFC 8446,
  August 2018, Section 3.4 (Vectors: length fields declare byte lengths rather than element
  counts).
-/

public section

namespace Cslib.Crypto.Protocols.DAP

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.HPKE Cslib.Probability
open scoped Cslib.Crypto.Format

/-! ### 1. DAP Roles and HPKE Input-Share Domain Separation -/

/-- DAP protocol roles (`draft-ietf-ppm-dap-15`, Section 4.1, p. 25; `draft-ietf-ppm-dap-21`,
Section 4.1, p. 32). -/
inductive Role where
  /-- Collector querying aggregated outputs (`0x00`). -/
  | collector
  /-- Client submitting encrypted VDAF reports (`0x01`). -/
  | client
  /-- Leader aggregator coordinating aggregation jobs (`0x02`). -/
  | leader
  /-- Helper aggregator co-verifying and aggregating shares (`0x03`). -/
  | helper
  deriving DecidableEq

/-- Single-octet wire encoding of a DAP `Role`. -/
@[expose] def Role.toByte : Role → Byte
  | .collector => 0x00
  | .client => 0x01
  | .leader => 0x02
  | .helper => 0x03

/-- `Role.toByte` on `collector`. -/
@[simp, scoped grind =] theorem Role.toByte_collector : Role.collector.toByte = 0x00 := rfl

/-- `Role.toByte` on `client`. -/
@[simp, scoped grind =] theorem Role.toByte_client : Role.client.toByte = 0x01 := rfl

/-- `Role.toByte` on `leader`. -/
@[simp, scoped grind =] theorem Role.toByte_leader : Role.leader.toByte = 0x02 := rfl

/-- `Role.toByte` on `helper`. -/
@[simp, scoped grind =] theorem Role.toByte_helper : Role.helper.toByte = 0x03 := rfl

/-- Distinct DAP roles have distinct wire octets. -/
theorem Role.toByte_injective : Function.Injective Role.toByte := by
  intro r₁ r₂ h
  cases r₁ <;> cases r₂ <;> first | rfl | exact absurd h (by decide)

/-- Map a 2-aggregator index (`0 : Fin 2` = Leader, `1 : Fin 2` = Helper) to its DAP `Role`. -/
@[expose] def Role.ofAggIndex : Fin 2 → Role
  | ⟨0, _⟩ => .leader
  | ⟨1, _⟩ => .helper

/-- `Role.ofAggIndex 0 = Role.leader`. -/
@[simp, scoped grind =] theorem Role.ofAggIndex_zero : Role.ofAggIndex 0 = .leader := rfl

/-- `Role.ofAggIndex 1 = Role.helper`. -/
@[simp, scoped grind =] theorem Role.ofAggIndex_one : Role.ofAggIndex 1 = .helper := rfl

/-- ASCII HPKE info prefix `"<draftVersion> input share"` (e.g. `"dap-15 input share"`). -/
@[expose] def dapInputShareLabel (draftVersion : String := "dap-15") : List Byte :=
  asciiBytes (draftVersion ++ " input share")

/-- DAP HPKE `info` context string `label || sender_role || receiver_role` binding each encrypted
input share to its protocol version, sender role, and intended recipient aggregator role. -/
@[expose] def dapInputShareInfo (label : List Byte) (sender receiver : Role) : List Byte :=
  label ++ [sender.toByte, receiver.toByte]

/-- For a fixed version label, `dapInputShareInfo` uniquely determines both sender and receiver
roles. -/
theorem dapInputShareInfo_injective (label : List Byte) {s₁ s₂ r₁ r₂ : Role}
    (h : dapInputShareInfo label s₁ r₁ = dapInputShareInfo label s₂ r₂) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  simp only [dapInputShareInfo, List.append_cancel_left_eq, List.cons.injEq, and_true] at h
  exact ⟨Role.toByte_injective h.1, Role.toByte_injective h.2⟩

/-- Leader and Helper HPKE `info` strings are strictly distinct for every version label. -/
theorem dapInputShareInfo_leader_ne_helper (label : List Byte) :
    dapInputShareInfo label .client .leader ≠ dapInputShareInfo label .client .helper := by
  intro h
  have hroles := (dapInputShareInfo_injective label h).2
  cases hroles

/-- Whenever `labeledExtract` does not collide on the distinct Leader and Helper
`dapInputShareInfo` strings (`dapInputShareInfo_leader_ne_helper`), the RFC 9180
`keyScheduleContext` values for Leader and Helper shares are strictly distinct. -/
theorem dap_keyScheduleContext_leader_ne_helper (suite : HPKESuiteParams) (label : List Byte)
    (hNoColl :
      labeledExtract suite.kdf suite.suiteId [] HPKELabel.infoHash.toBytes
        (dapInputShareInfo label .client .leader) ≠
      labeledExtract suite.kdf suite.suiteId [] HPKELabel.infoHash.toBytes
        (dapInputShareInfo label .client .helper)) :
    keyScheduleContext suite .modeBase (dapInputShareInfo label .client .leader) [] ≠
      keyScheduleContext suite .modeBase (dapInputShareInfo label .client .helper) [] :=
  fun h => hNoColl (keyScheduleContext_injective suite h).2.2

-- Positive and negative witnesses for `dap_keyScheduleContext_leader_ne_helper`:
-- (1) a 1-byte KDF preserving the final byte distinguishes `[0x02] ≠ [0x03]` and yields distinct
--     key-schedule contexts;
-- (2) a colliding 1-byte constant KDF fails `hNoColl` and produces identical contexts.
private example :
    let mkSuite (ext : List Byte → List Byte → List Byte)
        (hlen : ∀ s i, (ext s i).length = 1) : HPKESuiteParams :=
      { kemId := 0, kemId_lt := by decide
        kdfId := 0, kdfId_lt := by decide
        aeadId := 0, aeadId_lt := by decide
        kdf :=
          { digestLen := 1, maxExpandLen := 1
            extract := ext
            expand := fun _ _ L => if L ≤ 1 then some (List.replicate L 0) else none
            extract_length := hlen
            expand_length := fun _ _ L => by split_ifs <;> simp }
        nH_lt := show 1 < 65536 by decide, nH_le := le_rfl
        nK := 1, nK_lt := by decide, nK_le := le_rfl
        nN := 1, nN_lt := by decide, nN_le := le_rfl
        aead := { encrypt := fun _ pt _ _ => pt, decrypt := fun _ ct _ _ => some ct } }
    let suitePos := mkSuite (fun _ ikm => [ikm.getLastD 0]) (fun _ _ => rfl)
    let suiteNeg := mkSuite (fun _ _ => [0]) (fun _ _ => rfl)
    let label := dapInputShareLabel "dap-15"
    (labeledExtract suitePos.kdf suitePos.suiteId [] HPKELabel.infoHash.toBytes
        (dapInputShareInfo label .client .leader) = [0x02] ∧
      labeledExtract suitePos.kdf suitePos.suiteId [] HPKELabel.infoHash.toBytes
        (dapInputShareInfo label .client .helper) = [0x03] ∧
      keyScheduleContext suitePos .modeBase (dapInputShareInfo label .client .leader) [] ≠
        keyScheduleContext suitePos .modeBase (dapInputShareInfo label .client .helper) []) ∧
    keyScheduleContext suiteNeg .modeBase (dapInputShareInfo label .client .leader) [] =
      keyScheduleContext suiteNeg .modeBase (dapInputShareInfo label .client .helper) [] := by
  intro mkSuite suitePos suiteNeg label
  have hL : labeledExtract suitePos.kdf suitePos.suiteId [] HPKELabel.infoHash.toBytes
      (dapInputShareInfo label .client .leader) = [0x02] := by decide
  have hH : labeledExtract suitePos.kdf suitePos.suiteId [] HPKELabel.infoHash.toBytes
      (dapInputShareInfo label .client .helper) = [0x03] := by decide
  refine ⟨⟨hL, hH, dap_keyScheduleContext_leader_ne_helper suitePos label ?_⟩, rfl⟩
  rw [hL, hH]
  decide

/-! ### 2. DAP Report Metadata, Extensions, and AAD Wire Serialization -/

/-- A DAP report extension pairing a 16-bit extension type with an octet payload (length `< 2^16`).
-/
@[ext]
structure ReportExtension where
  /-- 16-bit extension type tag (`ExtensionType`). -/
  extType : ℕ
  /-- Opaque extension data octets. -/
  payload : List Byte
  deriving DecidableEq

/-- Prefix-free wire encoding `I2OSP(extType, 2) || I2OSP(payload.length, 2) || payload`, returning
`none` if `65536 ≤ extType` or `65536 ≤ payload.length`. -/
@[expose] def ReportExtension.encode (ext : ReportExtension) : Option (List Byte) := do
  let ty ← i2osp 2 ext.extType
  let len ← i2osp 2 ext.payload.length
  return ty ++ len ++ ext.payload

private theorem ReportExtension.encode_append_inj
    {e₁ e₂ : ReportExtension} {b₁ b₂ r₁ r₂ : List Byte}
    (h₁ : e₁.encode = some b₁) (h₂ : e₂.encode = some b₂)
    (heq : b₁ ++ r₁ = b₂ ++ r₂) : e₁ = e₂ ∧ r₁ = r₂ := by
  simp only [ReportExtension.encode, Option.bind_eq_bind, Option.pure_def,
    Option.bind_eq_some_iff, Option.some.injEq] at h₁ h₂
  obtain ⟨ty₁, hty₁, len₁, hlen₁, rfl⟩ := h₁
  obtain ⟨ty₂, hty₂, len₂, hlen₂, rfl⟩ := h₂
  obtain ⟨htEq, hrest₁⟩ := i2osp_append_inj hty₁ hty₂ (by simpa only [List.append_assoc] using heq)
  obtain ⟨hlEq, hrest₂⟩ := i2osp_append_inj hlen₁ hlen₂ hrest₁
  obtain ⟨hpEq, hrEq⟩ := List.append_inj hrest₂ hlEq
  exact ⟨ReportExtension.ext htEq hpEq, hrEq⟩

/-- `ReportExtension.encode` is injective on successful outputs. -/
theorem ReportExtension.encode_injective {e₁ e₂ : ReportExtension} {bs : List Byte}
    (h₁ : e₁.encode = some bs) (h₂ : e₂.encode = some bs) : e₁ = e₂ :=
  (ReportExtension.encode_append_inj h₁ h₂ (r₁ := []) (r₂ := []) rfl).1

/-- Encode a list of `ReportExtension`s sequentially as the concatenation of their prefix-free
encodings. -/
@[expose] def encodeExtensions : List ReportExtension → Option (List Byte)
  | [] => some []
  | e :: es => do
      let eb ← e.encode
      let rest ← encodeExtensions es
      return eb ++ rest

private theorem ReportExtension.encode_ne_nil {e : ReportExtension} {b : List Byte}
    (h : e.encode = some b) : b ≠ [] := by
  simp only [ReportExtension.encode, Option.bind_eq_bind, Option.pure_def,
    Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨ty, hty, _, _, rfl⟩ := h
  intro hnil
  have htyNil : ty = [] := by
    simp only [List.append_eq_nil_iff] at hnil
    exact hnil.1.1
  have hlen := i2osp_length hty
  rw [htyNil] at hlen
  cases hlen

/-- `encodeExtensions` is injective on successful outputs because each encoded `ReportExtension`
is nonempty and self-delimiting (`ReportExtension.encode_append_inj`). -/
theorem encodeExtensions_injective :
    ∀ {es₁ es₂ : List ReportExtension} {bs : List Byte},
      encodeExtensions es₁ = some bs →
      encodeExtensions es₂ = some bs →
      es₁ = es₂
  | [], [], _, _, _ => rfl
  | _ :: _, [], _, h₁, h₂ => by
      simp only [encodeExtensions, Option.bind_eq_bind, Option.pure_def,
        Option.bind_eq_some_iff, Option.some.injEq] at h₁ h₂
      obtain ⟨eb₁, heb₁, _, _, rfl⟩ := h₁
      exact absurd (List.append_eq_nil_iff.mp h₂.symm).1 (ReportExtension.encode_ne_nil heb₁)
  | [], _ :: _, _, h₁, h₂ => by
      simp only [encodeExtensions, Option.bind_eq_bind, Option.pure_def,
        Option.bind_eq_some_iff, Option.some.injEq] at h₁ h₂
      obtain ⟨eb₂, heb₂, _, _, rfl⟩ := h₂
      exact absurd (List.append_eq_nil_iff.mp h₁.symm).1 (ReportExtension.encode_ne_nil heb₂)
  | e₁ :: es₁, e₂ :: es₂, _, h₁, h₂ => by
      simp only [encodeExtensions, Option.bind_eq_bind, Option.pure_def,
        Option.bind_eq_some_iff, Option.some.injEq] at h₁ h₂
      obtain ⟨eb₁, heb₁, tail₁, htail₁, rfl⟩ := h₁
      obtain ⟨eb₂, heb₂, tail₂, htail₂, heq⟩ := h₂
      obtain ⟨heEq, htailEq⟩ := ReportExtension.encode_append_inj heb₁ heb₂ heq.symm
      subst htailEq
      exact congrArg₂ List.cons heEq (encodeExtensions_injective htail₁ htail₂)

/-- DAP `ReportMetadata` containing the per-report `reportId` (16 octets in DAP), 64-bit upload
timestamp `time`, and public report extensions (`draft-ietf-ppm-dap-15`, Section 4.5.2, p. 32, and
Section 4.5.3, pp. 36-37; `draft-ietf-ppm-dap-21`, Section 4.4.2, p. 41, and Section 4.4.3, p. 48).
-/
@[ext]
structure ReportMetadata where
  /-- Unique per-report identifier (`ReportID`, 16 bytes in DAP). -/
  reportId : List Byte
  /-- Client upload timestamp (`Time`, unsigned 64-bit seconds since epoch). -/
  time : ℕ
  /-- Public report extensions visible to both aggregators. -/
  extensions : List ReportExtension
  deriving DecidableEq

/-- Wire encoding of `ReportMetadata`:
`reportId || I2OSP(time, 8) || I2OSP(extBytes.length, 2) || extBytes` where
`extBytes = encodeExtensions(extensions)` (using TLS vector octet-length framing per RFC 8446,
Section 3.4), returning `none` if `reportId.length ≠ 16`, `256^8 ≤ time`, any extension fails to
encode, or `65536 ≤ extBytes.length`. -/
@[expose] def ReportMetadata.encode (m : ReportMetadata) : Option (List Byte) :=
  if m.reportId.length = 16 then do
    let tBytes ← i2osp 8 m.time
    let extBytes ← encodeExtensions m.extensions
    let extLen ← i2osp 2 extBytes.length
    return m.reportId ++ tBytes ++ extLen ++ extBytes
  else
    none

private theorem ReportMetadata.encode_append_inj {m₁ m₂ : ReportMetadata} {b₁ b₂ r₁ r₂ : List Byte}
    (h₁ : m₁.encode = some b₁) (h₂ : m₂.encode = some b₂)
    (heq : b₁ ++ r₁ = b₂ ++ r₂) : m₁ = m₂ ∧ r₁ = r₂ := by
  have hid₁ : m₁.reportId.length = 16 := by
    by_contra hne
    simp only [ReportMetadata.encode, hne, ↓reduceIte, reduceCtorEq] at h₁
  have hid₂ : m₂.reportId.length = 16 := by
    by_contra hne
    simp only [ReportMetadata.encode, hne, ↓reduceIte, reduceCtorEq] at h₂
  simp only [ReportMetadata.encode, hid₁, hid₂, ↓reduceIte, Option.bind_eq_bind, Option.pure_def,
    Option.bind_eq_some_iff, i2osp_eq_some_iff, Option.some.injEq] at h₁ h₂
  rcases h₁ with ⟨_, ⟨ht₁, rfl⟩, e₁, he₁, _, ⟨hl₁, rfl⟩, rfl⟩
  rcases h₂ with ⟨_, ⟨ht₂, rfl⟩, e₂, he₂, _, ⟨hl₂, rfl⟩, rfl⟩
  obtain ⟨hidEq, hrest₁⟩ :=
    List.append_inj (by simpa only [List.append_assoc] using heq) (hid₁.trans hid₂.symm)
  obtain ⟨htext, hrEq⟩ := (Format.u64 ⧺ Format.lp 2).encode_append_inj
    (x := (⟨m₁.time, ht₁⟩, ⟨e₁, hl₁⟩))
    (y := (⟨m₂.time, ht₂⟩, ⟨e₂, hl₂⟩))
    (by simpa [List.append_assoc] using hrest₁)
  have heBytes : e₁ = e₂ := congrArg (Subtype.val ∘ Prod.snd) htext
  have heEq : m₁.extensions = m₂.extensions :=
    encodeExtensions_injective (heBytes ▸ he₁) he₂
  exact ⟨ReportMetadata.ext hidEq (congrArg (Fin.val ∘ Prod.fst) htext) heEq, hrEq⟩

/-- `ReportMetadata.encode` is unconditionally injective on successful outputs (enforcing the
16-byte `ReportID` width and 2-byte octet-length framing of encoded extensions). -/
theorem ReportMetadata.encode_injective {m₁ m₂ : ReportMetadata} {bs : List Byte}
    (h₁ : m₁.encode = some bs) (h₂ : m₂.encode = some bs) : m₁ = m₂ :=
  (ReportMetadata.encode_append_inj h₁ h₂ (r₁ := []) (r₂ := []) rfl).1

/-- DAP `InputShareAad` structure bound as HPKE associated data (`draft-ietf-ppm-dap-15`,
Section 4.5.2, p. 34; cf. `draft-ietf-ppm-dap-21`, Section 4.4.2, p. 44, which adds
`TaskConfiguration`): binds `taskId`, `metadata`, and `publicShare` to each aggregator's encrypted
input share. -/
@[ext]
structure InputShareAad where
  /-- Task identifier (`TaskID`, 32 bytes in DAP). -/
  taskId : List Byte
  /-- Report metadata (`reportId`, `time`, public extensions). -/
  metadata : ReportMetadata
  /-- Broadcast VDAF `public_share` octets. -/
  publicShare : List Byte
  deriving DecidableEq

/-- Wire encoding of `InputShareAad`:
`taskId || metadata.encode || I2OSP(publicShare.length, 4) || publicShare`, returning `none` if
`taskId.length ≠ 32`, `metadata.encode` fails (including `reportId.length ≠ 16` or encoded
extensions of length `≥ 65536`), or `256^4 ≤ publicShare.length`. -/
@[expose] def InputShareAad.encode (aad : InputShareAad) : Option (List Byte) :=
  if aad.taskId.length = 32 then do
    let metaBytes ← aad.metadata.encode
    let pubLen ← i2osp 4 aad.publicShare.length
    return aad.taskId ++ metaBytes ++ pubLen ++ aad.publicShare
  else
    none

/-- Unconditional prefix-free injectivity of `InputShareAad.encode`: because `encode` enforces
32-byte `taskId`, 16-byte `reportId`, and length-prefixed extensions and `publicShare`, equal AAD
encodings force identical `taskId`, `metadata` (including `reportId`, `time`, and `extensions`),
and `publicShare`. -/
theorem InputShareAad.encode_injective {a₁ a₂ : InputShareAad} {bs : List Byte}
    (h₁ : a₁.encode = some bs) (h₂ : a₂.encode = some bs) : a₁ = a₂ := by
  have htask₁ : a₁.taskId.length = 32 := by
    by_contra hne
    simp only [InputShareAad.encode, hne, ↓reduceIte, reduceCtorEq] at h₁
  have htask₂ : a₂.taskId.length = 32 := by
    by_contra hne
    simp only [InputShareAad.encode, hne, ↓reduceIte, reduceCtorEq] at h₂
  simp only [InputShareAad.encode, htask₁, htask₂, ↓reduceIte, Option.bind_eq_bind,
    Option.pure_def, Option.bind_eq_some_iff, i2osp_eq_some_iff, Option.some.injEq] at h₁ h₂
  rcases h₁ with ⟨m₁, hm₁, _, ⟨hp₁, rfl⟩, rfl⟩
  rcases h₂ with ⟨m₂, hm₂, _, ⟨hp₂, rfl⟩, heq⟩
  obtain ⟨htaskEq, hrest₁⟩ :=
    List.append_inj (by simpa only [List.append_assoc] using heq.symm)
      (htask₁.trans htask₂.symm)
  obtain ⟨hmetaEq, hrest₂⟩ := ReportMetadata.encode_append_inj hm₁ hm₂ hrest₁
  have hpub := (Format.lp 4).encode_injective
    (a₁ := ⟨a₁.publicShare, hp₁⟩) (a₂ := ⟨a₂.publicShare, hp₂⟩) hrest₂
  exact InputShareAad.ext htaskEq hmetaEq (congrArg Subtype.val hpub)

/-! ### 3. HPKE-Encrypted DAP Reports (`uploadReport`, `openLeaderShare`, `openHelperShare`) -/

/-- DAP `HpkeCiphertext` wire structure pairing a 1-byte HPKE config ID, encapsulated KEM key `enc`,
and AEAD ciphertext `payload` (`draft-ietf-ppm-dap-15`, Section 4.1, pp. 25-26;
`draft-ietf-ppm-dap-21`, Section 4.1, p. 32). -/
@[ext]
structure HpkeCiphertext where
  /-- 1-byte identifier of the recipient aggregator's HPKE configuration. -/
  configId : Byte
  /-- Encapsulated ephemeral KEM public key `enc`. -/
  enc : List Byte
  /-- AEAD ciphertext encrypting the aggregator's `PlaintextInputShare`. -/
  payload : List Byte
  deriving DecidableEq

/-- Full DAP client `Report` uploaded to the Leader (`draft-ietf-ppm-dap-15`, Section 4.5.2, p. 32;
`draft-ietf-ppm-dap-21`, Section 4.4.2, p. 41). -/
@[ext]
structure DAPReport where
  /-- Public report metadata (`reportId`, `time`, extensions). -/
  metadata : ReportMetadata
  /-- Broadcast VDAF `public_share` octets. -/
  publicShare : List Byte
  /-- HPKE-encrypted input share for the Leader aggregator. -/
  leaderShare : HpkeCiphertext
  /-- HPKE-encrypted input share for the Helper aggregator. -/
  helperShare : HpkeCiphertext
  deriving DecidableEq

/-- Client report upload encryption (`draft-ietf-ppm-dap-15`, Section 4.5.2, pp. 33-34; IRTF
RFC 9180, Sections 5.1.1 and 6.1): seals Leader and Helper plaintext input shares using RFC 9180
Base-mode `HPKE.sealBase` with role-separated `dapInputShareInfo` and `InputShareAad.encode`
(returning `none` if `InputShareAad.encode` rejects `taskId`, `metadata`, or `publicShare`, or if
either `sealBase` call fails). -/
@[expose] def uploadReport {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (label taskId : List Byte) (leaderCfgId helperCfgId : Byte)
    (pkLeader pkHelper : List Byte) (metadata : ReportMetadata) (publicShare : List Byte)
    (leaderPlaintext helperPlaintext : List Byte) (skELeader skEHelper : (ZMod q)ˣ) :
    Option DAPReport := do
  let aad ← (InputShareAad.mk taskId metadata publicShare).encode
  let (encL, ctL) ← sealBase dhkem suite pkLeader
    (dapInputShareInfo label .client .leader) aad leaderPlaintext skELeader
  let (encH, ctH) ← sealBase dhkem suite pkHelper
    (dapInputShareInfo label .client .helper) aad helperPlaintext skEHelper
  return {
    metadata
    publicShare
    leaderShare := ⟨leaderCfgId, encL, ctL⟩
    helperShare := ⟨helperCfgId, encH, ctH⟩
  }

/-- Leader decryption of its encrypted input share from a `DAPReport` via RFC 9180 `HPKE.openBase`,
verifying `report.leaderShare.configId = expectedCfgId` (`draft-ietf-ppm-dap-15`, Sections 4.1 and
4.5.2) and binding `taskId`, `report.metadata`, `report.publicShare`, and the Leader role info
string (returning `none` if `configId` mismatches, `InputShareAad.encode` fails, or `openBase`
fails). -/
@[expose] def openLeaderShare {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (label taskId : List Byte) (expectedCfgId : Byte) (skLeader : (ZMod q)ˣ)
    (report : DAPReport) : Option (List Byte) :=
  if report.leaderShare.configId = expectedCfgId then do
    let aad ← (InputShareAad.mk taskId report.metadata report.publicShare).encode
    openBase dhkem suite report.leaderShare.enc skLeader
      (dapInputShareInfo label .client .leader) aad report.leaderShare.payload
  else
    none

/-- Helper decryption of its encrypted input share from a `DAPReport` via RFC 9180 `HPKE.openBase`,
verifying `report.helperShare.configId = expectedCfgId` (`draft-ietf-ppm-dap-15`, Sections 4.1 and
4.5.2) and binding `taskId`, `report.metadata`, `report.publicShare`, and the Helper role info
string (returning `none` if `configId` mismatches, `InputShareAad.encode` fails, or `openBase`
fails). -/
@[expose] def openHelperShare {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (label taskId : List Byte) (expectedCfgId : Byte) (skHelper : (ZMod q)ˣ)
    (report : DAPReport) : Option (List Byte) :=
  if report.helperShare.configId = expectedCfgId then do
    let aad ← (InputShareAad.mk taskId report.metadata report.publicShare).encode
    openBase dhkem suite report.helperShare.enc skHelper
      (dapInputShareInfo label .client .helper) aad report.helperShare.payload
  else
    none

/-- `openLeaderShare` rejects any report whose `leaderShare.configId` differs from
`expectedCfgId`. -/
theorem openLeaderShare_eq_none_of_configId_ne {q : ℕ} {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (label taskId : List Byte) (expectedCfgId : Byte) (skLeader : (ZMod q)ˣ)
    (report : DAPReport) (hne : report.leaderShare.configId ≠ expectedCfgId) :
    openLeaderShare dhkem suite label taskId expectedCfgId skLeader report = none := by
  simp only [openLeaderShare, hne, ↓reduceIte]

/-- `openHelperShare` rejects any report whose `helperShare.configId` differs from
`expectedCfgId`. -/
theorem openHelperShare_eq_none_of_configId_ne {q : ℕ} {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (label taskId : List Byte) (expectedCfgId : Byte) (skHelper : (ZMod q)ˣ)
    (report : DAPReport) (hne : report.helperShare.configId ≠ expectedCfgId) :
    openHelperShare dhkem suite label taskId expectedCfgId skHelper report = none := by
  simp only [openHelperShare, hne, ↓reduceIte]

/-- **End-to-end DAP HPKE report encryption/decryption correctness:** whenever `dhkem.g ≠ 0`,
`suite.aead.Correct`, `suite.supportsAead = true`, `dhkem.kemId = suite.kemId`, and
`InputShareAad.encode` succeeds (which enforces 32-byte `taskId`, 16-byte `metadata.reportId`, and
valid extension and `publicShare` length bounds), `uploadReport` succeeds with some `report`,
`openLeaderShare` with matching `leaderCfgId` recovers `leaderPlaintext`, and `openHelperShare`
with matching `helperCfgId` recovers `helperPlaintext`. -/
theorem dap_open_upload_correct {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (hg : dhkem.g ≠ 0) (hAead : suite.aead.Correct) (hSupports : suite.supportsAead = true)
    (hKem : dhkem.kemId = suite.kemId)
    (label taskId : List Byte) (leaderCfgId helperCfgId : Byte)
    (skLeader skHelper skELeader skEHelper : (ZMod q)ˣ)
    (metadata : ReportMetadata) (publicShare leaderPlaintext helperPlaintext : List Byte)
    {aadBytes : List Byte}
    (haad : (InputShareAad.mk taskId metadata publicShare).encode = some aadBytes) :
    ∃ report : DAPReport,
      uploadReport dhkem suite label taskId leaderCfgId helperCfgId
          (dhkem.pkOfSk skLeader) (dhkem.pkOfSk skHelper) metadata publicShare
          leaderPlaintext helperPlaintext skELeader skEHelper = some report ∧
        openLeaderShare dhkem suite label taskId leaderCfgId skLeader report =
          some leaderPlaintext ∧
        openHelperShare dhkem suite label taskId helperCfgId skHelper report =
          some helperPlaintext := by
  obtain ⟨encL, ctL, hsealL, hopenL⟩ := hpke_openBase_sealBase dhkem suite hg hAead hSupports hKem
    skLeader skELeader (dapInputShareInfo label .client .leader) aadBytes leaderPlaintext
  obtain ⟨encH, ctH, hsealH, hopenH⟩ := hpke_openBase_sealBase dhkem suite hg hAead hSupports hKem
    skHelper skEHelper (dapInputShareInfo label .client .helper) aadBytes helperPlaintext
  refine ⟨⟨metadata, publicShare, ⟨leaderCfgId, encL, ctL⟩, ⟨helperCfgId, encH, ctH⟩⟩,
    ?_, ?_, ?_⟩
  · simp only [uploadReport, Option.bind_eq_bind, Option.pure_def, haad, hsealL, hsealH,
      Option.bind_some]
  · simp only [openLeaderShare, ↓reduceIte, Option.bind_eq_bind, haad, hopenL, Option.bind_some]
  · simp only [openHelperShare, ↓reduceIte, Option.bind_eq_bind, haad, hopenH, Option.bind_some]

/-! ### 4. Batch Selection, Anti-Replay Tracking, and 2-Aggregator VDAF Collection -/

/-- DAP batch-selection predicate (`draft-ietf-ppm-dap-15`, Sections 5.1-5.2, pp. 74-77;
`draft-ietf-ppm-dap-21`, Sections 5.1-5.2, pp. 91-95): supports both half-open `TimeInterval`
queries `[start, start + duration)` and `LeaderSelected` report-ID lists. -/
inductive BatchSelector where
  /-- Select reports whose timestamp `t` satisfies `start ≤ t < start + duration`. -/
  | timeInterval (start duration : ℕ)
  /-- Select reports whose `reportId` belongs to the explicit leader-chosen list. -/
  | selected (reportIds : List (List Byte))
  deriving DecidableEq

/-- Evaluate whether a `ReportMetadata` satisfies a `BatchSelector`. -/
@[expose] def BatchSelector.matches : BatchSelector → ReportMetadata → Bool
  | .timeInterval start duration, m => decide (start ≤ m.time ∧ m.time < start + duration)
  | .selected ids, m => ids.contains m.reportId

/-- `timeInterval` matches iff `start ≤ m.time < start + duration`. -/
@[simp, scoped grind =] theorem BatchSelector.matches_timeInterval
    (start duration : ℕ) (m : ReportMetadata) :
    (BatchSelector.timeInterval start duration).matches m =
      decide (start ≤ m.time ∧ m.time < start + duration) := rfl

/-- `selected` matches iff `m.reportId ∈ ids`. -/
@[simp, scoped grind =] theorem BatchSelector.matches_selected
    (ids : List (List Byte)) (m : ReportMetadata) :
    (BatchSelector.selected ids).matches m = ids.contains m.reportId := rfl

/-- Two disjoint time intervals never match the same report metadata. -/
theorem BatchSelector.timeInterval_disjoint {s₁ d₁ s₂ d₂ : ℕ} (hdisj : s₁ + d₁ ≤ s₂)
    (m : ReportMetadata) (h₁ : (BatchSelector.timeInterval s₁ d₁).matches m = true) :
    (BatchSelector.timeInterval s₂ d₂).matches m = false := by
  simp only [matches_timeInterval, decide_eq_true_eq, decide_eq_false_iff_not] at h₁ ⊢
  omega

/-- Aggregator privacy and anti-replay policy parameters (`draft-ietf-ppm-dap-15`, Section 2.3,
p. 16, and Section 4.2, p. 28; `draft-ietf-ppm-dap-21`, Section 2.3, p. 19, and Section 4.2,
p. 36). -/
@[ext]
structure BatchPolicy where
  /-- Minimum number of distinct reports required before releasing a collected batch aggregate. -/
  minBatchSize : ℕ
  /-- Enforce per-report `report_id` anti-replay deduplication. -/
  enforceAntiReplay : Bool
  /-- Enforce strict pairwise disjointness across collected batches. -/
  enforceDisjointBatches : Bool
  deriving DecidableEq

/-- Standard strict DAP privacy policy enforcing both anti-replay and disjoint batches with a
configured `minBatchSize`. -/
@[expose] def BatchPolicy.strict (minBatchSize : ℕ) : BatchPolicy :=
  ⟨minBatchSize, true, true⟩

/-- Stateful anti-replay and batch-isolation tracker maintained by an honest DAP aggregator. -/
@[ext]
structure AggregatorState where
  /-- Report IDs already processed during aggregation (anti-replay filter). -/
  seenReportIds : List (List Byte)
  /-- Previously collected batch report-ID lists (batch-overlap filter). -/
  collectedBatches : List (List (List Byte))
  deriving DecidableEq

/-- Initial empty aggregator state. -/
@[expose] def AggregatorState.empty : AggregatorState := ⟨[], []⟩

/-- Check whether `reportId` appears in any previously collected batch in `st`. -/
@[expose] def AggregatorState.inCollectedBatches (st : AggregatorState)
    (reportId : List Byte) : Bool :=
  st.collectedBatches.any fun prev => prev.contains reportId

/-- Record an incoming report's `reportId` under `policy`: rejects `reportId` when
`policy.enforceAntiReplay` is `true` and `reportId` already appears in `st.seenReportIds`, or
when `policy.enforceAntiReplay || policy.enforceDisjointBatches` is `true` and `reportId` already
appears in some collected batch of `st.collectedBatches`. -/
@[expose] def AggregatorState.acceptReport (policy : BatchPolicy) (st : AggregatorState)
    (reportId : List Byte) : Option AggregatorState :=
  if (policy.enforceAntiReplay && st.seenReportIds.contains reportId) ||
      ((policy.enforceAntiReplay || policy.enforceDisjointBatches) &&
        st.inCollectedBatches reportId) then
    none
  else
    some { st with seenReportIds := reportId :: st.seenReportIds }

/-- Under `policy.enforceAntiReplay = true`, submitting an already-seen `reportId` is rejected. -/
theorem acceptReport_rejects_replay {policy : BatchPolicy} (hAnti : policy.enforceAntiReplay = true)
    (st : AggregatorState) {rid : List Byte} (hseen : rid ∈ st.seenReportIds) :
    st.acceptReport policy rid = none := by
  have hmem : st.seenReportIds.contains rid = true := List.contains_iff_mem.mpr hseen
  simp only [AggregatorState.acceptReport, hAnti, hmem, Bool.and_self, Bool.true_or, ↓reduceIte]

/-- Whenever `policy.enforceAntiReplay = true` or `policy.enforceDisjointBatches = true`,
`acceptReport` rejects any `reportId` already present in a previously collected batch of `st`. -/
theorem acceptReport_rejects_collected {policy : BatchPolicy}
    (hEnforce : policy.enforceAntiReplay = true ∨ policy.enforceDisjointBatches = true)
    (st : AggregatorState) {prev : List (List Byte)} (hprev : prev ∈ st.collectedBatches)
    {rid : List Byte} (hrid : rid ∈ prev) :
    st.acceptReport policy rid = none := by
  have hpol : (policy.enforceAntiReplay || policy.enforceDisjointBatches) = true :=
    Bool.or_eq_true_iff.mpr hEnforce
  have hin : st.inCollectedBatches rid = true :=
    List.any_eq_true.mpr ⟨prev, hprev, List.contains_iff_mem.mpr hrid⟩
  simp only [AggregatorState.acceptReport, hpol, hin, Bool.and_self, Bool.or_true, ↓reduceIte]

/-- Check whether `batchIds` is disjoint from every previously collected batch in `st`. -/
@[expose] def AggregatorState.isDisjointFromCollected (st : AggregatorState)
    (batchIds : List (List Byte)) : Bool :=
  st.collectedBatches.all fun prev => batchIds.all fun rid => !prev.contains rid

/-- Check whether `batchIds` is disjoint from every `reportId` recorded in `st.seenReportIds`. -/
@[expose] def AggregatorState.isDisjointFromSeen (st : AggregatorState)
    (batchIds : List (List Byte)) : Bool :=
  batchIds.all fun rid => !st.seenReportIds.contains rid

/-- Admit a collection query over `batchIds` under `policy`, checking minimum batch size,
within-batch `reportId` deduplication (when `enforceAntiReplay = true`), and disjointness from both
previously collected batches and `st.seenReportIds` (when `enforceDisjointBatches = true`), and
recording `batchIds` into both `seenReportIds` and `collectedBatches`. -/
@[expose] def AggregatorState.acceptBatch (policy : BatchPolicy) (st : AggregatorState)
    (batchIds : List (List Byte)) : Option AggregatorState :=
  let sizeOk := decide (policy.minBatchSize ≤ batchIds.length)
  let nodupOk := !policy.enforceAntiReplay || decide batchIds.Nodup
  let disjOk := !policy.enforceDisjointBatches ||
    (st.isDisjointFromCollected batchIds && st.isDisjointFromSeen batchIds)
  if sizeOk && nodupOk && disjOk then
    some { seenReportIds := batchIds ++ st.seenReportIds
           collectedBatches := batchIds :: st.collectedBatches }
  else
    none

/-- Under `policy.enforceDisjointBatches = true`, `acceptBatch` rejects any batch containing a
`reportId` already recorded in `st.seenReportIds`. -/
theorem acceptBatch_rejects_seen {policy : BatchPolicy}
    (hDisj : policy.enforceDisjointBatches = true) (st : AggregatorState)
    {batchIds : List (List Byte)} {rid : List Byte}
    (hseen : rid ∈ st.seenReportIds) (hrid : rid ∈ batchIds) :
    st.acceptBatch policy batchIds = none := by
  have hnotDisj : st.isDisjointFromSeen batchIds = false := by
    rw [AggregatorState.isDisjointFromSeen, List.all_eq_false]
    exact ⟨rid, hrid, by simp only [List.contains_iff_mem.mpr hseen, Bool.not_true,
      Bool.false_eq_true, not_false_eq_true]⟩
  simp only [AggregatorState.acceptBatch, hDisj, Bool.not_true, Bool.false_or, hnotDisj,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- Every accepted `acceptBatch` transition records `batchIds` into `st'.seenReportIds` while
preserving all previously seen `reportId`s. -/
theorem acceptBatch_seenReportIds_eq {policy : BatchPolicy} {st st' : AggregatorState}
    {batchIds : List (List Byte)} (hacc : st.acceptBatch policy batchIds = some st') :
    st'.seenReportIds = batchIds ++ st.seenReportIds := by
  simp only [AggregatorState.acceptBatch] at hacc
  split at hacc
  · cases hacc
    rfl
  · cases hacc

/-- Propositional invariant for a valid sequence of collected DAP batches under minimum batch size
`minSize`: every batch has size at least `minSize`, has no duplicate `reportId`s (anti-replay),
and is pairwise disjoint from every other collected batch. -/
@[expose] def BatchCollectionValid (minSize : ℕ) (batches : List (List (List Byte))) : Prop :=
  (∀ b ∈ batches, minSize ≤ b.length ∧ b.Nodup) ∧
  batches.Pairwise List.Disjoint

/-- Any batch accepted by `acceptBatch` under `BatchPolicy.strict minSize` satisfies size,
deduplication, and cross-batch disjointness. -/
theorem acceptBatch_implies_valid {minSize : ℕ} {st : AggregatorState}
    {batchIds : List (List Byte)} {st' : AggregatorState}
    (hacc : st.acceptBatch (BatchPolicy.strict minSize) batchIds = some st') :
    minSize ≤ batchIds.length ∧ batchIds.Nodup ∧
      ∀ prev ∈ st.collectedBatches, List.Disjoint batchIds prev := by
  simp only [AggregatorState.acceptBatch, BatchPolicy.strict, Bool.not_true, Bool.false_or] at hacc
  split at hacc
  · next hcond =>
    cases hacc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨hsize, hnodup⟩, hdisj, _⟩ := hcond
    refine ⟨decide_eq_true_eq.mp hsize, hnodup,
      fun prev hprev rid hrid hridPrev => ?_⟩
    simp only [AggregatorState.isDisjointFromCollected, List.all_eq_true,
      Bool.not_eq_true'] at hdisj
    have hnot : prev.contains rid = false := hdisj prev hprev rid hrid
    have hmem : prev.contains rid = true := List.contains_iff_mem.mpr hridPrev
    exact absurd (hnot.symm.trans hmem) (by decide)
  · cases hacc

/-- A strict-policy `acceptBatch` transition preserves `BatchCollectionValid`. -/
theorem acceptBatch_preserves_valid {minSize : ℕ} {st : AggregatorState}
    {batchIds : List (List Byte)} {st' : AggregatorState}
    (hprev : BatchCollectionValid minSize st.collectedBatches)
    (hacc : st.acceptBatch (BatchPolicy.strict minSize) batchIds = some st') :
    BatchCollectionValid minSize st'.collectedBatches := by
  obtain ⟨hsize, hnodup, hdisj⟩ := acceptBatch_implies_valid hacc
  have hst' : st'.collectedBatches = batchIds :: st.collectedBatches := by
    simp only [AggregatorState.acceptBatch] at hacc
    split at hacc
    · cases hacc; rfl
    · cases hacc
  rw [hst']
  refine ⟨?_, List.pairwise_cons.mpr ⟨hdisj, hprev.2⟩⟩
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb'
  · exact ⟨hsize, hnodup⟩
  · exact hprev.1 b hb'

/-- A DAP client submission carrying public metadata and a private measurement. -/
structure DAPClientInput (Measurement : Type) where
  /-- Public report metadata (`reportId`, `time`, extensions). -/
  metadata : ReportMetadata
  /-- Client's private measurement. -/
  measurement : Measurement

/-- Run a single honest 2-aggregator DAP batch collection over a 2-aggregator `VDAF` (`s = 2`)
subject to `policy` and `selector`: filters inputs matching `selector`, enforces `acceptBatch` on
their `reportId`s, and delegates sharding, preparation, aggregation, and unsharding to
`VDAF.runHonestBatch`. -/
@[expose] def runDAPBatch
    {Measurement AggParam VerifyKey PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate : Type}
    (v : VDAF 2 Measurement AggParam VerifyKey (List Byte) PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (policy : BatchPolicy) (st : AggregatorState) (selector : BatchSelector)
    (aggParam : AggParam) (inputs : List (DAPClientInput Measurement)) :
    ProbComp (Option (Aggregate × AggregatorState)) :=
  let selected := inputs.filter fun inp => selector.matches inp.metadata
  let batchIds := selected.map fun inp => inp.metadata.reportId
  match st.acceptBatch policy batchIds with
  | none => pure none
  | some st' => do
      let vdafReports : List (VDAF.Report Measurement (List Byte)) :=
        selected.map fun inp => ⟨inp.measurement, inp.metadata.reportId⟩
      let agg? ← v.runHonestBatch aggParam vdafReports
      pure (agg?.map fun agg => (agg, st'))

/-- **Honest 2-aggregator DAP batch collection correctness:** whenever a 2-aggregator `VDAF` `v`
satisfies `v.IsCorrect valid aggFn`, all selected reports are valid, and `st.acceptBatch` admits the
selected batch with next state `st'`, `runDAPBatch` recovers `(aggFn aggParam selectedMeasurements,
st')` with exact probability `1`. -/
theorem dap_batch_correct
    {Measurement AggParam VerifyKey PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate : Type}
    {v : VDAF 2 Measurement AggParam VerifyKey (List Byte) PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate}
    {valid : AggParam → Measurement → Prop}
    {aggFn : AggParam → List Measurement → Aggregate}
    (hcorr : v.IsCorrect valid aggFn)
    (policy : BatchPolicy) (st st' : AggregatorState) (selector : BatchSelector)
    (aggParam : AggParam) (inputs : List (DAPClientInput Measurement))
    (hacc : st.acceptBatch policy
      ((inputs.filter fun inp => selector.matches inp.metadata).map fun inp =>
        inp.metadata.reportId) = some st')
    (hvalid : ∀ inp ∈ inputs, selector.matches inp.metadata = true →
      valid aggParam inp.measurement) :
    ProbComp.eval (runDAPBatch v policy st selector aggParam inputs) =
      PMF.pure (some (aggFn aggParam
        ((inputs.filter fun inp => selector.matches inp.metadata).map
          DAPClientInput.measurement), st')) := by
  let selected := inputs.filter fun inp => selector.matches inp.metadata
  let vdafReports : List (VDAF.Report Measurement (List Byte)) :=
    selected.map fun inp => ⟨inp.measurement, inp.metadata.reportId⟩
  have hvalidV : ∀ r ∈ vdafReports, valid aggParam r.measurement := by
    intro r hr
    obtain ⟨inp, hinp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hinpIn, hmatch⟩ := List.mem_filter.mp hinp
    exact hvalid inp hinpIn hmatch
  have hmeas : vdafReports.map VDAF.Report.measurement =
      selected.map DAPClientInput.measurement := by
    simp only [vdafReports, List.map_map, Function.comp_def]
  simp only [runDAPBatch, hacc, pmf_norm]
  rw [hcorr aggParam vdafReports hvalidV]
  simp only [hmeas, PMF.pure_bind, Option.map_some, selected]

end Cslib.Crypto.Protocols.DAP
