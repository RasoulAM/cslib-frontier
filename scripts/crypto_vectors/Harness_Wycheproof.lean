import Lean.Data.Json
import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian
import CslibFrontier.Crypto.Primitives.ByteString.Xor
import CslibFrontier.Crypto.Primitives.Hash.SHA2
import CslibFrontier.Crypto.Primitives.Hash.HMAC
import CslibFrontier.Crypto.Primitives.KDF.HKDF
import CslibFrontier.Crypto.Primitives.BlockCipher.AES.Cipher
import CslibFrontier.Crypto.Primitives.BlockCipher.AES.Canright
import CslibFrontier.Crypto.Primitives.StreamCipher.ChaCha20
import CslibFrontier.Crypto.Primitives.MAC.Poly1305
import CslibFrontier.Crypto.Primitives.AEAD.ChaCha20Poly1305
import CslibFrontier.Crypto.Protocols.AEAD.Committing.AESGCMSIV
import CslibFrontier.Crypto.Protocols.AEAD.Chunked.C2SP
import CslibFrontier.Crypto.Protocols.Scrypt.ROMix
import CslibFrontier.Crypto.Primitives.Curves.Curve25519
import CslibFrontier.Crypto.Primitives.Curves.Ed25519
import CslibFrontier.Crypto.Protocols.EdDSABUFF.Taxonomy
import CslibFrontier.Crypto.Primitives.Curves.P256
import CslibFrontier.Crypto.Primitives.Curves.P384
import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.X25519Group
import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.P256Group

open Cslib.Crypto Lean

namespace WycheproofHarness

def hexNibble (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then 10 + (c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then 10 + (c.toNat - 'A'.toNat)
  else 0

def parseHex (s : String) : List Byte :=
  let rec go : List Char → List Byte → List Byte
    | a :: b :: rest, acc =>
      let v := hexNibble a * 16 + hexNibble b
      go rest (⟨v % 256, Nat.mod_lt _ (by decide)⟩ :: acc)
    | _, acc => acc.reverse
  go s.toList []

def toHex (bs : List Byte) : String :=
  let digits : Array Char := "0123456789abcdef".toList.toArray
  String.ofList <| bs.flatMap fun b => [digits[b.val / 16]!, digits[b.val % 16]!]

def arrToFB {n : Nat} (a : Array Byte) : FixedBytes n :=
  fun i => a.getD i.val 0

def jStr (j : Json) (k : String) (d : String := "") : String :=
  (j.getObjValAs? String k).toOption.getD d

def jNat (j : Json) (k : String) (d : Nat := 0) : Nat :=
  (j.getObjValAs? Nat k).toOption.getD d

def jArr (j : Json) (k : String) : Array Json :=
  match j.getObjVal? k with
  | .ok (.arr a) => a
  | _ => #[]

def jStrArr (j : Json) (k : String) : List String :=
  (jArr j k).toList.filterMap fun x => x.getStr?.toOption

structure FailureRecord where
  suite : String
  tcId : Nat
  result : String
  flags : List String
  comment : String
  leanFile : String
  leanDecl : String
  inputSummary : String
  expected : String
  actual : String

def FailureRecord.toJson (r : FailureRecord) : Json :=
  Json.mkObj [
    ("suite", .str r.suite),
    ("tcId", .num r.tcId),
    ("result", .str r.result),
    ("flags", Json.arr (r.flags.map Json.str).toArray),
    ("comment", .str r.comment),
    ("lean_file", .str r.leanFile),
    ("lean_decl", .str r.leanDecl),
    ("input", .str r.inputSummary),
    ("expected", .str r.expected),
    ("actual", .str r.actual)
  ]

structure SuiteReport where
  primitive : String
  suite : String
  vectorsRun : Nat := 0
  validPass : Nat := 0
  invalidPass : Nat := 0
  acceptablePass : Nat := 0
  skipped : Nat := 0
  failures : Array FailureRecord := #[]
  notes : String := ""
  elapsedMs : Nat := 0

def SuiteReport.toJson (r : SuiteReport) : Json :=
  Json.mkObj [
    ("primitive", .str r.primitive),
    ("suite", .str r.suite),
    ("vectors_run", .num r.vectorsRun),
    ("valid_pass", .num r.validPass),
    ("invalid_pass", .num r.invalidPass),
    ("acceptable_pass", .num r.acceptablePass),
    ("skipped", .num r.skipped),
    ("failure_count", .num r.failures.size),
    ("elapsed_ms", .num r.elapsedMs),
    ("notes", .str r.notes),
    ("failures", Json.arr (r.failures.map FailureRecord.toJson))
  ]

def readJsonFile (path : String) : IO Json := do
  let raw ← IO.FS.readFile path
  match Json.parse raw with
  | .ok j => pure j
  | .error e => throw <| IO.userError s!"JSON parse error in {path}: {e}"

/-! ### 1. ChaCha20-Poly1305 (`chacha20_poly1305_test.json`) -/
def runChaCha20Poly1305 (vdir : String) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile s!"{vdir}/chacha20_poly1305_test.json"
  let mut rep : SuiteReport := {
    primitive := "ChaCha20-Poly1305"
    suite := "chacha20_poly1305_test.json"
    notes := "9 invalid non-96-bit IV vectors rejected at FixedBytes 12 type boundary"
  }
  for g in jArr j "testGroups" do
    let keyBits := jNat g "keySize"
    let ivBits := jNat g "ivSize"
    let tagBits := jNat g "tagSize"
    for tv in jArr g "tests" do
      let tcId := jNat tv "tcId"
      let res := jStr tv "result"
      let flags := jStrArr tv "flags"
      let comment := jStr tv "comment"
      let keyBs := parseHex (jStr tv "key")
      let ivBs := parseHex (jStr tv "iv")
      let aadBs := parseHex (jStr tv "aad")
      let msgBs := parseHex (jStr tv "msg")
      let ctBs := parseHex (jStr tv "ct")
      let tagBs := parseHex (jStr tv "tag")
      rep := { rep with vectorsRun := rep.vectorsRun + 1 }
      if keyBits != 256 || ivBits != 96 || tagBits != 128 ||
          keyBs.length != 32 || ivBs.length != 12 || tagBs.length != 16 then
        if res == "invalid" then
          rep := { rep with invalidPass := rep.invalidPass + 1 }
        else
          rep := { rep with failures := rep.failures.push {
            suite := rep.suite, tcId, result := res, flags, comment,
            leanFile := "CslibFrontier/Crypto/Primitives/AEAD/ChaCha20Poly1305.lean",
            leanDecl := "Cslib.Crypto.ChaCha20Poly1305.chacha20Poly1305Open",
            inputSummary := s!"keyLen={keyBs.length} ivLen={ivBs.length} tagLen={tagBs.length}",
            expected := "valid", actual := "length_rejected"
          } }
      else
        let kArr := keyBs.toArray
        let ivArr := ivBs.toArray
        let tagArr := tagBs.toArray
        let kFB : FixedBytes 32 := arrToFB kArr
        let ivFB : FixedBytes 12 := arrToFB ivArr
        let tagFB : FixedBytes 16 := arrToFB tagArr
        let opened := ChaCha20Poly1305.chacha20Poly1305Open kFB ivFB aadBs ⟨ctBs, tagFB⟩
        if res == "valid" then
          let sealed := ChaCha20Poly1305.chacha20Poly1305Seal kFB ivFB aadBs msgBs
          let sealTag := sealed.tag.toList
          if sealed.ciphertext == ctBs && sealTag == tagBs && opened == some msgBs then
            rep := { rep with validPass := rep.validPass + 1 }
          else
            rep := { rep with failures := rep.failures.push {
              suite := rep.suite, tcId, result := res, flags, comment,
              leanFile := "CslibFrontier/Crypto/Primitives/AEAD/ChaCha20Poly1305.lean",
              leanDecl := "Cslib.Crypto.ChaCha20Poly1305.chacha20Poly1305Seal",
              inputSummary := s!"msgLen={msgBs.length} aadLen={aadBs.length}",
              expected := s!"ct={toHex ctBs} tag={toHex tagBs}",
              actual :=
                s!"ct={toHex sealed.ciphertext} tag={toHex sealTag} openSome={opened.isSome}"
            } }
        else if res == "invalid" then
          if opened.isNone then
            rep := { rep with invalidPass := rep.invalidPass + 1 }
          else
            rep := { rep with failures := rep.failures.push {
              suite := rep.suite, tcId, result := res, flags, comment,
              leanFile := "CslibFrontier/Crypto/Primitives/AEAD/ChaCha20Poly1305.lean",
              leanDecl := "Cslib.Crypto.ChaCha20Poly1305.chacha20Poly1305Open",
              inputSummary := s!"ctLen={ctBs.length} aadLen={aadBs.length}",
              expected := "none", actual := s!"some({opened.getD [] |>.length} bytes)"
            } }
        else
          rep := { rep with acceptablePass := rep.acceptablePass + 1 }
  let t1 ← IO.monoMsNow
  pure { rep with elapsedMs := t1 - t0 }

/-! ### 2. ChaCha20-IETF Counter Boundary (`chacha20_counter_test.json`) -/
def runChaCha20Counter (vdir : String) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile s!"{vdir}/chacha20_counter_test.json"
  let mut rep : SuiteReport := {
    primitive := "ChaCha20-IETF"
    suite := "chacha20_counter_test.json"
    notes :=
      "ChaCha20-IETF group (14 vectors); XChaCha20 group (28 vectors) skipped as unimplemented"
  }
  for g in jArr j "testGroups" do
    let alg := jStr g "algorithm"
    if alg != "ChaCha20-IETF" then
      rep := { rep with skipped := rep.skipped + (jArr g "tests").size }
    else
      for tv in jArr g "tests" do
        let tcId := jNat tv "tcId"
        let res := jStr tv "result"
        let flags := jStrArr tv "flags"
        let comment := jStr tv "comment"
        let keyArr := (parseHex (jStr tv "key")).toArray
        let ivArr := (parseHex (jStr tv "iv")).toArray
        let ctr := bytesToNatLE (parseHex (jStr tv "initialCounter"))
        let msgBs := parseHex (jStr tv "msg")
        let ctBs := parseHex (jStr tv "ct")
        let kFB : FixedBytes 32 := arrToFB keyArr
        let ivFB : FixedBytes 12 := arrToFB ivArr
        let out := ChaCha20.chacha20Encrypt kFB ctr ivFB msgBs
        rep := { rep with vectorsRun := rep.vectorsRun + 1 }
        if res == "valid" then
          if out == ctBs then
            rep := { rep with validPass := rep.validPass + 1 }
          else
            rep := { rep with failures := rep.failures.push {
              suite := rep.suite, tcId, result := res, flags, comment,
              leanFile := "CslibFrontier/Crypto/Primitives/StreamCipher/ChaCha20.lean",
              leanDecl := "Cslib.Crypto.ChaCha20.chacha20Encrypt",
              inputSummary := s!"ctr={ctr} msgLen={msgBs.length}",
              expected := toHex ctBs, actual := toHex out
            } }
        else if res == "invalid" then
          -- Total function chacha20Encrypt returns List Byte and wraps counter mod 2^32
          -- instead of rejecting overflow.
          rep := { rep with failures := rep.failures.push {
            suite := rep.suite, tcId, result := res, flags, comment,
            leanFile := "CslibFrontier/Crypto/Primitives/StreamCipher/ChaCha20.lean",
            leanDecl := "Cslib.Crypto.ChaCha20.chacha20Encrypt",
            inputSummary := s!"ctr={ctr} (0x{jStr tv "initialCounter"}) msgLen={msgBs.length}",
            expected :=
              "reject_counter_overflow (RFC 8439 §2.4 forbids 32-bit counter wraparound)",
            actual :=
              s!"silently_wrapped_and_encrypted ({out.length} bytes, head16={toHex (out.take 16)})"
          } }
  let t1 ← IO.monoMsNow
  pure { rep with elapsedMs := t1 - t0 }

/-! ### 3. AES-GCM-SIV (`aes_gcm_siv_test.json`) -/
def runAesGcmSiv (vdir : String) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile s!"{vdir}/aes_gcm_siv_test.json"
  let mut rep : SuiteReport := {
    primitive := "AES-GCM-SIV"
    suite := "aes_gcm_siv_test.json"
    notes :=
      "Uses canonical gcmSivDeriveKeys128/256, gcmSivTagInput, AES.aes128/256Encrypt, " ++
      "gcmSivCtrEncrypt with IO-eager Array materialization between FixedBytes stages"
  }
  for g in jArr j "testGroups" do
    let keyBits := jNat g "keySize"
    let ivBits := jNat g "ivSize"
    let tagBits := jNat g "tagSize"
    if keyBits != 128 && keyBits != 256 then
      rep := { rep with skipped := rep.skipped + (jArr g "tests").size }
    else
      let expKeyLen := if keyBits == 128 then 16 else 32
      let leanDecl :=
        if keyBits == 128 then
          "Cslib.Crypto.Protocols.AEAD.Committing.aes128GcmSivCipher"
        else
          "Cslib.Crypto.Protocols.AEAD.Committing.aes256GcmSivCipher"
      for tv in jArr g "tests" do
        let tcId := jNat tv "tcId"
        let res := jStr tv "result"
        let flags := jStrArr tv "flags"
        let comment := jStr tv "comment"
        let keyBs := parseHex (jStr tv "key")
        let ivBs := parseHex (jStr tv "iv")
        let aadBs := parseHex (jStr tv "aad")
        let msgBs := parseHex (jStr tv "msg")
        let ctBs := parseHex (jStr tv "ct")
        let tagBs := parseHex (jStr tv "tag")
        rep := { rep with vectorsRun := rep.vectorsRun + 1 }
        if ivBits != 96 || tagBits != 128 ||
            keyBs.length != expKeyLen || ivBs.length != 12 || tagBs.length != 16 then
          if res == "invalid" then
            rep := { rep with invalidPass := rep.invalidPass + 1 }
          else
            rep := { rep with failures := rep.failures.push {
              suite := rep.suite, tcId, result := res, flags, comment,
              leanFile := "CslibFrontier/Crypto/Protocols/AEAD/Committing/AESGCMSIV.lean",
              leanDecl,
              inputSummary :=
                s!"keyLen={keyBs.length} ivLen={ivBs.length} tagLen={tagBs.length}",
              expected := "valid", actual := "length_rejected"
            } }
        else
          let keyArr := keyBs.toArray
          let ivFB : FixedBytes 12 := arrToFB ivBs.toArray
          let tagInFB : FixedBytes 16 := arrToFB tagBs.toArray
          if keyBits == 128 then
            let kFB : FixedBytes 16 := arrToFB keyArr
            let (ak0, ek0) :=
              Protocols.AEAD.Committing.gcmSivDeriveKeys128 AES.aes128Encrypt kFB ivFB
            let ak : FixedBytes 16 := arrToFB (Array.ofFn ak0)
            let ek : FixedBytes 16 := arrToFB (Array.ofFn ek0)
            if res == "valid" then
              let tiArr : Array Byte :=
                Array.ofFn (Protocols.AEAD.Committing.gcmSivTagInput ak ivFB aadBs msgBs)
              let tagArr : Array Byte := Array.ofFn (AES.aes128Encrypt ek (arrToFB tiArr))
              let encCt := Protocols.AEAD.Committing.gcmSivCtrEncrypt
                AES.aes128Encrypt ek (arrToFB tagArr) msgBs
              let decPt := Protocols.AEAD.Committing.gcmSivCtrEncrypt
                AES.aes128Encrypt ek tagInFB ctBs
              let decTiArr : Array Byte :=
                Array.ofFn (Protocols.AEAD.Committing.gcmSivTagInput ak ivFB aadBs decPt)
              let decTagArr : Array Byte := Array.ofFn (AES.aes128Encrypt ek (arrToFB decTiArr))
              if encCt == ctBs && tagArr.toList == tagBs &&
                  decPt == msgBs && decTagArr.toList == tagBs then
                rep := { rep with validPass := rep.validPass + 1 }
              else
                rep := { rep with failures := rep.failures.push {
                  suite := rep.suite, tcId, result := res, flags, comment,
                  leanFile := "CslibFrontier/Crypto/Protocols/AEAD/Committing/AESGCMSIV.lean",
                  leanDecl,
                  inputSummary :=
                    s!"keyBits=128 msgLen={msgBs.length} aadLen={aadBs.length}",
                  expected := s!"ct={toHex ctBs} tag={toHex tagBs}",
                  actual := s!"ct={toHex encCt} tag={toHex tagArr.toList}"
                } }
            else
              let decPt := Protocols.AEAD.Committing.gcmSivCtrEncrypt
                AES.aes128Encrypt ek tagInFB ctBs
              let decTiArr : Array Byte :=
                Array.ofFn (Protocols.AEAD.Committing.gcmSivTagInput ak ivFB aadBs decPt)
              let decTagArr : Array Byte := Array.ofFn (AES.aes128Encrypt ek (arrToFB decTiArr))
              if decTagArr.toList != tagBs then
                rep := { rep with invalidPass := rep.invalidPass + 1 }
              else
                rep := { rep with failures := rep.failures.push {
                  suite := rep.suite, tcId, result := res, flags, comment,
                  leanFile := "CslibFrontier/Crypto/Protocols/AEAD/Committing/AESGCMSIV.lean",
                  leanDecl,
                  inputSummary :=
                    s!"keyBits=128 ctLen={ctBs.length} aadLen={aadBs.length}",
                  expected := "reject (tag mismatch)", actual := "accepted"
                } }
          else
            let kFB : FixedBytes 32 := arrToFB keyArr
            let (ak0, ek0) :=
              Protocols.AEAD.Committing.gcmSivDeriveKeys256 AES.aes256Encrypt kFB ivFB
            let ak : FixedBytes 16 := arrToFB (Array.ofFn ak0)
            let ek : FixedBytes 32 := arrToFB (Array.ofFn ek0)
            if res == "valid" then
              let tiArr : Array Byte :=
                Array.ofFn (Protocols.AEAD.Committing.gcmSivTagInput ak ivFB aadBs msgBs)
              let tagArr : Array Byte := Array.ofFn (AES.aes256Encrypt ek (arrToFB tiArr))
              let encCt := Protocols.AEAD.Committing.gcmSivCtrEncrypt
                AES.aes256Encrypt ek (arrToFB tagArr) msgBs
              let decPt := Protocols.AEAD.Committing.gcmSivCtrEncrypt
                AES.aes256Encrypt ek tagInFB ctBs
              let decTiArr : Array Byte :=
                Array.ofFn (Protocols.AEAD.Committing.gcmSivTagInput ak ivFB aadBs decPt)
              let decTagArr : Array Byte := Array.ofFn (AES.aes256Encrypt ek (arrToFB decTiArr))
              if encCt == ctBs && tagArr.toList == tagBs &&
                  decPt == msgBs && decTagArr.toList == tagBs then
                rep := { rep with validPass := rep.validPass + 1 }
              else
                rep := { rep with failures := rep.failures.push {
                  suite := rep.suite, tcId, result := res, flags, comment,
                  leanFile := "CslibFrontier/Crypto/Protocols/AEAD/Committing/AESGCMSIV.lean",
                  leanDecl,
                  inputSummary :=
                    s!"keyBits=256 msgLen={msgBs.length} aadLen={aadBs.length}",
                  expected := s!"ct={toHex ctBs} tag={toHex tagBs}",
                  actual := s!"ct={toHex encCt} tag={toHex tagArr.toList}"
                } }
            else
              let decPt := Protocols.AEAD.Committing.gcmSivCtrEncrypt
                AES.aes256Encrypt ek tagInFB ctBs
              let decTiArr : Array Byte :=
                Array.ofFn (Protocols.AEAD.Committing.gcmSivTagInput ak ivFB aadBs decPt)
              let decTagArr : Array Byte := Array.ofFn (AES.aes256Encrypt ek (arrToFB decTiArr))
              if decTagArr.toList != tagBs then
                rep := { rep with invalidPass := rep.invalidPass + 1 }
              else
                rep := { rep with failures := rep.failures.push {
                  suite := rep.suite, tcId, result := res, flags, comment,
                  leanFile := "CslibFrontier/Crypto/Protocols/AEAD/Committing/AESGCMSIV.lean",
                  leanDecl,
                  inputSummary :=
                    s!"keyBits=256 ctLen={ctBs.length} aadLen={aadBs.length}",
                  expected := "reject (tag mismatch)", actual := "accepted"
                } }
  let t1 ← IO.monoMsNow
  pure { rep with elapsedMs := t1 - t0 }

/-! ### 4. HMAC-SHA256 and HMAC-SHA512 -/
def runHmac (vdir fn prim decl : String)
    (hmacFn : List Byte → List Byte → List Byte) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile s!"{vdir}/{fn}"
  let mut rep : SuiteReport := { primitive := prim, suite := fn }
  for g in jArr j "testGroups" do
    let tagBytes := (jNat g "tagSize") / 8
    for tv in jArr g "tests" do
      let tcId := jNat tv "tcId"
      let res := jStr tv "result"
      let flags := jStrArr tv "flags"
      let comment := jStr tv "comment"
      let keyBs := parseHex (jStr tv "key")
      let msgBs := parseHex (jStr tv "msg")
      let tagBs := parseHex (jStr tv "tag")
      let full := hmacFn keyBs msgBs
      let ok := tagBs.length == tagBytes && full.take tagBytes == tagBs
      rep := { rep with vectorsRun := rep.vectorsRun + 1 }
      if res == "valid" then
        if ok then rep := { rep with validPass := rep.validPass + 1 }
        else rep := { rep with failures := rep.failures.push {
          suite := fn, tcId, result := res, flags, comment,
          leanFile := "CslibFrontier/Crypto/Primitives/Hash/HMAC.lean",
          leanDecl := decl,
          inputSummary := s!"keyLen={keyBs.length} msgLen={msgBs.length} tagBytes={tagBytes}",
          expected := toHex tagBs, actual := toHex (full.take tagBytes)
        } }
      else if res == "invalid" then
        if !ok then rep := { rep with invalidPass := rep.invalidPass + 1 }
        else rep := { rep with failures := rep.failures.push {
          suite := fn, tcId, result := res, flags, comment,
          leanFile := "CslibFrontier/Crypto/Primitives/Hash/HMAC.lean",
          leanDecl := decl,
          inputSummary := s!"keyLen={keyBs.length} msgLen={msgBs.length} tagBytes={tagBytes}",
          expected := "reject", actual := "accepted"
        } }
      else
        rep := { rep with acceptablePass := rep.acceptablePass + 1 }
  let t1 ← IO.monoMsNow
  pure { rep with elapsedMs := t1 - t0 }

/-! ### 5. HKDF-SHA256 and HKDF-SHA512 -/
def runHkdf (vdir fn prim decl : String)
    (hkdfFn : List Byte → List Byte → List Byte → Nat → Option (List Byte)) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile s!"{vdir}/{fn}"
  let mut rep : SuiteReport := { primitive := prim, suite := fn }
  for g in jArr j "testGroups" do
    for tv in jArr g "tests" do
      let tcId := jNat tv "tcId"
      let res := jStr tv "result"
      let flags := jStrArr tv "flags"
      let comment := jStr tv "comment"
      let ikmBs := parseHex (jStr tv "ikm")
      let saltBs := parseHex (jStr tv "salt")
      let infoBs := parseHex (jStr tv "info")
      let size := jNat tv "size"
      let okmBs := parseHex (jStr tv "okm")
      let out := hkdfFn saltBs ikmBs infoBs size
      rep := { rep with vectorsRun := rep.vectorsRun + 1 }
      if res == "valid" then
        if out == some okmBs then rep := { rep with validPass := rep.validPass + 1 }
        else rep := { rep with failures := rep.failures.push {
          suite := fn, tcId, result := res, flags, comment,
          leanFile := "CslibFrontier/Crypto/Primitives/KDF/HKDF.lean",
          leanDecl := decl,
          inputSummary :=
            s!"saltLen={saltBs.length} ikmLen={ikmBs.length} infoLen={infoBs.length} size={size}",
          expected := s!"some({toHex (okmBs.take 32)}...)",
          actual := match out with | none => "none" | some b => s!"some({toHex (b.take 32)}...)"
        } }
      else if res == "invalid" then
        if out.isNone then rep := { rep with invalidPass := rep.invalidPass + 1 }
        else rep := { rep with failures := rep.failures.push {
          suite := fn, tcId, result := res, flags, comment,
          leanFile := "CslibFrontier/Crypto/Primitives/KDF/HKDF.lean",
          leanDecl := decl,
          inputSummary := s!"size={size}",
          expected := "none", actual := "some(...)"
        } }
      else
        rep := { rep with acceptablePass := rep.acceptablePass + 1 }
  let t1 ← IO.monoMsNow
  pure { rep with elapsedMs := t1 - t0 }

/-! ### 6. PBKDF2-HMAC-SHA256 (`pbkdf2_hmacsha256_test.json`) -/

private theorem length_xorBothPads (xs : List Byte) :
    (HMAC.Internal.xorBothPads xs).1.length = xs.length ∧
    (HMAC.Internal.xorBothPads xs).2.length = xs.length := by
  induction xs with
  | nil => simp [HMAC.Internal.xorBothPads]
  | cons _ _ ih => simp [HMAC.Internal.xorBothPads, ih.1, ih.2]

private theorem length_hmacSHA256Pads (pw : List Byte) :
    (HMAC.Internal.xorBothPads
      (HMAC.Internal.keyBlockList SHA2.sha256Bytes 64 pw)).1.length = 64 ∧
    (HMAC.Internal.xorBothPads
      (HMAC.Internal.keyBlockList SHA2.sha256Bytes 64 pw)).2.length = 64 := by
  have hk : (HMAC.Internal.keyBlockList SHA2.sha256Bytes 64 pw).length = 64 := by
    unfold HMAC.Internal.keyBlockList
    split_ifs with hlt
    · simp [SHA2.length_sha256Bytes]
    · simp only [List.length_append, List.length_replicate]
      omega
  simpa [hk] using length_xorBothPads (HMAC.Internal.keyBlockList SHA2.sha256Bytes 64 pw)

private theorem takeWords32Rev_append {n : Nat} {xs ys : List Byte} {acc : List Nat}
    (hx : xs.length = 4 * n) :
    SHA2.Internal.takeWords32Rev n (xs ++ ys) acc =
      ((SHA2.Internal.takeWords32Rev n xs acc).1, ys) := by
  induction n generalizing xs acc with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero hx
    subst this
    rfl
  | succ n ih =>
    match xs with
    | b0 :: b1 :: b2 :: b3 :: rest =>
      simp only [List.cons_append, SHA2.Internal.takeWords32Rev]
      have hrest : rest.length = 4 * n := by
        simp only [List.length_cons] at hx
        omega
      exact ih hrest
    | [] | [_] | [_, _] | [_, _, _] =>
      simp only [List.length_cons, List.length_nil] at hx
      omega

private theorem testBit_0xff (i : Nat) : (0xff : Nat).testBit i = decide (i < 8) := by
  by_cases h : i < 8
  · interval_cases i <;> decide
  · simp only [h, decide_false]
    exact Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (by decide : 0xff < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem byte_testBit_of_ge (b : Byte) {k : Nat} (hk : 8 ≤ k) :
    b.val.testBit k = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hk))

private theorem takeWords32Rev_word32ToBytes {n : Nat} {w : Nat} (hw : w < 2 ^ 32)
    (rest : List Byte) (acc : List Nat) :
    SHA2.Internal.takeWords32Rev (n + 1) (SHA2.Internal.word32ToBytes w ++ rest) acc =
      SHA2.Internal.takeWords32Rev n rest (w :: acc) := by
  have hrec :
      (((SHA2.Internal.toByte (w >>> 24)).val <<< 24) |||
       ((SHA2.Internal.toByte (w >>> 16)).val <<< 16) |||
       ((SHA2.Internal.toByte (w >>> 8)).val <<< 8) |||
       (SHA2.Internal.toByte w).val) = w := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [SHA2.Internal.toByte, Nat.testBit_or, Nat.testBit_shiftLeft,
      Nat.testBit_and, Nat.testBit_shiftRight, testBit_0xff]
    by_cases h1 : i < 8
    · simp [h1, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega]
    · by_cases h2 : i < 16
      · simp [h1, show 8 ≤ i by omega, show i - 8 < 8 by omega,
          show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega, show 8 + (i - 8) = i by omega]
      · by_cases h3 : i < 24
        · simp [h1, show 8 ≤ i by omega, show 16 ≤ i by omega,
            show ¬(i - 8 < 8) by omega, show i - 16 < 8 by omega,
            show ¬(24 ≤ i) by omega, show 16 + (i - 16) = i by omega]
        · by_cases h4 : i < 32
          · simp [h1, show 8 ≤ i by omega, show 16 ≤ i by omega,
              show 24 ≤ i by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
              show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]
          · have hw' : w.testBit i = false := Nat.testBit_lt_two_pow
              (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega)))
            simp [hw', h1, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
              show ¬(i - 24 < 8) by omega]
  simp only [SHA2.Internal.word32ToBytes, List.cons_append, List.nil_append,
    SHA2.Internal.takeWords32Rev, hrec]

private theorem word32ToBytes_xor (a b : Nat) :
    xorBytes (SHA2.Internal.word32ToBytes a) (SHA2.Internal.word32ToBytes b) =
      SHA2.Internal.word32ToBytes (a ^^^ b) := by
  have hb : ∀ x y : Nat,
      xorByte (SHA2.Internal.toByte x) (SHA2.Internal.toByte y) =
        SHA2.Internal.toByte (x ^^^ y) := by
    intro x y
    apply Fin.ext
    simp only [xorByte, SHA2.Internal.toByte]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases (0xff : Nat).testBit i <;> simp
  simp only [SHA2.Internal.word32ToBytes, xorBytes, List.zipWith_cons_cons, List.zipWith_nil_left,
    Nat.shiftRight_xor_distrib, hb]

private theorem pack4_roundtrip (b0 b1 b2 b3 : Byte) :
    let w := (b0.val <<< 24) ||| (b1.val <<< 16) ||| (b2.val <<< 8) ||| b3.val
    w < 2 ^ 32 ∧ SHA2.Internal.word32ToBytes w = [b0, b1, b2, b3] := by
  have hb0 := b0.isLt
  have hb1 := b1.isLt
  have hb2 := b2.isLt
  have hb3 := b3.isLt
  have hw : ((b0.val <<< 24) ||| (b1.val <<< 16) ||| (b2.val <<< 8) ||| b3.val) < 2 ^ 32 := by
    refine Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow ?_ ?_) ?_) (by omega)
    · rw [Nat.shiftLeft_eq]
      omega
    · rw [Nat.shiftLeft_eq]
      omega
    · rw [Nat.shiftLeft_eq]
      omega
  refine ⟨hw, ?_⟩
  simp only [SHA2.Internal.word32ToBytes, List.cons.injEq, and_true]
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
  · apply Nat.eq_of_testBit_eq
    intro i
    simp only [SHA2.Internal.toByte, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_or, Nat.testBit_shiftLeft, testBit_0xff]
    by_cases hi : i < 8
    · simp [hi, show 24 + i - 24 = i by omega,
        byte_testBit_of_ge b1 (k := 24 + i - 16) (by omega),
        byte_testBit_of_ge b2 (k := 24 + i - 8) (by omega),
        byte_testBit_of_ge b3 (k := 24 + i) (by omega)]
    · simp [hi, byte_testBit_of_ge b0 (k := i) (by omega)]
  · apply Nat.eq_of_testBit_eq
    intro i
    simp only [SHA2.Internal.toByte, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_or, Nat.testBit_shiftLeft, testBit_0xff]
    by_cases hi : i < 8
    · simp [hi, show ¬(24 ≤ 16 + i) by omega, show 16 + i - 16 = i by omega,
        byte_testBit_of_ge b2 (k := 16 + i - 8) (by omega),
        byte_testBit_of_ge b3 (k := 16 + i) (by omega)]
    · simp [hi, byte_testBit_of_ge b1 (k := i) (by omega)]
  · apply Nat.eq_of_testBit_eq
    intro i
    simp only [SHA2.Internal.toByte, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_or, Nat.testBit_shiftLeft, testBit_0xff]
    by_cases hi : i < 8
    · simp [hi, show ¬(24 ≤ 8 + i) by omega, show ¬(16 ≤ 8 + i) by omega,
        show 8 + i - 8 = i by omega, byte_testBit_of_ge b3 (k := 8 + i) (by omega)]
    · simp [hi, byte_testBit_of_ge b2 (k := i) (by omega)]
  · apply Nat.eq_of_testBit_eq
    intro i
    simp only [SHA2.Internal.toByte, Nat.testBit_and, Nat.testBit_or,
      Nat.testBit_shiftLeft, testBit_0xff]
    by_cases hi : i < 8
    · simp [hi, show ¬(24 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(8 ≤ i) by omega]
    · simp [hi, byte_testBit_of_ge b3 (k := i) (by omega)]

private theorem bytes32_roundtrip {bs : List Byte} (hlen : bs.length = 32) :
    let ws := (SHA2.Internal.takeWords32Rev 8 bs []).1.reverse
    ws.length = 8 ∧ (∀ w ∈ ws, w < 2 ^ 32) ∧ ws.flatMap SHA2.Internal.word32ToBytes = bs := by
  have aux : ∀ (n : Nat) (xs : List Byte) (acc : List Nat),
      xs.length = 4 * n → (∀ w ∈ acc, w < 2 ^ 32) →
      let ws := (SHA2.Internal.takeWords32Rev n xs acc).1.reverse
      ws.length = acc.length + n ∧ (∀ w ∈ ws, w < 2 ^ 32) ∧
        ws.flatMap SHA2.Internal.word32ToBytes =
          acc.reverse.flatMap SHA2.Internal.word32ToBytes ++ xs := by
    intro n
    induction n with
    | zero =>
      intro xs acc hx hacc
      have : xs = [] := List.eq_nil_of_length_eq_zero hx
      subst this
      simpa [SHA2.Internal.takeWords32Rev] using hacc
    | succ n ih =>
      intro xs acc hx hacc
      match xs with
      | b0 :: b1 :: b2 :: b3 :: rest =>
        simp only [SHA2.Internal.takeWords32Rev]
        have ⟨hw, hwb⟩ := pack4_roundtrip b0 b1 b2 b3
        set w := (b0.val <<< 24) ||| (b1.val <<< 16) ||| (b2.val <<< 8) ||| b3.val
        have hrest : rest.length = 4 * n := by
          simp only [List.length_cons] at hx
          omega
        have hmemAcc : ∀ w' ∈ w :: acc, w' < 2 ^ 32 := by
          intro w' hmem
          rcases List.mem_cons.mp hmem with rfl | h'
          · exact hw
          · exact hacc w' h'
        have ⟨hl, hlt, hfm⟩ := ih rest (w :: acc) hrest hmemAcc
        have hlen' : (SHA2.Internal.takeWords32Rev n rest (w :: acc)).1.reverse.length =
            acc.length + (n + 1) := by
          simp only [hl, List.length_cons]
          omega
        refine ⟨hlen', hlt, ?_⟩
        simpa [List.reverse_cons, List.flatMap_append, List.flatMap_cons, hwb,
          List.append_assoc] using hfm
      | [] | [_] | [_, _] | [_, _, _] =>
        simp only [List.length_cons, List.length_nil] at hx
        omega
  simpa using aux 8 bs [] hlen (by simp)

private theorem sha256CompressNat_props (st w16rev : List Nat) (hst : st.length = 8)
    (hlt : ∀ w ∈ st, w < 2 ^ 32) :
    (SHA2.Internal.sha256CompressNat st w16rev).length = 8 ∧
    (∀ w ∈ SHA2.Internal.sha256CompressNat st w16rev, w < 2 ^ 32) := by
  have hm : ∀ x : Nat, (x &&& 0xffffffff) < 2 ^ 32 := fun x => by
    have := Nat.and_le_right (n := x) (m := 0xffffffff)
    omega
  unfold SHA2.Internal.sha256CompressNat
  split
  · dsimp only
    split
    · refine ⟨rfl, ?_⟩
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hm _
    · exact ⟨hst, hlt⟩
  · exact ⟨hst, hlt⟩

private theorem sha256Bytes_pad_words {pad : List Byte} (hpad : pad.length = 64)
    {m0 m1 m2 m3 m4 m5 m6 m7 : Nat}
    (hm0 : m0 < 2 ^ 32) (hm1 : m1 < 2 ^ 32) (hm2 : m2 < 2 ^ 32) (hm3 : m3 < 2 ^ 32)
    (hm4 : m4 < 2 ^ 32) (hm5 : m5 < 2 ^ 32) (hm6 : m6 < 2 ^ 32) (hm7 : m7 < 2 ^ 32) :
    SHA2.sha256Bytes (pad ++ [m0, m1, m2, m3, m4, m5, m6, m7].flatMap SHA2.Internal.word32ToBytes) =
      (SHA2.Internal.sha256CompressNat
        (SHA2.Internal.sha256CompressNat SHA2.Internal.sha256InitNat
          (SHA2.Internal.takeWords32Rev 16 pad []).1)
        [0x300, 0, 0, 0, 0, 0, 0, 0x80000000, m7, m6, m5, m4, m3, m2, m1, m0]).flatMap
        SHA2.Internal.word32ToBytes := by
  have hwl : ∀ w : Nat, (SHA2.Internal.word32ToBytes w).length = 4 := fun _ => rfl
  have hpadEq : SHA2.sha256Pad (pad ++ [m0, m1, m2, m3, m4, m5, m6, m7].flatMap
      SHA2.Internal.word32ToBytes) =
    pad ++ ([m0, m1, m2, m3, m4, m5, m6, m7].flatMap SHA2.Internal.word32ToBytes ++
      ([0x80] ++ List.replicate 23 0 ++ SHA2.Internal.natBytesBE 8 768)) := by
    simp [SHA2.sha256Pad, hpad, hwl, List.append_assoc]
  have hlenDiv : (SHA2.sha256Pad (pad ++ [m0, m1, m2, m3, m4, m5, m6, m7].flatMap
      SHA2.Internal.word32ToBytes)).length / 64 = 2 := by
    rw [hpadEq]
    simp [hpad, hwl, SHA2.Internal.natBytesBE, SHA2.Internal.natBytesBEAux]
  have htail :
      SHA2.Internal.takeWords32Rev 8 ([0x80] ++ (List.replicate 23 0 ++
        SHA2.Internal.natBytesBE 8 768)) [m7, m6, m5, m4, m3, m2, m1, m0] =
      ([0x300, 0, 0, 0, 0, 0, 0, 0x80000000, m7, m6, m5, m4, m3, m2, m1, m0], []) := rfl
  unfold SHA2.sha256Bytes
  dsimp only
  rw [hlenDiv, hpadEq, SHA2.Internal.sha256BlocksLoop, takeWords32Rev_append hpad]
  dsimp only
  rw [SHA2.Internal.sha256BlocksLoop]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [takeWords32Rev_word32ToBytes hm0, takeWords32Rev_word32ToBytes hm1,
    takeWords32Rev_word32ToBytes hm2, takeWords32Rev_word32ToBytes hm3,
    takeWords32Rev_word32ToBytes hm4, takeWords32Rev_word32ToBytes hm5,
    takeWords32Rev_word32ToBytes hm6, takeWords32Rev_word32ToBytes hm7, htail]
  rfl

/-- Precomputed inner and outer SHA-256 chaining states for an HMAC-SHA256 key. -/
def hmacKeyStates (pw : List Byte) : List Nat × List Nat :=
  let pads := HMAC.Internal.xorBothPads (HMAC.Internal.keyBlockList SHA2.sha256Bytes 64 pw)
  let inSt := SHA2.Internal.sha256CompressNat SHA2.Internal.sha256InitNat
    (SHA2.Internal.takeWords32Rev 16 pads.1 []).1
  let outSt := SHA2.Internal.sha256CompressNat SHA2.Internal.sha256InitNat
    (SHA2.Internal.takeWords32Rev 16 pads.2 []).1
  (inSt, outSt)

/-- One HMAC-SHA256 evaluation on an 8-word digest using precomputed inner/outer states. -/
def fastHmacWords (innerSt outerSt : List Nat) : List Nat → List Nat
  | [m0, m1, m2, m3, m4, m5, m6, m7] =>
    let wIn := [0x300, 0, 0, 0, 0, 0, 0, 0x80000000, m7, m6, m5, m4, m3, m2, m1, m0]
    match SHA2.Internal.sha256CompressNat innerSt wIn with
    | [h0, h1, h2, h3, h4, h5, h6, h7] =>
      let wOut := [0x300, 0, 0, 0, 0, 0, 0, 0x80000000, h7, h6, h5, h4, h3, h2, h1, h0]
      SHA2.Internal.sha256CompressNat outerSt wOut
    | st => st
  | u => u

private theorem fastHmacWords_eq (pw : List Byte) {u : List Nat}
    (hu : u.length = 8) (hlt : ∀ w ∈ u, w < 2 ^ 32) :
    let st := hmacKeyStates pw
    let res := fastHmacWords st.1 st.2 u
    res.length = 8 ∧ (∀ w ∈ res, w < 2 ^ 32) ∧
      res.flatMap SHA2.Internal.word32ToBytes =
        HMAC.hmacSHA256Bytes pw (u.flatMap SHA2.Internal.word32ToBytes) := by
  dsimp only [hmacKeyStates]
  have ⟨hip, hop⟩ := length_hmacSHA256Pads pw
  have hinit : SHA2.Internal.sha256InitNat.length = 8 ∧
      (∀ w ∈ SHA2.Internal.sha256InitNat, w < 2 ^ 32) := by decide
  set pads := HMAC.Internal.xorBothPads (HMAC.Internal.keyBlockList SHA2.sha256Bytes 64 pw)
  set inSt := SHA2.Internal.sha256CompressNat SHA2.Internal.sha256InitNat
    (SHA2.Internal.takeWords32Rev 16 pads.1 []).1
  set outSt := SHA2.Internal.sha256CompressNat SHA2.Internal.sha256InitNat
    (SHA2.Internal.takeWords32Rev 16 pads.2 []).1
  have hin := sha256CompressNat_props SHA2.Internal.sha256InitNat
    (SHA2.Internal.takeWords32Rev 16 pads.1 []).1 hinit.1 hinit.2
  have hout := sha256CompressNat_props SHA2.Internal.sha256InitNat
    (SHA2.Internal.takeWords32Rev 16 pads.2 []).1 hinit.1 hinit.2
  match u with
  | [m0, m1, m2, m3, m4, m5, m6, m7] =>
    dsimp only [fastHmacWords]
    have h1 := sha256Bytes_pad_words hip (hlt m0 (by simp)) (hlt m1 (by simp))
      (hlt m2 (by simp)) (hlt m3 (by simp)) (hlt m4 (by simp)) (hlt m5 (by simp))
      (hlt m6 (by simp)) (hlt m7 (by simp))
    set wIn := [0x300, 0, 0, 0, 0, 0, 0, 0x80000000, m7, m6, m5, m4, m3, m2, m1, m0]
    have hmid := sha256CompressNat_props inSt wIn hin.1 hin.2
    generalize hmc : SHA2.Internal.sha256CompressNat inSt wIn = mid at h1 hmid ⊢
    match mid with
    | [h0, h1w, h2, h3, h4, h5, h6, h7] =>
      have h2eq := sha256Bytes_pad_words hop (hmid.2 h0 (by simp)) (hmid.2 h1w (by simp))
        (hmid.2 h2 (by simp)) (hmid.2 h3 (by simp)) (hmid.2 h4 (by simp)) (hmid.2 h5 (by simp))
        (hmid.2 h6 (by simp)) (hmid.2 h7 (by simp))
      have hres := sha256CompressNat_props outSt
        [0x300, 0, 0, 0, 0, 0, 0, 0x80000000, h7, h6, h5, h4, h3, h2, h1w, h0] hout.1 hout.2
      refine ⟨hres.1, hres.2, ?_⟩
      simp only [HMAC.hmacSHA256Bytes, HMAC.Internal.hmacOuterInput]
      rw [h1]
      exact h2eq.symm
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
    | [_, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hmid
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hu

def fastPbkdf2IterWords (inSt outSt : List Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k + 1, u, acc =>
    let uNext := fastHmacWords inSt outSt u
    fastPbkdf2IterWords inSt outSt k uNext (List.zipWith (· ^^^ ·) acc uNext)

private theorem flatMap_zipWith_xor {a b : List Nat} (hab : a.length = b.length) :
    (List.zipWith (· ^^^ ·) a b).flatMap SHA2.Internal.word32ToBytes =
      xorBytes (a.flatMap SHA2.Internal.word32ToBytes) (b.flatMap SHA2.Internal.word32ToBytes) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at hab
  | cons x xs ih =>
    cases b with
    | nil => simp at hab
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.flatMap_cons]
      rw [← word32ToBytes_xor, ih (by simpa using hab)]
      simp only [SHA2.Internal.word32ToBytes, xorBytes, List.cons_append, List.nil_append,
        List.zipWith_cons_cons, List.zipWith_nil_left]

private theorem fastPbkdf2IterWords_eq (pw : List Byte) :
    ∀ (k : Nat) (u acc : List Nat),
      u.length = 8 → (∀ w ∈ u, w < 2 ^ 32) → acc.length = 8 →
      let st := hmacKeyStates pw
      (fastPbkdf2IterWords st.1 st.2 k u acc).flatMap SHA2.Internal.word32ToBytes =
        Protocols.Scrypt.pbkdf2BlockIter HMAC.hmacSHA256Bytes pw k
          (u.flatMap SHA2.Internal.word32ToBytes) (acc.flatMap SHA2.Internal.word32ToBytes)
  | 0, _, _, _, _, _ => rfl
  | k + 1, u, acc, hu, hult, hacc => by
    dsimp only [fastPbkdf2IterWords, Protocols.Scrypt.pbkdf2BlockIter]
    have ⟨hnl, hnlt, hneq⟩ := fastHmacWords_eq pw hu hult
    rw [← hneq, ← flatMap_zipWith_xor (by omega)]
    exact fastPbkdf2IterWords_eq pw k _ _ hnl hnlt (by simp [hacc, hnl])

/-- Precomputed-state PBKDF2-HMAC-SHA256 (kernel-proved equal to
`Protocols.Scrypt.pbkdf2HMACSHA256`). -/
def fastPbkdf2HMACSHA256 (pw salt : List Byte) (c dkLen : Nat) : Option (List Byte) :=
  if Protocols.Scrypt.ValidPbkdf2Params 32 c dkLen then
    let st := hmacKeyStates pw
    let numBlocks := (dkLen + 31) / 32
    let stream := (List.range numBlocks).flatMap fun i =>
      match c with
      | 0 => []
      | c' + 1 =>
        let u1 := HMAC.hmacSHA256Bytes pw (salt ++ (natToFixedBytesBE 4 (i + 1)).toList)
        let u1w := (SHA2.Internal.takeWords32Rev 8 u1 []).1.reverse
        (fastPbkdf2IterWords st.1 st.2 c' u1w u1w).flatMap SHA2.Internal.word32ToBytes
    some (stream.take dkLen)
  else none

theorem fastPbkdf2HMACSHA256_eq (pw salt : List Byte) (c dkLen : Nat) :
    fastPbkdf2HMACSHA256 pw salt c dkLen = Protocols.Scrypt.pbkdf2HMACSHA256 pw salt c dkLen := by
  unfold fastPbkdf2HMACSHA256 Protocols.Scrypt.pbkdf2HMACSHA256 Protocols.Scrypt.pbkdf2With
    Protocols.Scrypt.pbkdf2WithRaw
  split_ifs with hv
  · dsimp only
    congr 1
    have hceil : (dkLen + 31) / 32 = dkLen ⌈/⌉ 32 := by
      rw [Nat.ceilDiv_eq_add_pred_div]
      rfl
    rw [hceil]
    congr 1
    refine List.flatMap_congr fun i _ => ?_
    cases c with
    | zero => rfl
    | succ c' =>
      simp only [Protocols.Scrypt.pbkdf2Block]
      have ⟨hl, hlt, hrt⟩ := bytes32_roundtrip
        (HMAC.length_hmacSHA256Bytes pw (salt ++ (natToFixedBytesBE 4 (i + 1)).toList))
      have heq := fastPbkdf2IterWords_eq pw c' _ _ hl hlt hl
      simpa [hrt] using heq
  · rfl

def runPbkdf2Sha256 (vdir : String) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile s!"{vdir}/pbkdf2_hmacsha256_test.json"
  let mut rep : SuiteReport := {
    primitive := "PBKDF2-HMAC-SHA256"
    suite := "pbkdf2_hmacsha256_test.json"
  }
  for g in jArr j "testGroups" do
    for tv in jArr g "tests" do
      let tcId := jNat tv "tcId"
      let res := jStr tv "result"
      let flags := jStrArr tv "flags"
      let comment := jStr tv "comment"
      let pwBs := parseHex (jStr tv "password")
      let saltBs := parseHex (jStr tv "salt")
      let c := jNat tv "iterationCount"
      let dkLen := jNat tv "dkLen"
      let dkBs := parseHex (jStr tv "dk")
      let out := fastPbkdf2HMACSHA256 pwBs saltBs c dkLen
      rep := { rep with vectorsRun := rep.vectorsRun + 1 }
      if res == "valid" then
        if out == some dkBs then rep := { rep with validPass := rep.validPass + 1 }
        else rep := { rep with failures := rep.failures.push {
          suite := rep.suite, tcId, result := res, flags, comment,
          leanFile := "CslibFrontier/Crypto/Protocols/Scrypt/ROMix.lean",
          leanDecl := "Cslib.Crypto.Protocols.Scrypt.pbkdf2HMACSHA256",
          inputSummary := s!"pwLen={pwBs.length} saltLen={saltBs.length} c={c} dkLen={dkLen}",
          expected := s!"some({toHex dkBs})",
          actual := match out with | none => "none" | some b => s!"some({toHex b})"
        } }
      else if res == "invalid" then
        if out != some dkBs then rep := { rep with invalidPass := rep.invalidPass + 1 }
        else rep := { rep with failures := rep.failures.push {
          suite := rep.suite, tcId, result := res, flags, comment,
          leanFile := "CslibFrontier/Crypto/Protocols/Scrypt/ROMix.lean",
          leanDecl := "Cslib.Crypto.Protocols.Scrypt.pbkdf2HMACSHA256",
          inputSummary := s!"pwLen={pwBs.length} saltLen={saltBs.length} c={c} dkLen={dkLen}",
          expected := "none or mismatch",
          actual := s!"some({toHex dkBs})"
        } }
      else
        rep := { rep with acceptablePass := rep.acceptablePass + 1 }
  let t1 ← IO.monoMsNow
  pure { rep with elapsedMs := t1 - t0 }

/-! ### 7. Ed25519 (`ed25519_test.json`) - ALL 4 EdDSABUFF policies! -/
def runEd25519 (vdir : String) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile s!"{vdir}/ed25519_test.json"
  let mut rep : SuiteReport := { primitive := "Ed25519", suite := "ed25519_test.json" }
  let mut accCof := 0
  let mut accCfl := 0
  let mut accStrict := 0
  let mut accNonCanon := 0
  let mut cflValidFail := 0
  let mut strictValidFail := 0
  let mut cflInvAccept := 0
  let mut strictInvAccept := 0
  for g in jArr j "testGroups" do
    let pkObj := (g.getObjVal? "publicKey").toOption.getD Json.null
    let pkBs := parseHex (jStr pkObj "pk")
    for tv in jArr g "tests" do
      let tcId := jNat tv "tcId"
      let res := jStr tv "result"
      let flags := jStrArr tv "flags"
      let comment := jStr tv "comment"
      let msgBs := parseHex (jStr tv "msg")
      let sigBs := parseHex (jStr tv "sig")
      let vCof := Ed25519.verify pkBs msgBs sigBs
      let vCfl := Protocols.EdDSABUFF.verifyCofactorless pkBs msgBs sigBs
      let vStrict := Protocols.EdDSABUFF.verifyStrict pkBs msgBs sigBs
      let vNC := Protocols.EdDSABUFF.verifyNonCanonicalS pkBs msgBs sigBs
      rep := { rep with vectorsRun := rep.vectorsRun + 1 }
      if res == "valid" then
        if !vCfl then cflValidFail := cflValidFail + 1
        if !vStrict then strictValidFail := strictValidFail + 1
        if vCof && vCfl && vStrict then
          rep := { rep with validPass := rep.validPass + 1 }
        else
          rep := { rep with failures := rep.failures.push {
            suite := rep.suite, tcId, result := res, flags, comment,
            leanFile := "CslibFrontier/Crypto/Primitives/Curves/Ed25519.lean",
            leanDecl := "Cslib.Crypto.Ed25519.verify / EdDSABUFF.{verifyCofactorless,verifyStrict}",
            inputSummary := s!"pk={toHex pkBs} msgLen={msgBs.length} sigLen={sigBs.length}",
            expected := "cof=true cfl=true strict=true",
            actual := s!"cof={vCof} cfl={vCfl} strict={vStrict} nonCanonS={vNC}"
          } }
      else if res == "invalid" then
        if vCfl then cflInvAccept := cflInvAccept + 1
        if vStrict then strictInvAccept := strictInvAccept + 1
        if !vCof && !vCfl && !vStrict then
          rep := { rep with invalidPass := rep.invalidPass + 1 }
        else
          rep := { rep with failures := rep.failures.push {
            suite := rep.suite, tcId, result := res, flags, comment,
            leanFile := "CslibFrontier/Crypto/Primitives/Curves/Ed25519.lean",
            leanDecl := "Cslib.Crypto.Ed25519.verify / EdDSABUFF.{verifyCofactorless,verifyStrict}",
            inputSummary := s!"pk={toHex pkBs} msgLen={msgBs.length} sig={toHex sigBs}",
            expected := "cof=false cfl=false strict=false",
            actual := s!"cof={vCof} cfl={vCfl} strict={vStrict} nonCanonS={vNC}"
          } }
      else
        -- acceptable
        if vCof then accCof := accCof + 1
        if vCfl then accCfl := accCfl + 1
        if vStrict then accStrict := accStrict + 1
        if vNC then accNonCanon := accNonCanon + 1
        rep := { rep with acceptablePass := rep.acceptablePass + 1 }
  let t1 ← IO.monoMsNow
  pure { rep with
    elapsedMs := t1 - t0
    notes :=
      s!"acceptable_accepts(of 29): cof={accCof}, cfl={accCfl}, " ++
      s!"strict={accStrict}, nonCanonS={accNonCanon}; " ++
      s!"valid_fail: cfl={cflValidFail}, strict={strictValidFail}; " ++
      s!"invalid_accept: cfl={cflInvAccept}, strict={strictInvAccept}"
  }

/-! ### 8. X25519 (`x25519_test.json`) -/
def runX25519 (vdir : String) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile s!"{vdir}/x25519_test.json"
  let mut rep : SuiteReport := { primitive := "X25519", suite := "x25519_test.json" }
  let mut zeroFlagged := 0
  let mut zeroRejectedByNominal := 0
  let mut nonZeroRejectedByNominal := 0
  for g in jArr j "testGroups" do
    for tv in jArr g "tests" do
      let tcId := jNat tv "tcId"
      let res := jStr tv "result"
      let flags := jStrArr tv "flags"
      let comment := jStr tv "comment"
      let privBs := parseHex (jStr tv "private")
      let pubBs := parseHex (jStr tv "public")
      let sharedBs := parseHex (jStr tv "shared")
      let out := Curve25519.x25519 privBs pubBs
      let hasZeroFlag := flags.contains "ZeroSharedSecret"
      if hasZeroFlag then zeroFlagged := zeroFlagged + 1
      let nomOut :=
        Protocols.KEM.HybridCombiner.Concrete.x25519NominalGroup.elementToSharedSecret
          (arrToFB out.toArray)
      if hasZeroFlag && nomOut.isNone then zeroRejectedByNominal := zeroRejectedByNominal + 1
      if !hasZeroFlag && nomOut.isNone then
        nonZeroRejectedByNominal := nonZeroRejectedByNominal + 1
      let nomOk := hasZeroFlag == nomOut.isNone
      rep := { rep with vectorsRun := rep.vectorsRun + 1 }
      if out == sharedBs && nomOk then
        if res == "valid" then rep := { rep with validPass := rep.validPass + 1 }
        else if res == "acceptable" then
          rep := { rep with acceptablePass := rep.acceptablePass + 1 }
        else rep := { rep with invalidPass := rep.invalidPass + 1 }
      else
        rep := { rep with failures := rep.failures.push {
          suite := rep.suite, tcId, result := res, flags, comment,
          leanFile :=
            if out != sharedBs then "CslibFrontier/Crypto/Primitives/Curves/Curve25519.lean"
            else "CslibFrontier/Crypto/Protocols/KEM/HybridCombiner/Concrete/X25519Group.lean",
          leanDecl :=
            if out != sharedBs then "Cslib.Crypto.Curve25519.x25519"
            else "x25519NominalGroup.elementToSharedSecret",
          inputSummary := s!"priv={toHex privBs} pub={toHex pubBs}",
          expected := s!"shared={toHex sharedBs} nomIsNone={hasZeroFlag}",
          actual := s!"shared={toHex out} nomIsNone={nomOut.isNone}"
        } }
  let t1 ← IO.monoMsNow
  pure { rep with
    elapsedMs := t1 - t0
    notes :=
      s!"x25519NominalGroup.elementToSharedSecret rejected " ++
      s!"{zeroRejectedByNominal}/{zeroFlagged} ZeroSharedSecret vectors " ++
      s!"(nonzero false rejections: {nonZeroRejectedByNominal})"
  }

/-! ### 9. ECDH P-256 (`ecdh_secp256r1_ecpoint_test.json`) -/
def runEcdhP256 (vdir : String) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile s!"{vdir}/ecdh_secp256r1_ecpoint_test.json"
  let mut rep : SuiteReport := {
    primitive := "ECDH-P256 (SEC1)"
    suite := "ecdh_secp256r1_ecpoint_test.json"
  }
  let mut strictUncompRejectAcc := 0
  for g in jArr j "testGroups" do
    for tv in jArr g "tests" do
      let tcId := jNat tv "tcId"
      let res := jStr tv "result"
      let flags := jStrArr tv "flags"
      let comment := jStr tv "comment"
      let privNat := os2ip (parseHex (jStr tv "private"))
      let pubBs := parseHex (jStr tv "public")
      let sharedBs := parseHex (jStr tv "shared")
      let dec := P256.decodeSEC1 pubBs
      let strictDec := Protocols.KEM.HybridCombiner.Concrete.deserializeP256Element pubBs
      if res == "acceptable" && strictDec.isNone then
        strictUncompRejectAcc := strictUncompRejectAcc + 1
      let computed : Option (List Byte) := do
        let pt ← dec
        if pt == 0 then none
        let raw ← P256.rawSmul privNat (P256.toRaw pt)
        some (natToFixedBytesBE 32 raw.x).toList
      rep := { rep with vectorsRun := rep.vectorsRun + 1 }
      if res == "valid" then
        if computed == some sharedBs then
          rep := { rep with validPass := rep.validPass + 1 }
        else
          rep := { rep with failures := rep.failures.push {
            suite := rep.suite, tcId, result := res, flags, comment,
            leanFile := "CslibFrontier/Crypto/Primitives/Curves/P256.lean",
            leanDecl := "Cslib.Crypto.P256.decodeSEC1 / rawSmul",
            inputSummary := s!"pubLen={pubBs.length} privHex={jStr tv "private"}",
            expected := toHex sharedBs,
            actual := match computed with | none => "none" | some b => toHex b
          } }
      else if res == "invalid" then
        if computed.isNone then
          rep := { rep with invalidPass := rep.invalidPass + 1 }
        else
          rep := { rep with failures := rep.failures.push {
            suite := rep.suite, tcId, result := res, flags, comment,
            leanFile := "CslibFrontier/Crypto/Primitives/Curves/P256.lean",
            leanDecl := "Cslib.Crypto.P256.decodeSEC1",
            inputSummary := s!"pub={toHex pubBs}",
            expected := "none",
            actual := match computed with | none => "none" | some b => s!"some({toHex b})"
          } }
      else
        -- acceptable (compressed public key)
        if computed == some sharedBs then
          rep := { rep with acceptablePass := rep.acceptablePass + 1 }
        else
          rep := { rep with failures := rep.failures.push {
            suite := rep.suite, tcId, result := res, flags, comment,
            leanFile := "CslibFrontier/Crypto/Primitives/Curves/P256.lean",
            leanDecl := "Cslib.Crypto.P256.decodeSEC1 / rawSmul",
            inputSummary := s!"pub={toHex pubBs}",
            expected := toHex sharedBs,
            actual := match computed with | none => "none" | some b => toHex b
          } }
  let t1 ← IO.monoMsNow
  pure { rep with
    elapsedMs := t1 - t0
    notes :=
      "P256.decodeSEC1 accepts valid compressed point; strict uncompressed " ++
      s!"deserializeP256Element rejects {strictUncompRejectAcc} compressed acceptable vector"
  }

/-! ### 10. ECDH P-384 (`ecdh_secp384r1_ecpoint_test.json`) -/
def runEcdhP384 (vdir : String) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile s!"{vdir}/ecdh_secp384r1_ecpoint_test.json"
  let mut rep : SuiteReport := {
    primitive := "ECDH-P384 (SEC1)"
    suite := "ecdh_secp384r1_ecpoint_test.json"
  }
  for g in jArr j "testGroups" do
    for tv in jArr g "tests" do
      let tcId := jNat tv "tcId"
      let res := jStr tv "result"
      let flags := jStrArr tv "flags"
      let comment := jStr tv "comment"
      let privNat := os2ip (parseHex (jStr tv "private"))
      let pubBs := parseHex (jStr tv "public")
      let sharedBs := parseHex (jStr tv "shared")
      let dec := P384.decodeSEC1 pubBs
      let computed : Option (List Byte) := do
        let pt ← dec
        if pt == 0 then none
        let raw ← P384.rawSmul privNat (P384.toRaw pt)
        some (natToFixedBytesBE 48 raw.x).toList
      rep := { rep with vectorsRun := rep.vectorsRun + 1 }
      if res == "valid" then
        if computed == some sharedBs then
          rep := { rep with validPass := rep.validPass + 1 }
        else
          rep := { rep with failures := rep.failures.push {
            suite := rep.suite, tcId, result := res, flags, comment,
            leanFile := "CslibFrontier/Crypto/Primitives/Curves/P384.lean",
            leanDecl := "Cslib.Crypto.P384.decodeSEC1 / rawSmul",
            inputSummary := s!"pubLen={pubBs.length} privHex={jStr tv "private"}",
            expected := toHex sharedBs,
            actual := match computed with | none => "none" | some b => toHex b
          } }
      else if res == "invalid" then
        if computed.isNone then
          rep := { rep with invalidPass := rep.invalidPass + 1 }
        else
          rep := { rep with failures := rep.failures.push {
            suite := rep.suite, tcId, result := res, flags, comment,
            leanFile := "CslibFrontier/Crypto/Primitives/Curves/P384.lean",
            leanDecl := "Cslib.Crypto.P384.decodeSEC1",
            inputSummary := s!"pub={toHex pubBs}",
            expected := "none",
            actual := match computed with | none => "none" | some b => s!"some({toHex b})"
          } }
      else
        if computed == some sharedBs then
          rep := { rep with acceptablePass := rep.acceptablePass + 1 }
        else
          rep := { rep with failures := rep.failures.push {
            suite := rep.suite, tcId, result := res, flags, comment,
            leanFile := "CslibFrontier/Crypto/Primitives/Curves/P384.lean",
            leanDecl := "Cslib.Crypto.P384.decodeSEC1 / rawSmul",
            inputSummary := s!"pub={toHex pubBs}",
            expected := toHex sharedBs,
            actual := match computed with | none => "none" | some b => toHex b
          } }
  let t1 ← IO.monoMsNow
  pure { rep with elapsedMs := t1 - t0 }

/-! ### 11. AES-128 & AES-256 CBC (`aes_cbc_pkcs5_test.json`) + Canright S-box -/
def pkcs5Pad (bs : List Byte) : List Byte :=
  let padLen := 16 - (bs.length % 16)
  bs ++ List.replicate padLen ⟨padLen % 256, Nat.mod_lt _ (by decide)⟩

def pkcs5Unpad (bs : List Byte) : Option (List Byte) :=
  if bs.isEmpty || bs.length % 16 != 0 then none
  else
    let p := (bs.getLastD 0).val
    if p == 0 || p > 16 || p > bs.length then none
    else
      let suffix := bs.drop (bs.length - p)
      if suffix.all (fun b => b.val == p) then
        some (bs.take (bs.length - p))
      else none

def aesCbcEncrypt (encBlk : FixedBytes 16 → FixedBytes 16)
    (iv : List Byte) (padded : List Byte) : List Byte :=
  let rec go (fuel : Nat) (prev : List Byte) (rem : List Byte) (acc : List Byte) : List Byte :=
    match fuel, rem with
    | 0, _ | _, [] => acc
    | fuel + 1, _ :: _ =>
      let blk := rem.take 16
      let xored := xorBytes prev blk
      let ctBlk := (encBlk (arrToFB xored.toArray)).toList
      go fuel ctBlk (rem.drop 16) (acc ++ ctBlk)
  go padded.length iv padded []

def aesCbcDecrypt (decBlk : FixedBytes 16 → FixedBytes 16)
    (iv : List Byte) (ct : List Byte) : List Byte :=
  let rec go (fuel : Nat) (prev : List Byte) (rem : List Byte) (acc : List Byte) : List Byte :=
    match fuel, rem with
    | 0, _ | _, [] => acc
    | fuel + 1, _ :: _ =>
      let blk := rem.take 16
      let dec := (decBlk (arrToFB blk.toArray)).toList
      let ptBlk := xorBytes prev dec
      go fuel blk (rem.drop 16) (acc ++ ptBlk)
  go ct.length iv ct []

def runAesCbc (vdir : String) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile s!"{vdir}/aes_cbc_pkcs5_test.json"
  let mut rep : SuiteReport := {
    primitive := "AES-128/256 (CBC + S-box)"
    suite := "aes_cbc_pkcs5_test.json"
    notes :=
      "Tests AES-128 and AES-256 block cipher + Canright S-box (256 bytes); " ++
      "AES-192 group (72 vectors) skipped as unimplemented"
  }
  -- Check all 256 Canright S-box / invSbox values against AES.sbox / AES.invSbox
  for b in [:256] do
    if AES.Canright.sbox b != AES.sbox b || AES.Canright.invSbox (AES.sbox b) != b then
      rep := { rep with failures := rep.failures.push {
        suite := rep.suite, tcId := 10000 + b, result := "valid", flags := ["CanrightSBox"],
        comment := "Canright S-box mismatch",
        leanFile := "CslibFrontier/Crypto/Primitives/BlockCipher/AES/Canright.lean",
        leanDecl := "Cslib.Crypto.AES.Canright.sbox",
        inputSummary := s!"b={b}",
        expected := s!"sbox={AES.sbox b}",
        actual := s!"canright={AES.Canright.sbox b}"
      } }
  for g in jArr j "testGroups" do
    let keyBits := jNat g "keySize"
    if keyBits != 128 && keyBits != 256 then
      rep := { rep with skipped := rep.skipped + (jArr g "tests").size }
    else
      for tv in jArr g "tests" do
        let tcId := jNat tv "tcId"
        let res := jStr tv "result"
        let flags := jStrArr tv "flags"
        let comment := jStr tv "comment"
        let keyArr := (parseHex (jStr tv "key")).toArray
        let ivBs := parseHex (jStr tv "iv")
        let msgBs := parseHex (jStr tv "msg")
        let ctBs := parseHex (jStr tv "ct")
        let encBlk : FixedBytes 16 → FixedBytes 16 :=
          if keyBits == 128 then AES.aes128Encrypt (arrToFB keyArr)
          else AES.aes256Encrypt (arrToFB keyArr)
        let decBlk : FixedBytes 16 → FixedBytes 16 :=
          if keyBits == 128 then AES.aes128Decrypt (arrToFB keyArr)
          else AES.aes256Decrypt (arrToFB keyArr)
        rep := { rep with vectorsRun := rep.vectorsRun + 1 }
        if res == "valid" then
          let enc := aesCbcEncrypt encBlk ivBs (pkcs5Pad msgBs)
          let dec := pkcs5Unpad (aesCbcDecrypt decBlk ivBs ctBs)
          if enc == ctBs && dec == some msgBs then
            rep := { rep with validPass := rep.validPass + 1 }
          else
            rep := { rep with failures := rep.failures.push {
              suite := rep.suite, tcId, result := res, flags, comment,
              leanFile := "CslibFrontier/Crypto/Primitives/BlockCipher/AES/Cipher.lean",
              leanDecl :=
                if keyBits == 128 then "Cslib.Crypto.AES.aes128Encrypt"
                else "Cslib.Crypto.AES.aes256Encrypt",
              inputSummary := s!"keyBits={keyBits} msgLen={msgBs.length}",
              expected := toHex ctBs, actual := toHex enc
            } }
        else
          let dec :=
            if ctBs.length % 16 != 0 then none
            else pkcs5Unpad (aesCbcDecrypt decBlk ivBs ctBs)
          if dec.isNone then
            rep := { rep with invalidPass := rep.invalidPass + 1 }
          else
            rep := { rep with failures := rep.failures.push {
              suite := rep.suite, tcId, result := res, flags, comment,
              leanFile := "CslibFrontier/Crypto/Primitives/BlockCipher/AES/Cipher.lean",
              leanDecl :=
                if keyBits == 128 then "Cslib.Crypto.AES.aes128Decrypt"
                else "Cslib.Crypto.AES.aes256Decrypt",
              inputSummary := s!"keyBits={keyBits} ctLen={ctBs.length}",
              expected := "invalid_padding", actual := "accepted"
            } }
  let t1 ← IO.monoMsNow
  pure { rep with elapsedMs := t1 - t0 }

/-! ### 12. C2SP Chunked Encryption (Cobblestone KDF + Nonce) -/
def asciiBytesLocal (s : String) : List Byte :=
  s.toList.map fun c => ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩

def runCobblestone (extractedPath suiteName : String) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile extractedPath
  let arr := match j with | .arr a => a | _ => #[]
  let mut rep : SuiteReport := {
    primitive := "C2SP Cobblestone (HKDF+Nonce)"
    suite := suiteName
    notes :=
      "Verifies cobblestoneHKDFInfo + HKDF.hkdfExpandSHA512 key/nonce derivation " ++
      "and cobblestoneNonce rollover on extracted salts"
  }
  for tv in arr do
    let tcId := jNat tv "tcId"
    let aead := jStr tv "aead"
    let res := jStr tv "result"
    let flags := jStrArr tv "flags"
    let comment := jStr tv "comment"
    let keyBs := parseHex (jStr tv "key")
    let ctxBs := parseHex (jStr tv "ctx")
    let saltBs := parseHex (jStr tv "salt")
    let expAk := parseHex (jStr tv "aeadKey")
    let expBn := parseHex (jStr tv "baseNonce")
    if expAk.isEmpty || saltBs.length != 24 then
      rep := { rep with skipped := rep.skipped + 1 }
    else
      let info := Protocols.AEAD.cobblestoneHKDFInfo (asciiBytesLocal aead) saltBs ctxBs
      let outLen := expAk.length + expBn.length
      let derived := HKDF.hkdfExpandSHA512 keyBs info outLen
      rep := { rep with vectorsRun := rep.vectorsRun + 1 }
      match derived with
      | some okm =>
        let gotAk := okm.take expAk.length
        let gotBn := okm.drop expAk.length
        -- Also exercise cobblestoneNonce at chunk 0 and chunk 256 (0x100 rollover)
        let bnFB : FixedBytes 12 := arrToFB gotBn.toArray
        let n0 := (Protocols.AEAD.cobblestoneNonce bnFB 0).toList
        let n256 := (Protocols.AEAD.cobblestoneNonce bnFB 256).toList
        let nonceOk := n0 == gotBn && n256 != gotBn
        if gotAk == expAk && gotBn == expBn && nonceOk then
          if res == "valid" then rep := { rep with validPass := rep.validPass + 1 }
          else rep := { rep with invalidPass := rep.invalidPass + 1 }
        else
          rep := { rep with failures := rep.failures.push {
            suite := suiteName, tcId, result := res, flags, comment,
            leanFile := "CslibFrontier/Crypto/Protocols/AEAD/Chunked/C2SP.lean",
            leanDecl := "Cslib.Crypto.Protocols.AEAD.cobblestoneHKDFInfo",
            inputSummary := s!"aead={aead} ctxLen={ctxBs.length} saltLen={saltBs.length}",
            expected := s!"aeadKey={toHex expAk} baseNonce={toHex expBn}",
            actual := s!"aeadKey={toHex gotAk} baseNonce={toHex gotBn} nonceOk={nonceOk}"
          } }
      | none =>
        rep := { rep with failures := rep.failures.push {
          suite := suiteName, tcId, result := res, flags, comment,
          leanFile := "CslibFrontier/Crypto/Protocols/AEAD/Chunked/C2SP.lean",
          leanDecl := "Cslib.Crypto.Protocols.AEAD.cobblestoneHKDFInfo",
          inputSummary := s!"aead={aead}",
          expected := s!"aeadKey={toHex expAk}", actual := "none"
        } }
  let t1 ← IO.monoMsNow
  pure { rep with elapsedMs := t1 - t0 }

end WycheproofHarness

def main (args : List String) : IO Unit := do
  let vdir := args.head?.getD "wycheproof/testvectors_v1"
  let outPath := (args.drop 1).head?.getD "wycheproof_results.json"
  let filter := (args.drop 2).head?.getD "all"
  let cobbleDir := (args.drop 3).head?.getD "."
  let runOne (name : String) (act : IO WycheproofHarness.SuiteReport)
      (acc : Array WycheproofHarness.SuiteReport) : IO (Array WycheproofHarness.SuiteReport) := do
    if filter == "all" || filter == name then
      IO.println s!"[RUN] {name}..."
      let r ← act
      IO.println (
        s!"[DONE] {r.suite}: run={r.vectorsRun} valid={r.validPass} " ++
        s!"invalid={r.invalidPass} acc={r.acceptablePass} skip={r.skipped} " ++
        s!"fail={r.failures.size} ({r.elapsedMs} ms)")
      if r.notes != "" then IO.println s!"       notes: {r.notes}"
      for f in r.failures do
        IO.println (
          s!"  [FAIL] tcId={f.tcId} ({f.result}) flags={f.flags} " ++
          s!"comment={f.comment} | exp={f.expected} | act={f.actual}")
      pure (acc.push r)
    else
      pure acc

  let mut reps : Array WycheproofHarness.SuiteReport := #[]
  reps ← runOne "chacha20_poly1305" (WycheproofHarness.runChaCha20Poly1305 vdir) reps
  reps ← runOne "chacha20_counter" (WycheproofHarness.runChaCha20Counter vdir) reps
  reps ← runOne "aes_gcm_siv" (WycheproofHarness.runAesGcmSiv vdir) reps
  reps ← runOne "aes_cbc" (WycheproofHarness.runAesCbc vdir) reps
  reps ← runOne "hmac_sha256"
    (WycheproofHarness.runHmac vdir "hmac_sha256_test.json" "HMAC-SHA256"
      "Cslib.Crypto.HMAC.hmacSHA256Bytes" HMAC.hmacSHA256Bytes) reps
  reps ← runOne "hmac_sha512"
    (WycheproofHarness.runHmac vdir "hmac_sha512_test.json" "HMAC-SHA512"
      "Cslib.Crypto.HMAC.hmacSHA512Bytes" HMAC.hmacSHA512Bytes) reps
  reps ← runOne "hkdf_sha256"
    (WycheproofHarness.runHkdf vdir "hkdf_sha256_test.json" "HKDF-SHA256"
      "Cslib.Crypto.HKDF.hkdfSHA256" HKDF.hkdfSHA256) reps
  reps ← runOne "hkdf_sha512"
    (WycheproofHarness.runHkdf vdir "hkdf_sha512_test.json" "HKDF-SHA512"
      "Cslib.Crypto.HKDF.hkdfSHA512" HKDF.hkdfSHA512) reps
  reps ← runOne "pbkdf2_hmacsha256" (WycheproofHarness.runPbkdf2Sha256 vdir) reps
  reps ← runOne "ed25519" (WycheproofHarness.runEd25519 vdir) reps
  reps ← runOne "x25519" (WycheproofHarness.runX25519 vdir) reps
  reps ← runOne "ecdh_p256" (WycheproofHarness.runEcdhP256 vdir) reps
  reps ← runOne "ecdh_p384" (WycheproofHarness.runEcdhP384 vdir) reps
  let cob128 := "c2sp_chunked_encryption_aes_128_gcm_test.json"
  let cob256 := "c2sp_chunked_encryption_aes_256_gcm_test.json"
  reps ← runOne "cobblestone128"
    (WycheproofHarness.runCobblestone s!"{cobbleDir}/{cob128}.extracted.json" cob128) reps
  reps ← runOne "cobblestone256"
    (WycheproofHarness.runCobblestone s!"{cobbleDir}/{cob256}.extracted.json" cob256) reps

  let outJson := Json.arr (reps.map WycheproofHarness.SuiteReport.toJson)
  IO.FS.writeFile outPath (outJson.pretty ++ "\n")
  IO.println s!"Wrote {reps.size} suite reports to {outPath}"
