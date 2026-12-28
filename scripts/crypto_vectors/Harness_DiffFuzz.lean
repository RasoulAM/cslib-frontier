import Lean.Data.Json
import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian
import CslibFrontier.Crypto.Primitives.Hash.SHA2
import CslibFrontier.Crypto.Primitives.Hash.HMAC
import CslibFrontier.Crypto.Primitives.Hash.MGF1
import CslibFrontier.Crypto.Primitives.Hash.Keccak
import CslibFrontier.Crypto.Primitives.Hash.Keccak.SHAKE128
import CslibFrontier.Crypto.Primitives.KDF.HKDF
import CslibFrontier.Crypto.Primitives.BlockCipher.AES.Cipher
import CslibFrontier.Crypto.Primitives.StreamCipher.ChaCha20
import CslibFrontier.Crypto.Primitives.MAC.Poly1305
import CslibFrontier.Crypto.Primitives.AEAD.ChaCha20Poly1305
import CslibFrontier.Crypto.Protocols.AEAD.Committing.AESGCMSIV
import CslibFrontier.Crypto.Protocols.Scrypt.ROMix
import CslibFrontier.Crypto.Protocols.Argon2.BLAKE2b
import CslibFrontier.Crypto.Primitives.Curves.Curve25519
import CslibFrontier.Crypto.Primitives.Curves.Ed25519

open Cslib.Crypto Lean

namespace DiffFuzzHarness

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

def jBool (j : Json) (k : String) (d : Bool := true) : Bool :=
  (j.getObjValAs? Bool k).toOption.getD d

def jArr (j : Json) (k : String) : Array Json :=
  match j.getObjVal? k with
  | .ok (.arr a) => a
  | _ => #[]

structure FailRec where
  suite : String
  id : String
  leanFile : String
  leanDecl : String
  expected : String
  actual : String

def FailRec.toJson (r : FailRec) : Json :=
  Json.mkObj [
    ("suite", .str r.suite),
    ("id", .str r.id),
    ("lean_file", .str r.leanFile),
    ("lean_decl", .str r.leanDecl),
    ("expected", .str r.expected),
    ("actual", .str r.actual)
  ]

structure SuiteStat where
  suite : String
  run : Nat := 0
  pass : Nat := 0
  fails : Array FailRec := #[]
  elapsedMs : Nat := 0

def SuiteStat.toJson (s : SuiteStat) : Json :=
  Json.mkObj [
    ("suite", .str s.suite),
    ("vectors_run", .num s.run),
    ("pass", .num s.pass),
    ("failure_count", .num s.fails.size),
    ("elapsed_ms", .num s.elapsedMs),
    ("failures", Json.arr (s.fails.map FailRec.toJson))
  ]

def runSuite (name : String) (arr : Array Json)
    (check : Json → IO (Option FailRec)) : IO SuiteStat := do
  let t0 ← IO.monoMsNow
  let mut st : SuiteStat := { suite := name }
  for tv in arr do
    st := { st with run := st.run + 1 }
    match ← check tv with
    | none => st := { st with pass := st.pass + 1 }
    | some f => st := { st with fails := st.fails.push f }
  let t1 ← IO.monoMsNow
  st := { st with elapsedMs := t1 - t0 }
  IO.println s!"[DIFF] {name}: run={st.run} pass={st.pass} fail={st.fails.size} ({st.elapsedMs} ms)"
  for f in st.fails do
    IO.println s!"  [FAIL] {f.suite}/{f.id}: exp={f.expected} act={f.actual}"
  pure st

end DiffFuzzHarness

open DiffFuzzHarness in
def main (args : List String) : IO Unit := do
  let inPath := args.head?.getD "diff_fuzz_vectors.json"
  let outPath := (args.drop 1).head?.getD "diff_fuzz_results.json"
  let raw ← IO.FS.readFile inPath
  let root ← match Json.parse raw with
    | .ok j => pure j
    | .error e => throw <| IO.userError s!"JSON parse error: {e}"

  let mut stats : Array SuiteStat := #[]

  let mkFail (suite id leanFile leanDecl expected actual : String) : IO (Option FailRec) :=
    pure <| some { suite, id, leanFile, leanDecl, expected, actual }

  stats := stats.push <| ← runSuite "sha256" (jArr root "sha256") fun tv => do
    let got := SHA2.sha256Bytes (parseHex (jStr tv "msg"))
    let exp := jStr tv "digest"
    if toHex got == exp then pure none
    else
      mkFail "sha256" (jStr tv "id")
        "CslibFrontier/Crypto/Primitives/Hash/SHA2.lean"
        "Cslib.Crypto.SHA2.sha256Bytes" exp (toHex got)

  stats := stats.push <| ← runSuite "sha512" (jArr root "sha512") fun tv => do
    let got := SHA2.sha512Bytes (parseHex (jStr tv "msg"))
    let exp := jStr tv "digest"
    if toHex got == exp then pure none
    else
      mkFail "sha512" (jStr tv "id")
        "CslibFrontier/Crypto/Primitives/Hash/SHA2.lean"
        "Cslib.Crypto.SHA2.sha512Bytes" exp (toHex got)

  stats := stats.push <| ← runSuite "sha3_256" (jArr root "sha3_256") fun tv => do
    let got := Keccak.sha3256 (parseHex (jStr tv "msg"))
    let exp := jStr tv "digest"
    if toHex got == exp then pure none
    else
      mkFail "sha3_256" (jStr tv "id")
        "CslibFrontier/Crypto/Primitives/Hash/Keccak.lean"
        "Cslib.Crypto.Keccak.sha3256" exp (toHex got)

  stats := stats.push <| ← runSuite "sha3_512" (jArr root "sha3_512") fun tv => do
    let got := Keccak.sha3512 (parseHex (jStr tv "msg"))
    let exp := jStr tv "digest"
    if toHex got == exp then pure none
    else
      mkFail "sha3_512" (jStr tv "id")
        "CslibFrontier/Crypto/Primitives/Hash/Keccak.lean"
        "Cslib.Crypto.Keccak.sha3512" exp (toHex got)

  stats := stats.push <| ← runSuite "shake128" (jArr root "shake128") fun tv => do
    let got := Keccak.shake128 (parseHex (jStr tv "msg")) (jNat tv "outLen")
    let exp := jStr tv "digest"
    if toHex got == exp then pure none
    else
      mkFail "shake128" (jStr tv "id")
        "CslibFrontier/Crypto/Primitives/Hash/Keccak/SHAKE128.lean"
        "Cslib.Crypto.Keccak.shake128" exp (toHex got)

  stats := stats.push <| ← runSuite "shake256" (jArr root "shake256") fun tv => do
    let got := Keccak.shake256 (parseHex (jStr tv "msg")) (jNat tv "outLen")
    let exp := jStr tv "digest"
    if toHex got == exp then pure none
    else
      mkFail "shake256" (jStr tv "id")
        "CslibFrontier/Crypto/Primitives/Hash/Keccak.lean"
        "Cslib.Crypto.Keccak.shake256" exp (toHex got)

  stats := stats.push <| ← runSuite "hmac_sha256" (jArr root "hmac_sha256") fun tv => do
    let got := HMAC.hmacSHA256Bytes (parseHex (jStr tv "key")) (parseHex (jStr tv "msg"))
    let exp := jStr tv "tag"
    if toHex got == exp then pure none
    else
      mkFail "hmac_sha256" (jStr tv "id")
        "CslibFrontier/Crypto/Primitives/Hash/HMAC.lean"
        "Cslib.Crypto.HMAC.hmacSHA256Bytes" exp (toHex got)

  stats := stats.push <| ← runSuite "hmac_sha512" (jArr root "hmac_sha512") fun tv => do
    let got := HMAC.hmacSHA512Bytes (parseHex (jStr tv "key")) (parseHex (jStr tv "msg"))
    let exp := jStr tv "tag"
    if toHex got == exp then pure none
    else
      mkFail "hmac_sha512" (jStr tv "id")
        "CslibFrontier/Crypto/Primitives/Hash/HMAC.lean"
        "Cslib.Crypto.HMAC.hmacSHA512Bytes" exp (toHex got)

  stats := stats.push <| ← runSuite "hkdf_sha256" (jArr root "hkdf_sha256") fun tv => do
    let out := HKDF.hkdfSHA256 (parseHex (jStr tv "salt"))
      (parseHex (jStr tv "ikm")) (parseHex (jStr tv "info")) (jNat tv "size")
    let valid := jBool tv "valid"
    if valid then
      let exp := jStr tv "okm"
      if out.map toHex == some exp then pure none
      else
        mkFail "hkdf_sha256" (jStr tv "id")
          "CslibFrontier/Crypto/Primitives/KDF/HKDF.lean"
          "Cslib.Crypto.HKDF.hkdfSHA256" exp s!"{out.map toHex}"
    else
      if out.isNone then pure none
      else
        mkFail "hkdf_sha256" (jStr tv "id")
          "CslibFrontier/Crypto/Primitives/KDF/HKDF.lean"
          "Cslib.Crypto.HKDF.hkdfSHA256" "none" "some"

  stats := stats.push <| ← runSuite "hkdf_sha512" (jArr root "hkdf_sha512") fun tv => do
    let out := HKDF.hkdfSHA512 (parseHex (jStr tv "salt"))
      (parseHex (jStr tv "ikm")) (parseHex (jStr tv "info")) (jNat tv "size")
    let valid := jBool tv "valid"
    if valid then
      let exp := jStr tv "okm"
      if out.map toHex == some exp then pure none
      else
        mkFail "hkdf_sha512" (jStr tv "id")
          "CslibFrontier/Crypto/Primitives/KDF/HKDF.lean"
          "Cslib.Crypto.HKDF.hkdfSHA512" exp s!"{out.map toHex}"
    else
      if out.isNone then pure none
      else
        mkFail "hkdf_sha512" (jStr tv "id")
          "CslibFrontier/Crypto/Primitives/KDF/HKDF.lean"
          "Cslib.Crypto.HKDF.hkdfSHA512" "none" "some"

  stats := stats.push <| ← runSuite "pbkdf2_hmacsha256" (jArr root "pbkdf2_hmacsha256") fun tv => do
    let out := Protocols.Scrypt.pbkdf2HMACSHA256
      (parseHex (jStr tv "password")) (parseHex (jStr tv "salt"))
      (jNat tv "c") (jNat tv "dkLen")
    let valid := jBool tv "valid"
    if valid then
      let exp := jStr tv "dk"
      if out.map toHex == some exp then pure none
      else
        mkFail "pbkdf2_hmacsha256" (jStr tv "id")
          "CslibFrontier/Crypto/Protocols/Scrypt/ROMix.lean"
          "Cslib.Crypto.Protocols.Scrypt.pbkdf2HMACSHA256" exp s!"{out.map toHex}"
    else
      if out.isNone then pure none
      else
        mkFail "pbkdf2_hmacsha256" (jStr tv "id")
          "CslibFrontier/Crypto/Protocols/Scrypt/ROMix.lean"
          "Cslib.Crypto.Protocols.Scrypt.pbkdf2HMACSHA256" "none" s!"{out.map toHex}"

  stats := stats.push <| ← runSuite "scrypt" (jArr root "scrypt") fun tv => do
    let out := Protocols.Scrypt.scrypt
      (parseHex (jStr tv "password")) (parseHex (jStr tv "salt"))
      (jNat tv "N") (jNat tv "r") (jNat tv "p") (jNat tv "dkLen")
    let valid := jBool tv "valid"
    if valid then
      let exp := jStr tv "dk"
      if out.map toHex == some exp then pure none
      else
        mkFail "scrypt" (jStr tv "id")
          "CslibFrontier/Crypto/Protocols/Scrypt/ROMix.lean"
          "Cslib.Crypto.Protocols.Scrypt.scrypt" exp s!"{out.map toHex}"
    else
      if out.isNone then pure none
      else
        mkFail "scrypt" (jStr tv "id")
          "CslibFrontier/Crypto/Protocols/Scrypt/ROMix.lean"
          "Cslib.Crypto.Protocols.Scrypt.scrypt" "none" s!"{out.map toHex}"

  stats := stats.push <| ← runSuite "blake2b" (jArr root "blake2b") fun tv => do
    let got := Protocols.Argon2.blake2b
      (jNat tv "outLen") (parseHex (jStr tv "key")) (parseHex (jStr tv "msg"))
    let exp := jStr tv "digest"
    if toHex got == exp then pure none
    else
      mkFail "blake2b" (jStr tv "id")
        "CslibFrontier/Crypto/Protocols/Argon2/BLAKE2b.lean"
        "Cslib.Crypto.Protocols.Argon2.blake2b" exp (toHex got)

  stats := stats.push <| ← runSuite "mgf1_sha256" (jArr root "mgf1_sha256") fun tv => do
    let got := (MGF1.mgf1SHA256 (parseHex (jStr tv "seed")) (jNat tv "maskLen")).toList
    let exp := jStr tv "mask"
    if toHex got == exp then pure none
    else
      mkFail "mgf1_sha256" (jStr tv "id")
        "CslibFrontier/Crypto/Primitives/Hash/MGF1.lean"
        "Cslib.Crypto.MGF1.mgf1SHA256" exp (toHex got)

  stats := stats.push <| ← runSuite "mgf1_sha512" (jArr root "mgf1_sha512") fun tv => do
    let got := (MGF1.mgf1SHA512 (parseHex (jStr tv "seed")) (jNat tv "maskLen")).toList
    let exp := jStr tv "mask"
    if toHex got == exp then pure none
    else
      mkFail "mgf1_sha512" (jStr tv "id")
        "CslibFrontier/Crypto/Primitives/Hash/MGF1.lean"
        "Cslib.Crypto.MGF1.mgf1SHA512" exp (toHex got)

  stats := stats.push <| ← runSuite "aes128" (jArr root "aes128") fun tv => do
    let kFB : FixedBytes 16 := arrToFB (parseHex (jStr tv "key")).toArray
    let pFB : FixedBytes 16 := arrToFB (parseHex (jStr tv "pt")).toArray
    let ct := (AES.aes128Encrypt kFB pFB).toList
    let rt := (AES.aes128Decrypt kFB (arrToFB ct.toArray)).toList
    let exp := jStr tv "ct"
    if toHex ct == exp && toHex rt == jStr tv "pt" then pure none
    else
      mkFail "aes128" (jStr tv "id")
        "CslibFrontier/Crypto/Primitives/BlockCipher/AES/Cipher.lean"
        "Cslib.Crypto.AES.aes128Encrypt" exp s!"ct={toHex ct} rt={toHex rt}"

  stats := stats.push <| ← runSuite "aes256" (jArr root "aes256") fun tv => do
    let kFB : FixedBytes 32 := arrToFB (parseHex (jStr tv "key")).toArray
    let pFB : FixedBytes 16 := arrToFB (parseHex (jStr tv "pt")).toArray
    let ct := (AES.aes256Encrypt kFB pFB).toList
    let rt := (AES.aes256Decrypt kFB (arrToFB ct.toArray)).toList
    let exp := jStr tv "ct"
    if toHex ct == exp && toHex rt == jStr tv "pt" then pure none
    else
      mkFail "aes256" (jStr tv "id")
        "CslibFrontier/Crypto/Primitives/BlockCipher/AES/Cipher.lean"
        "Cslib.Crypto.AES.aes256Encrypt" exp s!"ct={toHex ct} rt={toHex rt}"

  stats := stats.push <| ← runSuite "chacha20" (jArr root "chacha20") fun tv => do
    let kFB : FixedBytes 32 := arrToFB (parseHex (jStr tv "key")).toArray
    let nFB : FixedBytes 12 := arrToFB (parseHex (jStr tv "nonce")).toArray
    let ctr := jNat tv "counter"
    let got := ChaCha20.chacha20Encrypt kFB ctr nFB (parseHex (jStr tv "pt"))
    let exp := jStr tv "ct"
    if toHex got == exp then pure none
    else
      mkFail "chacha20" (jStr tv "id")
        "CslibFrontier/Crypto/Primitives/StreamCipher/ChaCha20.lean"
        "Cslib.Crypto.ChaCha20.chacha20Encrypt" exp (toHex got)

  stats := stats.push <| ← runSuite "poly1305" (jArr root "poly1305") fun tv => do
    let kFB : FixedBytes 32 := arrToFB (parseHex (jStr tv "key")).toArray
    let got := (Poly1305.poly1305Mac kFB (parseHex (jStr tv "msg"))).toList
    let exp := jStr tv "tag"
    if toHex got == exp then pure none
    else
      mkFail "poly1305" (jStr tv "id")
        "CslibFrontier/Crypto/Primitives/MAC/Poly1305.lean"
        "Cslib.Crypto.Poly1305.poly1305Mac" exp (toHex got)

  stats := stats.push <| ← runSuite "chacha20_poly1305" (jArr root "chacha20_poly1305") fun tv => do
    let kFB : FixedBytes 32 := arrToFB (parseHex (jStr tv "key")).toArray
    let nFB : FixedBytes 12 := arrToFB (parseHex (jStr tv "nonce")).toArray
    let aad := parseHex (jStr tv "aad")
    let pt := parseHex (jStr tv "pt")
    let s := ChaCha20Poly1305.chacha20Poly1305Seal kFB nFB aad pt
    let tagL := s.tag.toList
    let op := ChaCha20Poly1305.chacha20Poly1305Open kFB nFB aad
      ⟨s.ciphertext, arrToFB tagL.toArray⟩
    let expCt := jStr tv "ct"
    let expTag := jStr tv "tag"
    if toHex s.ciphertext == expCt && toHex tagL == expTag && op == some pt then pure none
    else
      mkFail "chacha20_poly1305" (jStr tv "id")
        "CslibFrontier/Crypto/Primitives/AEAD/ChaCha20Poly1305.lean"
        "Cslib.Crypto.ChaCha20Poly1305.chacha20Poly1305Seal"
        s!"{expCt}/{expTag}" s!"{toHex s.ciphertext}/{toHex tagL}"

  stats := stats.push <| ← runSuite "aes128_gcm_siv" (jArr root "aes128_gcm_siv") fun tv => do
    let kFB : FixedBytes 16 := arrToFB (parseHex (jStr tv "key")).toArray
    let nFB : FixedBytes 12 := arrToFB (parseHex (jStr tv "nonce")).toArray
    let aad := parseHex (jStr tv "aad")
    let pt := parseHex (jStr tv "pt")
    let (ak0, ek0) := Protocols.AEAD.Committing.gcmSivDeriveKeys128 AES.aes128Encrypt kFB nFB
    let akArr : Array Byte := Array.ofFn ak0
    let ekArr : Array Byte := Array.ofFn ek0
    let tiArr : Array Byte := Array.ofFn
      (Protocols.AEAD.Committing.gcmSivTagInput (arrToFB akArr) nFB aad pt)
    let tagArr : Array Byte := Array.ofFn (AES.aes128Encrypt (arrToFB ekArr) (arrToFB tiArr))
    let ct := Protocols.AEAD.Committing.gcmSivCtrEncrypt
      AES.aes128Encrypt (arrToFB ekArr) (arrToFB tagArr) pt
    let expCt := jStr tv "ct"
    let expTag := jStr tv "tag"
    if toHex ct == expCt && toHex tagArr.toList == expTag then pure none
    else
      mkFail "aes128_gcm_siv" (jStr tv "id")
        "CslibFrontier/Crypto/Protocols/AEAD/Committing/AESGCMSIV.lean"
        "Cslib.Crypto.Protocols.AEAD.Committing.aes128GcmSivCipher"
        s!"{expCt}/{expTag}" s!"{toHex ct}/{toHex tagArr.toList}"

  stats := stats.push <| ← runSuite "aes256_gcm_siv" (jArr root "aes256_gcm_siv") fun tv => do
    let kFB : FixedBytes 32 := arrToFB (parseHex (jStr tv "key")).toArray
    let nFB : FixedBytes 12 := arrToFB (parseHex (jStr tv "nonce")).toArray
    let aad := parseHex (jStr tv "aad")
    let pt := parseHex (jStr tv "pt")
    let (ak0, ek0) := Protocols.AEAD.Committing.gcmSivDeriveKeys256 AES.aes256Encrypt kFB nFB
    let akArr : Array Byte := Array.ofFn ak0
    let ekArr : Array Byte := Array.ofFn ek0
    let tiArr : Array Byte := Array.ofFn
      (Protocols.AEAD.Committing.gcmSivTagInput (arrToFB akArr) nFB aad pt)
    let tagArr : Array Byte := Array.ofFn (AES.aes256Encrypt (arrToFB ekArr) (arrToFB tiArr))
    let ct := Protocols.AEAD.Committing.gcmSivCtrEncrypt
      AES.aes256Encrypt (arrToFB ekArr) (arrToFB tagArr) pt
    let expCt := jStr tv "ct"
    let expTag := jStr tv "tag"
    if toHex ct == expCt && toHex tagArr.toList == expTag then pure none
    else
      mkFail "aes256_gcm_siv" (jStr tv "id")
        "CslibFrontier/Crypto/Protocols/AEAD/Committing/AESGCMSIV.lean"
        "Cslib.Crypto.Protocols.AEAD.Committing.aes256GcmSivCipher"
        s!"{expCt}/{expTag}" s!"{toHex ct}/{toHex tagArr.toList}"

  stats := stats.push <| ← runSuite "ed25519" (jArr root "ed25519") fun tv => do
    let sk := parseHex (jStr tv "sk")
    let msg := parseHex (jStr tv "msg")
    let pk := Ed25519.keygen sk
    let sig := Ed25519.sign sk msg
    let ok := Ed25519.verify pk msg sig
    let expPk := jStr tv "pk"
    let expSig := jStr tv "sig"
    if toHex pk == expPk && toHex sig == expSig && ok then pure none
    else
      mkFail "ed25519" (jStr tv "id")
        "CslibFrontier/Crypto/Primitives/Curves/Ed25519.lean"
        "Cslib.Crypto.Ed25519.sign"
        s!"pk={expPk} sig={expSig}" s!"pk={toHex pk} sig={toHex sig} ok={ok}"

  stats := stats.push <| ← runSuite "x25519" (jArr root "x25519") fun tv => do
    let aSk := parseHex (jStr tv "a_sk")
    let bSk := parseHex (jStr tv "b_sk")
    let aPk := Curve25519.x25519KeyGen aSk
    let bPk := Curve25519.x25519KeyGen bSk
    let ss1 := Curve25519.x25519 aSk bPk
    let ss2 := Curve25519.x25519 bSk aPk
    let ssMsb := Curve25519.x25519 aSk (parseHex (jStr tv "b_pk_msb"))
    let expA := jStr tv "a_pk"
    let expB := jStr tv "b_pk"
    let expS := jStr tv "shared"
    if toHex aPk == expA && toHex bPk == expB && toHex ss1 == expS &&
        ss1 == ss2 && ss1 == ssMsb then pure none
    else
      mkFail "x25519" (jStr tv "id")
        "CslibFrontier/Crypto/Primitives/Curves/Curve25519.lean"
        "Cslib.Crypto.Curve25519.x25519"
        expS s!"aPk={toHex aPk} ss1={toHex ss1} ssMsb={toHex ssMsb}"

  let outJson := Json.arr (stats.map SuiteStat.toJson)
  IO.FS.writeFile outPath (outJson.pretty ++ "\n")
  IO.println s!"Wrote {stats.size} differential fuzz suite reports to {outPath}"
