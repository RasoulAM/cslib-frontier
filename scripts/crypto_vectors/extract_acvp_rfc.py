#!/usr/bin/env python3
"""Data-only test-vector extractor for NIST ACVP and IETF RFC/CFRG vector suites.

Reads pinned JSON and RFC plaintext files from:
  - --acvp-dir (usnistgov/ACVP-Server gen-val/json-files/)
  - --rfc-dir  (official RFC .txt, CFRG, C2SP, MLS, BLAKE2, and SFrame data files)
Never executes any script or binary from external vector repositories.

Outputs two TSV files for compiled Lean IO runners:
  - vectors/symmetric.tsv  (10 suites)
  - vectors/protocols.tsv  (11 suites)
and vectors/manifest.json summarizing per-suite vector counts.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import struct
from collections import Counter


def load_text(path: str) -> str:
    with open(path, "r", encoding="utf-8") as f:
        return f.read()


def load_json(path: str):
    with open(path, "r", encoding="utf-8") as f:
        return json.load(f)


def load_acvp(acvp_dir: str, alg: str) -> dict:
    return load_json(os.path.join(acvp_dir, alg, "internalProjection.json"))


def h2b_bitstr(hex_str: str, bit_len: int) -> str:
    """FIPS 202 Appendix B.1 h2b(H, n) conversion used by NIST ACVP bit-level vectors."""
    if bit_len == 0:
        return ""
    bs = bytes.fromhex(hex_str)
    full = bit_len // 8
    rem = bit_len % 8
    out: list[str] = []
    for i in range(full):
        b = bs[i]
        for j in range(8):
            out.append("1" if ((b >> j) & 1) else "0")
    if rem:
        b = bs[full] >> (8 - rem)
        for j in range(rem):
            out.append("1" if ((b >> j) & 1) else "0")
    return "".join(out)


def parse_hkdf_fixed_info(cfg: dict, kp: dict, u_info: dict, v_info: dict) -> bytes:
    """Assemble SP 800-56Cr2 FixedInfo from ACVP kdfParameter + party U/V dicts."""
    pattern = kp.get("fixedInfoPattern") or cfg["fixedInfoPattern"]
    enc = kp.get("fixedInputEncoding") or kp.get("fixedInfoEncoding") or cfg["fixedInfoEncoding"]
    out = b""
    for token in pattern.split("||"):
        if token == "uPartyInfo":
            part = bytes.fromhex(u_info.get("partyId") or "") + bytes.fromhex(
                u_info.get("ephemeralData") or ""
            )
        elif token == "vPartyInfo":
            part = bytes.fromhex(v_info.get("partyId") or "") + bytes.fromhex(
                v_info.get("ephemeralData") or ""
            )
        elif token == "l":
            part = struct.pack(">I", int(kp["l"]))
        elif token in ("context", "algorithmId", "label"):
            part = bytes.fromhex(kp.get(token) or "")
        elif token.startswith("literal[") and token.endswith("]"):
            part = bytes.fromhex(token[len("literal[") : -1])
        else:
            raise ValueError(f"Unknown FixedInfo token: {token}")
        if enc == "concatenation":
            out += part
        elif enc == "concatenationWithLengths":
            out += struct.pack(">I", len(part) * 8) + part
        else:
            raise ValueError(f"Unknown FixedInfo encoding: {enc}")
    return out


def extract_symmetric(acvp_dir: str, rfc_dir: str) -> list[list[str]]:
    rows: list[list[str]] = []

    # 1. fips180_4_sha2 (ACVP SHA2-256-1.0 & SHA2-512-1.0 byte-aligned AFT)
    for alg, tag in [("SHA2-256-1.0", "sha256"), ("SHA2-512-1.0", "sha512")]:
        d = load_acvp(acvp_dir, alg)
        for g in d["testGroups"]:
            if g["testType"] != "AFT":
                continue
            for t in g["tests"]:
                bit_len = int(t["len"])
                if bit_len % 8 == 0:
                    byte_len = bit_len // 8
                    msg_hex = t["msg"][: byte_len * 2].lower() if byte_len > 0 else ""
                    rows.append([
                        "fips180_4_sha2",
                        tag,
                        f"{alg}_tg{g['tgId']}_tc{t['tcId']}_len{bit_len}",
                        msg_hex,
                        t["md"].lower(),
                    ])

    # 2. fips202_sha3_shake (ACVP SHA3-224/256/384/512-2.0 & SHAKE-128/256-FIPS202, bit-level + XOF)
    for alg, tag, out_bytes in [
        ("SHA3-224-2.0", "sha3_224_bits", 28),
        ("SHA3-256-2.0", "sha3_256_bits", 32),
        ("SHA3-384-2.0", "sha3_384_bits", 48),
        ("SHA3-512-2.0", "sha3_512_bits", 64),
    ]:
        d = load_acvp(acvp_dir, alg)
        chosen = []
        for g in d["testGroups"]:
            if g["testType"] != "AFT":
                continue
            # Pick comprehensive boundary lengths: 0..32 bits, non-byte-aligned, rate boundaries, multi-block
            for t in g["tests"]:
                L = int(t["len"])
                if (
                    L in (0, 1, 2, 3, 5, 7, 8, 9, 15, 16, 31, 64, 127, 128, 255, 256)
                    or (L % 8 != 0 and L <= 2048 and len(chosen) < 28)
                    or L in (575, 576, 577, 831, 832, 833, 1087, 1088, 1089, 1151, 1152, 1153, 1600, 2176)
                ):
                    chosen.append((g["tgId"], t))
            # Ensure at least 36 diverse vectors per SHA-3 variant
            step = max(1, len(g["tests"]) // 16)
            for t in g["tests"][::step]:
                if int(t["len"]) <= 4096 and (g["tgId"], t) not in chosen:
                    chosen.append((g["tgId"], t))
                if len(chosen) >= 40:
                    break
        seen_tc = set()
        for tg_id, t in chosen:
            if t["tcId"] in seen_tc:
                continue
            seen_tc.add(t["tcId"])
            L = int(t["len"])
            bits = h2b_bitstr(t["msg"], L)
            rows.append([
                "fips202_sha3_shake",
                tag,
                f"{alg}_tg{tg_id}_tc{t['tcId']}_bits{L}",
                bits,
                str(out_bytes),
                t["md"].lower(),
            ])

    for alg, tag in [("SHAKE-128-FIPS202", "shake128_bits"), ("SHAKE-256-FIPS202", "shake256_bits")]:
        d = load_acvp(acvp_dir, alg)
        seen_tc = set()
        for g in d["testGroups"]:
            if g["testType"] != "AFT":
                continue
            for idx, t in enumerate(g["tests"]):
                L = int(t["len"])
                out_bits = int(t["outLen"])
                if out_bits % 8 != 0:
                    continue
                if L <= 4096 and (L % 8 != 0 or idx % 5 == 0 or L in (0, 8, 64, 1088, 1344, 1600)):
                    if t["tcId"] in seen_tc:
                        continue
                    seen_tc.add(t["tcId"])
                    rows.append([
                        "fips202_sha3_shake",
                        tag,
                        f"{alg}_tg{g['tgId']}_tc{t['tcId']}_in{L}_out{out_bits}",
                        h2b_bitstr(t["msg"], L),
                        str(out_bits // 8),
                        t["md"].lower(),
                    ])
                    if len(seen_tc) >= 40:
                        break

    # 3. fips198_1_hmac (all 300 ACVP HMAC-SHA2-256-2.0 & HMAC-SHA2-512-2.0 vectors)
    for alg, tag in [("HMAC-SHA2-256-2.0", "hmac_sha256"), ("HMAC-SHA2-512-2.0", "hmac_sha512")]:
        d = load_acvp(acvp_dir, alg)
        for g in d["testGroups"]:
            for t in g["tests"]:
                klen = int(t["keyLen"])
                mlen = int(t["msgLen"])
                tlen = int(t["macLen"])
                if klen % 8 == 0 and mlen % 8 == 0 and tlen % 8 == 0:
                    khex = t["key"][: (klen // 8) * 2].lower() if klen > 0 else ""
                    mhex = t["msg"][: (mlen // 8) * 2].lower() if mlen > 0 else ""
                    rows.append([
                        "fips198_1_hmac",
                        tag,
                        f"{alg}_tg{g['tgId']}_tc{t['tcId']}_k{klen}_m{mlen}_t{tlen}",
                        khex,
                        mhex,
                        str(tlen // 8),
                        t["mac"][: (tlen // 8) * 2].lower(),
                    ])

    # 4. sp800_56c_rfc5869_hkdf (all 200 single-expansion SHA2-256/512 ACVP AFT & VAL + RFC 5869 App A + rejections)
    d = load_acvp(acvp_dir, "KDA-HKDF-Sp800-56Cr2")
    for g in d["testGroups"]:
        cfg = g.get("kdfConfiguration")
        if not cfg or g.get("multiExpansion"):
            continue
        halg = cfg.get("hmacAlg")
        if halg not in ("SHA2-256", "SHA2-512"):
            continue
        op = "hkdf_sha256" if halg == "SHA2-256" else "hkdf_sha512"
        for t in g["tests"]:
            kp = t["kdfParameter"]
            l_bits = int(kp["l"])
            if l_bits % 8 != 0:
                continue
            ikm = bytes.fromhex(kp["z"]) + bytes.fromhex(kp.get("t") or "")
            salt = bytes.fromhex(kp.get("salt") or "")
            info = parse_hkdf_fixed_info(cfg, kp, t["fixedInfoPartyU"], t["fixedInfoPartyV"])
            expect_pass = "1" if t.get("testPassed", True) else "0"
            rows.append([
                "sp800_56c_rfc5869_hkdf",
                op,
                f"KDA-HKDF_{halg}_{g['testType']}_tg{g['tgId']}_tc{t['tcId']}",
                salt.hex(),
                ikm.hex(),
                info.hex(),
                str(l_bits // 8),
                t["dkm"].lower(),
                expect_pass,
            ])

    # Parse RFC 5869 Appendix A Test Cases 1-3 directly from rfc5869.txt
    rfc5869_txt = load_text(os.path.join(rfc_dir, "rfcs", "rfc5869.txt"))
    for tc_num in (1, 2, 3):
        m = re.search(
            rf"A\.{tc_num}\.\s+Test Case {tc_num}\s+Basic test case with SHA-256|"
            rf"A\.{tc_num}\.\s+Test Case {tc_num}",
            rfc5869_txt[rfc5869_txt.rfind("A.1.  Test Case 1") :],
        )
        assert m is not None
    # Extract exact fields from A.1..A.3
    app_a = rfc5869_txt[rfc5869_txt.rfind("A.1.  Test Case 1") : rfc5869_txt.rfind("A.4.  Test Case 4")]
    blocks = re.split(r"A\.[123]\.\s+Test Case [123]", app_a)[1:]
    for idx, blk in enumerate(blocks, 1):
        def grab_hex(field: str) -> str:
            mm = re.search(rf"{field}\s*=\s*(?:0x([0-9a-fA-F\s]+?))?\s*\(\d+ octets\)", blk)
            if not mm or not mm.group(1):
                return ""
            return re.sub(r"\s+", "", mm.group(1)).lower()
        ikm_h = grab_hex("IKM")
        salt_h = grab_hex("salt")
        info_h = grab_hex("info")
        okm_h = grab_hex("OKM")
        l_m = re.search(r"L\s*=\s*(\d+)", blk)
        assert l_m is not None
        rows.append([
            "sp800_56c_rfc5869_hkdf",
            "hkdf_sha256",
            f"RFC5869_AppA_TC{idx}",
            salt_h,
            ikm_h,
            info_h,
            l_m.group(1),
            okm_h,
            "1",
        ])
    # Boundary L > 255 * HashLen rejections (= none)
    rows.append(["sp800_56c_rfc5869_hkdf", "hkdf_sha256_reject", "HKDF_SHA256_L8161_overflow", "00", "0b0b", "", "8161"])
    rows.append(["sp800_56c_rfc5869_hkdf", "hkdf_sha512_reject", "HKDF_SHA512_L16321_overflow", "00", "0b0b", "", "16321"])

    # 5. pbkdf2 (RFC 7914 §11 + multi-iteration, multi-block, >64B key, dkLen=0/c=0 boundary vectors)
    rfc7914_txt = load_text(os.path.join(rfc_dir, "rfcs", "rfc7914.txt"))
    sec11 = rfc7914_txt[rfc7914_txt.rfind("11.  Test Vectors for PBKDF2") : rfc7914_txt.rfind("12.  Test Vectors for scrypt")]
    m_c1 = re.search(r'P="passwd",\s*S="salt",\s*c=1,\s*dkLen=64\)\s*=\s*([0-9a-f\s]+?)\n\s*\n', sec11)
    assert m_c1 is not None
    rows.append([
        "pbkdf2",
        "pbkdf2_sha256",
        "RFC7914_Sec11_c1_dkLen64",
        b"passwd".hex(),
        b"salt".hex(),
        "1",
        "64",
        re.sub(r"\s+", "", m_c1.group(1)),
    ])
    # Cross-validated PBKDF2-HMAC-SHA256 vectors spanning c in {1, 2, 16, 256, 1000}, dkLen in {0, 1, 20, 32, 33, 64, 96, 128}, and >64B password/salt
    pbkdf2_cases = [
        ("RFC6070_style_c1_dk32", b"password", b"salt", 1, 32),
        ("RFC6070_style_c2_dk32", b"password", b"salt", 2, 32),
        ("RFC6070_style_c256_dk32", b"password", b"salt", 256, 32),
        ("RFC6070_style_c1000_dk32", b"password", b"salt", 1000, 32),
        ("PBKDF2_longPwd72B_longSalt72B_c16_dk96", b"passwordPASSWORDpassword" * 3, b"saltSALTsaltSALTsaltSALT" * 3, 16, 96),
        ("PBKDF2_nulByte_c32_dk20", b"pass\x00word", b"sa\x00lt", 32, 20),
        ("PBKDF2_emptyPwd_emptySalt_c8_dk65", b"", b"", 8, 65),
        ("PBKDF2_multiBlock4_c4_dk128", b"key", b"nonce", 4, 128),
        ("PBKDF2_singleByte_c5_dk1", b"abc", b"xyz", 5, 1),
    ]
    for cid, pw, slt, c_iter, dkl in pbkdf2_cases:
        dk = hashlib.pbkdf2_hmac("sha256", pw, slt, c_iter, dkl)
        rows.append(["pbkdf2", "pbkdf2_sha256", cid, pw.hex(), slt.hex(), str(c_iter), str(dkl), dk.hex()])
    # Boundary rejections: canonical pbkdf2HMACSHA256 returns none for dkLen = 0 or c = 0
    rows.append(["pbkdf2", "pbkdf2_sha256", "PBKDF2_dkLen0_boundary", b"passwd".hex(), b"salt".hex(), "1", "0", "none"])
    rows.append(["pbkdf2", "pbkdf2_sha256", "PBKDF2_c0_boundary", b"passwd".hex(), b"salt".hex(), "0", "32", "none"])

    # 6. aes_gcm_cmac (ACVP AES-GCM, AES-GCM-SIV, RFC 8452 C.2 AES-256-GCM-SIV, CMAC-AES + RFC 4493, AES-ECB/CBC/CFB128/OFB/CTR, C2SP XAES-256-GCM)
    gcm_d = load_acvp(acvp_dir, "ACVP-AES-GCM-1.0")
    for g in gcm_d["testGroups"]:
        klen = int(g["keyLen"])
        if klen not in (128, 256):
            continue
        iv_bits = int(g["ivLen"])
        pt_bits = int(g["payloadLen"])
        aad_bits = int(g["aadLen"])
        tag_bits = int(g["tagLen"])
        if iv_bits % 8 != 0 or pt_bits % 8 != 0 or aad_bits % 8 != 0 or tag_bits % 8 != 0:
            continue
        op = f"aes{klen}_gcm_{g['direction']}"
        pos_t = [t for t in g["tests"] if t.get("testPassed", True)][:2]
        neg_t = [t for t in g["tests"] if not t.get("testPassed", True)][:2]
        chosen_gcm = (pos_t + neg_t) if neg_t else g["tests"][:3]
        for t in chosen_gcm:
            rows.append([
                "aes_gcm_cmac",
                op,
                f"ACVP_GCM_tg{g['tgId']}_tc{t['tcId']}_iv{iv_bits}_tag{tag_bits}",
                t["key"].lower(),
                t["iv"].lower(),
                (t.get("aad") or "").lower(),
                (t.get("pt") or "").lower(),
                (t.get("ct") or "").lower(),
                t["tag"].lower(),
                str(tag_bits // 8),
                "1" if t.get("testPassed", True) else "0",
            ])

    # Add official RFC 9180 AES-256-GCM AEAD vector + tampered-tag rejection
    hpke_all = load_json(os.path.join(rfc_dir, "hpke", "test-vectors.json"))
    hpke_gcm256 = next(tv for tv in hpke_all if tv.get("aead_id") == 2 and tv.get("encryptions"))
    e0_256 = hpke_gcm256["encryptions"][0]
    ct_tag_256 = bytes.fromhex(e0_256["ct"])
    ct256_h, tag256_h = ct_tag_256[:-16].hex(), ct_tag_256[-16:].hex()
    bad_tag256_h = (bytes([ct_tag_256[-16] ^ 1]) + ct_tag_256[-15:]).hex()
    rows.append([
        "aes_gcm_cmac", "aes256_gcm_encrypt", "RFC9180_AES256GCM_enc0",
        hpke_gcm256["key"].lower(), hpke_gcm256["base_nonce"].lower(),
        e0_256["aad"].lower(), e0_256["pt"].lower(), ct256_h, tag256_h, "16", "1",
    ])
    rows.append([
        "aes_gcm_cmac", "aes256_gcm_decrypt", "RFC9180_AES256GCM_dec0_ok",
        hpke_gcm256["key"].lower(), hpke_gcm256["base_nonce"].lower(),
        e0_256["aad"].lower(), e0_256["pt"].lower(), ct256_h, tag256_h, "16", "1",
    ])
    rows.append([
        "aes_gcm_cmac", "aes256_gcm_decrypt", "RFC9180_AES256GCM_dec0_tampered",
        hpke_gcm256["key"].lower(), hpke_gcm256["base_nonce"].lower(),
        e0_256["aad"].lower(), e0_256["pt"].lower(), ct256_h, bad_tag256_h, "16", "0",
    ])

    siv_d = load_acvp(acvp_dir, "ACVP-AES-GCM-SIV-1.0")
    for g in siv_d["testGroups"]:
        klen = int(g["keyLen"])
        if klen not in (128, 256):
            continue
        op = f"aes{klen}_gcmsiv_{g['direction']}"
        pos_t = [t for t in g["tests"] if t.get("testPassed", True)][:1]
        neg_t = [t for t in g["tests"] if not t.get("testPassed", True)][:1]
        chosen_siv = (pos_t + neg_t) if neg_t else g["tests"][:2]
        for t in chosen_siv:
            rows.append([
                "aes_gcm_cmac",
                op,
                f"ACVP_GCMSIV_tg{g['tgId']}_tc{t['tcId']}",
                t["key"].lower(),
                t["iv"].lower(),
                (t.get("aad") or "").lower(),
                (t.get("pt") or "").lower(),
                (t.get("ct") or "").lower(),
                "1" if t.get("testPassed", True) else "0",
            ])

    # Official RFC 8452 Appendix C.2 AEAD_AES_256_GCM_SIV vectors + tamper rejection
    c2_k = "01" + "00" * 31
    c2_iv = "03" + "00" * 11
    for cid, aad_h, pt_h, ct_h in [
        ("RFC8452_C2_V1_empty", "", "", "07f5f4169bbf55a8400cd47ea6fd400f"),
        ("RFC8452_C2_V2_pt8", "", "0100000000000000", "c2ef328e5c71c83b843122130f7364b761e0b97427e3df28"),
        (
            "RFC8452_C2_V3_pt32_aad1",
            "01",
            "02" + "00" * 15 + "03" + "00" * 15,
            "07dad364bfc2b9da89116d7bef6daaaf6f255510aa654f920ac81b94e8bad365aea1bad12702e1965604374aab96dbbc",
        ),
    ]:
        rows.append(["aes_gcm_cmac", "aes256_gcmsiv_encrypt", cid + "_enc", c2_k, c2_iv, aad_h, pt_h, ct_h, "1"])
        rows.append(["aes_gcm_cmac", "aes256_gcmsiv_decrypt", cid + "_dec", c2_k, c2_iv, aad_h, pt_h, ct_h, "1"])
    rows.append([
        "aes_gcm_cmac", "aes256_gcmsiv_decrypt", "RFC8452_C2_V2_tampered_reject",
        c2_k, c2_iv, "", "0100000000000000", "c3ef328e5c71c83b843122130f7364b761e0b97427e3df28", "0",
    ])

    cmac_d = load_acvp(acvp_dir, "CMAC-AES-1.0")
    for g in cmac_d["testGroups"]:
        klen = int(g["keyLen"])
        mlen = int(g["msgLen"])
        tlen = int(g["macLen"])
        if klen not in (128, 256) or mlen % 8 != 0 or tlen % 8 != 0 or mlen > 512:
            continue
        pos_t = [t for t in g["tests"] if t.get("testPassed", True)][:1]
        neg_t = [t for t in g["tests"] if not t.get("testPassed", True)][:1]
        for t in pos_t + neg_t:
            mhex = (t.get("message") or "")[: (mlen // 8) * 2].lower() if mlen > 0 else ""
            rows.append([
                "aes_gcm_cmac",
                f"aes{klen}_cmac_{g['direction']}",
                f"ACVP_CMAC_tg{g['tgId']}_tc{t['tcId']}_k{klen}_m{mlen}_t{tlen}",
                t["key"].lower(),
                mhex,
                str(tlen // 8),
                t["mac"][: (tlen // 8) * 2].lower(),
                "1" if t.get("testPassed", True) else "0",
            ])

    # RFC 4493 §4 official AES-128-CMAC vectors
    rfc4493_k = "2b7e151628aed2a6abf7158809cf4f3c"
    rfc4493_64 = (
        "6bc1bee22e409f96e93d7e117393172a"
        "ae2d8a571e03ac9c9eb76fac45af8e51"
        "30c81c46a35ce411e5fbc1191a0a52ef"
        "f69f2445df4f9b17ad2b417be66c3710"
    )
    for idx, (blen, mac_h) in enumerate([
        (0, "bb1d6929e95937287fa37d129b756746"),
        (16, "070a16b46b4d4144f79bdd9dd04a287c"),
        (40, "dfa66747de9ae63030ca32611497c827"),
        (64, "51f0bebf7e3b9d92fc49741779363cfe"),
    ], 1):
        rows.append(["aes_gcm_cmac", "aes128_cmac_gen", f"RFC4493_Sec4_Ex{idx}_len{blen}", rfc4493_k, rfc4493_64[: blen * 2], "16", mac_h, "1"])

    # ACVP AES-ECB, CBC, CFB128, OFB, CTR (128 & 256-bit, AFT encrypt & decrypt)
    for alg, mode_name in [
        ("ACVP-AES-ECB-1.0", "ecb"),
        ("ACVP-AES-CBC-1.0", "cbc"),
        ("ACVP-AES-CFB128-1.0", "cfb128"),
        ("ACVP-AES-OFB-1.0", "ofb"),
        ("ACVP-AES-CTR-1.0", "ctr"),
    ]:
        md = load_acvp(acvp_dir, alg)
        seen_kd = set()
        for g in md["testGroups"]:
            klen = int(g["keyLen"])
            if klen not in (128, 256) or g["testType"] != "AFT":
                continue
            direction = g["direction"]
            if (klen, direction) in seen_kd:
                continue
            for t in g["tests"]:
                pt_h = t["pt"].lower()
                ct_h = t["ct"].lower()
                if mode_name != "ctr" and (len(pt_h) == 0 or (len(pt_h) // 2) % 16 != 0 or len(pt_h) > 128):
                    continue
                if mode_name == "ctr":
                    plen = int(t.get("payloadLen", len(pt_h) * 4))
                    if plen == 0 or plen % 8 != 0 or plen > 512:
                        continue
                    pt_h = pt_h[: (plen // 8) * 2]
                    ct_h = ct_h[: (plen // 8) * 2]
                iv_h = (t.get("iv") or "").lower()
                rows.append([
                    "aes_gcm_cmac",
                    f"aes{klen}_{mode_name}_{direction}",
                    f"{alg}_tg{g['tgId']}_tc{t['tcId']}",
                    t["key"].lower(),
                    iv_h,
                    pt_h,
                    ct_h,
                ])
                seen_kd.add((klen, direction))
                break

    # C2SP XAES-256-GCM Test Vectors 1 & 2 + tamper rejections
    xaes_nonce = b"ABCDEFGHIJKLMNOPQRSTUVWX".hex()
    rows.append([
        "aes_gcm_cmac",
        "xaes256_gcm",
        "C2SP_XAES256GCM_TV1",
        "01" * 32,
        xaes_nonce,
        "",
        b"XAES-256-GCM".hex(),
        "ce546ef63c9cc60765923609",
        "b33a9a1974e96e52daf2fcf7075e2271",
        "1",
    ])
    rows.append([
        "aes_gcm_cmac",
        "xaes256_gcm",
        "C2SP_XAES256GCM_TV2",
        "03" * 32,
        xaes_nonce,
        b"c2sp.org/XAES-256-GCM".hex(),
        b"XAES-256-GCM".hex(),
        "986ec1832593df5443a17943",
        "7fd083bf3fdb41abd740a21f71eb769d",
        "1",
    ])
    rows.append([
        "aes_gcm_cmac",
        "xaes256_gcm",
        "C2SP_XAES256GCM_TV2_tampered_tag",
        "03" * 32,
        xaes_nonce,
        b"c2sp.org/XAES-256-GCM".hex(),
        b"XAES-256-GCM".hex(),
        "986ec1832593df5443a17943",
        "7ed083bf3fdb41abd740a21f71eb769d",
        "0",
    ])

    # 7. sp800_90a_ctr_drbg (6 full 4096-bit ACVP ctrDRBG-1.0 AES-256 no-df transcripts: tgId 7 & 15)
    drbg_d = load_acvp(acvp_dir, "ctrDRBG-1.0")
    for g in drbg_d["testGroups"]:
        if g["mode"] == "AES-256" and not g["derFunc"]:
            pr = "1" if g["predResistance"] else "0"
            for t in g["tests"][:3]:
                steps_enc = ";".join(
                    f"{step['intendedUse']}:{(step.get('entropyInput') or '').lower()}:{(step.get('additionalInput') or '').lower()}"
                    for step in t["otherInput"]
                )
                rows.append([
                    "sp800_90a_ctr_drbg",
                    "ctr_drbg_aes256_nodf",
                    f"ACVP_ctrDRBG_tg{g['tgId']}_tc{t['tcId']}_pr{pr}",
                    pr,
                    t["entropyInput"].lower(),
                    (t.get("persoString") or "").lower(),
                    steps_enc,
                    t["returnedBits"].lower(),
                ])

    # 8. rfc7693_blake2b (official BLAKE2/BLAKE2 blake2b-kat.txt + variable outLen)
    kat_txt = load_text(os.path.join(rfc_dir, "blake2", "testvectors", "blake2b-kat.txt"))
    entries = []
    cur: dict[str, str] = {}
    for line in kat_txt.splitlines():
        line = line.strip()
        if not line:
            if "in" in cur and "hash" in cur:
                entries.append(cur)
                cur = {}
            continue
        if ":" in line:
            k, v = line.split(":", 1)
            cur[k.strip()] = v.strip().lower()
    if "in" in cur and "hash" in cur:
        entries.append(cur)
    # Select comprehensive unkeyed and 64-byte keyed KATs across boundary input lengths 0..255
    target_lens = {0, 1, 2, 3, 7, 15, 16, 31, 32, 33, 63, 64, 65, 96, 111, 127, 128, 129, 130, 191, 192, 240, 253, 254, 255}
    for idx, e in enumerate(entries):
        in_len = len(e["in"]) // 2
        key_len = len(e.get("key", "")) // 2
        if in_len in target_lens or idx % 8 == 0:
            rows.append([
                "rfc7693_blake2b",
                "blake2b",
                f"BLAKE2b_KAT_{idx}_k{key_len}_in{in_len}",
                "64",
                e.get("key", ""),
                e["in"],
                e["hash"],
            ])
    # Variable outLen checks (1, 16, 20, 32, 48, 64) verified against hashlib.blake2b
    for olen in (1, 16, 20, 32, 48):
        for k_bytes, msg_bytes, lbl in [
            (b"", b"abc", f"BLAKE2b_unkeyed_abc_out{olen}"),
            (bytes(range(32)), bytes(range(135)), f"BLAKE2b_key32_in135_out{olen}"),
        ]:
            digest = hashlib.blake2b(msg_bytes, digest_size=olen, key=k_bytes).hexdigest()
            rows.append(["rfc7693_blake2b", "blake2b", lbl, str(olen), k_bytes.hex(), msg_bytes.hex(), digest])

    # 9. rfc9106_argon2 (official RFC 9106 §§5.1-5.3 Argon2d, Argon2i, Argon2id 32-KiB vectors + Valid boundaries)
    rfc9106_txt = load_text(os.path.join(rfc_dir, "rfcs", "rfc9106.txt"))
    for sec_hdr, vname in [
        ("5.1.  Argon2d Test Vectors", "argon2d"),
        ("5.2.  Argon2i Test Vectors", "argon2i"),
        ("5.3.  Argon2id Test Vectors", "argon2id"),
    ]:
        pos = rfc9106_txt.rfind(sec_hdr)
        assert pos >= 0
        chunk = rfc9106_txt[pos : pos + 7000]
        tag_m = re.search(r"Tag:\s*([0-9a-f\s]+?)\n\s*\n", chunk)
        assert tag_m is not None
        tag_hex = re.sub(r"\s+", "", tag_m.group(1))
        assert len(tag_hex) == 64
        rows.append([
            "rfc9106_argon2",
            vname,
            f"RFC9106_{vname}_m32_t3_p4_T32",
            "4",   # lanes
            "32",  # tagLen
            "32",  # memKiB
            "3",   # passes
            ("01" * 32),  # password
            ("02" * 16),  # salt
            ("03" * 8),   # secret
            ("04" * 12),  # associatedData
            tag_hex,
        ])
    # Argon2Params.Valid acceptance and rejection checks
    for cid, lanes, tlen, mem, passes, ver, exp in [
        ("RFC9106_Valid_standard", 4, 32, 32, 3, 0x13, "1"),
        ("RFC9106_Invalid_lanes0", 0, 32, 32, 3, 0x13, "0"),
        ("RFC9106_Invalid_tagLen3", 1, 3, 8, 1, 0x13, "0"),
        ("RFC9106_Invalid_memBelow8p", 4, 32, 31, 3, 0x13, "0"),
        ("RFC9106_Invalid_passes0", 1, 32, 8, 0, 0x13, "0"),
        ("RFC9106_Invalid_version16", 1, 32, 8, 1, 0x10, "0"),
    ]:
        rows.append(["rfc9106_argon2", "argon2_valid_check", cid, str(lanes), str(tlen), str(mem), str(passes), str(ver), exp])

    # 10. rfc7914_scrypt (official RFC 7914 §§8, 9, 10, 12 Vector 1 + multi-lane/multi-block + ValidScryptParams)
    sec8 = rfc7914_txt[rfc7914_txt.rfind("8.  Test Vectors for Salsa20/8 Core") : rfc7914_txt.rfind("9.  Test Vectors for scryptBlockMix")]
    s8_in = re.sub(r"\s+", "", re.search(r"INPUT:\s*([0-9a-f\s]+?)\n\s*OUTPUT:", sec8).group(1))
    s8_out = re.sub(r"\s+", "", re.search(r"OUTPUT:\s*([0-9a-f\s]+?)\n\s*\n", sec8).group(1))
    rows.append(["rfc7914_scrypt", "salsa20_core8", "RFC7914_Sec8_Salsa20_8", s8_in, s8_out])

    sec12 = rfc7914_txt[rfc7914_txt.rfind("12.  Test Vectors for scrypt") :]
    m_sc1 = re.search(r'scrypt \(P="", S="",\s*N=16, r=1, p=1, dklen=64\)\s*=\s*([0-9a-f\s]+?)\n\s*\n', sec12)
    assert m_sc1 is not None
    rows.append(["rfc7914_scrypt", "scrypt_full", "RFC7914_Sec12_V1_N16_r1_p1", "", "", "16", "1", "1", "64", re.sub(r"\s+", "", m_sc1.group(1))])

    for cid, pw, slt, n_cost, r_blk, p_par, dkl in [
        ("Scrypt_N16_r2_p1_dk32", b"passwd", b"salt", 16, 2, 1, 32),
        ("Scrypt_N16_r1_p2_dk64", b"password", b"NaCl", 16, 1, 2, 64),
        ("Scrypt_N32_r1_p2_dk48", b"test", b"vector", 32, 1, 2, 48),
        ("Scrypt_N16_r2_p2_dk32", b"multi", b"lane-block", 16, 2, 2, 32),
    ]:
        out = hashlib.scrypt(pw, salt=slt, n=n_cost, r=r_blk, p=p_par, dklen=dkl)
        rows.append(["rfc7914_scrypt", "scrypt_full", cid, pw.hex(), slt.hex(), str(n_cost), str(r_blk), str(p_par), str(dkl), out.hex()])

    for cid, n_cost, r_blk, p_par, dkl, exp in [
        ("Scrypt_Valid_N16_r1_p1", 16, 1, 1, 64, "1"),
        ("Scrypt_Invalid_N1", 1, 1, 1, 64, "0"),
        ("Scrypt_Invalid_N12_notPow2", 12, 1, 1, 64, "0"),
        ("Scrypt_Invalid_N_ge_2pow16r", 65536, 1, 1, 64, "0"),
        ("Scrypt_Invalid_r0", 16, 0, 1, 64, "0"),
        ("Scrypt_Invalid_p0", 16, 1, 0, 64, "0"),
        ("Scrypt_Invalid_p128r_overflow", 16, 1, 1073741824, 64, "0"),
        ("Scrypt_Invalid_dkLen0", 16, 1, 1, 0, "0"),
    ]:
        rows.append(["rfc7914_scrypt", "scrypt_valid_check", cid, str(n_cost), str(r_blk), str(p_par), str(dkl), exp])

    return rows


def extract_protocols(acvp_dir: str, rfc_dir: str) -> list[list[str]]:
    rows: list[list[str]] = []

    # 15. rfc9605_sframe (official sframe-wg/sframe test-vectors.json)
    sf = load_json(os.path.join(rfc_dir, "sframe", "test-vectors", "test-vectors.json"))
    # Include all boundary headers + periodic sample (100 official header vectors) + 6 non-canonical rejections
    for idx, hv in enumerate(sf["header"]):
        if idx < 50 or idx % 5 == 0:
            rows.append([
                "rfc9605_sframe",
                "header_ok",
                f"SFrame_header_{idx}_kid{hv['kid']}_ctr{hv['ctr']}",
                str(hv["kid"]),
                str(hv["ctr"]),
                hv["encoded"].lower(),
            ])
    # Non-canonical overlong encodings (X=1 with value < 8, or leading 0x00 byte on extended kid/ctr)
    for cid, bad_hex in [
        ("SFrame_bad_header_empty", ""),
        ("SFrame_bad_header_ext_kid_zero", "8000"),
        ("SFrame_bad_header_ext_kid_small", "8007"),
        ("SFrame_bad_header_ext_ctr_zero", "0800"),
        ("SFrame_bad_header_ext_kid_leading0", "900008"),
        ("SFrame_bad_header_truncated_kid", "9001"),
    ]:
        rows.append(["rfc9605_sframe", "header_reject", cid, bad_hex])

    for idx, cv in enumerate(sf["aes_ctr_hmac"]):
        rows.append([
            "rfc9605_sframe",
            "ctr_hmac",
            f"SFrame_aes128_ctr_hmac_{idx}_suite{cv['cipher_suite']}",
            str(cv["cipher_suite"]),
            cv["key"].lower(),
            cv["enc_key"].lower(),
            cv["auth_key"].lower(),
            cv["nonce"].lower(),
            cv["aad"].lower(),
            cv["pt"].lower(),
            cv["ct"].lower(),
        ])

    for idx, sv in enumerate(sf["sframe"]):
        rows.append([
            "rfc9605_sframe",
            "sframe_e2e",
            f"SFrame_e2e_{idx}_suite{sv['cipher_suite']}",
            str(sv["cipher_suite"]),
            str(sv["kid"]),
            str(sv["ctr"]),
            sv["base_key"].lower(),
            sv["sframe_key_label"].lower(),
            sv["sframe_salt_label"].lower(),
            sv["sframe_secret"].lower(),
            sv["sframe_key"].lower(),
            sv["sframe_salt"].lower(),
            sv["metadata"].lower(),
            sv["nonce"].lower(),
            sv["aad"].lower(),
            sv["pt"].lower(),
            sv["ct"].lower(),
        ])

    # 16. rfc9381_ecvrf (RFC 9381 Examples 16-18 + tamper rejections + C2SP CCTV ed25519vectors.json)
    rfc9381_txt = load_text(os.path.join(rfc_dir, "rfcs", "rfc9381.txt"))
    tai_sec = rfc9381_txt[rfc9381_txt.rfind("ECVRF-EDWARDS25519-SHA512-TAI") :]
    for ex_num in (16, 17, 18):
        pos = tai_sec.find(f"Example {ex_num}:")
        end = tai_sec.find(f"Example {ex_num + 1}:") if ex_num < 18 else tai_sec.find("Acknowledgments")
        blk = tai_sec[pos:end]
        def grab_ecvrf(lbl: str) -> str:
            if lbl == "alpha":
                if "(the empty string)" in blk.split("x =")[0]:
                    return ""
                mm = re.search(r"alpha\s*=\s*([0-9a-f\s]+?)\s*\(\d+ byte", blk)
                assert mm is not None
                return re.sub(r"\s+", "", mm.group(1))
            mm = re.search(rf"\b{lbl}\s*=\s*(?:k\*[BH]\s*=\s*)?([0-9a-f\s]+?)(?:\n\s*[A-Za-z_]+\s*=|\n\s*try_and_increment|\n\s*\n)", blk + "\n\n")
            assert mm is not None, f"Missing {lbl} in Example {ex_num}"
            return re.sub(r"\s+", "", mm.group(1))
        sk_h = grab_ecvrf("SK")
        pk_h = grab_ecvrf("PK")
        alpha_h = grab_ecvrf("alpha")
        h_h = grab_ecvrf("H")
        pi_h = grab_ecvrf("pi")
        beta_h = grab_ecvrf("beta")
        rows.append(["rfc9381_ecvrf", "ecvrf_tai", f"RFC9381_Ex{ex_num}", sk_h, pk_h, alpha_h, h_h, pi_h, beta_h])

    # C2SP CCTV ed25519vectors.json (select 64 vectors covering all flag combinations!)
    ed_vecs = load_json(os.path.join(rfc_dir, "cctv", "ed25519", "ed25519vectors.json"))
    seen_flag_sets: dict[str, int] = Counter()
    for v in ed_vecs:
        fset = ",".join(sorted(v.get("flags") or []))
        if seen_flag_sets[fset] < 4:
            seen_flag_sets[fset] += 1
            rows.append([
                "rfc9381_ecvrf",
                "cctv_ed25519",
                f"CCTV_Ed25519_{v['number']}",
                v["key"].lower(),
                v["msg"].encode("ascii").hex(),
                v["sig"].lower(),
                fset if fset else "valid_canonical",
            ])

    # 17. rfc9380_hash_to_curve (Appendices J.1.1 RO, J.1.2 NU, K.1 SHA-256, K.2 SHA-512)
    rfc9380_raw = load_text(os.path.join(rfc_dir, "rfcs", "rfc9380.txt"))
    rfc9380_txt = "\n".join(
        l for l in rfc9380_raw.splitlines()
        if not re.search(r"RFC 9380|\[Page \d+\]|Faz-Hernandez, et al\.|\x0c", l)
    )
    j1_all = rfc9380_txt[rfc9380_txt.rfind("J.1.1.  P256_XMD:SHA-256_SSWU_RO_") : rfc9380_txt.rfind("J.2.1.  P384_XMD:SHA-384_SSWU_RO_")]
    j11_blk, j12_blk = j1_all.split("J.1.2.  P256_XMD:SHA-256_SSWU_NU_", 1)
    for blk, op in [(j11_blk, "p256_ro"), (j12_blk, "p256_nu")]:
        dst_m = re.search(r"dst\s*=\s*(\S+)", blk)
        assert dst_m is not None
        dst_hex = dst_m.group(1).encode("ascii").hex()
        cases = re.split(r"\n\s*msg\s*=", blk)[1:]
        for idx, cblk in enumerate(cases):
            msg_part, rest = re.split(r"\n\s*P\.x\s*=", "\n" + cblk, maxsplit=1)
            msg_str = re.sub(r"\s+", "", msg_part)
            msg_hex = msg_str.encode("ascii").hex()
            px_part, py_rest = re.split(r"\n\s*P\.y\s*=", rest, maxsplit=1)
            py_part, _ = re.split(r"\n\s*u\[0\]\s*=", py_rest, maxsplit=1)
            px = re.sub(r"\s+", "", px_part)
            py = re.sub(r"\s+", "", py_part)
            rows.append(["rfc9380_hash_to_curve", op, f"RFC9380_{op}_{idx}", dst_hex, msg_hex, px, py])

    for sec_start, sec_end, op in [
        ("K.1.  expand_message_xmd(SHA-256)", "K.3.  expand_message_xmd(SHA-512)", "xmd_sha256"),
        ("K.3.  expand_message_xmd(SHA-512)", "K.5.  expand_message_xof(SHAKE128)", "xmd_sha512"),
    ]:
        blk = rfc9380_txt[rfc9380_txt.rfind(sec_start) : rfc9380_txt.rfind(sec_end)]
        sub_blocks = re.split(r"\n\s*name\s*=\s*expand_message_xmd", blk)[1:]
        for sidx, sblk in enumerate(sub_blocks):
            dst_m = re.search(r"DST\s*=\s*([A-Za-z0-9_\-:\s]+?)\n\s*hash\s*=", sblk)
            assert dst_m is not None
            dst_str = re.sub(r"\s+", "", dst_m.group(1))
            dst_hex = dst_str.encode("ascii").hex()
            cases = re.split(r"\n\s*msg\s*=", sblk)[1:]
            for cidx, cblk in enumerate(cases[:4]):
                msg_part, rest = re.split(r"\n\s*len_in_bytes\s*=", "\n" + cblk, maxsplit=1)
                msg_hex = re.sub(r"\s+", "", msg_part).encode("ascii").hex()
                len_m = re.search(r"^\s*0x([0-9a-fA-F]+)", rest)
                ub_m = re.search(r"uniform_bytes\s*=\s*([0-9a-f\s]+?)(?:\n\s*[A-Za-z_]+\s*=|\n\s*\n|\Z)", rest.strip() + "\n\n")
                assert len_m and ub_m
                L = int(len_m.group(1), 16)
                ub_hex = re.sub(r"\s+", "", ub_m.group(1))
                rows.append(["rfc9380_hash_to_curve", op, f"RFC9380_{op}_sub{sidx}_tc{cidx}_L{L}", dst_hex, msg_hex, str(L), ub_hex])

    # 18. rfc9496_ristretto255 (Appendices A.1 [0]B..[15]B, A.2 29 invalid encodings, A.3 from_uniform_bytes)
    rfc9496_txt = load_text(os.path.join(rfc_dir, "rfcs", "rfc9496.txt"))
    a1_blk = rfc9496_txt[rfc9496_txt.rfind("A.1.  Multiples of the Generator") : rfc9496_txt.rfind("A.2.  Invalid Encodings")]
    for m in re.finditer(r"B\[\s*(\d+)\]:\s*([0-9a-f\s]{64,90})", a1_blk):
        k_idx = int(m.group(1))
        enc_h = re.sub(r"\s+", "", m.group(2))[:64]
        rows.append(["rfc9496_ristretto255", "generator_mul", f"RFC9496_A1_B{k_idx}", str(k_idx), enc_h])

    a2_blk = rfc9496_txt[rfc9496_txt.rfind("A.2.  Invalid Encodings") : rfc9496_txt.rfind("A.3.  Group Elements from Uniform Byte Strings")]
    a2_clean = "\n".join(l for l in a2_blk.splitlines() if not l.strip().startswith("#") and "RFC 9496" not in l and "[Page" not in l and "ristretto255" not in l)
    inv_hexes = re.findall(r"(?:[0-9a-f]{8}\s+){7}[0-9a-f]{8}", a2_clean)
    assert len(inv_hexes) == 29, f"Expected 29 invalid ristretto255 encodings, got {len(inv_hexes)}"
    for idx, ih in enumerate(inv_hexes):
        rows.append(["rfc9496_ristretto255", "decode_invalid", f"RFC9496_A2_invalid_{idx}", re.sub(r"\s+", "", ih)])

    a3_blk = rfc9496_txt[rfc9496_txt.rfind("A.3.  Group Elements from Uniform Byte Strings") : rfc9496_txt.rfind("A.4.  Square Root of a Ratio of Field Elements")]
    a3_clean = "\n".join(l for l in a3_blk.splitlines() if "RFC 9496" not in l and "[Page" not in l and "ristretto255" not in l)
    pending_inputs: list[str] = []
    a3_idx = 0
    for m in re.finditer(r"([IO]):\s*([0-9a-f\s]+?)(?=\n\s*[IO]:|\n\s*The following|\Z)", a3_clean):
        kind = m.group(1)
        val = re.sub(r"\s+", "", m.group(2))
        if kind == "I":
            assert len(val) == 128, f"Bad A.3 I len: {len(val)}"
            pending_inputs.append(val)
        else:
            assert len(val) == 64 and pending_inputs, f"Bad A.3 O len: {len(val)}"
            for inp_h in pending_inputs:
                rows.append(["rfc9496_ristretto255", "from_uniform_bytes", f"RFC9496_A3_uniform_{a3_idx}", inp_h, val])
                a3_idx += 1
            pending_inputs = []
    assert a3_idx == 11, f"Expected 11 RFC 9496 A.3 vectors, got {a3_idx}"

    a4_blk = rfc9496_txt[rfc9496_txt.rfind("A.4.  Square Root of a Ratio of Field Elements") : rfc9496_txt.rfind("Appendix B.  Test Vectors for decaf448")]
    a4_clean = "\n".join(l for l in a4_blk.splitlines() if "RFC 9496" not in l and "[Page" not in l and "ristretto255" not in l)
    a4_matches = re.findall(r"u:\s*([0-9a-f]{64})\s+v:\s*([0-9a-f]{64})\s+was_square:\s*(TRUE|FALSE)\s+r:\s*([0-9a-f]{64})", a4_clean)
    assert len(a4_matches) == 6, f"Expected 6 RFC 9496 A.4 vectors, got {len(a4_matches)}"
    for idx, (uh, vh, ws, rh) in enumerate(a4_matches):
        rows.append(["rfc9496_ristretto255", "sqrt_ratio_m1", f"RFC9496_A4_sqrt_{idx}", uh, vh, "1" if ws == "TRUE" else "0", rh])

    # 19. rfc9591_frost (Appendices E.1 Ed25519, E.3 ristretto255, E.4 P-256)
    rfc9591_txt = load_text(os.path.join(rfc_dir, "rfcs", "rfc9591.txt"))
    for sec_hdr, next_hdr, suite_tag in [
        ("E.1.  FROST(Ed25519, SHA-512)", "E.2.  FROST(Ed448, SHAKE256)", "ed25519"),
        ("E.3.  FROST(ristretto255, SHA-512)", "E.4.  FROST(P-256, SHA-256)", "ristretto255"),
        ("E.4.  FROST(P-256, SHA-256)", "E.5.  FROST(secp256k1, SHA-256)", "p256"),
    ]:
        end_pos = rfc9591_txt.rfind(next_hdr)
        if end_pos < 0:
            end_pos = len(rfc9591_txt)
        blk = rfc9591_txt[rfc9591_txt.rfind(sec_hdr) : end_pos]
        blk_clean = "\n".join(
            l for l in blk.splitlines()
            if not re.search(r"RFC 9591|\[Page \d+\]|Connolly, et al\.", l)
        )
        def grab_frost(key: str) -> str:
            mm = re.search(rf"{re.escape(key)}:\s*([0-9a-f\s]+?)(?:\n\s*(?://|[A-Za-z0-9_\[\] ]+:)|\n\s*\n)", blk_clean + "\n\n")
            assert mm is not None, f"Missing {key} in {suite_tag}"
            return re.sub(r"\s+", "", mm.group(1))
        rows.append([
            "rfc9591_frost",
            f"frost_{suite_tag}",
            f"RFC9591_{suite_tag}_2of3",
            grab_frost("group_secret_key"),
            grab_frost("group_public_key"),
            grab_frost("share_polynomial_coefficients[1]"),
            grab_frost("P1 participant_share"),
            grab_frost("P2 participant_share"),
            grab_frost("P3 participant_share"),
            grab_frost("P1 hiding_nonce"),
            grab_frost("P1 binding_nonce"),
            grab_frost("P1 hiding_nonce_commitment"),
            grab_frost("P1 binding_nonce_commitment"),
            grab_frost("P3 hiding_nonce"),
            grab_frost("P3 binding_nonce"),
            grab_frost("P3 hiding_nonce_commitment"),
            grab_frost("P3 binding_nonce_commitment"),
            grab_frost("P1 binding_factor"),
            grab_frost("P3 binding_factor"),
            grab_frost("message"),
            grab_frost("P1 sig_share"),
            grab_frost("P3 sig_share"),
            grab_frost("sig"),
        ])

    # 20. rfc9807_opaque (Appendices C.1.2 ristretto255-SHA512 & C.1.6 P256-SHA256)
    rfc9807_txt = load_text(os.path.join(rfc_dir, "rfcs", "rfc9807.txt"))
    for sec_hdr, next_hdr, suite_tag in [
        ("C.1.2.1.  Configuration", "C.1.3.1.  Configuration", "ristretto255_sha512"),
        ("C.1.6.1.  Configuration", "C.2.1.1.  Configuration", "p256_sha256"),
    ]:
        blk = rfc9807_txt[rfc9807_txt.rfind(sec_hdr) : rfc9807_txt.rfind(next_hdr)]
        blk_clean = "\n".join(
            l for l in blk.splitlines()
            if not re.search(r"RFC 9807|\[Page \d+\]|Bourdrez, et al\.", l)
        )
        def grab_op(key: str) -> str:
            mm = re.search(rf"\b{re.escape(key)}:\s*([0-9a-f\s]+?)(?:\n\s*[A-Za-z0-9_]+:|\n\s*\n)", blk_clean + "\n\n")
            assert mm is not None, f"Missing {key} in OPAQUE {suite_tag}"
            return re.sub(r"\s+", "", mm.group(1))
        rows.append([
            "rfc9807_opaque",
            f"opaque_{suite_tag}",
            f"RFC9807_{suite_tag}",
            grab_op("Context"),
            grab_op("client_identity"),
            grab_op("server_identity"),
            grab_op("oprf_seed"),
            grab_op("credential_identifier"),
            grab_op("password"),
            grab_op("envelope_nonce"),
            grab_op("masking_nonce"),
            grab_op("server_private_key"),
            grab_op("server_public_key"),
            grab_op("server_nonce"),
            grab_op("client_nonce"),
            grab_op("client_keyshare_seed"),
            grab_op("server_keyshare_seed"),
            grab_op("blind_registration"),
            grab_op("blind_login"),
            grab_op("client_public_key"),
            grab_op("randomized_password"),
            grab_op("registration_request"),
            grab_op("registration_response"),
            grab_op("registration_upload"),
            grab_op("KE1"),
            grab_op("KE2"),
            grab_op("KE3"),
            grab_op("export_key"),
            grab_op("session_key"),
        ])

    # 21. rfc9420_mls (mlswg/mls-implementations tree-math.json & key-schedule.json)
    tm_d = load_json(os.path.join(rfc_dir, "mls", "test-vectors", "tree-math.json"))
    for idx, tv in enumerate(tm_d):
        n_leaves = int(tv["n_leaves"])
        # Power-of-two trees map 1-1 onto height-h full binary TreeKEM NodePos
        if n_leaves > 0 and (n_leaves & (n_leaves - 1)) == 0:
            rows.append([
                "rfc9420_mls",
                "tree_math_pow2",
                f"MLS_tree_math_leaves{n_leaves}",
                str(n_leaves),
                str(tv["root"]),
                ",".join("none" if x is None else str(x) for x in tv["left"]),
                ",".join("none" if x is None else str(x) for x in tv["right"]),
                ",".join("none" if x is None else str(x) for x in tv["parent"]),
                ",".join("none" if x is None else str(x) for x in tv["sibling"]),
            ])

    ks_d = load_json(os.path.join(rfc_dir, "mls", "test-vectors", "key-schedule.json"))
    for item in ks_d:
        cs = int(item["cipher_suite"])
        # Suites 1, 2, 3 use SHA-256; Suites 4, 5, 6 use SHA-512 (Suite 7 uses SHA-384, out of SHA2.lean scope)
        if cs == 7:
            continue
        hash_alg = "sha256" if cs in (1, 2, 3) else "sha512"
        prev_init = item["initial_init_secret"].lower()
        for ep_idx, ep in enumerate(item["epochs"]):
            rows.append([
                "rfc9420_mls",
                f"key_schedule_{hash_alg}",
                f"MLS_KS_suite{cs}_epoch{ep_idx}",
                prev_init,
                ep["commit_secret"].lower(),
                ep["group_context"].lower(),
                ep["psk_secret"].lower(),
                ep["joiner_secret"].lower(),
                ep["welcome_secret"].lower(),
                ep["encryption_secret"].lower(),
                ep["exporter_secret"].lower(),
                ep["epoch_authenticator"].lower(),
                ep["external_secret"].lower(),
                ep["confirmation_key"].lower(),
                ep["membership_key"].lower(),
                ep["resumption_psk"].lower(),
                ep["init_secret"].lower(),
            ])
            prev_init = ep["init_secret"].lower()

    # 22. rfc9180_hpke (cfrg/draft-irtf-cfrg-hpke test-vectors.json: full suite cover across P-256/X25519 x SHA-256/512 x AES-128/256-GCM/ChaCha20Poly1305/ExportOnly & modes 0..3)
    hpke_d = load_json(os.path.join(rfc_dir, "hpke", "test-vectors.json"))
    seen_hpke_suite = set()
    seen_hpke_mode = set()
    for idx, tv in enumerate(hpke_d):
        kem_id = int(tv["kem_id"])
        kdf_id = int(tv["kdf_id"])
        aead_id = int(tv["aead_id"])
        mode = int(tv["mode"])
        if kem_id not in (0x0010, 0x0020) or kdf_id not in (0x0001, 0x0003) or aead_id not in (0x0001, 0x0002, 0x0003, 0xFFFF):
            continue
        # Include all ChaCha20Poly1305 & ExportOnly suites across all modes, plus 1 full cover of every (kem, kdf, AES-128/256-GCM) & every mode
        if aead_id in (0x0001, 0x0002):
            if (kem_id, kdf_id, aead_id) in seen_hpke_suite and (kem_id, aead_id, mode) in seen_hpke_mode:
                continue
        seen_hpke_suite.add((kem_id, kdf_id, aead_id))
        seen_hpke_mode.add((kem_id, aead_id, mode))
        encs = tv.get("encryptions", [])
        enc0 = encs[0] if len(encs) > 0 else {"aad": "", "pt": "", "ct": ""}
        enc1 = encs[1] if len(encs) > 1 else {"aad": "", "pt": "", "ct": ""}
        exps = tv.get("exports", [])
        exp0 = exps[0] if len(exps) > 0 else {"exporter_context": "", "L": 0, "exported_value": ""}
        rows.append([
            "rfc9180_hpke",
            "hpke_vector",
            f"RFC9180_vec{idx}_mode{tv['mode']}_kem{kem_id}_kdf{kdf_id}_aead{aead_id}",
            str(tv["mode"]),
            str(kem_id),
            str(kdf_id),
            str(aead_id),
            tv["info"].lower(),
            (tv.get("psk") or "").lower(),
            (tv.get("psk_id") or "").lower(),
            tv["skRm"].lower(),
            tv["skEm"].lower(),
            (tv.get("skSm") or "").lower(),
            tv["pkRm"].lower(),
            tv["pkEm"].lower(),
            (tv.get("pkSm") or "").lower(),
            tv["enc"].lower(),
            tv["shared_secret"].lower(),
            tv["key_schedule_context"].lower(),
            tv["secret"].lower(),
            (tv.get("key") or "").lower(),
            (tv.get("base_nonce") or "").lower(),
            tv["exporter_secret"].lower(),
            enc0["aad"].lower(),
            enc0["pt"].lower(),
            enc0["ct"].lower(),
            enc1["aad"].lower(),
            enc1["pt"].lower(),
            enc1["ct"].lower(),
            exp0["exporter_context"].lower(),
            str(exp0["L"]),
            exp0["exported_value"].lower(),
        ])

    # 23. rfc9458_ohttp (RFC 9458 Appendix A complete request + response example)
    rows.append([
        "rfc9458_ohttp",
        "ohttp_app_a",
        "RFC9458_AppA_X25519_SHA256_AES128GCM",
        "1",       # key_id
        "32",      # kem_id = 0x0020
        "1",       # kdf_id = 0x0001
        "1",       # aead_id = 0x0001
        "3c168975674b2fa8e465970b79c8dcf09f1c741626480bd4c6162fc5b6a98e1a",  # skR
        "31e1f05a740102115220e9af918f738674aec95f54db6e04eb705aae8e798155",  # pkR
        "bc51d5e930bda26589890ac7032f70ad12e4ecb37abb1b65b1256c9c48999c73",  # skE
        "4b28f881333e7c164ffc499ad9796f877f4e1051ee6d31bad19dec96c208b472",  # pkE / enc
        "00034745540568747470730b6578616d706c652e636f6d012f",                # bhttp request
        "010020000100014b28f881333e7c164ffc499ad9796f877f4e1051ee6d31bad19dec96c208b4726374e469135906992e1268c594d2a10c695d858c40a026e7965e7d86b83dd440b2c0185204b4d63525",  # enc_req
        "0140c8",                                                            # bhttp response
        "c789e7151fcba46158ca84b04464910d",                                  # response_nonce
        "5d0172a080e428b16d298c4ea0db620d",                                  # aead_key
        "f6bf1aeb88d6df87007fa263",                                          # aead_nonce
        "c789e7151fcba46158ca84b04464910d86f9013e404feea014e7be4a441f234f857fbd",  # enc_resp
    ])

    # 24. rfc9497_oprf (Appendices A.1 ristretto255-SHA512 & A.3 P256-SHA256 across OPRF, VOPRF, POPRF)
    rfc9497_txt = load_text(os.path.join(rfc_dir, "rfcs", "rfc9497.txt"))
    rfc9497_clean = "\n".join(
        l for l in rfc9497_txt.splitlines()
        if not re.search(r"RFC 9497|\[Page \d+\]|Davidson, et al\.", l)
    )
    for suite_sec, next_sec, suite_name in [
        ("A.1.  ristretto255-SHA512", "A.2.  decaf448-SHAKE256", "r255_sha512"),
        ("A.3.  P256-SHA256", "A.4.  P384-SHA384", "p256_sha256"),
    ]:
        sblk = rfc9497_clean[rfc9497_clean.rfind(suite_sec) : rfc9497_clean.rfind(next_sec)]
        for mode_sub, next_sub, mode_name in [
            (".1.  OPRF Mode", ".2.  VOPRF Mode", "oprf"),
            (".2.  VOPRF Mode", ".3.  POPRF Mode", "voprf"),
            (".3.  POPRF Mode", "END_MODE", "poprf"),
        ]:
            mstart = sblk.find(mode_sub)
            mend = sblk.find(next_sub) if next_sub != "END_MODE" else len(sblk)
            mblk = sblk[mstart:mend]
            sk_m = re.search(r"skSm\s*=\s*([0-9a-f\s]+?)(?:\n\s*pkSm|\n\s*A\.)", mblk)
            pk_m = re.search(r"pkSm\s*=\s*([0-9a-f\s]+?)\n\s*A\.", mblk)
            sk_h = re.sub(r"\s+", "", sk_m.group(1))
            pk_h = re.sub(r"\s+", "", pk_m.group(1)) if pk_m else ""
            # Grab Test Vector 1 & Test Vector 2 (Batch Size 1)
            tv_splits = re.split(r"A\.\d\.\d\.\d\.\s+Test Vector (\d+), Batch Size (\d+)", mblk)
            for i in range(1, len(tv_splits), 3):
                tv_num = tv_splits[i]
                batch_sz = int(tv_splits[i + 1])
                tblk = tv_splits[i + 2]
                if batch_sz != 1:
                    continue
                def grab_9497(k: str) -> str:
                    mm = re.search(rf"\b{k}\s*=\s*([0-9a-f\s]+?)(?:\n\s*[A-Za-z]+\s*=|\n\s*\n|\Z)", tblk.strip() + "\n\n")
                    return re.sub(r"\s+", "", mm.group(1)) if mm else ""
                rows.append([
                    "rfc9497_oprf",
                    f"{suite_name}_{mode_name}",
                    f"RFC9497_{suite_name}_{mode_name}_TV{tv_num}",
                    sk_h,
                    pk_h,
                    grab_9497("Info"),
                    grab_9497("Input"),
                    grab_9497("Blind"),
                    grab_9497("BlindedElement"),
                    grab_9497("EvaluationElement"),
                    grab_9497("Proof"),
                    grab_9497("ProofRandomScalar"),
                    grab_9497("Output"),
                ])

    # 25. rfc9578_privacy_pass (Appendix A.1 VOPRF(P-384, SHA-384) Test Vectors 1-5)
    rfc9578_txt = load_text(os.path.join(rfc_dir, "rfcs", "rfc9578.txt"))
    a1_9578 = rfc9578_txt[rfc9578_txt.rfind("A.1.  Issuance Protocol 1") : rfc9578_txt.rfind("A.2.  Issuance Protocol 2")]
    a1_9578_clean = "\n".join(
        l for l in a1_9578.splitlines()
        if not re.search(r"RFC 9578|\[Page \d+\]|Celi, et al\.", l)
    )
    tv_blocks = re.split(r"// Test vector (\d+)", a1_9578_clean)[1:]
    for i in range(0, len(tv_blocks), 2):
        tv_id = tv_blocks[i]
        tblk = tv_blocks[i + 1]
        def grab_9578(k: str) -> str:
            mm = re.search(rf"\b{k}:\s*([0-9a-f\s]+?)(?:\n\s*[a-z_A-Z]+:|\n\s*\n|\Z)", tblk.strip() + "\n\n")
            assert mm is not None, f"Missing {k} in RFC 9578 TV {tv_id}"
            return re.sub(r"\s+", "", mm.group(1))
        rows.append([
            "rfc9578_privacy_pass",
            "privacypass_a1",
            f"RFC9578_AppA1_TV{tv_id}",
            grab_9578("skI"),
            grab_9578("pkI"),
            grab_9578("token_challenge"),
            grab_9578("nonce"),
            grab_9578("blind"),
            grab_9578("token_request"),
            grab_9578("token_response"),
            grab_9578("token"),
        ])

    return rows


def write_tsv(path: str, rows: list[list[str]]) -> None:
    os.makedirs(os.path.dirname(path), exist_ok=True)
    content = "".join("\t".join(r) + "\n" for r in rows)
    if os.path.exists(path):
        with open(path, "r", encoding="utf-8") as existing:
            if existing.read() == content:
                return
    with open(path, "w", encoding="utf-8") as f:
        f.write(content)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--acvp-dir", required=True, help="Path to verified ACVP-Server gen-val/json-files directory")
    ap.add_argument("--rfc-dir", required=True, help="Path to verified RFC/CFRG vectors root directory")
    ap.add_argument(
        "--out-dir",
        required=True, help="Output directory for generated TSV and manifest files",
    )
    ap.add_argument(
        "--group",
        choices=("all", "symmetric", "protocols"),
        default="all",
        help="Restrict extraction to a single vector group (default: all)",
    )
    args = ap.parse_args()

    sym = extract_symmetric(args.acvp_dir, args.rfc_dir) if args.group in ("all", "symmetric") else []
    proto = extract_protocols(args.acvp_dir, args.rfc_dir) if args.group in ("all", "protocols") else []

    if sym:
        write_tsv(os.path.join(args.out_dir, "symmetric.tsv"), sym)
    if proto:
        write_tsv(os.path.join(args.out_dir, "protocols.tsv"), proto)

    counts = Counter(r[0] for r in (sym + proto))
    manifest = {
        "group": args.group,
        "total_suites": len(counts),
        "total_extracted_rows": len(sym) + len(proto),
        "runner_files": {
            "symmetric.tsv": len(sym),
            "protocols.tsv": len(proto),
        },
        "per_suite_rows": dict(sorted(counts.items())),
    }
    with open(os.path.join(args.out_dir, "manifest.json"), "w", encoding="utf-8") as f:
        json.dump(manifest, f, indent=2)
    print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
