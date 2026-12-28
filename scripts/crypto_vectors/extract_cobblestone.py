#!/usr/bin/env python3
"""Extract 24-byte salts and official Wycheproof aeadKey/baseNonce fields from C2SP
Cobblestone Wycheproof JSON vectors (data-only; uses stdlib zlib/json)."""

import json
import pathlib
import sys
import zlib


def extract_file(src_path: pathlib.Path, dst_path: pathlib.Path) -> int:
    data = json.loads(src_path.read_text(encoding="utf-8"))
    rows = []
    for g in data.get("testGroups", []):
        aead = g.get("aead", "")
        for tv in g.get("tests", []):
            key = bytes.fromhex(tv["key"])
            ctx = bytes.fromhex(tv.get("ctx", ""))
            ct_raw = bytes.fromhex(tv.get("ct", ""))
            try:
                ct = zlib.decompress(ct_raw)
            except zlib.error:
                ct = ct_raw
            salt = ct[:24] if len(ct) >= 24 else b""
            aead_key = tv.get("aeadKey", "")
            base_nonce = tv.get("baseNonce", "")
            rows.append({
                "tcId": tv["tcId"],
                "aead": aead,
                "result": tv["result"],
                "flags": tv.get("flags", []),
                "comment": tv.get("comment", ""),
                "key": key.hex(),
                "ctx": ctx.hex(),
                "salt": salt.hex(),
                "aeadKey": aead_key,
                "baseNonce": base_nonce,
            })
    dst_path.write_text(json.dumps(rows, indent=2) + "\n", encoding="utf-8")
    return len(rows)


def main() -> None:
    if len(sys.argv) < 3:
        sys.exit("Usage: extract_cobblestone.py <wycheproof_testvectors_v1_dir> <out_dir>")
    vdir = pathlib.Path(sys.argv[1])
    odir = pathlib.Path(sys.argv[2])
    odir.mkdir(parents=True, exist_ok=True)
    for fn in [
        "c2sp_chunked_encryption_aes_128_gcm_test.json",
        "c2sp_chunked_encryption_aes_256_gcm_test.json",
    ]:
        n = extract_file(vdir / fn, odir / f"{fn}.extracted.json")
        print(f"Extracted {n} Cobblestone rows from {fn}")


if __name__ == "__main__":
    main()
