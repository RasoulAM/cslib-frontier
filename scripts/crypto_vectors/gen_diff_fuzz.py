#!/usr/bin/env python3
"""Generate deterministic boundary + pseudorandom differential fuzz vectors
using Python hashlib/hmac/cryptography and OpenSSL cross-checks."""

import hashlib
import hmac
import json
import pathlib
import random
import subprocess
import sys

from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ed25519, x25519
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from cryptography.hazmat.primitives.kdf.hkdf import HKDF
from cryptography.hazmat.primitives.poly1305 import Poly1305

_POLYVAL_MOD = (1 << 128) | (1 << 127) | (1 << 126) | (1 << 121) | 1


def _aes_ecb_block(key: bytes, block: bytes) -> bytes:
    enc = Cipher(algorithms.AES(key), modes.ECB()).encryptor()
    return enc.update(block) + enc.finalize()


def _polyval_mul(a: int, b: int) -> int:
    """RFC 8452 Section 3 POLYVAL multiplication: a * b * x^(-128) mod (x^128+x^127+x^126+x^121+1)."""
    prod = 0
    for i in range(128):
        if (a >> i) & 1:
            prod ^= b << i
    for _ in range(128):
        if prod & 1:
            prod ^= _POLYVAL_MOD
        prod >>= 1
    return prod


def _polyval(h: bytes, data: bytes) -> bytes:
    """RFC 8452 Section 3 POLYVAL over a sequence of 16-byte blocks."""
    if len(h) != 16 or len(data) % 16 != 0:
        raise ValueError("POLYVAL requires a 16-byte key and 16-byte-aligned input")
    h_int = int.from_bytes(h, "little")
    acc = 0
    for off in range(0, len(data), 16):
        blk = int.from_bytes(data[off : off + 16], "little")
        acc = _polyval_mul(acc ^ blk, h_int)
    return acc.to_bytes(16, "little")


def aes_gcm_siv_encrypt(key: bytes, nonce: bytes, pt: bytes, aad: bytes) -> bytes:
    """RFC 8452 AEAD_AES_{128,256}_GCM_SIV using AES-ECB (works on cryptography 41.0.7 / OpenSSL 3.0)."""
    if len(key) not in (16, 32):
        raise ValueError(f"unsupported AES-GCM-SIV key length: {len(key)}")
    if len(nonce) != 12:
        raise ValueError(f"unsupported AES-GCM-SIV nonce length: {len(nonce)}")
    n_enc_halves = 2 if len(key) == 16 else 4
    halves = [
        _aes_ecb_block(key, ctr.to_bytes(4, "little") + nonce)[:8]
        for ctr in range(2 + n_enc_halves)
    ]
    auth_key = halves[0] + halves[1]
    enc_key = b"".join(halves[2:])

    aad_pad = aad + bytes((-len(aad)) % 16)
    pt_pad = pt + bytes((-len(pt)) % 16)
    len_blk = (len(aad) * 8).to_bytes(8, "little") + (len(pt) * 8).to_bytes(8, "little")

    s = bytearray(_polyval(auth_key, aad_pad + pt_pad + len_blk))
    for i in range(12):
        s[i] ^= nonce[i]
    s[15] &= 0x7F
    tag = _aes_ecb_block(enc_key, bytes(s))

    ctr_init = int.from_bytes(tag[:4], "little")
    tail12 = bytearray(tag[4:16])
    tail12[11] |= 0x80
    tail12_bytes = bytes(tail12)
    ct = bytearray()
    for blk_idx, off in enumerate(range(0, len(pt), 16)):
        ctr_blk = ((ctr_init + blk_idx) & 0xFFFFFFFF).to_bytes(4, "little") + tail12_bytes
        ks = _aes_ecb_block(enc_key, ctr_blk)
        chunk = pt[off : off + 16]
        ct.extend(a ^ b for a, b in zip(chunk, ks))
    return bytes(ct) + tag

rng = random.Random(20261223)

def rbytes(n: int) -> bytes:
    return rng.randbytes(n)

def openssl_dgst(alg: str, data: bytes) -> str:
    p = subprocess.run(
        ["openssl", "dgst", f"-{alg}", "-binary"],
        input=data, capture_output=True, check=True,
    )
    return p.stdout.hex()

def mgf1(hfunc, seed: bytes, mask_len: int) -> bytes:
    out = bytearray()
    ctr = 0
    while len(out) < mask_len:
        out.extend(hfunc(seed + ctr.to_bytes(4, "big")).digest())
        ctr += 1
    return bytes(out[:mask_len])

vectors = {}

# 1. SHA-256 (cross-check boundary lengths against BOTH hashlib and openssl)
sha256_lens = [0, 1, 2, 31, 32, 33, 54, 55, 56, 57, 58, 63, 64, 65,
               118, 119, 120, 121, 127, 128, 129, 191, 192, 193, 255, 256, 257, 512, 1024]
sha256_vecs = []
for i, L in enumerate(sha256_lens):
    m = bytes([(j * 37 + i * 13 + 7) & 0xff for j in range(L)])
    d = hashlib.sha256(m).hexdigest()
    if L <= 257:
        assert d == openssl_dgst("sha256", m), f"openssl sha256 mismatch at {L}"
    sha256_vecs.append({"id": f"b_{L}", "msg": m.hex(), "digest": d})
for i in range(50):
    m = rbytes(rng.randint(0, 500))
    sha256_vecs.append({"id": f"r_{i}", "msg": m.hex(), "digest": hashlib.sha256(m).hexdigest()})
vectors["sha256"] = sha256_vecs

# 2. SHA-512
sha512_lens = [0, 1, 2, 63, 64, 65, 110, 111, 112, 113, 114, 127, 128, 129,
               238, 239, 240, 241, 255, 256, 257, 384, 512, 1024]
sha512_vecs = []
for i, L in enumerate(sha512_lens):
    m = bytes([(j * 53 + i * 17 + 3) & 0xff for j in range(L)])
    d = hashlib.sha512(m).hexdigest()
    if L <= 257:
        assert d == openssl_dgst("sha512", m), f"openssl sha512 mismatch at {L}"
    sha512_vecs.append({"id": f"b_{L}", "msg": m.hex(), "digest": d})
for i in range(50):
    m = rbytes(rng.randint(0, 600))
    sha512_vecs.append({"id": f"r_{i}", "msg": m.hex(), "digest": hashlib.sha512(m).hexdigest()})
vectors["sha512"] = sha512_vecs

# 3. SHA3-256 (rate = 136)
sha3_256_lens = [0, 1, 2, 64, 134, 135, 136, 137, 138, 270, 271, 272, 273, 408, 512]
sha3_256_vecs = []
for i, L in enumerate(sha3_256_lens):
    m = bytes([(j * 29 + i * 11 + 5) & 0xff for j in range(L)])
    d = hashlib.sha3_256(m).hexdigest()
    if L <= 273:
        assert d == openssl_dgst("sha3-256", m)
    sha3_256_vecs.append({"id": f"b_{L}", "msg": m.hex(), "digest": d})
for i in range(30):
    m = rbytes(rng.randint(0, 420))
    sha3_256_vecs.append({"id": f"r_{i}", "msg": m.hex(), "digest": hashlib.sha3_256(m).hexdigest()})
vectors["sha3_256"] = sha3_256_vecs

# 4. SHA3-512 (rate = 72)
sha3_512_lens = [0, 1, 2, 36, 70, 71, 72, 73, 74, 142, 143, 144, 145, 216, 288]
sha3_512_vecs = []
for i, L in enumerate(sha3_512_lens):
    m = bytes([(j * 41 + i * 19 + 1) & 0xff for j in range(L)])
    d = hashlib.sha3_512(m).hexdigest()
    if L <= 145:
        assert d == openssl_dgst("sha3-512", m)
    sha3_512_vecs.append({"id": f"b_{L}", "msg": m.hex(), "digest": d})
for i in range(30):
    m = rbytes(rng.randint(0, 300))
    sha3_512_vecs.append({"id": f"r_{i}", "msg": m.hex(), "digest": hashlib.sha3_512(m).hexdigest()})
vectors["sha3_512"] = sha3_512_vecs

# 5. SHAKE128 (rate = 168)
shake128_vecs = []
for idx, (inL, outL) in enumerate([
    (0, 0), (0, 1), (0, 32), (0, 168), (0, 169), (1, 32),
    (166, 32), (167, 32), (168, 32), (169, 32), (168, 168), (168, 337),
    (335, 64), (336, 64), (337, 170),
]):
    m = rbytes(inL)
    shake128_vecs.append({"id": f"b_{idx}_{inL}_{outL}", "msg": m.hex(), "outLen": outL, "digest": hashlib.shake_128(m).hexdigest(outL)})
for i in range(25):
    m = rbytes(rng.randint(0, 360))
    outL = rng.randint(0, 220)
    shake128_vecs.append({"id": f"r_{i}", "msg": m.hex(), "outLen": outL, "digest": hashlib.shake_128(m).hexdigest(outL)})
vectors["shake128"] = shake128_vecs

# 6. SHAKE256 (rate = 136)
shake256_vecs = []
for idx, (inL, outL) in enumerate([
    (0, 0), (0, 1), (0, 32), (0, 64), (0, 136), (0, 137), (1, 64),
    (134, 64), (135, 64), (136, 64), (137, 64), (136, 136), (136, 273),
    (271, 64), (272, 64), (273, 140),
]):
    m = rbytes(inL)
    shake256_vecs.append({"id": f"b_{idx}_{inL}_{outL}", "msg": m.hex(), "outLen": outL, "digest": hashlib.shake_256(m).hexdigest(outL)})
for i in range(25):
    m = rbytes(rng.randint(0, 300))
    outL = rng.randint(0, 200)
    shake256_vecs.append({"id": f"r_{i}", "msg": m.hex(), "outLen": outL, "digest": hashlib.shake_256(m).hexdigest(outL)})
vectors["shake256"] = shake256_vecs

# 7. HMAC-SHA256
hmac256_vecs = []
for kl in [0, 1, 31, 32, 33, 63, 64, 65, 128, 131]:
    for ml in [0, 1, 55, 56, 63, 64, 65]:
        k, m = rbytes(kl), rbytes(ml)
        hmac256_vecs.append({"id": f"b_k{kl}_m{ml}", "key": k.hex(), "msg": m.hex(), "tag": hmac.digest(k, m, "sha256").hex()})
for i in range(40):
    k, m = rbytes(rng.randint(0, 150)), rbytes(rng.randint(0, 260))
    hmac256_vecs.append({"id": f"r_{i}", "key": k.hex(), "msg": m.hex(), "tag": hmac.digest(k, m, "sha256").hex()})
vectors["hmac_sha256"] = hmac256_vecs

# 8. HMAC-SHA512
hmac512_vecs = []
for kl in [0, 1, 63, 64, 65, 127, 128, 129, 200]:
    for ml in [0, 1, 111, 112, 127, 128, 129]:
        k, m = rbytes(kl), rbytes(ml)
        hmac512_vecs.append({"id": f"b_k{kl}_m{ml}", "key": k.hex(), "msg": m.hex(), "tag": hmac.digest(k, m, "sha512").hex()})
for i in range(40):
    k, m = rbytes(rng.randint(0, 200)), rbytes(rng.randint(0, 300))
    hmac512_vecs.append({"id": f"r_{i}", "key": k.hex(), "msg": m.hex(), "tag": hmac.digest(k, m, "sha512").hex()})
vectors["hmac_sha512"] = hmac512_vecs

# 9. HKDF-SHA256 and HKDF-SHA512
hkdf256_vecs = []
for idx, (sl, il, infl, outL) in enumerate([
    (0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 0, 32), (0, 0, 0, 33),
    (0, 32, 0, 64), (32, 32, 10, 65), (64, 64, 64, 96), (65, 65, 65, 100),
    (128, 16, 0, 128), (16, 128, 32, 32),
]):
    salt, ikm, info = rbytes(sl), rbytes(il), rbytes(infl)
    okm = b"" if outL == 0 else HKDF(algorithm=hashes.SHA256(), length=outL, salt=(salt if sl > 0 else None), info=info).derive(ikm)
    hkdf256_vecs.append({"id": f"b_{idx}", "salt": salt.hex(), "ikm": ikm.hex(), "info": info.hex(), "size": outL, "okm": okm.hex(), "valid": True})
hkdf256_vecs.append({"id": "b_max_valid", "salt": "00", "ikm": "0b"*22, "info": "f0", "size": 255*32,
                     "okm": HKDF(algorithm=hashes.SHA256(), length=255*32, salt=b"\x00", info=b"\xf0").derive(b"\x0b"*22).hex(), "valid": True})
hkdf256_vecs.append({"id": "b_over_max", "salt": "00", "ikm": "0b"*22, "info": "f0", "size": 255*32 + 1, "okm": "", "valid": False})
for i in range(30):
    sl, il, infl, outL = rng.randint(0, 100), rng.randint(0, 100), rng.randint(0, 100), rng.randint(0, 160)
    salt, ikm, info = rbytes(sl), rbytes(il), rbytes(infl)
    okm = b"" if outL == 0 else HKDF(algorithm=hashes.SHA256(), length=outL, salt=(salt if sl > 0 else None), info=info).derive(ikm)
    hkdf256_vecs.append({"id": f"r_{i}", "salt": salt.hex(), "ikm": ikm.hex(), "info": info.hex(), "size": outL, "okm": okm.hex(), "valid": True})
vectors["hkdf_sha256"] = hkdf256_vecs

hkdf512_vecs = []
for idx, (sl, il, infl, outL) in enumerate([
    (0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 0, 64), (0, 0, 0, 65),
    (0, 64, 0, 128), (64, 64, 10, 129), (128, 128, 64, 192), (129, 129, 65, 200),
]):
    salt, ikm, info = rbytes(sl), rbytes(il), rbytes(infl)
    okm = b"" if outL == 0 else HKDF(algorithm=hashes.SHA512(), length=outL, salt=(salt if sl > 0 else None), info=info).derive(ikm)
    hkdf512_vecs.append({"id": f"b_{idx}", "salt": salt.hex(), "ikm": ikm.hex(), "info": info.hex(), "size": outL, "okm": okm.hex(), "valid": True})
hkdf512_vecs.append({"id": "b_over_max", "salt": "00", "ikm": "0b"*22, "info": "f0", "size": 255*64 + 1, "okm": "", "valid": False})
for i in range(30):
    sl, il, infl, outL = rng.randint(0, 160), rng.randint(0, 160), rng.randint(0, 100), rng.randint(0, 200)
    salt, ikm, info = rbytes(sl), rbytes(il), rbytes(infl)
    okm = b"" if outL == 0 else HKDF(algorithm=hashes.SHA512(), length=outL, salt=(salt if sl > 0 else None), info=info).derive(ikm)
    hkdf512_vecs.append({"id": f"r_{i}", "salt": salt.hex(), "ikm": ikm.hex(), "info": info.hex(), "size": outL, "okm": okm.hex(), "valid": True})
vectors["hkdf_sha512"] = hkdf512_vecs

# 10. PBKDF2-HMAC-SHA256
pbkdf2_vecs = []
for idx, (pl, sl, c, dl) in enumerate([
    (0, 0, 1, 1), (0, 0, 2, 32), (0, 16, 5, 33), (16, 0, 5, 64),
    (1, 1, 1, 1), (63, 16, 3, 32), (64, 16, 3, 32), (65, 16, 3, 32),
    (80, 64, 10, 65), (32, 65, 50, 96), (12, 8, 1, 0),
]):
    pw, sa = rbytes(pl), rbytes(sl)
    valid = c > 0 and dl > 0
    dk = hashlib.pbkdf2_hmac("sha256", pw, sa, c, dklen=dl) if valid else b""
    pbkdf2_vecs.append({
        "id": f"b_{idx}", "password": pw.hex(), "salt": sa.hex(),
        "c": c, "dkLen": dl, "dk": dk.hex(), "valid": valid,
    })
for i in range(25):
    pw, sa = rbytes(rng.randint(0, 100)), rbytes(rng.randint(0, 80))
    c, dl = rng.choice([1, 2, 5, 17, 64]), rng.choice([1, 16, 31, 32, 33, 48, 64, 65])
    dk = hashlib.pbkdf2_hmac("sha256", pw, sa, c, dklen=dl)
    pbkdf2_vecs.append({
        "id": f"r_{i}", "password": pw.hex(), "salt": sa.hex(),
        "c": c, "dkLen": dl, "dk": dk.hex(), "valid": True,
    })
vectors["pbkdf2_hmacsha256"] = pbkdf2_vecs

# 11. scrypt
scrypt_vecs = []
for idx, (pl, sl, N, r, p, dl) in enumerate([
    (0, 0, 2, 1, 1, 32), (8, 4, 2, 1, 1, 1), (8, 4, 4, 1, 1, 32), (8, 4, 8, 1, 1, 64),
    (12, 10, 2, 2, 1, 32), (12, 10, 4, 2, 1, 65), (16, 16, 2, 1, 2, 32), (16, 16, 4, 1, 2, 48),
    (65, 32, 2, 1, 1, 32),
]):
    pw, sa = rbytes(pl), rbytes(sl)
    dk = hashlib.scrypt(pw, salt=sa, n=N, r=r, p=p, dklen=dl)
    scrypt_vecs.append({
        "id": f"b_{idx}", "password": pw.hex(), "salt": sa.hex(),
        "N": N, "r": r, "p": p, "dkLen": dl, "dk": dk.hex(), "valid": True,
    })
vectors["scrypt"] = scrypt_vecs

# 12. BLAKE2b
blake2b_vecs = []
for idx, (dl, kl, ml) in enumerate([
    (64, 0, 0), (32, 0, 0), (1, 0, 0), (64, 0, 1), (64, 0, 127), (64, 0, 128), (64, 0, 129),
    (64, 0, 255), (64, 0, 256), (64, 0, 257), (32, 0, 384), (48, 0, 385),
    (64, 1, 0), (64, 32, 0), (64, 64, 0), (64, 32, 1), (64, 32, 127), (64, 32, 128),
    (64, 32, 129), (64, 64, 256), (32, 64, 257), (16, 16, 128),
]):
    k, m = rbytes(kl), rbytes(ml)
    d = hashlib.blake2b(m, digest_size=dl, key=k).hexdigest()
    blake2b_vecs.append({"id": f"b_{idx}", "outLen": dl, "key": k.hex(), "msg": m.hex(), "digest": d})
for i in range(30):
    dl, kl, ml = rng.randint(1, 64), rng.choice([0, 0, 1, 16, 32, 64]), rng.randint(0, 400)
    k, m = rbytes(kl), rbytes(ml)
    blake2b_vecs.append({"id": f"r_{i}", "outLen": dl, "key": k.hex(), "msg": m.hex(), "digest": hashlib.blake2b(m, digest_size=dl, key=k).hexdigest()})
vectors["blake2b"] = blake2b_vecs

# 13. MGF1-SHA256 & MGF1-SHA512
mgf1_256_vecs = []
for idx, (sl, ml) in enumerate([(0, 0), (0, 1), (0, 31), (0, 32), (0, 33), (1, 64), (32, 65), (64, 100), (65, 128)]):
    s = rbytes(sl)
    mgf1_256_vecs.append({"id": f"b_{idx}", "seed": s.hex(), "maskLen": ml, "mask": mgf1(hashlib.sha256, s, ml).hex()})
vectors["mgf1_sha256"] = mgf1_256_vecs

mgf1_512_vecs = []
for idx, (sl, ml) in enumerate([(0, 0), (0, 1), (0, 63), (0, 64), (0, 65), (1, 128), (64, 129), (128, 200), (129, 256)]):
    s = rbytes(sl)
    mgf1_512_vecs.append({"id": f"b_{idx}", "seed": s.hex(), "maskLen": ml, "mask": mgf1(hashlib.sha512, s, ml).hex()})
vectors["mgf1_sha512"] = mgf1_512_vecs

# 14. AES-128 & AES-256 ECB single-block
aes128_vecs = []
for idx, (k, p) in enumerate([
    (bytes(16), bytes(16)), (b"\xff"*16, b"\xff"*16), (b"\x01" + bytes(15), bytes(16)),
    (bytes(16), b"\x80" + bytes(15)), (bytes(range(16)), bytes(range(0, 256, 16))),
]):
    ct = Cipher(algorithms.AES(k), modes.ECB()).encryptor().update(p)
    aes128_vecs.append({"id": f"b_{idx}", "key": k.hex(), "pt": p.hex(), "ct": ct.hex()})
for i in range(100):
    k, p = rbytes(16), rbytes(16)
    ct = Cipher(algorithms.AES(k), modes.ECB()).encryptor().update(p)
    aes128_vecs.append({"id": f"r_{i}", "key": k.hex(), "pt": p.hex(), "ct": ct.hex()})
vectors["aes128"] = aes128_vecs

aes256_vecs = []
for idx, (k, p) in enumerate([
    (bytes(32), bytes(16)), (b"\xff"*32, b"\xff"*16), (b"\x01" + bytes(31), bytes(16)),
    (bytes(32), b"\x80" + bytes(15)), (bytes(range(32)), bytes(range(0, 256, 16))),
]):
    ct = Cipher(algorithms.AES(k), modes.ECB()).encryptor().update(p)
    aes256_vecs.append({"id": f"b_{idx}", "key": k.hex(), "pt": p.hex(), "ct": ct.hex()})
for i in range(100):
    k, p = rbytes(32), rbytes(16)
    ct = Cipher(algorithms.AES(k), modes.ECB()).encryptor().update(p)
    aes256_vecs.append({"id": f"r_{i}", "key": k.hex(), "pt": p.hex(), "ct": ct.hex()})
vectors["aes256"] = aes256_vecs

# 15. ChaCha20, Poly1305, ChaCha20-Poly1305
chacha_vecs = []
for idx, (ctr, ml) in enumerate([
    (0, 0), (0, 1), (0, 63), (0, 64), (0, 65), (1, 127), (1, 128), (1, 129),
    (0xfffffffe, 128), (0xffffffff, 64),
]):
    k, n, pt = rbytes(32), rbytes(12), rbytes(ml)
    nonce16 = ctr.to_bytes(4, "little") + n
    ct = Cipher(algorithms.ChaCha20(k, nonce16), mode=None).encryptor().update(pt)
    chacha_vecs.append({"id": f"b_{idx}", "key": k.hex(), "counter": ctr, "nonce": n.hex(), "pt": pt.hex(), "ct": ct.hex()})
for i in range(30):
    k, n, pt = rbytes(32), rbytes(12), rbytes(rng.randint(0, 300))
    ctr = rng.randint(0, 100000)
    ct = Cipher(algorithms.ChaCha20(k, ctr.to_bytes(4, "little") + n), mode=None).encryptor().update(pt)
    chacha_vecs.append({"id": f"r_{i}", "key": k.hex(), "counter": ctr, "nonce": n.hex(), "pt": pt.hex(), "ct": ct.hex()})
vectors["chacha20"] = chacha_vecs

poly_vecs = []
for ml in [0, 1, 15, 16, 17, 31, 32, 33, 63, 64, 65, 128]:
    k, m = rbytes(32), rbytes(ml)
    poly_vecs.append({"id": f"b_{ml}", "key": k.hex(), "msg": m.hex(), "tag": Poly1305.generate_tag(k, m).hex()})
for i in range(30):
    k, m = rbytes(32), rbytes(rng.randint(0, 260))
    poly_vecs.append({"id": f"r_{i}", "key": k.hex(), "msg": m.hex(), "tag": Poly1305.generate_tag(k, m).hex()})
vectors["poly1305"] = poly_vecs

cc20p1305_vecs = []
for idx, (al, ml) in enumerate([
    (0, 0), (0, 1), (1, 0), (15, 15), (16, 16), (17, 17), (31, 63), (32, 64), (33, 65), (64, 128), (65, 129),
]):
    k, n, aad, pt = rbytes(32), rbytes(12), rbytes(al), rbytes(ml)
    out = ChaCha20Poly1305(k).encrypt(n, pt, aad)
    cc20p1305_vecs.append({"id": f"b_{idx}", "key": k.hex(), "nonce": n.hex(), "aad": aad.hex(), "pt": pt.hex(), "ct": out[:-16].hex(), "tag": out[-16:].hex()})
for i in range(40):
    k, n, aad, pt = rbytes(32), rbytes(12), rbytes(rng.randint(0, 100)), rbytes(rng.randint(0, 260))
    out = ChaCha20Poly1305(k).encrypt(n, pt, aad)
    cc20p1305_vecs.append({"id": f"r_{i}", "key": k.hex(), "nonce": n.hex(), "aad": aad.hex(), "pt": pt.hex(), "ct": out[:-16].hex(), "tag": out[-16:].hex()})
vectors["chacha20_poly1305"] = cc20p1305_vecs

# 16. AES-128-GCM-SIV and AES-256-GCM-SIV (RFC 8452 via AES-ECB)
for bits, name in [(128, "aes128_gcm_siv"), (256, "aes256_gcm_siv")]:
    vecs = []
    for idx, (al, ml) in enumerate([
        (0, 0), (0, 1), (1, 0), (15, 15), (16, 16), (17, 17), (31, 31), (32, 32), (33, 33), (48, 64), (65, 65),
    ]):
        k, n, aad, pt = rbytes(bits // 8), rbytes(12), rbytes(al), rbytes(ml)
        out = aes_gcm_siv_encrypt(k, n, pt, aad)
        vecs.append({"id": f"b_{idx}", "key": k.hex(), "nonce": n.hex(), "aad": aad.hex(), "pt": pt.hex(), "ct": out[:-16].hex(), "tag": out[-16:].hex()})
    for i in range(30):
        k, n, aad, pt = rbytes(bits // 8), rbytes(12), rbytes(rng.randint(0, 80)), rbytes(rng.randint(0, 160))
        out = aes_gcm_siv_encrypt(k, n, pt, aad)
        vecs.append({"id": f"r_{i}", "key": k.hex(), "nonce": n.hex(), "aad": aad.hex(), "pt": pt.hex(), "ct": out[:-16].hex(), "tag": out[-16:].hex()})
    vectors[name] = vecs

# 17. Ed25519
ed_vecs = []
for idx, ml in enumerate([0, 1, 32, 63, 64, 65, 127, 128, 129, 256] + [rng.randint(0, 200) for _ in range(20)]):
    sk_bytes = rbytes(32)
    sk = ed25519.Ed25519PrivateKey.from_private_bytes(sk_bytes)
    pk_bytes = sk.public_key().public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw)
    msg = rbytes(ml)
    sig = sk.sign(msg)
    ed_vecs.append({"id": f"ed_{idx}", "sk": sk_bytes.hex(), "pk": pk_bytes.hex(), "msg": msg.hex(), "sig": sig.hex()})
vectors["ed25519"] = ed_vecs

# 18. X25519
x25519_vecs = []
for idx in range(50):
    a_bytes, b_bytes = rbytes(32), rbytes(32)
    a = x25519.X25519PrivateKey.from_private_bytes(a_bytes)
    b = x25519.X25519PrivateKey.from_private_bytes(b_bytes)
    a_pub = a.public_key().public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw)
    b_pub = b.public_key().public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw)
    ss = a.exchange(b.public_key())
    assert ss == b.exchange(a.public_key())
    # Also test setting bit 255 on peer public key (must be masked by RFC 7748)
    b_pub_msb = bytearray(b_pub)
    b_pub_msb[31] ^= 0x80
    x25519_vecs.append({
        "id": f"x_{idx}",
        "a_sk": a_bytes.hex(), "a_pk": a_pub.hex(),
        "b_sk": b_bytes.hex(), "b_pk": b_pub.hex(),
        "b_pk_msb": bytes(b_pub_msb).hex(),
        "shared": ss.hex(),
    })
vectors["x25519"] = x25519_vecs

out = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else "diff_fuzz_vectors.json")
out.write_text(json.dumps(vectors, indent=2) + "\n", encoding="utf-8")
total = sum(len(v) for v in vectors.values())
print(f"Generated {total} differential fuzz vectors across {len(vectors)} suites -> {out}")
for k, v in vectors.items():
    print(f"  {k:22s}: {len(v)}")
