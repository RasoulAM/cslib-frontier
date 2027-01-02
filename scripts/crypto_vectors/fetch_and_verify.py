#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Data-only pinned fetcher, SHA-256 verifier, and report summarizer for nightly crypto vectors.

SECURITY INVARIANTS:
- Clones external test-vector repositories strictly as DATA ONLY (`-c core.symlinks=false`,
  `--no-checkout`, commit-SHA pinned, sparse-checkout for large repos) and NEVER executes any
  script, build file, or binary from fetched vector repositories.
- Rejects symlinks and path traversal (`..` or absolute paths) before reading any file.
- Verifies commit SHA, license SHA-256 (when pinned), and every pinned vector file's SHA-256
  before any Lean runner executes.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time
import urllib.error
import urllib.request

SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
COMMIT_SHA_RE = re.compile(r"^[0-9a-f]{40}$")
MAX_RFC_BYTES = 2 * 1024 * 1024

# Mapping from `acvp_rfc_pin.json` repository keys to the directory names expected by
# `extract_acvp_rfc.py` under `--rfc-dir` (or `--acvp-dir` for `usnistgov/ACVP-Server`).
ACVP_RFC_REPO_DEST: dict[str, str] = {
    "cfrg/draft-irtf-cfrg-hpke": "hpke",
    "C2SP/CCTV": "cctv",
    "mlswg/mls-implementations": "mls",
    "BLAKE2/BLAKE2": "blake2",
    "sframe-wg/sframe": "sframe",
}

ACVP_SYMMETRIC_SUITES: frozenset[str] = frozenset({
    "ACVP-AES-CBC-1.0",
    "ACVP-AES-CFB128-1.0",
    "ACVP-AES-CTR-1.0",
    "ACVP-AES-ECB-1.0",
    "ACVP-AES-GCM-1.0",
    "ACVP-AES-GCM-SIV-1.0",
    "ACVP-AES-OFB-1.0",
    "CMAC-AES-1.0",
    "HMAC-SHA2-256-2.0",
    "HMAC-SHA2-512-2.0",
    "KDA-HKDF-Sp800-56Cr2",
    "SHA2-256-1.0",
    "SHA2-512-1.0",
    "SHA3-224-2.0",
    "SHA3-256-2.0",
    "SHA3-384-2.0",
    "SHA3-512-2.0",
    "SHAKE-128-FIPS202",
    "SHAKE-256-FIPS202",
    "ctrDRBG-1.0",
})

ACVP_MLKEM_SUITES = frozenset({"ML-KEM-keyGen-FIPS203", "ML-KEM-encapDecap-FIPS203"})

GROUP_REPOS: dict[str, frozenset[str]] = {
    "mlkem": frozenset({"usnistgov/ACVP-Server"}),
    "symmetric": frozenset({"usnistgov/ACVP-Server", "cfrg/draft-irtf-cfrg-hpke", "BLAKE2/BLAKE2"}),
    "protocols": frozenset({
        "cfrg/draft-irtf-cfrg-hpke",
        "C2SP/CCTV",
        "mlswg/mls-implementations",
        "sframe-wg/sframe",
    }),
    "all": frozenset({
        "usnistgov/ACVP-Server",
        "cfrg/draft-irtf-cfrg-hpke",
        "C2SP/CCTV",
        "mlswg/mls-implementations",
        "BLAKE2/BLAKE2",
        "sframe-wg/sframe",
    }),
}

GROUP_RFCS: dict[str, frozenset[str]] = {
    "mlkem": frozenset(),
    "symmetric": frozenset({"rfc5869.txt", "rfc7914.txt", "rfc9106.txt"}),
    "protocols": frozenset({
        "rfc9380.txt",
        "rfc9381.txt",
        "rfc9496.txt",
        "rfc9497.txt",
        "rfc9578.txt",
        "rfc9591.txt",
        "rfc9807.txt",
    }),
}


ALLOWED_DATA_SUFFIXES: tuple[str, ...] = (".json", ".txt", ".txt.gz", ".md")


def _is_allowed_data_rel(rel: str) -> bool:
    return rel.endswith(ALLOWED_DATA_SUFFIXES) or Path(rel).name == "LICENSE"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def safe_rel_path(root: Path, rel: str) -> Path:
    """Resolve `rel` strictly inside `root`, rejecting absolute paths, traversal, and symlinks."""
    if not rel or rel.startswith("/") or "\\" in rel:
        raise ValueError(f"unsafe relative path: {rel!r}")
    parts = Path(rel).parts
    if any(p in ("", ".", "..") for p in parts):
        raise ValueError(f"path traversal rejected: {rel!r}")
    root_resolved = root.resolve()
    cur = root_resolved
    for part in parts:
        cur = cur / part
        if cur.is_symlink():
            raise ValueError(f"symlink rejected: {cur}")
    resolved = cur.resolve()
    try:
        resolved.relative_to(root_resolved)
    except ValueError as exc:
        raise ValueError(f"path escapes root {root_resolved}: {rel!r}") from exc
    return resolved


def anchor_sparse_patterns(sparse_paths: list[str]) -> list[str]:
    """Anchor `--no-cone` sparse-checkout patterns at the repository root with a leading `/`."""
    anchored: list[str] = []
    for rel in sparse_paths:
        if not rel or rel.startswith("/") or "\\" in rel:
            raise ValueError(f"unsafe sparse-checkout path: {rel!r}")
        parts = Path(rel).parts
        if any(p in ("", ".", "..") for p in parts):
            raise ValueError(f"path traversal rejected in sparse-checkout: {rel!r}")
        anchored.append("/" + rel)
    return anchored


def _clone_pinned_data_only(url: str, commit: str, dest: Path, sparse_paths: list[str] | None = None) -> None:
    """Clone a pinned commit strictly as data (`-c core.symlinks=false`, zero hooks/filters)."""
    if not url.startswith("https://"):
        raise ValueError(f"non-HTTPS vector repository URL rejected: {url!r}")
    if not COMMIT_SHA_RE.fullmatch(commit):
        raise ValueError(f"invalid 40-char commit SHA: {commit!r}")
    anchored = anchor_sparse_patterns(sparse_paths) if sparse_paths else None
    if (dest / ".git").exists():
        head = subprocess.check_output(["git", "-C", str(dest), "rev-parse", "HEAD"], text=True).strip()
        if head != commit:
            raise RuntimeError(f"existing clone at {dest} is at {head}, expected {commit}")
        if anchored is not None:
            existing_out = subprocess.run(
                ["git", "-C", str(dest), "sparse-checkout", "list"],
                capture_output=True,
                text=True,
                check=False,
            )
            existing = [line.strip() for line in existing_out.stdout.splitlines() if line.strip()]
            normalized_existing = [p if p.startswith("/") else "/" + p for p in existing]
            merged = sorted(set(normalized_existing) | set(anchored))
            subprocess.run(["git", "-C", str(dest), "sparse-checkout", "init", "--no-cone"], check=True)
            subprocess.run(
                ["git", "-C", str(dest), "-c", "core.symlinks=false",
                 "sparse-checkout", "set", "--no-cone", "--", *merged],
                check=True,
            )
            for rel in sparse_paths or []:
                p = safe_rel_path(dest, rel)
                if not p.is_file():
                    raise RuntimeError(f"sparse-checkout did not materialize {rel!r} in {dest}")
        return
    dest.parent.mkdir(parents=True, exist_ok=True)
    cmd = [
        "git", "clone", "--no-checkout", "--filter=blob:none",
        "-c", "core.symlinks=false",
        "-c", "core.hooksPath=/dev/null",
        url, str(dest),
    ]
    subprocess.run(cmd, check=True)
    if anchored is not None:
        subprocess.run(["git", "-C", str(dest), "sparse-checkout", "init", "--no-cone"], check=True)
        subprocess.run(
            ["git", "-C", str(dest), "sparse-checkout", "set", "--no-cone", "--", *anchored],
            check=True,
        )
    subprocess.run(["git", "-C", str(dest), "fetch", "--depth", "1", "origin", commit], check=True)
    subprocess.run(["git", "-C", str(dest), "-c", "core.symlinks=false", "checkout", "--detach", commit], check=True)


def verify_wycheproof(pin_path: Path, clone_dir: Path) -> int:
    """Verify Wycheproof commit SHA, LICENSE SHA-256, and all pinned vector JSON SHA-256s."""
    pin = json.loads(pin_path.read_text(encoding="utf-8"))
    expected_commit = str(pin["commit"])
    if not COMMIT_SHA_RE.fullmatch(expected_commit):
        raise ValueError(f"invalid pinned commit SHA: {expected_commit!r}")
    head = subprocess.check_output(["git", "-C", str(clone_dir), "rev-parse", "HEAD"], text=True).strip()
    if head != expected_commit:
        raise ValueError(f"Wycheproof commit mismatch: got {head}, expected {expected_commit}")

    lic_path = safe_rel_path(clone_dir, "LICENSE")
    if not lic_path.is_file():
        raise ValueError(f"missing Wycheproof LICENSE at {lic_path}")
    got_lic = sha256_file(lic_path)
    if got_lic != pin["license_file_sha256"]:
        raise ValueError(f"LICENSE SHA-256 mismatch: got {got_lic}, expected {pin['license_file_sha256']}")

    vector_files = pin["vector_files"]
    for rel, meta in sorted(vector_files.items()):
        p = safe_rel_path(clone_dir, rel)
        if not p.is_file():
            raise ValueError(f"missing pinned vector file: {rel}")
        exp_sha = str(meta["sha256"])
        if not SHA256_RE.fullmatch(exp_sha):
            raise ValueError(f"invalid pinned SHA-256 for {rel}: {exp_sha!r}")
        got = sha256_file(p)
        if got != exp_sha:
            raise ValueError(f"SHA-256 mismatch for {rel}: got {got}, expected {exp_sha}")
    return len(vector_files)


def _download_pinned_file(url: str, dest: Path, expected_sha: str) -> None:
    if not url.startswith("https://"):
        raise ValueError(f"non-HTTPS document URL rejected: {url!r}")
    if not SHA256_RE.fullmatch(expected_sha):
        raise ValueError(f"invalid pinned SHA-256: {expected_sha!r}")
    dest.parent.mkdir(parents=True, exist_ok=True)
    if dest.exists():
        if dest.is_symlink():
            raise ValueError(f"symlink rejected at {dest}")
        if sha256_file(dest) == expected_sha:
            return
    last_err: Exception | None = None
    for attempt in range(3):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "cslib-frontier-crypto-vectors/1.0"})
            with urllib.request.urlopen(req, timeout=30) as resp:
                data = resp.read(MAX_RFC_BYTES + 1)
            if len(data) > MAX_RFC_BYTES:
                raise ValueError(f"downloaded file exceeds {MAX_RFC_BYTES} bytes: {url}")
            got = hashlib.sha256(data).hexdigest()
            if got != expected_sha:
                raise ValueError(f"SHA-256 mismatch for {url}: got {got}, expected {expected_sha}")
            dest.write_bytes(data)
            return
        except (urllib.error.URLError, TimeoutError, OSError) as exc:
            last_err = exc
            time.sleep(2 * (attempt + 1))
    raise RuntimeError(f"failed to fetch {url}: {last_err}")


def fetch_and_verify_acvp_rfc(
    pin_path: Path,
    acvp_root: Path,
    rfc_root: Path,
    *,
    group: str = "all",
    verify_only: bool = False,
) -> tuple[int, int]:
    """Fetch (unless `verify_only`) and SHA-256-verify pinned ACVP/CFRG/RFC vector data."""
    pin = json.loads(pin_path.read_text(encoding="utf-8"))
    selected_repos = GROUP_REPOS[group]
    repos_cfg = pin["repositories"]
    verified_files = 0

    for repo_key in sorted(selected_repos):
        if repo_key not in repos_cfg:
            raise ValueError(f"repository {repo_key!r} missing from {pin_path}")
        meta = repos_cfg[repo_key]
        commit = str(meta["commit_sha"])
        url = str(meta["url"])

        if repo_key == "usnistgov/ACVP-Server":
            dest = acvp_root
            suites = meta["suites"]
            if group == "mlkem":
                if missing := ACVP_MLKEM_SUITES.difference(suites):
                    raise ValueError(f"missing ML-KEM suite pins: {sorted(missing)}")
                wanted_suites = sorted(ACVP_MLKEM_SUITES)
            elif group == "symmetric":
                wanted_suites = sorted(ACVP_SYMMETRIC_SUITES & set(suites))
            else:
                wanted_suites = sorted(suites)
            sparse = [f"gen-val/json-files/{s}/internalProjection.json" for s in wanted_suites]
            if not verify_only:
                _clone_pinned_data_only(url, commit, dest, sparse_paths=sparse)
            head = subprocess.check_output(["git", "-C", str(dest), "rev-parse", "HEAD"], text=True).strip()
            if head != commit:
                raise ValueError(f"{repo_key} commit mismatch: got {head}, expected {commit}")
            for s in wanted_suites:
                rel = f"gen-val/json-files/{s}/internalProjection.json"
                p = safe_rel_path(dest, rel)
                if not p.is_file():
                    raise ValueError(f"missing ACVP vector file: {rel}")
                exp_sha = str(suites[s]["internalProjection_sha256"])
                got = sha256_file(p)
                if got != exp_sha:
                    raise ValueError(f"ACVP SHA-256 mismatch for {rel}: got {got}, expected {exp_sha}")
                verified_files += 1
        else:
            dest_name = ACVP_RFC_REPO_DEST[repo_key]
            dest = rfc_root / dest_name
            files_map = meta["files"]
            # Fail closed on any pinned entry that is not an allowed vector data file.
            data_rels = sorted(files_map)
            for rel in data_rels:
                if not _is_allowed_data_rel(rel):
                    raise ValueError(f"disallowed non-data pinned file {repo_key}:{rel}")
            if not verify_only:
                _clone_pinned_data_only(url, commit, dest, sparse_paths=data_rels)
            head = subprocess.check_output(["git", "-C", str(dest), "rev-parse", "HEAD"], text=True).strip()
            if head != commit:
                raise ValueError(f"{repo_key} commit mismatch: got {head}, expected {commit}")
            for rel in data_rels:
                p = safe_rel_path(dest, rel)
                if not p.is_file():
                    raise ValueError(f"missing pinned vector file {repo_key}:{rel}")
                exp_sha = str(files_map[rel])
                got = sha256_file(p)
                if got != exp_sha:
                    raise ValueError(f"SHA-256 mismatch for {repo_key}:{rel}: got {got}, expected {exp_sha}")
                verified_files += 1

    rfc_docs = pin["rfc_documents"]
    wanted_rfcs = sorted(GROUP_RFCS[group]) if group in GROUP_RFCS else sorted(rfc_docs)
    rfcs_dir = rfc_root / "rfcs"
    if rfcs_dir.is_symlink():
        raise ValueError(f"symlink rejected: {rfcs_dir}")
    if not verify_only:
        rfcs_dir.mkdir(parents=True, exist_ok=True)
    verified_rfcs = 0
    for fname in wanted_rfcs:
        doc = rfc_docs[fname]
        dest = safe_rel_path(rfcs_dir, fname)
        exp_sha = str(doc["sha256"])
        if verify_only:
            if not dest.is_file():
                raise ValueError(f"missing RFC document: {fname}")
            got = sha256_file(dest)
            if got != exp_sha:
                raise ValueError(f"RFC SHA-256 mismatch for {fname}: got {got}, expected {exp_sha}")
        else:
            _download_pinned_file(str(doc["url"]), dest, exp_sha)
        verified_rfcs += 1

    return verified_files, verified_rfcs


def summarize_results(
    results_dir: Path,
    *,
    allowlist_path: Path | None = None,
) -> tuple[str, int, int, int]:
    """Summarize runner JSON reports into Markdown.

    Returns `(markdown, total_vectors, total_failures, unexpected_failures)`.
    """
    allowed_keys: set[tuple[str, str]] = set()
    if allowlist_path is not None:
        if not allowlist_path.is_file():
            raise FileNotFoundError(f"allowlist file not found: {allowlist_path}")
        allow_data = json.loads(allowlist_path.read_text(encoding="utf-8"))
        for entry in allow_data.get("known_failures", []):
            suite = str(entry["suite"])
            for cid in entry.get("case_ids", []):
                allowed_keys.add((suite, str(cid)))

    rows: list[tuple[str, str, int, int, int]] = []
    unexpected_lines: list[str] = []
    total_vectors = 0
    total_failures = 0
    unexpected_failures = 0

    for json_path in sorted(results_dir.glob("*_results.json")):
        payload = json.loads(json_path.read_text(encoding="utf-8"))
        suite_entries: list[dict[str, object]] = []
        top_failures: list[dict[str, object]] = []
        if isinstance(payload, list):
            suite_entries = [x for x in payload if isinstance(x, dict)]
        elif isinstance(payload, dict):
            raw_suites = payload.get("suites")
            if isinstance(raw_suites, list):
                suite_entries = [x for x in raw_suites if isinstance(x, dict)]
            raw_fails = payload.get("failures")
            if isinstance(raw_fails, list):
                top_failures = [x for x in raw_fails if isinstance(x, dict)]

        fails_by_suite: dict[str, list[dict[str, object]]] = {}
        for f in top_failures:
            fails_by_suite.setdefault(str(f.get("suite") or ""), []).append(f)

        consumed_top_suites: set[str] = set()
        for entry in suite_entries:
            suite_name = str(entry.get("suite") or entry.get("primitive") or json_path.stem)
            vrun = int(entry.get("vectors_run") or entry.get("run") or 0)
            efails = entry.get("failures")
            if isinstance(efails, list):
                fail_list = [x for x in efails if isinstance(x, dict)]
            else:
                fail_list = fails_by_suite.get(suite_name, [])
                consumed_top_suites.add(suite_name)
            fcount = int(entry.get("failure_count") or entry.get("vectors_failed") or len(fail_list))
            unexp = 0
            for f in fail_list:
                f_suite = str(f.get("suite") or suite_name)
                cid = str(f.get("tcId") if "tcId" in f else f.get("case_id", f.get("id", "unknown")))
                if (f_suite, cid) not in allowed_keys:
                    unexp += 1
                    unexpected_lines.append(f"- `{f_suite}` case `{cid}` ({json_path.name})")
            if fcount > len(fail_list):
                unexp += fcount - len(fail_list)
                unexpected_lines.append(f"- `{suite_name}` had {fcount - len(fail_list)} unlisted failure(s)")
            rows.append((json_path.stem, suite_name, vrun, fcount, unexp))
            total_vectors += vrun
            total_failures += fcount
            unexpected_failures += unexp

        for orphan_suite, orphan_fails in sorted(fails_by_suite.items()):
            if orphan_suite in consumed_top_suites:
                continue
            display_suite = orphan_suite or json_path.stem
            unexp = 0
            for f in orphan_fails:
                f_suite = str(f.get("suite") or display_suite)
                cid = str(f.get("tcId") if "tcId" in f else f.get("case_id", f.get("id", "unknown")))
                if (f_suite, cid) not in allowed_keys:
                    unexp += 1
                    unexpected_lines.append(f"- `{f_suite}` case `{cid}` ({json_path.name})")
            rows.append((json_path.stem, display_suite, 0, len(orphan_fails), unexp))
            total_failures += len(orphan_fails)
            unexpected_failures += unexp

    md_lines = [
        "### Nightly Crypto Test-Vector Summary",
        "",
        f"Executed **{total_vectors:,}** vectors across **{len(rows)}** suite(s): "
        f"**{total_failures}** total failure(s), **{unexpected_failures}** unexpected regression(s).",
        "",
        "| Runner | Suite | Vectors | Failures | Unexpected |",
        "| --- | --- | ---: | ---: | ---: |",
    ]
    for runner, suite_name, vrun, fcount, unexp in rows:
        md_lines.append(f"| `{runner}` | `{suite_name}` | {vrun:,} | {fcount} | {unexp} |")
    if unexpected_lines:
        md_lines.extend(["", "#### Unexpected Failures", *unexpected_lines[:50]])
    return "\n".join(md_lines) + "\n", total_vectors, total_failures, unexpected_failures


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_wp = sub.add_parser("wycheproof", help="Fetch and verify pinned C2SP Wycheproof JSON vectors.")
    p_wp.add_argument("--pin", type=Path, required=True)
    p_wp.add_argument("--dest", type=Path, required=True)
    p_wp.add_argument("--verify-only", action="store_true")

    p_acvp = sub.add_parser("acvp-rfc", help="Fetch and verify pinned NIST ACVP and RFC/CFRG vectors.")
    p_acvp.add_argument("--pin", type=Path, required=True)
    p_acvp.add_argument("--acvp-dest", type=Path, required=True)
    p_acvp.add_argument("--rfc-dest", type=Path, required=True)
    p_acvp.add_argument("--group", choices=tuple(GROUP_REPOS), default="all")
    p_acvp.add_argument("--verify-only", action="store_true")

    p_sum = sub.add_parser("summarize", help="Summarize JSON vector reports and gate on unexpected failures.")
    p_sum.add_argument("--results-dir", type=Path, required=True)
    p_sum.add_argument("--allowlist", type=Path, default=None)
    p_sum.add_argument("--summary-file", type=Path, default=None)
    p_sum.add_argument("--strict", action="store_true")

    args = ap.parse_args(argv)
    if args.cmd == "wycheproof":
        pin = json.loads(args.pin.read_text(encoding="utf-8"))
        if not args.verify_only:
            sparse = ["LICENSE", *sorted(pin["vector_files"].keys())]
            _clone_pinned_data_only(str(pin["source_repo"]) + ".git", str(pin["commit"]), args.dest, sparse_paths=sparse)
        count = verify_wycheproof(args.pin, args.dest)
        print(f"Verified Wycheproof commit {pin['commit']} ({count} pinned JSON files).")
        return 0

    if args.cmd == "acvp-rfc":
        vfiles, vrfcs = fetch_and_verify_acvp_rfc(
            args.pin,
            args.acvp_dest,
            args.rfc_dest,
            group=args.group,
            verify_only=args.verify_only,
        )
        print(f"Verified {vfiles} pinned repo vector files and {vrfcs} pinned RFC documents (group={args.group}).")
        return 0

    result_files = sorted(args.results_dir.glob("*_results.json"))
    md, total_v, total_f, unexp_f = summarize_results(args.results_dir, allowlist_path=args.allowlist)
    print(md, end="")
    if args.summary_file is not None:
        args.summary_file.parent.mkdir(parents=True, exist_ok=True)
        with args.summary_file.open("a", encoding="utf-8") as fh:
            fh.write("\n" + md)
    if args.strict:
        if not result_files:
            print(f"ERROR: no *_results.json files found in {args.results_dir}.", file=sys.stderr)
            return 1
        if unexp_f > 0:
            print(
                f"ERROR: {unexp_f} unexpected crypto vector failure(s) out of {total_v} run ({total_f} total).",
                file=sys.stderr,
            )
            return 1
        if total_v == 0:
            print(f"ERROR: zero crypto vectors executed across {len(result_files)} report file(s).", file=sys.stderr)
            return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
