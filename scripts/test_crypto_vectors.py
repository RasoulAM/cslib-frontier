# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit tests for nightly crypto test-vector pin verification, summary gating, and workflow."""

from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
CV_DIR = ROOT / "scripts" / "crypto_vectors"
sys.path.insert(0, str(CV_DIR))
import fetch_and_verify as fav  # noqa: E402

SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
COMMIT_RE = re.compile(r"^[0-9a-f]{40}$")


class CryptoVectorPinTests(unittest.TestCase):
    """Validate pinned manifests, fail-closed SHA-256 verification, and regression gating."""

    def test_wycheproof_pin_manifest_schema(self):
        pin = json.loads((CV_DIR / "wycheproof_pin.json").read_text(encoding="utf-8"))
        self.assertTrue(str(pin["source_repo"]).startswith("https://"))
        self.assertRegex(str(pin["commit"]), COMMIT_RE)
        self.assertRegex(str(pin["license_file_sha256"]), SHA256_RE)
        self.assertTrue(pin["data_only_fetch"])
        self.assertGreaterEqual(len(pin["vector_files"]), 15)
        for rel, meta in pin["vector_files"].items():
            self.assertFalse(rel.startswith("/"))
            self.assertNotIn("..", Path(rel).parts)
            self.assertRegex(str(meta["sha256"]), SHA256_RE)

    def test_acvp_rfc_pin_manifest_schema(self):
        pin = json.loads((CV_DIR / "acvp_rfc_pin.json").read_text(encoding="utf-8"))
        repos = pin["repositories"]
        self.assertIn("usnistgov/ACVP-Server", repos)
        for key, meta in repos.items():
            self.assertTrue(str(meta["url"]).startswith("https://"), key)
            self.assertRegex(str(meta["commit_sha"]), COMMIT_RE, key)
            if "suites" in meta:
                for suite_name, digests in meta["suites"].items():
                    self.assertRegex(str(digests["internalProjection_sha256"]), SHA256_RE, suite_name)
            if "files" in meta:
                for rel, digest in meta["files"].items():
                    self.assertFalse(rel.startswith("/"), rel)
                    self.assertNotIn("..", Path(rel).parts, rel)
                    self.assertRegex(str(digest), SHA256_RE, rel)
        for fname, doc in pin["rfc_documents"].items():
            self.assertTrue(str(doc["url"]).startswith("https://"), fname)
            self.assertRegex(str(doc["sha256"]), SHA256_RE, fname)

    def test_verify_wycheproof_happy_path_and_tamper_rejection(self):
        with tempfile.TemporaryDirectory(prefix="crypto-vectors-test-") as td:
            root = Path(td)
            repo = root / "wp"
            repo.mkdir()
            env = os.environ.copy()
            env.update({
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "t@example.invalid",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "t@example.invalid",
            })
            subprocess.run(["git", "init", "-q", "-b", "main"], cwd=repo, check=True, env=env)
            lic = b"Apache License 2.0\n"
            vec = b'{"testGroups": []}\n'
            (repo / "LICENSE").write_bytes(lic)
            (repo / "testvectors_v1").mkdir()
            (repo / "testvectors_v1" / "demo.json").write_bytes(vec)
            subprocess.run(["git", "add", "."], cwd=repo, check=True, env=env)
            subprocess.run(["git", "commit", "-qm", "init"], cwd=repo, check=True, env=env)
            commit = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()

            pin_file = root / "pin.json"
            pin_data = {
                "source_repo": "https://github.com/C2SP/wycheproof",
                "commit": commit,
                "license": "Apache-2.0",
                "license_file_sha256": hashlib.sha256(lic).hexdigest(),
                "data_only_fetch": True,
                "vector_files": {
                    "testvectors_v1/demo.json": {"sha256": hashlib.sha256(vec).hexdigest()},
                },
            }
            pin_file.write_text(json.dumps(pin_data), encoding="utf-8")
            self.assertEqual(fav.verify_wycheproof(pin_file, repo), 1)

            # Tampered vector file must fail closed.
            (repo / "testvectors_v1" / "demo.json").write_bytes(b'{"tampered": true}\n')
            with self.assertRaises(ValueError):
                fav.verify_wycheproof(pin_file, repo)

            # Symlinked vector file must fail closed.
            target = root / "outside.json"
            target.write_bytes(vec)
            (repo / "testvectors_v1" / "demo.json").unlink()
            (repo / "testvectors_v1" / "demo.json").symlink_to(target)
            with self.assertRaises(ValueError):
                fav.verify_wycheproof(pin_file, repo)

            # Path traversal in pin must fail closed.
            pin_data["vector_files"] = {"../outside.json": {"sha256": hashlib.sha256(vec).hexdigest()}}
            pin_file.write_text(json.dumps(pin_data), encoding="utf-8")
            with self.assertRaises(ValueError):
                fav.verify_wycheproof(pin_file, repo)

    def test_summarize_allowlist_and_unexpected_regression_gating(self):
        with tempfile.TemporaryDirectory(prefix="crypto-vectors-sum-") as td:
            root = Path(td)
            allow = root / "known.json"
            allow.write_text(
                json.dumps({
                    "known_failures": [
                        {"suite": "chacha20_counter_test.json", "case_ids": ["40", "41"]},
                    ]
                }),
                encoding="utf-8",
            )
            # Only allowlisted failures -> strict exits 0.
            (root / "wycheproof_results.json").write_text(
                json.dumps([
                    {
                        "suite": "chacha20_counter_test.json",
                        "vectors_run": 42,
                        "failure_count": 2,
                        "failures": [{"suite": "chacha20_counter_test.json", "tcId": 40}, {"suite": "chacha20_counter_test.json", "tcId": 41}],
                    }
                ]),
                encoding="utf-8",
            )
            md, total_v, total_f, unexp_f = fav.summarize_results(root, allowlist_path=allow)
            self.assertEqual((total_v, total_f, unexp_f), (42, 2, 0))
            self.assertIn("chacha20_counter_test.json", md)
            self.assertEqual(
                fav.main(["summarize", "--results-dir", str(root), "--allowlist", str(allow), "--strict"]),
                0,
            )

            # Adding one unexpected regression -> strict exits 1.
            (root / "symmetric_results.json").write_text(
                json.dumps({
                    "runner": "SymmetricRunner.lean",
                    "suites": [{"suite": "fips180_4_sha2", "vectors_run": 10, "vectors_failed": 1}],
                    "failures": [{"suite": "fips180_4_sha2", "case_id": "SHA2_tc99"}],
                }),
                encoding="utf-8",
            )
            md2, total_v2, total_f2, unexp_f2 = fav.summarize_results(root, allowlist_path=allow)
            self.assertEqual((total_v2, total_f2, unexp_f2), (52, 3, 1))
            self.assertIn("SHA2_tc99", md2)
            self.assertEqual(
                fav.main(["summarize", "--results-dir", str(root), "--allowlist", str(allow), "--strict"]),
                1,
            )

    def test_workflow_references_existing_runners_and_pins(self):
        wf = (ROOT / ".github" / "workflows" / "crypto-vectors.yml").read_text(encoding="utf-8")
        for expected in (
            "scripts/crypto_vectors/fetch_and_verify.py",
            "scripts/crypto_vectors/wycheproof_pin.json",
            "scripts/crypto_vectors/acvp_rfc_pin.json",
            "scripts/crypto_vectors/known_failures.json",
            "scripts/crypto_vectors/extract_cobblestone.py",
            "scripts/crypto_vectors/gen_diff_fuzz.py",
            "scripts/crypto_vectors/extract_acvp_rfc.py",
            "scripts/crypto_vectors/Harness_Wycheproof.lean",
            "scripts/crypto_vectors/Harness_DiffFuzz.lean",
            "scripts/crypto_vectors/Harness_MLKEM.lean",
            "scripts/crypto_vectors/Harness_MLDSA.lean",
            "scripts/crypto_vectors/SymmetricRunner.lean",
            "scripts/crypto_vectors/ProtocolsRunner.lean",
            "scripts/cache/get_mathlib.py --lean-action",
            "scripts/cache/get-missing.sh",
        ):
            self.assertIn(expected, wf)
            path_part = expected.split()[0]
            self.assertTrue((ROOT / path_part).is_file(), f"missing {path_part}")

    def test_wycheproof_pin_trailing_newline_and_no_dead_acvp_pins(self):
        self.assertTrue((CV_DIR / "wycheproof_pin.json").read_bytes().endswith(b"\n"))
        pin = json.loads((CV_DIR / "acvp_rfc_pin.json").read_text(encoding="utf-8"))
        self.assertEqual(set(pin["repositories"]), set(fav.GROUP_REPOS["all"]))
        acvp_suites = set(pin["repositories"]["usnistgov/ACVP-Server"]["suites"])
        self.assertTrue(fav.ACVP_MLKEM_SUITES.isdisjoint(fav.ACVP_SYMMETRIC_SUITES))
        self.assertEqual(acvp_suites, fav.ACVP_SYMMETRIC_SUITES | fav.ACVP_MLKEM_SUITES)
        expected_rfcs = set(fav.GROUP_RFCS["symmetric"]) | set(fav.GROUP_RFCS["protocols"])
        self.assertEqual(set(pin["rfc_documents"]), expected_rfcs)
        forbidden_suffixes = (".go", ".py", ".rs", ".patch", "go.mod", "go.sum", "Cargo.toml", "Cargo.lock")
        for repo_key, meta in pin["repositories"].items():
            for rel in meta.get("files", {}):
                self.assertFalse(rel.endswith(forbidden_suffixes), f"non-data pin {repo_key}:{rel}")

    def test_mlkem_group_verifies_both_projections_before_the_nightly_run(self):
        wf = (ROOT / ".github" / "workflows" / "crypto-vectors.yml").read_text(encoding="utf-8")
        self.assertLess(wf.index("--group mlkem"), wf.index("Harness_MLKEM.lean"))
        with tempfile.TemporaryDirectory(prefix="crypto-vectors-mlkem-") as td:
            root = Path(td)
            pin = json.loads((CV_DIR / "acvp_rfc_pin.json").read_text(encoding="utf-8"))
            repo = pin["repositories"]["usnistgov/ACVP-Server"]
            suites = repo["suites"]
            selected = ("ML-KEM-keyGen-FIPS203", "ML-KEM-encapDecap-FIPS203")
            for name in selected:
                data = root / "gen-val" / "json-files" / name / "internalProjection.json"
                data.parent.mkdir(parents=True)
                data.write_bytes(name.encode())
                suites[name]["internalProjection_sha256"] = fav.sha256_file(data)

            def verify():
                manifest = root / "pin.json"
                manifest.write_text(json.dumps(pin), encoding="utf-8")
                with mock.patch.object(fav.subprocess, "check_output", return_value=repo["commit_sha"]):
                    return fav.fetch_and_verify_acvp_rfc(
                        manifest, root, root / "rfc", group="mlkem", verify_only=True
                    )

            self.assertEqual(verify(), (2, 0))
            for name in selected:
                saved = suites.pop(name)
                with self.assertRaisesRegex(ValueError, "missing ML-KEM suite pins"):
                    verify()
                suites[name] = {"internalProjection_sha256": "0" * 64}
                with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                    verify()
                suites[name] = saved

    def test_rfc_download_rejects_path_traversal_on_fresh_dir(self):
        with tempfile.TemporaryDirectory(prefix="crypto-vectors-rfc-") as td:
            root = Path(td)
            rfc_root = root / "fresh_rfc_root"
            self.assertFalse((rfc_root / "rfcs").exists())
            pin_file = root / "pin.json"
            bad_pin = {
                "repositories": {},
                "rfc_documents": {
                    "../escape.txt": {
                        "url": "https://www.rfc-editor.org/rfc/rfc5869.txt",
                        "sha256": "0" * 64,
                    },
                },
            }
            pin_file.write_text(json.dumps(bad_pin), encoding="utf-8")
            with mock.patch.dict(fav.GROUP_REPOS, {"all": frozenset()}):
                with mock.patch.object(fav, "_download_pinned_file") as dl_mock:
                    with self.assertRaises(ValueError):
                        fav.fetch_and_verify_acvp_rfc(
                            pin_file, root / "acvp", rfc_root, group="all", verify_only=False
                        )
                    dl_mock.assert_not_called()

            # Absolute path must also fail closed on a fresh directory.
            rfc_root2 = root / "fresh_rfc_root2"
            bad_pin["rfc_documents"] = {
                "/etc/passwd": {
                    "url": "https://www.rfc-editor.org/rfc/rfc5869.txt",
                    "sha256": "0" * 64,
                },
            }
            pin_file.write_text(json.dumps(bad_pin), encoding="utf-8")
            with mock.patch.dict(fav.GROUP_REPOS, {"all": frozenset()}):
                with mock.patch.object(fav, "_download_pinned_file") as dl_mock:
                    with self.assertRaises(ValueError):
                        fav.fetch_and_verify_acvp_rfc(
                            pin_file, root / "acvp", rfc_root2, group="all", verify_only=False
                        )
                    dl_mock.assert_not_called()

    def test_sparse_anchoring_and_wider_rerun_materializes_files(self):
        self.assertEqual(
            fav.anchor_sparse_patterns(["LICENSE", "test-vectors/a.json"]),
            ["/LICENSE", "/test-vectors/a.json"],
        )
        for bad in ("/abs.json", "../up.json", "sub/../up.json", r"a\b.json", ""):
            with self.assertRaises(ValueError):
                fav.anchor_sparse_patterns([bad])

        with tempfile.TemporaryDirectory(prefix="crypto-vectors-sparse-") as td:
            root = Path(td)
            repo = root / "repo"
            repo.mkdir()
            env = os.environ.copy()
            env.update({
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "t@example.invalid",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "t@example.invalid",
            })
            subprocess.run(["git", "init", "-q", "-b", "main"], cwd=repo, check=True, env=env)
            (repo / "LICENSE").write_text("root license\n", encoding="utf-8")
            (repo / "nested").mkdir()
            (repo / "nested" / "LICENSE").write_text("nested license\n", encoding="utf-8")
            (repo / "a.json").write_text("{}\n", encoding="utf-8")
            (repo / "b.json").write_text("{}\n", encoding="utf-8")
            subprocess.run(["git", "add", "."], cwd=repo, check=True, env=env)
            subprocess.run(["git", "commit", "-qm", "init"], cwd=repo, check=True, env=env)
            commit = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()

            # Simulate an existing narrow sparse checkout, then re-run with wider sparse_paths.
            subprocess.run(["git", "-C", str(repo), "sparse-checkout", "init", "--no-cone"], check=True)
            subprocess.run(
                ["git", "-C", str(repo), "sparse-checkout", "set", "--no-cone", "--", "/LICENSE", "/a.json"],
                check=True,
            )
            self.assertTrue((repo / "LICENSE").is_file())
            self.assertFalse((repo / "nested" / "LICENSE").exists())
            self.assertFalse((repo / "b.json").exists())

            fav._clone_pinned_data_only(
                "https://example.invalid/repo.git",
                commit,
                repo,
                sparse_paths=["LICENSE", "b.json"],
            )
            self.assertTrue((repo / "LICENSE").is_file())
            self.assertTrue((repo / "a.json").is_file())
            self.assertTrue((repo / "b.json").is_file())
            self.assertFalse((repo / "nested" / "LICENSE").exists())

    def test_summarize_strict_fail_closed_and_missing_allowlist(self):
        with tempfile.TemporaryDirectory(prefix="crypto-vectors-strict-") as td:
            root = Path(td)
            # 1. Zero *_results.json files -> strict must fail closed.
            self.assertEqual(fav.main(["summarize", "--results-dir", str(root), "--strict"]), 1)

            # 2. Missing allowlist path -> must raise FileNotFoundError.
            with self.assertRaises(FileNotFoundError):
                fav.summarize_results(root, allowlist_path=root / "does_not_exist.json")

            # 3. Report with zero vectors executed -> strict must fail closed.
            (root / "empty_results.json").write_text(
                json.dumps({"suites": [{"suite": "demo", "vectors_run": 0, "vectors_failed": 0}], "failures": []}),
                encoding="utf-8",
            )
            self.assertEqual(fav.main(["summarize", "--results-dir", str(root), "--strict"]), 1)

            # 4. Top-level failure whose suite is absent from `suites` must NOT be dropped.
            (root / "empty_results.json").write_text(
                json.dumps({
                    "suites": [{"suite": "known_suite", "vectors_run": 10, "vectors_failed": 0}],
                    "failures": [{"suite": "orphan_suite", "case_id": "bad_row_1"}],
                }),
                encoding="utf-8",
            )
            md, total_v, total_f, unexp_f = fav.summarize_results(root)
            self.assertEqual((total_v, total_f, unexp_f), (10, 1, 1))
            self.assertIn("orphan_suite", md)
            self.assertIn("bad_row_1", md)
            self.assertEqual(fav.main(["summarize", "--results-dir", str(root), "--strict"]), 1)

    def test_acvp_rfc_rejects_disallowed_file_suffixes(self):
        with tempfile.TemporaryDirectory(prefix="crypto-vectors-suffix-") as td:
            root = Path(td)
            pin_file = root / "pin.json"
            bad_pin = {
                "repositories": {
                    "C2SP/CCTV": {
                        "url": "https://github.com/C2SP/CCTV.git",
                        "commit_sha": "b88c4b206254ac543df240097e0f1fcc6a664821",
                        "files": {
                            "ed25519/ed25519vectors.json": "0" * 64,
                            "ed25519/run.py": "1" * 64,
                        },
                    },
                },
                "rfc_documents": {},
            }
            pin_file.write_text(json.dumps(bad_pin), encoding="utf-8")
            with mock.patch.dict(fav.GROUP_REPOS, {"all": frozenset({"C2SP/CCTV"})}):
                with mock.patch.object(fav, "_clone_pinned_data_only") as clone_mock:
                    with self.assertRaisesRegex(ValueError, "disallowed non-data pinned file"):
                        fav.fetch_and_verify_acvp_rfc(
                            pin_file, root / "acvp", root / "rfc", group="all", verify_only=False
                        )
                    clone_mock.assert_not_called()

    def test_gen_diff_fuzz_pbkdf2_dklen0_boundary(self):
        src = (CV_DIR / "gen_diff_fuzz.py").read_text(encoding="utf-8")
        self.assertNotIn("AESGCMSIV", src)
        self.assertIn("valid = c > 0 and dl > 0", src)
        self.assertIn('"valid": valid', src)
        if importlib.util.find_spec("cryptography") is not None:
            # Verify the self-contained RFC 8452 AES-GCM-SIV implementation against Appendix C.1 & C.2.
            tree = ast.parse(src, filename=str(CV_DIR / "gen_diff_fuzz.py"))
            helper_nodes = [
                node for node in tree.body
                if isinstance(node, (ast.Import, ast.ImportFrom, ast.FunctionDef))
                or (
                    isinstance(node, ast.Assign)
                    and any(
                        isinstance(t, ast.Name) and t.id == "_POLYVAL_MOD"
                        for t in node.targets
                    )
                )
            ]
            ns: dict[str, object] = {}
            exec(compile(ast.Module(body=helper_nodes, type_ignores=[]), "<gen_diff_fuzz>", "exec"), ns)
            siv_encrypt = ns["aes_gcm_siv_encrypt"]
            # RFC 8452 Appendix C.1 (AEAD_AES_128_GCM_SIV)
            c1_k = bytes.fromhex("01" + "00" * 15)
            c1_n = bytes.fromhex("03" + "00" * 11)
            self.assertEqual(
                siv_encrypt(c1_k, c1_n, b"", b"").hex(),
                "dc20e2d83f25705bb49e439eca56de25",
            )
            self.assertEqual(
                siv_encrypt(c1_k, c1_n, bytes.fromhex("0100000000000000"), b"").hex(),
                "b5d839330ac7b786578782fff6013b815b287c22493a364c",
            )
            self.assertEqual(
                siv_encrypt(
                    c1_k, c1_n, bytes.fromhex("02" + "00" * 15 + "03" + "00" * 15), b"\x01"
                ).hex(),
                "620048ef3c1e73e57e02bb8562c416a319e73e4caac8e96a1ecb2933145a1d71e6af6a7f87287da059a71684ed3498e1",
            )
            # RFC 8452 Appendix C.2 (AEAD_AES_256_GCM_SIV)
            c2_k = bytes.fromhex("01" + "00" * 31)
            c2_n = bytes.fromhex("03" + "00" * 11)
            self.assertEqual(
                siv_encrypt(c2_k, c2_n, b"", b"").hex(),
                "07f5f4169bbf55a8400cd47ea6fd400f",
            )
            self.assertEqual(
                siv_encrypt(c2_k, c2_n, bytes.fromhex("0100000000000000"), b"").hex(),
                "c2ef328e5c71c83b843122130f7364b761e0b97427e3df28",
            )
            self.assertEqual(
                siv_encrypt(
                    c2_k, c2_n, bytes.fromhex("02" + "00" * 15 + "03" + "00" * 15), b"\x01"
                ).hex(),
                "07dad364bfc2b9da89116d7bef6daaaf6f255510aa654f920ac81b94e8bad365aea1bad12702e1965604374aab96dbbc",
            )
            with tempfile.TemporaryDirectory(prefix="crypto-vectors-df-") as td:
                out_json = Path(td) / "diff_fuzz.json"
                subprocess.run([sys.executable, "-B", str(CV_DIR / "gen_diff_fuzz.py"), str(out_json)], check=True)
                data = json.loads(out_json.read_text(encoding="utf-8"))
                dk0 = [v for v in data["pbkdf2_hmacsha256"] if v["dkLen"] == 0]
                self.assertEqual(len(dk0), 1)
                self.assertIs(dk0[0]["valid"], False)
                self.assertEqual(dk0[0]["dk"], "")
                for v in data["pbkdf2_hmacsha256"]:
                    if v["dkLen"] > 0 and v["c"] > 0:
                        self.assertIs(v["valid"], True)
                for v in data["scrypt"]:
                    self.assertIs(v["valid"], True)

    def test_extract_acvp_rfc_boundaries_and_no_uncalled_pqc(self):
        src = (CV_DIR / "extract_acvp_rfc.py").read_text(encoding="utf-8")
        self.assertNotIn("def extract_pqc", src)
        self.assertNotIn("NTT wire failure", src)
        self.assertIn('"PBKDF2_dkLen0_boundary", b"passwd".hex(), b"salt".hex(), "1", "0", "none"', src)
        self.assertIn('"PBKDF2_c0_boundary", b"passwd".hex(), b"salt".hex(), "0", "32", "none"', src)
        self.assertIn("Scrypt_Invalid_N_ge_2pow16r", src)
        self.assertIn("Scrypt_Invalid_p128r_overflow", src)

    def test_workflow_hardening_choice_cache_and_lake_build_targets(self):
        wf = (ROOT / ".github" / "workflows" / "crypto-vectors.yml").read_text(encoding="utf-8")
        # Blocker 1: valid cache scripts only (no nonexistent restore_project.sh or ensure.sh).
        self.assertNotIn("restore_project.sh", wf)
        self.assertNotIn("scripts/cache/ensure.sh", wf)
        self.assertIn("python3 -B scripts/cache/get_mathlib.py --lean-action", wf)
        self.assertIn("scripts/cache/get-missing.sh", wf)
        self.assertIn("id: packages-cache", wf)
        self.assertIn("steps.packages-cache.outputs.cache-hit == 'true'", wf)
        # Blocker 2: explicit if ! guard for python3-cryptography install.
        self.assertIn('if ! python3 -B -c "import cryptography" 2>/dev/null; then', wf)
        # Blocker 4: choice input + fail-fast validation on unrecognized suite.
        self.assertIn("type: choice", wf)
        for opt in ("all", "wycheproof", "diff-fuzz", "acvp-symmetric", "rfc-protocols"):
            self.assertIn(f"- {opt}", wf)
        self.assertIn("unrecognized suite input", wf)

        # Every CslibFrontier.Crypto.* import of every runner must be built in its matrix leg.
        leg_runners = {
            "wycheproof": ["Harness_Wycheproof.lean", "Harness_MLKEM.lean", "Harness_MLDSA.lean"],
            "diff-fuzz": ["Harness_DiffFuzz.lean"],
            "acvp-symmetric": ["SymmetricRunner.lean"],
            "rfc-protocols": ["ProtocolsRunner.lean"],
        }
        import_re = re.compile(r"^import\s+(CslibFrontier\.Crypto\.[A-Za-z0-9_.]+)\s*$", re.M)
        for leg, runners in leg_runners.items():
            m = re.search(rf"^\s*{re.escape(leg)}\)\n(.*?)^\s*;;", wf, re.M | re.S)
            self.assertIsNotNone(m, f"missing lake build case arm for {leg}")
            arm_mods = set(re.findall(r"CslibFrontier\.Crypto\.[A-Za-z0-9_.]+", m.group(1)))
            needed: set[str] = set()
            for rname in runners:
                rsrc = (CV_DIR / rname).read_text(encoding="utf-8")
                needed.update(import_re.findall(rsrc))
            self.assertEqual(arm_mods, needed, f"lake build target mismatch for {leg}")
            for mod in arm_mods:
                rel_lean = Path(*mod.split(".")).with_suffix(".lean")
                self.assertTrue((ROOT / rel_lean).is_file(), f"built target missing source: {rel_lean}")

    def test_lean_runners_fail_closed_and_line_lengths(self):
        for fname in ("SymmetricRunner.lean", "ProtocolsRunner.lean"):
            src = (CV_DIR / fname).read_text(encoding="utf-8")
            self.assertNotIn("| _ => .ok", src, f"fail-open row parser in {fname}")
        sym_src = (CV_DIR / "SymmetricRunner.lean").read_text(encoding="utf-8")
        self.assertIn("decide (ValidScryptParams n r p dk)", sym_src)
        wp_src = (CV_DIR / "Harness_Wycheproof.lean").read_text(encoding="utf-8")
        self.assertIn("if vCof && vCfl && vStrict then", wp_src)
        self.assertIn("if !vCof && !vCfl && !vStrict then", wp_src)
        self.assertIn("let nomOk := hasZeroFlag == nomOut.isNone", wp_src)
        self.assertIn("if out == sharedBs && nomOk then", wp_src)
        for lean_path in sorted(CV_DIR.glob("*.lean")):
            for lineno, line in enumerate(lean_path.read_text(encoding="utf-8").splitlines(), 1):
                self.assertLessEqual(
                    len(line), 100, f"{lean_path.name}:{lineno} exceeds 100 cols ({len(line)})"
                )

    def test_extract_cobblestone_decompresses_ct_and_uses_wycheproof_fields(self):
        import zlib
        import extract_cobblestone as ec  # noqa: E402

        with tempfile.TemporaryDirectory(prefix="crypto-vectors-cob-") as td:
            root = Path(td)
            salt = bytes(range(24))
            ct_z = zlib.compress(salt + b"\xaa" * 55)
            src = root / "cob.json"
            dst = root / "cob.extracted.json"
            src.write_text(
                json.dumps({
                    "testGroups": [{
                        "aead": "AEAD_AES_128_GCM",
                        "tests": [
                            {
                                "tcId": 1,
                                "result": "valid",
                                "key": "00" * 16,
                                "ctx": "",
                                "ct": ct_z.hex(),
                                "aeadKey": "11" * 16,
                                "baseNonce": "22" * 12,
                            },
                            {
                                "tcId": 2,
                                "result": "invalid",
                                "flags": ["HeaderFailure"],
                                "key": "00" * 16,
                                "ctx": "",
                                "ct": ct_z.hex(),
                            },
                        ],
                    }]
                }),
                encoding="utf-8",
            )
            self.assertEqual(ec.extract_file(src, dst), 2)
            rows = json.loads(dst.read_text(encoding="utf-8"))
            self.assertEqual(rows[0]["salt"], salt.hex())
            self.assertEqual(rows[0]["aeadKey"], "11" * 16)
            self.assertEqual(rows[0]["baseNonce"], "22" * 12)
            self.assertEqual(rows[1]["aeadKey"], "")
            self.assertEqual(rows[1]["baseNonce"], "")


if __name__ == "__main__":
    unittest.main()
