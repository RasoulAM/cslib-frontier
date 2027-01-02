# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit tests for scripts/ci/run_lake_check_shard.py and .github/workflows/lake-check.yml."""

from __future__ import annotations

import contextlib
import importlib.util
import io
import json
import math
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

try:
    import yaml
except ImportError:  # pragma: no cover - stdlib fallback
    yaml = None

ROOT = Path(__file__).resolve().parents[1]
SCRIPT_PATH = ROOT / "scripts/ci/run_lake_check_shard.py"
WORKFLOW_PATH = ROOT / ".github/workflows/lake-check.yml"

_SPEC = importlib.util.spec_from_file_location("run_lake_check_shard", SCRIPT_PATH)
assert _SPEC is not None and _SPEC.loader is not None
shard_runner = importlib.util.module_from_spec(_SPEC)
sys.modules[_SPEC.name] = shard_runner
_SPEC.loader.exec_module(shard_runner)


def _accepted_report(
    *,
    axioms_text: str = "Uses axioms: propext, Classical.choice, Quot.sound",
    judgement: str = "accepted",
    sandboxed: bool = True,
    kernels: dict[str, str] | None = None,
    axiom_judgement: str = "success",
) -> dict:
    kernel_map = kernels or {"Lean default": "success"}
    return {
        "version": "0.2.0",
        "sandboxed": sandboxed,
        "judgement": judgement,
        "report": {
            "resolve_dependencies": {
                "judgement": "skipped",
                "output": {"str": {"string": ""}},
            },
            "build_report": {
                "judgement": "skipped",
                "output": {"str": {"string": ""}},
            },
            "check_axioms": {
                "judgement": axiom_judgement,
                "output": {"str": {"string": axioms_text}},
            },
            "kernel_reports": {
                name: {
                    "judgement": status,
                    "output": {"proc": {"stdout": "", "stderr": ""}},
                }
                for name, status in kernel_map.items()
            },
        },
    }


class RealRepoPartitionTests(unittest.TestCase):
    def test_real_repo_partition_is_complete_disjoint_and_non_empty(self):
        modules = shard_runner.discover_modules(ROOT)
        self.assertGreater(len(modules), 1000)
        self.assertTrue(any(m.startswith("CslibFrontier.") for m in modules))
        self.assertTrue(any(m.startswith("CslibFrontierResults.") for m in modules))

        buckets = shard_runner.partition_modules(modules)
        errors = shard_runner.verify_partition(
            modules, buckets, require_non_empty=True
        )
        self.assertEqual(errors, [])

        # Confirm exact disjointness and 100% union equality independently.
        flattened = [mod for mods in buckets.values() for mod in mods]
        self.assertEqual(len(flattened), len(modules))
        self.assertEqual(set(flattened), set(modules))
        self.assertEqual(shard_runner.SHARDS[-1].name, "core-other")
        self.assertTrue(shard_runner.SHARDS[-1].is_catch_all)
        self.assertEqual(len(shard_runner.SHARDS), 22)
        self.assertFalse(
            any(
                m == "CslibFrontier.Computability.PCP.TwoProverGame"
                or m.startswith("CslibFrontier.Computability.PCP.TwoProverGame.")
                for m in buckets["computability-comm-pcp"]
            )
        )
        self.assertFalse(
            any(
                m == "CslibFrontier.Foundations.Quantum"
                or m.startswith("CslibFrontier.Foundations.Quantum.")
                for m in buckets["foundations-other"]
            )
        )


class SyntheticPartitionTests(unittest.TestCase):
    def test_new_top_level_dir_and_prefix_boundary_fall_into_catch_all(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            rel_files = [
                "CslibFrontier/Init.lean",
                "CslibFrontier/Computability/Circuit/Boolean/A.lean",
                "CslibFrontier/Computability/Complexity/Classes/B.lean",
                "CslibFrontier/ComputabilityExtra/NotComputability.lean",
                "CslibFrontier/Crypto/Protocols/UC/C.lean",
                "CslibFrontier/CryptoExtra/NotCrypto.lean",
                "CslibFrontier/BrandNewTopLevel/Theorem.lean",
                "CslibFrontierResults/Registry.lean",
                "CslibFrontierResults/Entries.lean",
                "CslibFrontierResults/Entries/Alpha.lean",
                "CslibFrontierResults/FutureArea/Extra.lean",
                "CslibFrontier/.hidden/Ignored.lean",
            ]
            for rel in rel_files:
                path = root / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("-- fixture\n", encoding="utf-8")

            modules = shard_runner.discover_modules(root)
            self.assertNotIn("CslibFrontier..hidden.Ignored", modules)
            self.assertEqual(len(modules), len(rel_files) - 1)

            buckets = shard_runner.partition_modules(modules)
            self.assertEqual(shard_runner.verify_partition(modules, buckets), [])

            # Prefix boundary checks: ComputabilityExtra and CryptoExtra must NOT match
            # Computability or Crypto; BrandNewTopLevel must land in core-other.
            self.assertIn(
                "CslibFrontier.BrandNewTopLevel.Theorem", buckets["core-other"]
            )
            self.assertIn(
                "CslibFrontier.ComputabilityExtra.NotComputability",
                buckets["core-other"],
            )
            self.assertIn(
                "CslibFrontier.CryptoExtra.NotCrypto", buckets["core-other"]
            )
            self.assertIn("CslibFrontier.Init", buckets["core-other"])

            # Every CslibFrontierResults module lands in core-other automatically.
            for expected in (
                "CslibFrontierResults.Registry",
                "CslibFrontierResults.Entries",
                "CslibFrontierResults.Entries.Alpha",
                "CslibFrontierResults.FutureArea.Extra",
            ):
                self.assertIn(expected, buckets["core-other"])

    def test_verify_partition_detects_missing_and_duplicate_modules(self):
        modules = ["CslibFrontier.Init", "CslibFrontier.Logics.A"]
        buckets = shard_runner.partition_modules(modules)
        buckets["core-other"].append("CslibFrontier.Logics.A")
        errors = shard_runner.verify_partition(modules, buckets)
        self.assertTrue(any("assigned to both" in e for e in errors))

        buckets_missing = shard_runner.partition_modules(modules)
        buckets_missing["logics"].clear()
        errors_missing = shard_runner.verify_partition(modules, buckets_missing)
        self.assertTrue(any("missing from partition" in e for e in errors_missing))

    def test_pcp_games_quantum_splits_and_tightened_caps(self):
        names = [spec.name for spec in shard_runner.SHARDS]
        self.assertEqual(
            names.index("computability-pcp-games") + 1,
            names.index("computability-comm-pcp"),
        )
        self.assertEqual(
            names.index("foundations-quantum") + 1,
            names.index("foundations-other"),
        )

        # TwoProverGame routes to computability-pcp-games; other PCP stays in comm-pcp.
        self.assertEqual(
            shard_runner.assign_module("CslibFrontier.Computability.PCP.TwoProverGame"),
            "computability-pcp-games",
        )
        self.assertEqual(
            shard_runner.assign_module("CslibFrontier.Computability.PCP.TwoProverGame.Foo"),
            "computability-pcp-games",
        )
        self.assertEqual(
            shard_runner.assign_module("CslibFrontier.Computability.PCP.GapTheorem"),
            "computability-comm-pcp",
        )
        self.assertEqual(
            shard_runner.assign_module(
                "CslibFrontier.Computability.PCP.TwoProverGameExtra.Foo"
            ),
            "computability-comm-pcp",
        )

        # Foundations.Quantum routes to foundations-quantum; other Foundations stays in foundations-other.
        self.assertEqual(
            shard_runner.assign_module("CslibFrontier.Foundations.Quantum"),
            "foundations-quantum",
        )
        self.assertEqual(
            shard_runner.assign_module("CslibFrontier.Foundations.Quantum.Foo"),
            "foundations-quantum",
        )
        self.assertEqual(
            shard_runner.assign_module("CslibFrontier.Foundations.Analysis.Foo"),
            "foundations-other",
        )
        self.assertEqual(
            shard_runner.assign_module("CslibFrontier.Foundations.QuantumExtra.Foo"),
            "foundations-other",
        )

        # Verify tightened batch caps for OOM headroom (#21808).
        cc_spec = shard_runner.SHARD_BY_NAME["computability-complexity-classes"]
        self.assertEqual(cc_spec.max_batch_modules, 105)
        self.assertEqual(cc_spec.paranoid_max_batch_modules, 85)
        self.assertEqual(cc_spec.effective_max_batch_modules(paranoid=False), 105)
        self.assertEqual(cc_spec.effective_max_batch_modules(paranoid=True), 85)

        pcp_games_spec = shard_runner.SHARD_BY_NAME["computability-pcp-games"]
        self.assertEqual(pcp_games_spec.max_batch_modules, 300)
        self.assertEqual(pcp_games_spec.paranoid_max_batch_modules, 250)

        comm_pcp_spec = shard_runner.SHARD_BY_NAME["computability-comm-pcp"]
        self.assertEqual(comm_pcp_spec.max_batch_modules, 130)
        self.assertEqual(comm_pcp_spec.paranoid_max_batch_modules, 100)

        quantum_spec = shard_runner.SHARD_BY_NAME["foundations-quantum"]
        self.assertEqual(quantum_spec.max_batch_modules, 350)
        self.assertEqual(quantum_spec.paranoid_max_batch_modules, 250)

        uc_spec = shard_runner.SHARD_BY_NAME["crypto-protocols-uc"]
        self.assertEqual(uc_spec.max_batch_modules, 120)
        self.assertEqual(uc_spec.paranoid_max_batch_modules, 95)

        crypto_proto_other = shard_runner.SHARD_BY_NAME["crypto-protocols-other"]
        self.assertEqual(crypto_proto_other.max_batch_modules, 120)
        self.assertEqual(crypto_proto_other.paranoid_max_batch_modules, 95)
        self.assertEqual(crypto_proto_other.effective_max_batch_modules(paranoid=False), 120)
        self.assertEqual(crypto_proto_other.effective_max_batch_modules(paranoid=True), 95)

        crypto_other_spec = shard_runner.SHARD_BY_NAME["crypto-other"]
        self.assertEqual(crypto_other_spec.max_batch_modules, 260)
        self.assertEqual(crypto_other_spec.paranoid_max_batch_modules, 200)

        ds_spec = shard_runner.SHARD_BY_NAME["datastructure"]
        self.assertEqual(ds_spec.max_batch_modules, 130)
        self.assertEqual(ds_spec.paranoid_max_batch_modules, 100)

    def test_chunk_modules_balances_batches(self):
        mods = [f"M{i}" for i in range(10)]
        chunks = shard_runner.chunk_modules(mods, 4)
        self.assertEqual([len(c) for c in chunks], [4, 3, 3])
        self.assertEqual([m for c in chunks for m in c], mods)


class CliPlumbingTests(unittest.TestCase):
    def _run_cli(self, *args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, "-B", str(SCRIPT_PATH), *args],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )

    def test_list_shards_and_check_partition_cli(self):
        res_json = self._run_cli("--list-shards", "--json")
        self.assertEqual(res_json.returncode, 0, res_json.stderr)
        names = json.loads(res_json.stdout)
        self.assertEqual(names, [s.name for s in shard_runner.SHARDS])
        self.assertEqual(names[-1], "core-other")

        res_text = self._run_cli("--list-shards")
        self.assertEqual(res_text.returncode, 0, res_text.stderr)
        self.assertIn("core-other", res_text.stdout)

        res_paranoid_text = self._run_cli("--list-shards", "--paranoid")
        self.assertEqual(res_paranoid_text.returncode, 0, res_paranoid_text.stderr)
        self.assertNotEqual(res_text.stdout, res_paranoid_text.stdout)
        self.assertIn("crypto-protocols-uc", res_paranoid_text.stdout)

        res_part = self._run_cli("--check-partition", "--require-non-empty", "--json")
        self.assertEqual(res_part.returncode, 0, res_part.stderr)
        payload = json.loads(res_part.stdout)
        self.assertTrue(payload["ok"])
        self.assertEqual(payload["errors"], [])
        self.assertEqual(payload["shard_count"], len(shard_runner.SHARDS))
        self.assertEqual(sum(payload["shards"].values()), payload["total_modules"])

    def test_dry_run_and_paranoid_flag_plumbing(self):
        with tempfile.TemporaryDirectory() as tmp:
            res = self._run_cli(
                "--shard",
                "computability-circuit-boolean",
                "--paranoid",
                "--export-dir",
                tmp,
                "--dry-run",
                "--json",
            )
            self.assertEqual(res.returncode, 0, res.stderr)
            data = json.loads(res.stdout)
            self.assertTrue(data["dry_run"])
            self.assertEqual(data["shard"], "computability-circuit-boolean")
            self.assertTrue(data["paranoid"])
            self.assertTrue(data["sandboxed"])
            self.assertGreater(data["module_count"], 480)
            self.assertGreaterEqual(data["batch_count"], 2)
            self.assertIn("--paranoid", data["check_cmd"])
            self.assertIn("--json", data["check_cmd"])
            self.assertNotIn("--inadvisably-no-sandbox", data["check_cmd"])
            self.assertIn(tmp, " ".join(data["check_cmd"]))
            self.assertEqual(list(Path(tmp).iterdir()), [])

    def test_paranoid_batch_sizing_and_cli_override(self):
        # Every configured paranoid cap must be valid and <= default cap.
        shard_runner.validate_shard_specs(shard_runner.SHARDS)
        uc_spec = shard_runner.SHARD_BY_NAME["crypto-protocols-uc"]
        self.assertIsNotNone(uc_spec.paranoid_max_batch_modules)
        self.assertLess(
            uc_spec.effective_max_batch_modules(paranoid=True),
            uc_spec.effective_max_batch_modules(paranoid=False),
        )

        # Controlled 701-module fixture checks default / paranoid / CLI override
        # counts independent of live repository size.
        synth_uc = [f"CslibFrontier.Crypto.Protocols.UC.M{i}" for i in range(701)]
        def_cap = uc_spec.effective_max_batch_modules(paranoid=False)
        par_cap = uc_spec.effective_max_batch_modules(paranoid=True)
        synth_def = shard_runner.plan_shard_batches(
            "crypto-protocols-uc", synth_uc, paranoid=False
        )
        synth_par = shard_runner.plan_shard_batches(
            "crypto-protocols-uc", synth_uc, paranoid=True
        )
        synth_ovr = shard_runner.plan_shard_batches(
            "crypto-protocols-uc", synth_uc, paranoid=True, max_batch_modules=700
        )
        self.assertEqual(len(synth_def), math.ceil(len(synth_uc) / def_cap))
        self.assertEqual(len(synth_par), math.ceil(len(synth_uc) / par_cap))
        self.assertEqual(len(synth_ovr), 2)
        self.assertEqual(
            [len(ms) for _, ms, _ in synth_par],
            [88, 88, 88, 88, 88, 87, 87, 87],
        )
        self.assertEqual([len(ms) for _, ms, _ in synth_ovr], [351, 350])
        for planned, cap in (
            (synth_def, def_cap),
            (synth_par, par_cap),
            (synth_ovr, 700),
        ):
            self.assertTrue(all(len(ms) <= cap for _, ms, _ in planned))
            self.assertEqual([m for _, ms, _ in planned for m in ms], synth_uc)

        # CLI dry-run smoke check asserts batch counts dynamically against
        # discovered module_count so library growth cannot break this test.
        res_def = self._run_cli("--shard", "crypto-protocols-uc", "--dry-run", "--json")
        res_par = self._run_cli(
            "--shard", "crypto-protocols-uc", "--paranoid", "--dry-run", "--json"
        )
        res_ovr = self._run_cli(
            "--shard",
            "crypto-protocols-uc",
            "--paranoid",
            "--max-batch-modules",
            "700",
            "--dry-run",
            "--json",
        )
        self.assertEqual(res_def.returncode, 0, res_def.stderr)
        self.assertEqual(res_par.returncode, 0, res_par.stderr)
        self.assertEqual(res_ovr.returncode, 0, res_ovr.stderr)
        self.assertEqual(res_par.stderr, "")
        def_data = json.loads(res_def.stdout)
        par_data = json.loads(res_par.stdout)
        ovr_data = json.loads(res_ovr.stdout)
        discovered = def_data["module_count"]
        self.assertGreater(discovered, 0)
        self.assertEqual(par_data["module_count"], discovered)
        self.assertEqual(ovr_data["module_count"], discovered)
        self.assertEqual(def_data["batch_count"], math.ceil(discovered / def_cap))
        self.assertEqual(par_data["batch_count"], math.ceil(discovered / par_cap))
        self.assertEqual(ovr_data["batch_count"], math.ceil(discovered / 700))

        # Validation rejects invalid paranoid_max_batch_modules values.
        bad_zero = (
            shard_runner.ShardSpec(
                name="core-other",
                prefixes=(),
                description="catch-all",
                max_batch_modules=100,
                paranoid_max_batch_modules=0,
                is_catch_all=True,
            ),
        )
        with self.assertRaises(ValueError):
            shard_runner.validate_shard_specs(bad_zero)

        bad_larger = (
            shard_runner.ShardSpec(
                name="core-other",
                prefixes=(),
                description="catch-all",
                max_batch_modules=100,
                paranoid_max_batch_modules=150,
                is_catch_all=True,
            ),
        )
        with self.assertRaises(ValueError):
            shard_runner.validate_shard_specs(bad_larger)

    def test_build_only_dry_run_and_unknown_shard(self):
        res = self._run_cli("--shard", "logics", "--build-only", "--dry-run", "--json")
        self.assertEqual(res.returncode, 0, res.stderr)
        data = json.loads(res.stdout)
        self.assertEqual(data["shard"], "logics")
        self.assertEqual(data["build_chunks"], 1)

        bad = self._run_cli("--shard", "does-not-exist", "--dry-run")
        self.assertEqual(bad.returncode, 2)
        self.assertIn("unknown shard", bad.stderr)


class ExecutionAndCleanupTests(unittest.TestCase):
    def _run_with_fake_subprocesses(
        self,
        *,
        shard_name: str = "logics",
        modules: list[str] | None = None,
        max_batch_modules: int | None = None,
        results_const_counts: dict[str, int] | None = None,
        export_rc: int = 0,
        export_payload: bytes = b'{"meta":{"format":{"version":"3.2.0"}}}\n{"in":1}\n',
        export_stderr: bytes = b"",
        check_rc: int = 0,
        check_stdout: str | None = None,
        check_stderr: str = "",
        paranoid: bool = False,
        no_sandbox: bool = False,
        fail_on_batch: int | None = None,
        progress_stream: io.StringIO | None = None,
    ) -> tuple[dict | None, Exception | None, list[dict], Path]:
        calls: list[dict] = []
        batch_counter = {"export": 0, "check": 0}
        if modules is None:
            modules = ["CslibFrontier.Logics.A", "CslibFrontier.Logics.B"]
        if check_stdout is None:
            kernels = (
                {
                    "Lean default": "success",
                    "Lean paranoid": "success",
                    "con-leche": "success",
                    "con-ron": "success",
                }
                if paranoid
                else {"Lean default": "success"}
            )
            check_stdout = json.dumps(_accepted_report(kernels=kernels))

        def fake_run(cmd, *, cwd=None, env=None, stdout=None, stderr=None, **kwargs):
            calls.append({"cmd": list(cmd), "env": dict(env or {})})
            if cmd[0] == "/fake/bin/leanexport":
                batch_counter["export"] += 1
                if stdout is not None and export_payload:
                    stdout.write(export_payload)
                    stdout.flush()
                return subprocess.CompletedProcess(
                    cmd, export_rc, stdout=None, stderr=export_stderr
                )
            if cmd[:2] == ["lake", "check"]:
                batch_counter["check"] += 1
                rc = check_rc
                out = check_stdout
                if fail_on_batch is not None and batch_counter["check"] == fail_on_batch:
                    rc = 1
                    out = json.dumps(_accepted_report(judgement="failure"))
                return subprocess.CompletedProcess(
                    cmd, rc, stdout=out, stderr=check_stderr
                )
            raise AssertionError(f"unexpected subprocess command: {cmd}")

        tmp_dir = Path(tempfile.mkdtemp(prefix="test-lake-check-shard-"))
        self.addCleanup(lambda: _rmdir_safe(tmp_dir))
        try:
            with (
                patch.object(
                    shard_runner,
                    "resolve_lean_env",
                    return_value=("/fake/lean_path", "/fake/bin", "/fake/bin/leanexport"),
                ),
                patch.object(
                    shard_runner,
                    "inspect_declared_const_counts",
                    return_value=results_const_counts or {},
                ),
                patch.object(shard_runner.subprocess, "run", side_effect=fake_run),
            ):
                result = shard_runner.run_shard_check(
                    shard_name,
                    modules,
                    root=ROOT,
                    paranoid=paranoid,
                    export_dir=tmp_dir,
                    no_sandbox=no_sandbox,
                    max_batch_modules=max_batch_modules,
                    progress_stream=(
                        progress_stream if progress_stream is not None else io.StringIO()
                    ),
                )
            return result, None, calls, tmp_dir
        except Exception as exc:
            return None, exc, calls, tmp_dir

    def test_happy_path_default_and_paranoid_cleans_up_export(self):
        for paranoid in (False, True):
            with self.subTest(paranoid=paranoid):
                result, exc, calls, tmp_dir = self._run_with_fake_subprocesses(
                    paranoid=paranoid
                )
                self.assertIsNone(exc)
                assert result is not None
                self.assertEqual(result["judgement"], "accepted")
                self.assertTrue(result["sandboxed"])
                self.assertEqual(
                    result["axioms"],
                    ["propext", "Classical.choice", "Quot.sound"],
                )
                self.assertEqual(len(calls), 2)
                self.assertEqual(calls[0]["cmd"][0], "/fake/bin/leanexport")
                self.assertEqual(calls[0]["env"].get("LEAN_PATH"), "/fake/lean_path")
                self.assertEqual(calls[0]["env"].get("LEAN_ABORT_ON_PANIC"), "1")
                self.assertEqual(calls[1]["env"].get("LEAN_ABORT_ON_PANIC"), "1")
                if paranoid:
                    self.assertIn("--paranoid", calls[1]["cmd"])
                else:
                    self.assertNotIn("--paranoid", calls[1]["cmd"])
                # Export NDJSON must be deleted immediately.
                self.assertEqual(list(tmp_dir.iterdir()), [])

    def test_multi_batch_runs_all_batches_and_cleans_up_on_second_batch_failure(self):
        mods = [f"CslibFrontier.Logics.M{i}" for i in range(5)]
        progress = io.StringIO()
        result, exc, calls, tmp_dir = self._run_with_fake_subprocesses(
            modules=mods,
            max_batch_modules=2,
            paranoid=True,
            progress_stream=progress,
        )
        self.assertIsNone(exc)
        assert result is not None
        self.assertEqual(result["batch_count"], 3)
        self.assertEqual(len(calls), 6)
        self.assertEqual(list(tmp_dir.iterdir()), [])
        log = progress.getvalue()
        self.assertIn("batch 1/3 (logics-b1): exporting 2 modules...", log)
        self.assertIn("batch 2/3 (logics-b2): exporting 2 modules...", log)
        self.assertIn("batch 3/3 (logics-b3): exporting 1 module...", log)
        self.assertIn("MiB in ", log)
        self.assertIn("starting lake check --paranoid...", log)
        self.assertIn("accepted in ", log)
        self.assertIn("con-ron=success", log)

        fail_progress = io.StringIO()
        _, exc_fail, calls_fail, tmp_fail = self._run_with_fake_subprocesses(
            modules=mods,
            max_batch_modules=2,
            fail_on_batch=2,
            progress_stream=fail_progress,
        )
        self.assertIsInstance(exc_fail, RuntimeError)
        self.assertEqual(len(calls_fail), 4)
        self.assertEqual(list(tmp_fail.iterdir()), [])
        fail_log = fail_progress.getvalue()
        self.assertIn("batch 1/3 (logics-b1): accepted in ", fail_log)
        self.assertIn("batch 2/3 (logics-b2): exported ", fail_log)
        self.assertNotIn("batch 2/3 (logics-b2): accepted in ", fail_log)

    def test_progress_logs_go_to_stderr_keeping_json_stdout_clean(self):
        mods = ["CslibFrontier.Logics.A", "CslibFrontier.Logics.B"]
        fake_report = json.dumps(_accepted_report())

        def fake_run(cmd, *, cwd=None, env=None, stdout=None, stderr=None, **kwargs):
            if cmd[0] == "/fake/bin/leanexport":
                if stdout is not None:
                    stdout.write(b'{"meta":{"format":{"version":"3.2.0"}}}\n{"in":1}\n')
                    stdout.flush()
                return subprocess.CompletedProcess(cmd, 0, stdout=None, stderr=b"")
            if cmd[:2] == ["lake", "check"]:
                return subprocess.CompletedProcess(cmd, 0, stdout=fake_report, stderr="")
            raise AssertionError(f"unexpected subprocess command: {cmd}")

        out_buf = io.StringIO()
        err_buf = io.StringIO()
        with (
            patch.object(shard_runner, "discover_modules", return_value=mods),
            patch.object(
                shard_runner,
                "resolve_lean_env",
                return_value=("/fake/lean_path", "/fake/bin", "/fake/bin/leanexport"),
            ),
            patch.object(shard_runner.subprocess, "run", side_effect=fake_run),
            contextlib.redirect_stdout(out_buf),
            contextlib.redirect_stderr(err_buf),
        ):
            rc = shard_runner.main(["--shard", "logics", "--json"])
        self.assertEqual(rc, 0)
        parsed = json.loads(out_buf.getvalue())
        self.assertEqual(parsed["judgement"], "accepted")
        err_text = err_buf.getvalue()
        self.assertIn("[lake-check] batch 1/1 (logics): exporting 2 modules...", err_text)
        self.assertIn("starting lake check...", err_text)
        self.assertIn("accepted in ", err_text)

    def test_progress_stream_flush_failure_cleans_up_export(self):
        class FailOnNthFlush(io.StringIO):
            def __init__(self, fail_at: int) -> None:
                super().__init__()
                self._fail_at = fail_at
                self._flushes = 0

            def flush(self) -> None:
                self._flushes += 1
                if self._flushes == self._fail_at:
                    raise OSError(28, "No space left on device")
                super().flush()

        for fail_at, expected_calls in ((1, 0), (2, 1), (3, 2)):
            with self.subTest(fail_at=fail_at):
                _, exc, calls, tmp_dir = self._run_with_fake_subprocesses(
                    progress_stream=FailOnNthFlush(fail_at)
                )
                self.assertIsInstance(exc, OSError)
                self.assertEqual(len(calls), expected_calls)
                self.assertEqual(list(tmp_dir.iterdir()), [])

    def test_results_modules_separate_declaration_bearing_from_empty_registry_entries(self):
        mods = [
            "CslibFrontier.Init",
            "CslibFrontierResults.Registry",
            "CslibFrontierResults.Entries",
            "CslibFrontierResults.Entries.Alpha",
            "CslibFrontierResults.Entries.Beta",
            "CslibFrontierResults.CustomProof",
        ]
        const_counts = {
            "CslibFrontierResults.Registry": 114,
            "CslibFrontierResults.Entries": 0,
            "CslibFrontierResults.Entries.Alpha": 0,
            "CslibFrontierResults.Entries.Beta": 0,
            "CslibFrontierResults.CustomProof": 3,
        }
        result, exc, calls, tmp_dir = self._run_with_fake_subprocesses(
            shard_name="core-other",
            modules=mods,
            results_const_counts=const_counts,
        )
        self.assertIsNone(exc)
        assert result is not None
        export_cmds = [c["cmd"] for c in calls if c["cmd"][0] == "/fake/bin/leanexport"]
        # Batch 1: CslibFrontier.Init (full export, no `--`)
        # Batch 2: Registry + CustomProof (full export, no `--`)
        # Batch 3: Entries root (0-const `--` export, isolated)
        # Batch 4: Entries.Alpha + Entries.Beta (0-const `--` export)
        self.assertEqual(len(export_cmds), 4)
        self.assertEqual(export_cmds[0], ["/fake/bin/leanexport", "CslibFrontier.Init"])
        self.assertEqual(
            export_cmds[1],
            [
                "/fake/bin/leanexport",
                "CslibFrontierResults.Registry",
                "CslibFrontierResults.CustomProof",
            ],
        )
        self.assertEqual(
            export_cmds[2],
            ["/fake/bin/leanexport", "CslibFrontierResults.Entries", "--"],
        )
        self.assertEqual(
            export_cmds[3],
            [
                "/fake/bin/leanexport",
                "CslibFrontierResults.Entries.Alpha",
                "CslibFrontierResults.Entries.Beta",
                "--",
            ],
        )
        self.assertEqual(list(tmp_dir.iterdir()), [])

    def test_rejects_non_accepted_verdict_and_cleans_up(self):
        bad_json = json.dumps(_accepted_report(judgement="failure"))
        _, exc, _, tmp_dir = self._run_with_fake_subprocesses(
            check_rc=0, check_stdout=bad_json
        )
        self.assertIsInstance(exc, ValueError)
        self.assertIn("expected 'accepted'", str(exc))
        self.assertEqual(list(tmp_dir.iterdir()), [])

    def test_rejects_disallowed_axiom_and_cleans_up(self):
        bad_json = json.dumps(
            _accepted_report(axioms_text="Uses axioms: propext, sorryAx")
        )
        _, exc, _, tmp_dir = self._run_with_fake_subprocesses(
            check_rc=0, check_stdout=bad_json
        )
        self.assertIsInstance(exc, ValueError)
        self.assertIn("sorryAx", str(exc))
        self.assertEqual(list(tmp_dir.iterdir()), [])

    def test_rejects_failed_kernel_and_unsandboxed_report(self):
        bad_kernel = json.dumps(
            _accepted_report(
                kernels={"Lean default": "success", "con-ron": "failure"}
            )
        )
        _, exc1, _, tmp1 = self._run_with_fake_subprocesses(
            check_rc=0, check_stdout=bad_kernel, paranoid=True
        )
        self.assertIsInstance(exc1, ValueError)
        self.assertIn("con-ron=failure", str(exc1))
        self.assertEqual(list(tmp1.iterdir()), [])

        unsandboxed = json.dumps(_accepted_report(sandboxed=False))
        _, exc2, _, tmp2 = self._run_with_fake_subprocesses(
            check_rc=0, check_stdout=unsandboxed
        )
        self.assertIsInstance(exc2, ValueError)
        self.assertIn("without sandbox", str(exc2))
        self.assertEqual(list(tmp2.iterdir()), [])

    def test_rejects_missing_empty_or_panicking_leanexport_and_cleans_up(self):
        _, exc_empty, calls_empty, tmp_empty = self._run_with_fake_subprocesses(
            export_payload=b""
        )
        self.assertIsInstance(exc_empty, ValueError)
        self.assertIn("empty export", str(exc_empty))
        self.assertEqual(len(calls_empty), 1)
        self.assertEqual(list(tmp_empty.iterdir()), [])

        _, exc_rc, calls_rc, tmp_rc = self._run_with_fake_subprocesses(
            export_rc=1, export_stderr=b"boom"
        )
        self.assertIsInstance(exc_rc, RuntimeError)
        self.assertIn("leanexport failed", str(exc_rc))
        self.assertEqual(len(calls_rc), 1)
        self.assertEqual(list(tmp_rc.iterdir()), [])

        _, exc_panic, _, tmp_panic = self._run_with_fake_subprocesses(
            export_rc=0, export_stderr=b"PANIC at LeanExport.Basic"
        )
        self.assertIsInstance(exc_panic, RuntimeError)
        self.assertIn("PANIC", str(exc_panic))
        self.assertEqual(list(tmp_panic.iterdir()), [])

    def test_argv_budget_guard(self):
        with self.assertRaises(ValueError):
            shard_runner.check_argv_budget(["a" * 1000] * 10, limit=5000)

    def test_inspect_declared_const_counts_uses_temp_file_and_enforces_split_invariants(self):
        seen_paths: list[Path] = []
        seen_envs: list[dict[str, str]] = []
        seen_inputs: list[str] = []

        def fake_run(cmd, *, cwd=None, env=None, input=None, **kwargs):
            seen_envs.append(dict(env or {}))
            seen_inputs.append(str(input or ""))
            mod_file = Path(env["SHARD_INSPECT_MODULES_FILE"])
            seen_paths.append(mod_file)
            self.assertTrue(mod_file.is_file())
            self.assertNotIn("SHARD_INSPECT_MODULES_JSON", env)
            mods = json.loads(mod_file.read_text(encoding="utf-8"))
            self.assertEqual(
                mods,
                ["CslibFrontierResults.Registry", "CslibFrontierResults.Entries"],
            )
            stdout = (
                "CONST_COUNT CslibFrontierResults.Registry 362\n"
                "CONST_COUNT CslibFrontierResults.Entries 0\n"
            )
            return subprocess.CompletedProcess(cmd, 0, stdout=stdout, stderr="")

        with (
            patch.object(shard_runner.shutil, "which", return_value="/fake/bin/lean"),
            patch.object(shard_runner.subprocess, "run", side_effect=fake_run),
        ):
            counts = shard_runner.inspect_declared_const_counts(
                ["CslibFrontierResults.Registry", "CslibFrontierResults.Entries"],
                root=ROOT,
                lean_path="/fake/lp",
                path_val="/fake/bin",
            )
        self.assertEqual(
            counts,
            {"CslibFrontierResults.Registry": 362, "CslibFrontierResults.Entries": 0},
        )
        # Temp file must be removed on exit.
        self.assertEqual(len(seen_paths), 1)
        self.assertFalse(seen_paths[0].exists())
        # Lean snippet enforces split-module completeness and constNames/constants parity.
        snippet = seen_inputs[0]
        self.assertIn("SHARD_INSPECT_MODULES_FILE", snippet)
        self.assertIn("IO.FS.readFile", snippet)
        self.assertIn("srvExists == privExists", snippet)
        self.assertIn("exportedData.isModule == srvExists", snippet)
        self.assertIn("md.constNames.size == md.constants.size", snippet)

        # Error paths: non-zero exit and missing module both fail closed and clean up temp file.
        def fake_fail(cmd, *, env=None, **kwargs):
            seen_paths.append(Path(env["SHARD_INSPECT_MODULES_FILE"]))
            return subprocess.CompletedProcess(cmd, 1, stdout="", stderr="incomplete split")

        with (
            patch.object(shard_runner.shutil, "which", return_value="/fake/bin/lean"),
            patch.object(shard_runner.subprocess, "run", side_effect=fake_fail),
            self.assertRaises(RuntimeError) as raised,
        ):
            shard_runner.inspect_declared_const_counts(
                ["CslibFrontierResults.Registry"],
                root=ROOT,
                lean_path="/fake/lp",
                path_val="/fake/bin",
            )
        self.assertIn("incomplete split", str(raised.exception))
        self.assertFalse(seen_paths[-1].exists())

        def fake_missing(cmd, *, env=None, **kwargs):
            seen_paths.append(Path(env["SHARD_INSPECT_MODULES_FILE"]))
            return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

        with (
            patch.object(shard_runner.shutil, "which", return_value="/fake/bin/lean"),
            patch.object(shard_runner.subprocess, "run", side_effect=fake_missing),
            self.assertRaises(RuntimeError) as raised_missing,
        ):
            shard_runner.inspect_declared_const_counts(
                ["CslibFrontierResults.Registry"],
                root=ROOT,
                lean_path="/fake/lp",
                path_val="/fake/bin",
            )
        self.assertIn("missing declaration count", str(raised_missing.exception))
        self.assertFalse(seen_paths[-1].exists())

    def test_validation_edge_cases_and_fail_closed_cli_guards(self):
        # `Uses no axioms` succeeds; bare `Uses axioms:` fails closed.
        ok_none = shard_runner.validate_lake_check_report(
            _accepted_report(axioms_text="Uses no axioms")
        )
        self.assertEqual(ok_none["axioms"], [])
        with self.assertRaises(ValueError):
            shard_runner.validate_lake_check_report(_accepted_report(axioms_text="Uses axioms:"))
        with self.assertRaises(ValueError):
            shard_runner.validate_lake_check_report(_accepted_report(axiom_judgement="failure"))
        with self.assertRaises(ValueError):
            shard_runner.validate_lake_check_report(_accepted_report(), paranoid=True)

        # Malformed NDJSON and missing `meta` fail closed.
        with tempfile.TemporaryDirectory() as tmp:
            bad_json = Path(tmp) / "bad.ndjson"
            bad_json.write_text("{not-json\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                shard_runner.validate_export_file(bad_json)
            no_meta = Path(tmp) / "nometa.ndjson"
            no_meta.write_text('{"other": 1}\n', encoding="utf-8")
            with self.assertRaises(ValueError):
                shard_runner.validate_export_file(no_meta)

            # Empty --root fails closed for --check-partition and --build-only.
            res_part = subprocess.run(
                [sys.executable, "-B", str(SCRIPT_PATH), "--root", tmp, "--check-partition"],
                cwd=ROOT, capture_output=True, text=True, check=False,
            )
            self.assertEqual(res_part.returncode, 1)
            self.assertIn("no Lean modules discovered", res_part.stderr)
            res_build = subprocess.run(
                [
                    sys.executable, "-B", str(SCRIPT_PATH), "--root", tmp,
                    "--shard", "logics", "--build-only",
                ],
                cwd=ROOT, capture_output=True, text=True, check=False,
            )
            self.assertEqual(res_build.returncode, 1)
            self.assertIn("matched 0 modules", res_build.stderr)

        # Negative or boolean constant counts fail closed in plan_shard_batches.
        with self.assertRaises(ValueError):
            shard_runner.plan_shard_batches(
                "core-other",
                ["CslibFrontierResults.Entries"],
                results_const_counts={"CslibFrontierResults.Entries": -1},
            )
        with self.assertRaises(ValueError):
            shard_runner.plan_shard_batches(
                "core-other",
                ["CslibFrontierResults.Entries"],
                results_const_counts={"CslibFrontierResults.Entries": False},
            )

        # build_shard_modules raises on non-zero lake build exit.
        with patch.object(
            shard_runner.subprocess,
            "run",
            return_value=subprocess.CompletedProcess(["lake", "build"], 1),
        ):
            with self.assertRaises(RuntimeError):
                shard_runner.build_shard_modules(["CslibFrontier.Logics.A"], root=ROOT)

    def test_adaptive_split_on_oversized_export_preserves_full_coverage_and_cleans_up(self):
        mods = [f"CslibFrontier.Logics.M{i}" for i in range(4)]
        checked_batches: list[list[str]] = []
        fake_report = json.dumps(_accepted_report())
        # Payload scales with module count: 4 mods -> >4 KiB (>0.003 MiB limit); <=2 mods -> small.
        header = b'{"meta":{"format":{"version":"3.2.0"}}}\n'

        def fake_run(cmd, *, cwd=None, env=None, stdout=None, stderr=None, **kwargs):
            if cmd[0] == "/fake/bin/leanexport":
                batch_mods = cmd[1:]
                payload = header + (b'{"in":1}\n' * (500 if len(batch_mods) > 2 else 10))
                if stdout is not None:
                    stdout.write(payload)
                    stdout.flush()
                return subprocess.CompletedProcess(cmd, 0, stdout=None, stderr=b"")
            if cmd[:2] == ["lake", "check"]:
                export_file = Path(cmd[cmd.index("--from-export") + 1])
                self.assertTrue(export_file.is_file())
                # Record which sub-batch ran from the temp filename label.
                checked_batches.append([export_file.name])
                return subprocess.CompletedProcess(cmd, 0, stdout=fake_report, stderr="")
            raise AssertionError(f"unexpected subprocess command: {cmd}")

        tmp_dir = Path(tempfile.mkdtemp(prefix="test-lake-check-split-"))
        self.addCleanup(lambda: _rmdir_safe(tmp_dir))
        progress = io.StringIO()
        with (
            patch.object(
                shard_runner,
                "resolve_lean_env",
                return_value=("/fake/lean_path", "/fake/bin", "/fake/bin/leanexport"),
            ),
            patch.object(shard_runner.subprocess, "run", side_effect=fake_run),
        ):
            result = shard_runner.run_shard_check(
                "logics",
                mods,
                root=ROOT,
                export_dir=tmp_dir,
                max_batch_modules=4,
                max_export_mib=0.002,
                progress_stream=progress,
            )
        self.assertEqual(result["judgement"], "accepted")
        self.assertEqual(result["module_count"], 4)
        self.assertEqual(result["batch_count"], 2)
        self.assertEqual(sum(b["module_count"] for b in result["batches"]), 4)
        self.assertEqual([b["batch"] for b in result["batches"]], ["logicsa", "logicsb"])
        self.assertEqual(len(checked_batches), 2)
        self.assertEqual(list(tmp_dir.iterdir()), [])
        self.assertIn("exceeds --max-export-mib", progress.getvalue())

        # A single-module batch exceeding max_export_mib must STILL be kernel-checked, never skipped.
        single_progress = io.StringIO()
        with (
            patch.object(
                shard_runner,
                "resolve_lean_env",
                return_value=("/fake/lean_path", "/fake/bin", "/fake/bin/leanexport"),
            ),
            patch.object(shard_runner.subprocess, "run", side_effect=fake_run),
        ):
            single_res = shard_runner.run_shard_check(
                "logics",
                ["CslibFrontier.Logics.M0"],
                root=ROOT,
                export_dir=tmp_dir,
                max_export_mib=0.00001,
                progress_stream=single_progress,
            )
        self.assertEqual(single_res["judgement"], "accepted")
        self.assertEqual(single_res["batch_count"], 1)
        self.assertIn("continuing full kernel check", single_progress.getvalue())
        self.assertEqual(list(tmp_dir.iterdir()), [])

    def test_fail_closed_on_child_terminations_panics_and_malformed_reports(self):
        mods = [f"CslibFrontier.Logics.M{i}" for i in range(4)]
        tmp_dir = Path(tempfile.mkdtemp(prefix="test-lake-check-failclosed-"))
        self.addCleanup(lambda: _rmdir_safe(tmp_dir))

        # 1. Any signal termination (including unexplained SIGTERM/SIGKILL as well as
        #    crash signals SIGSEGV/SIGABRT/SIGBUS) must fail closed immediately in both
        #    leanexport and lake check, without split-retrying.
        for bad_rc in (-15, 143, -9, 137, -11, 139, -6, 134, -7, 135):
            for stage in ("export", "check"):
                with self.subTest(stage=stage, rc=bad_rc):
                    calls = 0

                    def fake_signal(cmd, *, cwd=None, env=None, stdout=None, stderr=None, **kwargs):
                        nonlocal calls
                        if cmd[0] == "/fake/bin/leanexport":
                            if stage == "export":
                                calls += 1
                                return subprocess.CompletedProcess(cmd, bad_rc, stdout=None, stderr=b"")
                            if stdout is not None:
                                stdout.write(b'{"meta":{"format":{"version":"3.2.0"}}}\n{"in":1}\n')
                                stdout.flush()
                            return subprocess.CompletedProcess(cmd, 0, stdout=None, stderr=b"")
                        if cmd[:2] == ["lake", "check"]:
                            calls += 1
                            return subprocess.CompletedProcess(cmd, bad_rc, stdout="", stderr="")
                        raise AssertionError(f"unexpected subprocess command: {cmd}")

                    with (
                        patch.object(
                            shard_runner,
                            "resolve_lean_env",
                            return_value=("/fake/lean_path", "/fake/bin", "/fake/bin/leanexport"),
                        ),
                        patch.object(shard_runner.subprocess, "run", side_effect=fake_signal),
                        self.assertRaises(RuntimeError) as ctx,
                    ):
                        shard_runner.run_shard_check(
                            "logics",
                            mods,
                            root=ROOT,
                            export_dir=tmp_dir,
                            max_batch_modules=4,
                            progress_stream=io.StringIO(),
                        )
                    self.assertEqual(calls, 1)
                    self.assertIn("mem:", str(ctx.exception))
                    self.assertEqual(list(tmp_dir.iterdir()), [])

        # 2. Real JSON rejections, checker panics with no parsed report, and malformed or
        #    partial checker JSON must fail closed immediately without split-retrying.
        checker_cases = [
            ("json_rejection_sigterm", 143, json.dumps(_accepted_report(judgement="failure")), ""),
            ("panic_sigabrt", -6, "", "PANIC at Lean.Kernel: unexpected expression"),
            ("panic_sigterm", 143, "", "thread 'main' panicked at checker.rs:42"),
            ("panic_sigkill", -9, "", "PANIC: kernel assertion failed"),
            ("panic_exit_zero", 0, json.dumps(_accepted_report()), "PANIC at Lean.Kernel: internal"),
            ("partial_json_sigterm", 143, '{"judgement":"failure","errors":[', ""),
            ("partial_json_sigkill", 137, '{"judgement":"rejected"', ""),
            ("malformed_stdout_sigkill", -9, "kernel rejected declaration foo", ""),
        ]
        for label, rc, out_text, err_text in checker_cases:
            with self.subTest(case=label):
                check_calls = 0

                def fake_checker_fail(cmd, *, cwd=None, env=None, stdout=None, stderr=None, **kwargs):
                    nonlocal check_calls
                    if cmd[0] == "/fake/bin/leanexport":
                        if stdout is not None:
                            stdout.write(b'{"meta":{"format":{"version":"3.2.0"}}}\n{"in":1}\n')
                            stdout.flush()
                        return subprocess.CompletedProcess(cmd, 0, stdout=None, stderr=b"")
                    if cmd[:2] == ["lake", "check"]:
                        check_calls += 1
                        return subprocess.CompletedProcess(cmd, rc, stdout=out_text, stderr=err_text)
                    raise AssertionError(f"unexpected subprocess command: {cmd}")

                with (
                    patch.object(
                        shard_runner,
                        "resolve_lean_env",
                        return_value=("/fake/lean_path", "/fake/bin", "/fake/bin/leanexport"),
                    ),
                    patch.object(shard_runner.subprocess, "run", side_effect=fake_checker_fail),
                    self.assertRaises(RuntimeError),
                ):
                    shard_runner.run_shard_check(
                        "logics",
                        mods,
                        root=ROOT,
                        export_dir=tmp_dir,
                        max_batch_modules=4,
                        progress_stream=io.StringIO(),
                    )
                self.assertEqual(check_calls, 1)
                self.assertEqual(list(tmp_dir.iterdir()), [])

    def test_sigterm_flushes_diagnostics_cleans_up_export_and_exits_143(self):
        import os
        import signal

        mods = ["CslibFrontier.Logics.A", "CslibFrontier.Logics.B"]

        def fake_run_sigterm(cmd, *, cwd=None, env=None, stdout=None, stderr=None, **kwargs):
            if cmd[0] == "/fake/bin/leanexport":
                if stdout is not None:
                    stdout.write(b'{"meta":{"format":{"version":"3.2.0"}}}\n{"in":1}\n')
                    stdout.flush()
                return subprocess.CompletedProcess(cmd, 0, stdout=None, stderr=b"")
            if cmd[:2] == ["lake", "check"]:
                os.kill(os.getpid(), signal.SIGTERM)
                return subprocess.CompletedProcess(cmd, 143, stdout="", stderr="")
            raise AssertionError(f"unexpected subprocess command: {cmd}")

        tmp_dir = Path(tempfile.mkdtemp(prefix="test-lake-check-sigterm-"))
        self.addCleanup(lambda: _rmdir_safe(tmp_dir))
        summary_file = tmp_dir / "step_summary.md"
        export_dir = tmp_dir / "exports"
        err_buf = io.StringIO()
        with (
            patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": str(summary_file)}),
            patch.object(shard_runner, "discover_modules", return_value=mods),
            patch.object(
                shard_runner,
                "resolve_lean_env",
                return_value=("/fake/lean_path", "/fake/bin", "/fake/bin/leanexport"),
            ),
            patch.object(shard_runner.subprocess, "run", side_effect=fake_run_sigterm),
            contextlib.redirect_stderr(err_buf),
        ):
            rc = shard_runner.main(["--shard", "logics", "--export-dir", str(export_dir)])
        self.assertEqual(rc, 143)
        self.assertIn("interrupted by SIGTERM on shard 'logics'", err_buf.getvalue())
        self.assertTrue(summary_file.is_file())
        self.assertIn("Sharded lake check interrupted (`logics`)", summary_file.read_text(encoding="utf-8"))
        self.assertEqual(list(export_dir.iterdir()), [])


class WorkflowWiringTests(unittest.TestCase):
    def test_lake_check_workflow_wiring_and_safety(self):
        self.assertTrue(WORKFLOW_PATH.is_file())
        text = WORKFLOW_PATH.read_text(encoding="utf-8")
        self.assertIn("scripts/ci/run_lake_check_shard.py --check-partition", text)
        self.assertIn("scripts/ci/run_lake_check_shard.py --list-shards --json", text)
        self.assertIn("fail-fast: false", text)
        self.assertIn("runs-on: ubuntu-24.04", text)
        self.assertIn("bwrap --ro-bind / / --unshare-all", text)
        self.assertIn("scripts/cache/get_mathlib.py --lean-action", text)
        self.assertIn("scripts/cache/get-missing.sh", text)
        self.assertIn("./.github/actions/install-lean", text)
        self.assertIn("!github.event.deleted", text)
        self.assertIn('event_ref.startswith("refs/tags/")', text)
        self.assertNotIn("--inadvisably-no-sandbox", text)
        self.assertNotIn("\u2014", text)

        if yaml is not None:
            data = yaml.safe_load(text)
            self.assertIsInstance(data, dict)
            triggers = data.get("on", data.get(True))
            self.assertIn("schedule", triggers)
            self.assertIn("push", triggers)
            self.assertEqual(
                triggers["push"]["tags"],
                ["v[0-9]+.[0-9]+.[0-9]+", "v[0-9]+.[0-9]+.[0-9]+-rc[0-9]+"],
            )
            self.assertIn("release", triggers)
            self.assertIn("workflow_dispatch", triggers)
            self.assertEqual(data["permissions"], {"contents": "read"})
            jobs = data["jobs"]
            self.assertEqual(set(jobs.keys()), {"plan", "check", "alert"})
            self.assertIn("!github.event.deleted", str(jobs["plan"].get("if", "")))
            self.assertIn("!github.event.deleted", str(jobs["check"].get("if", "")))
            for job_name, job_cfg in jobs.items():
                self.assertEqual(job_cfg["runs-on"], "ubuntu-24.04", job_name)
                for step in job_cfg.get("steps", []):
                    run_body = step.get("run", "")
                    self.assertNotIn("${{ inputs.", run_body)
            self.assertEqual(jobs["check"]["timeout-minutes"], 180)
            self.assertEqual(jobs["check"]["permissions"], {"contents": "read"})
            self.assertEqual(
                jobs["alert"]["permissions"], {"contents": "read", "issues": "write"}
            )


def _rmdir_safe(path: Path) -> None:
    if not path.exists():
        return
    for item in path.iterdir():
        if item.is_dir():
            _rmdir_safe(item)
        else:
            item.unlink(missing_ok=True)
    path.rmdir()


if __name__ == "__main__":
    unittest.main()
