#!/usr/bin/env python3
"""C3/A Diffo Live Golden-Vector Parity & Tampered-Mutant Negative Control Test."""

from __future__ import annotations

import json
import pathlib
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.run_go_witness import run_witness


def test_diffo_live_golden_vectors_and_tampered_mutant(tmp_path: pathlib.Path) -> None:
    golden_path = REPO_ROOT / "artifacts" / "golden_vectors.json"
    assert golden_path.is_file(), "missing artifacts/golden_vectors.json"

    # 1. Genuine Lean-emitted 160 vectors must achieve 160/160 exact parity (r = 1.0)
    parity_out = tmp_path / "parity_clean.json"
    rc_clean, log_clean, bf_clean = run_witness(
        repo_root=REPO_ROOT,
        test_regex="^TestLayer1_GoldenVectorsParity$",
        golden_json=str(golden_path),
        parity_out=str(parity_out),
        timeout=300,
    )
    assert not bf_clean, f"unexpected Go build failure:\n{log_clean}"
    assert rc_clean == 0, f"clean parity failed (rc={rc_clean}):\n{log_clean}"
    assert "PARITY_OK: 160/160" in log_clean
    rep = json.loads(parity_out.read_text(encoding="utf-8"))
    assert rep["ok"] is True
    assert rep["total_vectors"] == 160
    assert rep["agreed_vectors"] == 160
    assert rep["pearson_r"] == 1.0

    # 2. Hard-negative tampered mutant: flip B1-11 (CVE-2019-9893 high-word boundary) lean_bit 0 -> 1
    tampered = json.loads(golden_path.read_text(encoding="utf-8"))
    flipped = False
    for vec in tampered["vectors"]:
        if vec["id"] == "B1-11":
            vec["lean_bit"] = 1 - int(vec["lean_bit"])
            vec["expected_allow"] = not bool(vec["expected_allow"])
            flipped = True
            break
    assert flipped, "vector B1-11 not found"
    tampered_path = tmp_path / "tampered_golden.json"
    tampered_path.write_text(json.dumps(tampered, indent=2) + "\n", encoding="utf-8", newline="\n")

    rc_mut, log_mut, bf_mut = run_witness(
        repo_root=REPO_ROOT,
        test_regex="^TestLayer1_GoldenVectorsParity$",
        golden_json=str(tampered_path),
        timeout=300,
    )
    assert not bf_mut, f"tampered run must not fail with build error:\n{log_mut}"
    assert rc_mut != 0, "tampered golden vectors falsely passed!"
    assert "PARITY MISMATCH" in log_mut, f"missing explicit PARITY MISMATCH marker:\n{log_mut}"
    assert "B1-11" in log_mut, f"missing tampered vector ID B1-11 in failure output:\n{log_mut}"
