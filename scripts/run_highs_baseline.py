#!/usr/bin/env python3
"""Optional replay script for the 30-minute raw HiGHS 1.16.1 baseline.

Requires optional dependency `highspy` (not needed for ./verify_all.sh).
Reproduces the author-run 4-thread, 1800s nominal time-limit baseline
recorded in data/highs_baseline.log and emits the exact JSON receipt schema
used in data/highs_baseline.json (with git hash and presolve diagnostics
parsed directly from the HiGHS terminal log). Zero ast.Assert statements.
"""

import argparse
import hashlib
import json
import math
import os
import platform
import re
import subprocess
import time
from pathlib import Path


EXPECTED_MPS_SHA256 = "e805d533f2216a6ba683e186b730c517cbd22425f730077d51269ca9c03ad87f"
EXPECTED_NUM_ROWS = 761450
EXPECTED_NUM_COLS = 4376

RECEIPT_KEYS = (
    "command",
    "hardware",
    "highs_git_hash",
    "highs_version",
    "threads",
    "nominal_time_limit_s",
    "observed_read_time_s",
    "observed_solve_time_s",
    "observed_presolve_time_s",
    "mps_sha256",
    "read_status",
    "run_status",
    "model_status",
    "rows_removed_presolve",
    "mip_dual_bound",
    "objective_function_value",
    "mip_gap",
    "mip_node_count",
    "simplex_iteration_count",
    "primal_solution_status",
    "dual_solution_status",
    "solver_log",
)


def detect_hardware() -> str:
    mach = platform.machine() or "unknown"
    if platform.system() == "Darwin":
        try:
            brand = subprocess.check_output(
                ["sysctl", "-n", "machdep.cpu.brand_string"],
                text=True,
                timeout=5,
            ).strip()
            if brand:
                return f"{brand} ({mach})"
        except Exception:
            pass
    return f"{platform.system()} ({mach})"


def format_json_bound(val: float):
    if math.isinf(val):
        return "-inf" if val < 0 else "inf"
    if math.isnan(val):
        return "nan"
    return float(val)


def parse_highs_log(log_text: str) -> dict:
    git_m = re.search(r"\(git hash:\s*([0-9a-fA-F]+)\)", log_text)
    pres_t_m = re.search(r"([0-9]+(?:\.[0-9]+)?)\s+\(Presolve\)", log_text)
    pres_r_m = re.search(r"Presolve reductions:\s*rows\s+[0-9]+\(-([0-9]+)\)", log_text)
    return {
        "highs_git_hash": git_m.group(1) if git_m else None,
        "observed_presolve_time_s": float(pres_t_m.group(1)) if pres_t_m else None,
        "rows_removed_presolve": int(pres_r_m.group(1)) if pres_r_m else None,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data-dir", default=os.environ.get("KAURU_DATA_DIR", ""))
    ap.add_argument("--threads", type=int, default=4)
    ap.add_argument("--time-limit", type=float, default=1800.0)
    ap.add_argument("--out-json", default="highs_baseline_replay.json")
    ap.add_argument("--out-log", default="highs_baseline_replay.log")
    args = ap.parse_args()

    if not args.data_dir:
        raise SystemExit("Provide --data-dir or set KAURU_DATA_DIR")

    mps_path = Path(args.data_dir) / "neos-3634244-kauru.mps.gz"
    if not mps_path.is_file():
        raise SystemExit(f"ERROR: missing MPS input: {mps_path}")
    mps_sha = hashlib.sha256(mps_path.read_bytes()).hexdigest()
    if mps_sha != EXPECTED_MPS_SHA256:
        raise SystemExit(
            f"ERROR: MPS SHA-256 mismatch for {mps_path}: got {mps_sha}, expected {EXPECTED_MPS_SHA256}"
        )

    import highspy  # optional dependency

    log_path = Path(args.out_log)
    try:
        if log_path.parent and str(log_path.parent) not in ("", "."):
            log_path.parent.mkdir(parents=True, exist_ok=True)
        with log_path.open("w", encoding="utf-8") as fh:
            fh.truncate(0)
    except OSError as exc:
        raise SystemExit(f"ERROR: cannot prepare writable fresh log file {log_path}: {exc}") from exc

    h = highspy.Highs()
    for opt_name, opt_val in (
        ("threads", args.threads),
        ("time_limit", args.time_limit),
        ("log_to_console", True),
        ("log_file", str(log_path)),
    ):
        st_opt = h.setOptionValue(opt_name, opt_val)
        if st_opt != highspy.HighsStatus.kOk:
            raise SystemExit(f"ERROR: HiGHS setOptionValue({opt_name!r}, {opt_val!r}) failed: {st_opt}")

    t0 = time.monotonic()
    st_read = h.readModel(str(mps_path))
    t_read = time.monotonic() - t0
    if st_read != highspy.HighsStatus.kOk:
        raise SystemExit(f"ERROR: HiGHS readModel failed with status {st_read}")
    num_rows = int(h.getNumRow())
    num_cols = int(h.getNumCol())
    if num_rows != EXPECTED_NUM_ROWS or num_cols != EXPECTED_NUM_COLS:
        raise SystemExit(
            f"ERROR: unexpected model dimensions ({num_rows} rows, {num_cols} cols); "
            f"expected ({EXPECTED_NUM_ROWS} rows, {EXPECTED_NUM_COLS} cols)"
        )
    t1 = time.monotonic()
    st_run = h.run()
    t_run = time.monotonic() - t1

    model_status_enum = h.getModelStatus()
    if model_status_enum in (
        highspy.HighsModelStatus.kNotset,
        highspy.HighsModelStatus.kLoadError,
        highspy.HighsModelStatus.kModelError,
        highspy.HighsModelStatus.kPresolveError,
        highspy.HighsModelStatus.kSolveError,
        highspy.HighsModelStatus.kPostsolveError,
        highspy.HighsModelStatus.kModelEmpty,
        highspy.HighsModelStatus.kUnknown,
    ):
        raise SystemExit(f"ERROR: invalid HiGHS model status after solve: {h.modelStatusToString(model_status_enum)}")

    info = h.getInfo()
    if not log_path.is_file():
        raise SystemExit(f"ERROR: expected fresh HiGHS log file missing after solve: {log_path}")
    log_text = log_path.read_text(encoding="utf-8")
    if not log_text.strip():
        raise SystemExit(f"ERROR: HiGHS produced an empty log file: {log_path}")
    parsed = parse_highs_log(log_text)
    git_hash = parsed.get("highs_git_hash") or getattr(highspy, "HIGHS_GITHASH", None)
    tl_str = f"{int(args.time_limit)}" if args.time_limit.is_integer() else f"{args.time_limit:g}"

    out = {
        "command": f"python3 scripts/run_highs_baseline.py --data-dir \"$KAURU_DATA_DIR\" --threads {args.threads} --time-limit {tl_str}",
        "hardware": detect_hardware(),
        "highs_git_hash": git_hash,
        "highs_version": f"{highspy.HIGHS_VERSION_MAJOR}.{highspy.HIGHS_VERSION_MINOR}.{highspy.HIGHS_VERSION_PATCH}",
        "threads": args.threads,
        "nominal_time_limit_s": float(args.time_limit),
        "observed_read_time_s": round(t_read, 3),
        "observed_solve_time_s": round(t_run, 3),
        "observed_presolve_time_s": parsed.get("observed_presolve_time_s"),
        "mps_sha256": mps_sha,
        "read_status": str(st_read),
        "run_status": str(st_run),
        "model_status": h.modelStatusToString(h.getModelStatus()),
        "rows_removed_presolve": parsed.get("rows_removed_presolve"),
        "mip_dual_bound": format_json_bound(float(info.mip_dual_bound)),
        "objective_function_value": format_json_bound(float(info.objective_function_value)),
        "mip_gap": format_json_bound(float(info.mip_gap)),
        "mip_node_count": int(info.mip_node_count),
        "simplex_iteration_count": int(info.simplex_iteration_count),
        "primal_solution_status": int(info.primal_solution_status),
        "dual_solution_status": int(info.dual_solution_status),
        "solver_log": args.out_log,
    }
    Path(args.out_json).write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
