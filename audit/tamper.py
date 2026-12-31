#!/usr/bin/env python3
"""Adversarial tamper suite for kauru-clustering-bounds.

Zero ast.Assert statements. Propagates Python optimization flags (-O / -OO)
explicitly to all verifier, geometry, and parity child processes (Verifier B,
check_cayley_menger.py, and guard.py), while intentionally running explicit
-O0, -O1, and -O2 subprocess probes for compiled-constant tuple hygiene.
Reports exact counts of distinct mutations, total negative rejection checks,
and positive controls separately. Zero embedded private/model names.
"""

import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


EXPECTED_TAMPER_CHECKS = 402
EXPECTED_TAMPER_MUTATIONS = 307
EXPECTED_TAMPER_POS_CONTROLS = 4


class TamperFailure(RuntimeError):
    pass


def need(cond: bool, msg: str) -> None:
    if not cond:
        raise TamperFailure(msg)


def run_cmd(cmd, env=None, timeout=120, cwd=None):
    p = subprocess.run(
        cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        env=env,
        cwd=cwd,
        timeout=timeout,
    )
    return p.returncode, p.stdout, p.stderr


def expect_fail(name, mut_id, cmd, expected_substrings, env=None, timeout=120, forbidden_substrings=()):
    rc, out, err = run_cmd(cmd, env=env, timeout=timeout)
    combined = out + "\n" + err
    if rc == 0:
        raise TamperFailure(f"TAMPER UNDETECTED [{name}]: exited 0!\n{combined[:400]}")
    if isinstance(expected_substrings, str):
        expected_substrings = (expected_substrings,)
    if not any(sub in combined for sub in expected_substrings):
        raise TamperFailure(
            f"TAMPER WRONG ERROR [{name}]: expected one of {expected_substrings!r}, got rc={rc}:\n{combined[:500]}"
        )
    for bad in forbidden_substrings:
        if bad in combined:
            raise TamperFailure(
                f"TAMPER FORBIDDEN OUTPUT [{name}]: saw {bad!r} in:\n{combined[:500]}"
            )
    return (name, mut_id)


def expect_pass(name, cmd, required_substrings=(), env=None, timeout=120):
    rc, out, err = run_cmd(cmd, env=env, timeout=timeout)
    combined = out + "\n" + err
    if rc != 0:
        raise TamperFailure(f"POSITIVE CONTROL FAILED [{name}]: rc={rc}\n{combined[:500]}")
    for sub in required_substrings:
        if sub not in combined:
            raise TamperFailure(f"POSITIVE CONTROL MISSING [{name}]: {sub!r}\n{combined[:400]}")
    return name


def gz_bytes(raw: bytes, trailing: bytes = b"") -> bytes:
    return gzip.compress(raw, compresslevel=1) + trailing


def make_synthetic_mps_base():
    """Small valid-grammar MPS snippet for fast grammar/syntax tamper tests."""
    return (
        "NAME          synthetic-kauru\n"
        "ROWS\n"
        " N  R0000\n"
        " E  R0001\n"
        " L  R0002\n"
        "COLUMNS\n"
        "    C0001     R0000     1\n"
        "    C0001     R0002     -1\n"
        "    INT1      'MARKER'                 'INTORG'\n"
        "    C0002     R0001     1\n"
        "    C0002     R0002     10\n"
        "    INT1END   'MARKER'                 'INTEND'\n"
        "RHS\n"
        "    RHS1      R0001     1\n"
        "    RHS1      R0002     10\n"
        "BOUNDS\n"
        " UP BOUND     C0002     1\n"
        "ENDATA\n"
    )


def renumber_nat_ctors_ndjson(ndjson_text: str) -> str:
    """Consistently swap exporter name IDs for Nat.zero and Nat.succ."""
    lines = ndjson_text.splitlines()
    parsed = [json.loads(ln) for ln in lines]
    names = {0: ()}
    nat_zero_id = None
    nat_succ_id = None
    for b in parsed:
        if "in" in b:
            idx = b["in"]
            if "str" in b:
                nm = names[b["str"]["pre"]] + (b["str"]["str"],)
            else:
                nm = names[b["num"]["pre"]] + (b["num"]["i"],)
            names[idx] = nm
            if nm == ("Nat", "zero"):
                nat_zero_id = idx
            elif nm == ("Nat", "succ"):
                nat_succ_id = idx
    need(nat_zero_id is not None and nat_succ_id is not None, "NAT_CTORS_NOT_FOUND")

    def sw(x):
        if x == nat_zero_id:
            return nat_succ_id
        if x == nat_succ_id:
            return nat_zero_id
        return x

    def rewrite_decl(d):
        out = {}
        for k, v in d.items():
            if k in ("name", "induct", "ctor"):
                out[k] = sw(v)
            elif k in ("levelParams", "all", "ctors"):
                out[k] = [sw(u) for u in v]
            elif k == "rules":
                out[k] = [{**r, "ctor": sw(r["ctor"])} for r in v]
            else:
                out[k] = v
        return out

    out_lines = []
    for b in parsed:
        if "in" in b:
            nb = dict(b)
            nb["in"] = sw(nb["in"])
            if "str" in nb:
                nb["str"] = {**nb["str"], "pre": sw(nb["str"]["pre"])}
            else:
                nb["num"] = {**nb["num"], "pre": sw(nb["num"]["pre"])}
            out_lines.append(json.dumps(nb, separators=(",", ":")))
        elif "il" in b:
            nb = dict(b)
            if "param" in nb:
                nb["param"] = sw(nb["param"])
            out_lines.append(json.dumps(nb, separators=(",", ":")))
        elif "ie" in b:
            nb = dict(b)
            if "const" in nb:
                nb["const"] = {**nb["const"], "name": sw(nb["const"]["name"])}
            elif "proj" in nb:
                nb["proj"] = {**nb["proj"], "typeName": sw(nb["proj"]["typeName"])}
            elif "forallE" in nb:
                nb["forallE"] = {**nb["forallE"], "name": sw(nb["forallE"]["name"])}
            elif "lam" in nb:
                nb["lam"] = {**nb["lam"], "name": sw(nb["lam"]["name"])}
            elif "letE" in nb:
                nb["letE"] = {**nb["letE"], "name": sw(nb["letE"]["name"])}
            out_lines.append(json.dumps(nb, separators=(",", ":")))
        elif "inductive" in b:
            ind = b["inductive"]
            nb = {
                "inductive": {
                    k: [rewrite_decl(x) for x in grp]
                    for k, grp in ind.items()
                }
            }
            out_lines.append(json.dumps(nb, separators=(",", ":")))
        else:
            k, v = next(iter(b.items()))
            if k in ("def", "thm", "opaque", "quot", "axiom"):
                out_lines.append(json.dumps({k: rewrite_decl(v)}, separators=(",", ":")))
            else:
                out_lines.append(json.dumps(b, separators=(",", ":")))
    return "\n".join(out_lines) + "\n"


def main():
    need(len(sys.argv) == 4, "USAGE: tamper.py <root> <out_dir> <data_dir>")
    root = Path(sys.argv[1]).resolve()
    out_dir = Path(sys.argv[2]).resolve()
    data_dir = Path(sys.argv[3]).resolve()
    py = sys.executable
    py_flags = ([f"-{'O' * sys.flags.optimize}"] if sys.flags.optimize else []) + ["-IB"]
    verify_a = str(out_dir / "verify_A")
    verify_b = [py, *py_flags, str(root / "verify/verify_py.py")]
    check_cm = [py, *py_flags, str(root / "scripts/check_cayley_menger.py")]
    guard = [py, *py_flags, str(root / "audit/guard.py")]
    lean_data = str(root / "lean/KauruData.lean")
    pins_file = str(root / "data/upstream_sha256.tsv")
    raw_workers = os.environ.get("TAMPER_WORKERS", "4").strip()
    need(raw_workers.isdigit() and int(raw_workers) >= 1, f"INVALID_TAMPER_WORKERS: {raw_workers!r}")
    tamper_workers = int(raw_workers)

    neg_passed = []
    pos_passed = []

    with tempfile.TemporaryDirectory(prefix="kauru_tamper.") as tmp_s:
        tmp = Path(tmp_s)

        real_mps_gz = (data_dir / "neos-3634244-kauru.mps.gz").read_bytes()
        real_s1_gz = (data_dir / "neos-3634244-kauru.sol1.gz").read_bytes()
        real_s2_gz = (data_dir / "neos-3634244-kauru.sol2.gz").read_bytes()
        real_s1_txt = gzip.decompress(real_s1_gz).decode("ascii")
        real_mps_txt = gzip.decompress(real_mps_gz).decode("ascii")
        real_lean_data = (root / "lean/KauruData.lean").read_text(encoding="utf-8")

        def make_case_dir(tag, mps_gz=None, s1_gz=None, s2_gz=None):
            d = tmp / tag
            d.mkdir(parents=True, exist_ok=True)
            (d / "neos-3634244-kauru.mps.gz").write_bytes(real_mps_gz if mps_gz is None else mps_gz)
            (d / "neos-3634244-kauru.sol1.gz").write_bytes(real_s1_gz if s1_gz is None else s1_gz)
            (d / "neos-3634244-kauru.sol2.gz").write_bytes(real_s2_gz if s2_gz is None else s2_gz)
            return d

        def run_verifiers(tag, d, exp, allow_unpinned=True, custom_lean=None, custom_pins=None, only_a=False):
            ld = custom_lean or lean_data
            pf = pins_file if custom_pins is None else custom_pins
            extra = ["--allow-unpinned"] if allow_unpinned else []
            jobs = []
            cmd_a = [verify_a, "--data-dir", str(d), "--lean-data", ld, "--pins", pf] + extra
            jobs.append((f"A:{tag}", tag, cmd_a, exp))
            if not only_a:
                cmd_b = verify_b + ["--data-dir", str(d), "--lean-data", ld, "--pins", pf] + extra
                jobs.append((f"B:{tag}", tag, cmd_b, exp))
            return jobs

        verifier_jobs = []
        pos_jobs = []

        # ------------------------------------------------------------------
        # Group 1: Fail-closed SHA-256 pinning (4 mutations x 2 + 2 positive controls)
        # ------------------------------------------------------------------
        for fname_key, idx_arg in (("mps", "mps_gz"), ("sol1", "s1_gz"), ("sol2", "s2_gz")):
            orig = {"mps": real_mps_gz, "sol1": real_s1_gz, "sol2": real_s2_gz}[fname_key]
            mut = bytearray(orig)
            mut[-1] ^= 0xFF
            d = make_case_dir(f"pin_{fname_key}", **{idx_arg: bytes(mut)})
            verifier_jobs.extend(run_verifiers(f"pin_{fname_key}", d, "SHA256_MISMATCH", allow_unpinned=False))

        bad_pins = tmp / "bad_pins.tsv"
        bad_pins.write_text(
            "file\tsha256\turl\n"
            "neos-3634244-kauru.mps.gz\t" + ("0" * 64) + "\thttps://example.invalid\n"
            "neos-3634244-kauru.sol1.gz\t" + ("0" * 64) + "\thttps://example.invalid\n"
            "neos-3634244-kauru.sol2.gz\t" + ("0" * 64) + "\thttps://example.invalid\n",
            encoding="ascii",
        )
        pos_jobs.append((
            "pos_A_allow_unpinned",
            [verify_a, "--data-dir", str(data_dir), "--lean-data", lean_data, "--pins", str(bad_pins), "--allow-unpinned"],
            ('"DIAGNOSTIC_UNPINNED"', '"unpinned":true'),
        ))
        pos_jobs.append((
            "pos_B_allow_unpinned",
            verify_b + ["--data-dir", str(data_dir), "--lean-data", lean_data, "--pins", str(bad_pins), "--allow-unpinned"],
            ('"DIAGNOSTIC_UNPINNED"', '"unpinned": true'),
        ))
        verifier_jobs.extend(run_verifiers("pin_tsv_mismatch", data_dir, "SHA256_MISMATCH", allow_unpinned=False, custom_pins=str(bad_pins)))

        # Strict pin-file uniqueness & hex digest schema checks (both A and B)
        orig_pin_lines = (root / "data/upstream_sha256.tsv").read_text(encoding="ascii").splitlines()
        p_name, _p_sha, p_url = orig_pin_lines[1].split("\t")
        dup_pins = tmp / "dup_pins.tsv"
        dup_rows = list(orig_pin_lines)
        dup_rows.insert(1, f"{p_name}\t{'0' * 64}\t{p_url}")
        dup_pins.write_text("\n".join(dup_rows) + "\n", encoding="ascii")
        verifier_jobs.extend(run_verifiers("dup_pins_tsv", data_dir, "DUPLICATE_PINS_FILE", allow_unpinned=False, custom_pins=str(dup_pins)))

        bad_hex_pins = tmp / "bad_hex_pins.tsv"
        bad_hex_rows = list(orig_pin_lines)
        bad_hex_rows[1] = f"{p_name}\t{'z' * 64}\t{p_url}"
        bad_hex_pins.write_text("\n".join(bad_hex_rows) + "\n", encoding="ascii")
        verifier_jobs.extend(run_verifiers("bad_pins_hex", data_dir, "BAD_PINS_SHA256", allow_unpinned=False, custom_pins=str(bad_hex_pins)))

        # Explicit empty --pins "" argument must fail cleanly and identically in both A and B (zero traceback)
        neg_passed.append(
            expect_fail(
                "A:empty_pins_arg",
                "empty_pins_arg",
                [verify_a, "--data-dir", str(data_dir), "--lean-data", lean_data, "--pins", ""],
                ("EMPTY_PINS_PATH",),
                forbidden_substrings=("Traceback", "FileNotFoundError"),
            )
        )
        neg_passed.append(
            expect_fail(
                "B:empty_pins_arg",
                "empty_pins_arg",
                verify_b + ["--data-dir", str(data_dir), "--lean-data", lean_data, "--pins", ""],
                ("EMPTY_PINS_PATH",),
                forbidden_substrings=("Traceback", "FileNotFoundError"),
            )
        )

        # ------------------------------------------------------------------
        # Group 2: Gzip & byte-level hygiene (14 mutations x 2 verifiers = 28)
        # ------------------------------------------------------------------
        base_mps = make_synthetic_mps_base()
        hygiene_cases = [
            ("gz_trailing_mps", gz_bytes(base_mps.encode("ascii"), b"JUNK"), ("GZIP_TRAILING_BYTES",)),
            ("gz_truncated_mps", gz_bytes(base_mps.encode("ascii"))[:-8], ("GZIP_TRUNCATED", "GZIP_DECOMPRESS_ERROR")),
            ("gz_corrupt_mps", b"not a gzip stream at all", ("GZIP_DECOMPRESS_ERROR",)),
            ("cr_in_mps", gz_bytes(base_mps.replace("\n", "\r\n").encode("ascii")), ("CR_FORBIDDEN",)),
            ("missing_final_lf_mps", gz_bytes(base_mps[:-1].encode("ascii")), ("MISSING_FINAL_LF",)),
            ("nul_in_mps", gz_bytes((base_mps[:10] + "\x00" + base_mps[10:]).encode("latin1")), ("NON_PRINTABLE_ASCII",)),
            ("bel_in_mps", gz_bytes((base_mps[:10] + "\x07" + base_mps[10:]).encode("latin1")), ("NON_PRINTABLE_ASCII",)),
            ("tab_in_mps", gz_bytes(base_mps.replace(" E  R0001", " E\tR0001").encode("ascii")), ("NON_PRINTABLE_ASCII",)),
            ("high_byte_mps", gz_bytes((base_mps[:10] + "\x80" + base_mps[10:]).encode("latin1")), ("NON_PRINTABLE_ASCII",)),
            ("blank_line_mps", gz_bytes(base_mps.replace("ROWS\n", "ROWS\n\n").encode("ascii")), ("BLANK_LINE_IN_MPS",)),
        ]
        for tag, payload, exp in hygiene_cases:
            d = make_case_dir(tag, mps_gz=payload)
            verifier_jobs.extend(run_verifiers(tag, d, exp, allow_unpinned=True))

        for tag, payload, exp in [
            ("gz_trailing_sol1", gz_bytes(b"C0001 1\n", b"X"), ("GZIP_TRAILING_BYTES",)),
            ("cr_in_sol1", gz_bytes(b"C0001 1\r\n"), ("CR_FORBIDDEN",)),
            ("bel_in_sol1", gz_bytes(b"C0001\x07 1\n"), ("NON_PRINTABLE_ASCII",)),
            ("empty_sol1", gz_bytes(b""), ("EMPTY_FILE",)),
        ]:
            d = make_case_dir(tag, mps_gz=gz_bytes(base_mps.encode("ascii")), s1_gz=payload)
            verifier_jobs.extend(run_verifiers(tag, d, exp, allow_unpinned=True))

        # ------------------------------------------------------------------
        # Group 3: Identical strict MPS & numeric grammar (31 mutations x 2 = 62)
        # ------------------------------------------------------------------
        grammar_cases = [
            ("objsense", base_mps.replace("ROWS\n", "OBJSENSE\n MAX\nROWS\n"), ("DISALLOWED_SECTION",)),
            ("ranges", base_mps.replace("BOUNDS\n", "RANGES\n RNG R0002 1\nBOUNDS\n"), ("DISALLOWED_SECTION",)),
            ("quadobj", base_mps.replace("ENDATA\n", "QUADOBJ\n C0001 C0001 1\nENDATA\n"), ("DISALLOWED_SECTION",)),
            ("sos_section", base_mps.replace("ENDATA\n", "SOS\n S1 S\nENDATA\n"), ("DISALLOWED_SECTION",)),
            ("objname", base_mps.replace("ROWS\n", "OBJNAME\n R0000\nROWS\n"), ("DISALLOWED_SECTION",)),
            ("dup_rows_sec", base_mps.replace("COLUMNS\n", "ROWS\n E R9999\nCOLUMNS\n"), ("DUPLICATE_SECTION", "OUT_OF_ORDER_SECTION")),
            ("out_of_order_sec", base_mps.replace("RHS\n", "TMP_SEC\n").replace("BOUNDS\n", "RHS\n").replace("TMP_SEC\n", "BOUNDS\n"), ("OUT_OF_ORDER_SECTION",)),
            ("trailing_endata", base_mps + " EXTRA\n", ("TRAILING_AFTER_ENDATA",)),
            ("dup_row_name", base_mps.replace(" L  R0002\n", " L  R0001\n"), ("DUPLICATE_ROW",)),
            ("bad_row_sense", base_mps.replace(" L  R0002\n", " X  R0002\n"), ("INVALID_ROW_SENSE",)),
            ("underscore_num", base_mps.replace("    C0002     R0002     10\n", "    C0002     R0002     1_00\n"), ("INVALID_NUMERIC_LITERAL",)),
            ("nan_num", base_mps.replace("    C0002     R0002     10\n", "    C0002     R0002     NaN\n"), ("INVALID_NUMERIC_LITERAL",)),
            ("inf_num", base_mps.replace("    C0002     R0002     10\n", "    C0002     R0002     Inf\n"), ("INVALID_NUMERIC_LITERAL",)),
            ("hex_num", base_mps.replace("    C0002     R0002     10\n", "    C0002     R0002     0x10\n"), ("INVALID_NUMERIC_LITERAL",)),
            ("exp_overflow_zero", base_mps.replace("    C0002     R0002     10\n", "    C0002     R0002     0e100000\n"), ("INVALID_NUMERIC_LITERAL",)),
            ("exp_overflow_one", base_mps.replace("    C0002     R0002     10\n", "    C0002     R0002     1e100000\n"), ("INVALID_NUMERIC_LITERAL",)),
            ("long_mantissa_num", base_mps.replace("    C0002     R0002     10\n", "    C0002     R0002     " + ("1" * 5000) + "\n"), ("INVALID_NUMERIC_LITERAL",)),
            ("long_exp_zeros_num", base_mps.replace("    C0002     R0002     10\n", "    C0002     R0002     1e" + ("0" * 5000) + "1\n"), ("INVALID_NUMERIC_LITERAL",)),
            ("tok_len_257_num", base_mps.replace("    C0002     R0002     10\n", "    C0002     R0002     " + ("9" * 257) + "\n"), ("INVALID_NUMERIC_LITERAL",)),
            ("non_contig_col", base_mps.replace("    INT1END   'MARKER'                 'INTEND'\n", "    INT1END   'MARKER'                 'INTEND'\n    C0001     R0001     0\n"), ("NON_CONTIGUOUS_COLUMN",)),
            ("nested_intorg", base_mps.replace("    C0002     R0001     1\n", "    INT2      'MARKER'                 'INTORG'\n    C0002     R0001     1\n"), ("NESTED_INTORG",)),
            ("unmatched_intend", base_mps.replace("    INT1      'MARKER'                 'INTORG'\n", ""), ("UNMATCHED_INTEND",)),
            ("unclosed_intorg", base_mps.replace("    INT1END   'MARKER'                 'INTEND'\n", ""), ("UNCLOSED_INTORG_AT_END_OF_COLUMNS",)),
            ("mid_col_marker_split", base_mps.replace("    C0002     R0002     10\n", "    INT1END   'MARKER'                 'INTEND'\n    C0002     R0002     10\n    INT2      'MARKER'                 'INTORG'\n"), ("NON_CONTIGUOUS_COLUMN",)),
            ("unknown_marker", base_mps.replace("'INTORG'", "'BOGUS'"), ("UNKNOWN_MARKER",)),
            ("dup_coeff", base_mps.replace("    C0002     R0002     10\n", "    C0002     R0001     1\n"), ("DUPLICATE_COEFF",)),
            ("undeclared_row_col", base_mps.replace("    C0002     R0002     10\n", "    C0002     R9999     10\n"), ("UNDECLARED_ROW_IN_COLUMNS",)),
            ("rhs_on_obj", base_mps.replace("    RHS1      R0001     1\n", "    RHS1      R0000     5\n    RHS1      R0001     1\n"), ("RHS_ON_OBJECTIVE_ROW",)),
            ("dup_rhs", base_mps.replace("    RHS1      R0002     10\n", "    RHS1      R0001     1\n"), ("DUPLICATE_RHS",)),
            ("multi_rhs_name", base_mps.replace("    RHS1      R0002     10\n", "    RHS2      R0002     10\n"), ("MULTIPLE_RHS_VECTORS",)),
            ("dup_bound", base_mps.replace("ENDATA\n", " UP BOUND     C0002     1\nENDATA\n"), ("DUPLICATE_BOUND",)),
        ]
        for tag, mtxt, exp in grammar_cases:
            d = make_case_dir(f"gram_{tag}", mps_gz=gz_bytes(mtxt.encode("ascii")))
            verifier_jobs.extend(run_verifiers(f"gram_{tag}", d, exp, allow_unpinned=True))

        # ------------------------------------------------------------------
        # Group 4: Full-instance mathematical, SOL grammar, & Lean WTree attacks
        # ------------------------------------------------------------------
        def replace_once(src, old, new):
            need(old in src, f"TEMPLATE_NOT_FOUND: {old!r}")
            return src.replace(old, new, 1)

        rhs_pos = real_mps_txt.index("\nRHS\n")
        m_bnd_c1 = replace_once(real_mps_txt, "ENDATA\n", " LO BOUND     C0001     0\nENDATA\n")
        m_cap8 = real_mps_txt[:rhs_pos] + replace_once(real_mps_txt[rhs_pos:], "R0176     7\n", "R0176     8\n")
        m_ass2 = real_mps_txt[:rhs_pos] + replace_once(real_mps_txt[rhs_pos:], "R0001     1\n", "R0001     2\n")
        m_ass_entry = replace_once(real_mps_txt, "R0001     1\n", "R0001     2\n")
        m_tcoeff = replace_once(real_mps_txt, "R0201     -1\n", "R0201     -2\n")
        r201_pos = real_mps_txt.index("R0201", rhs_pos)
        r201_nl = real_mps_txt.index("\n", r201_pos)
        m_asym = real_mps_txt[:r201_pos] + "R0201     9999.1234567" + real_mps_txt[r201_nl:]
        m_lower_tight = real_mps_txt.replace("1398.0156859", "1397.9999999")
        m_up2 = replace_once(real_mps_txt, " UP BOUND     C0002     1\n", " UP BOUND     C0002     2\n")

        for tag, mtxt, exp, both in [
            ("real_bnd_c0001", m_bnd_c1, ("EXPECTED_4375_BOUNDS", "UNEXPECTED_BOUND_ON_C0001"), False),
            ("real_cap_8", m_cap8, ("BAD_CAP_RHS",), True),
            ("real_assign_2", m_ass2, ("BAD_ASSIGN_RHS",), False),
            ("real_assign_entry_2", m_ass_entry, ("BAD_ASSIGN_ENTRY",), False),
            ("real_bad_t_coeff", m_tcoeff, ("BAD_T_COEFF",), False),
            ("real_asym_weight", m_asym, ("ASYMMETRIC_OR_BAD_WEIGHT",), True),
            ("real_lower_tight_edge", m_lower_tight, ("EXPECTED_24_CROSS_EDGES_LT_T", "EXPECTED_3_CROSSING_7CLIQUES"), True),
            ("real_binary_up_2", m_up2, ("BAD_BINARY_BOUND",), False),
        ]:
            d = make_case_dir(tag, mps_gz=gz_bytes(mtxt.encode("ascii")))
            verifier_jobs.extend(run_verifiers(tag, d, exp, allow_unpinned=True, only_a=(not both)))

        # Huge-exponent objective coefficient must fail cleanly with UNEXPECTED_OBJ_ROW (no ValueError/Traceback)
        m_huge_obj = replace_once(real_mps_txt, "    C0001     R761451   1\n", "    C0001     R761451   1e99999\n")
        d_huge_obj = make_case_dir("mps_huge_obj_coeff", mps_gz=gz_bytes(m_huge_obj.encode("ascii")))
        neg_passed.append(
            expect_fail(
                "A:mps_huge_obj_coeff",
                "mps_huge_obj_coeff",
                [verify_a, "--data-dir", str(d_huge_obj), "--lean-data", lean_data, "--pins", pins_file, "--allow-unpinned"],
                ("UNEXPECTED_OBJ_ROW",),
            )
        )
        neg_passed.append(
            expect_fail(
                "B:mps_huge_obj_coeff",
                "mps_huge_obj_coeff",
                verify_b + ["--data-dir", str(d_huge_obj), "--lean-data", lean_data, "--pins", pins_file, "--allow-unpinned"],
                ("UNEXPECTED_OBJ_ROW",),
                forbidden_substrings=("Traceback", "ValueError"),
            )
        )

        # Sol 1 attacks + identical =obj= grammar tests
        s1_low_obj = real_s1_txt.replace("1398.0156859", "1398.0000000", 1)
        s1_frac = replace_once(real_s1_txt, "C0002                       0\n", "C0002                     0.5\n")
        s1_viol = replace_once(real_s1_txt, "C0002                       0\n", "C0002                       1\n")
        s1_dup = real_s1_txt + "C0002 0\n"
        s1_unk = real_s1_txt + "C9999 0\n"
        s1_obj_junk = "=obj=JUNK 5 6 7\n" + real_s1_txt
        s1_obj_extra = "=obj= 1 2\n" + real_s1_txt
        s1_huge_neg_exp = replace_once(real_s1_txt, "C0002                       0\n", "C0002                 1e-99999\n")
        for tag, stxt, exp, both in [
            ("sol1_low_obj", s1_low_obj, ("SOL1_OBJ_MISMATCH", "SOL1_ROW_VIOLATION"), True),
            ("sol1_frac", s1_frac, ("SOL1_FRACTIONAL_BINARIES", "SOL1_ROW_VIOLATION"), False),
            ("sol1_viol", s1_viol, ("SOL1_ROW_VIOLATION",), False),
            ("sol1_dup_col", s1_dup, ("DUPLICATE_SOL_COL",), False),
            ("sol1_unk_col", s1_unk, ("UNKNOWN_SOL_COL",), False),
            ("sol1_obj_junk", s1_obj_junk, ("BAD_SOL_LINE",), True),
            ("sol1_obj_extra", s1_obj_extra, ("BAD_SOL_LINE",), True),
        ]:
            d = make_case_dir(tag, s1_gz=gz_bytes(stxt.encode("ascii")))
            verifier_jobs.extend(run_verifiers(tag, d, exp, allow_unpinned=True, only_a=(not both)))

        # Huge-exponent rational residual must fail cleanly with SOL1_ROW_VIOLATION (no ValueError/Traceback)
        d_huge = make_case_dir("sol1_huge_neg_exp", s1_gz=gz_bytes(s1_huge_neg_exp.encode("ascii")))
        neg_passed.append(
            expect_fail(
                "A:sol1_huge_neg_exp",
                "sol1_huge_neg_exp",
                [verify_a, "--data-dir", str(d_huge), "--lean-data", lean_data, "--pins", pins_file, "--allow-unpinned"],
                ("SOL1_ROW_VIOLATION",),
            )
        )
        neg_passed.append(
            expect_fail(
                "B:sol1_huge_neg_exp",
                "sol1_huge_neg_exp",
                verify_b + ["--data-dir", str(d_huge), "--lean-data", lean_data, "--pins", pins_file, "--allow-unpinned"],
                ("SOL1_ROW_VIOLATION",),
                forbidden_substrings=("Traceback", "ValueError"),
            )
        )

        # LeanData leaf, tree-routing, invalid-character, and comment-stripping attacks (BOTH A and B!)
        w0_pos = real_lean_data.index("def wBlk0")
        ld_w = tmp / "KauruData_bad_w.lean"
        ld_w.write_text(real_lean_data[:w0_pos] + real_lean_data[w0_pos:].replace("L ", "L 9", 1), encoding="utf-8")
        ld_a = tmp / "KauruData_bad_a.lean"
        in_a_pos = real_lean_data.index("def inCompATree")
        ld_a.write_text(real_lean_data[:in_a_pos] + real_lean_data[in_a_pos:].replace("L 0", "L 1", 1), encoding="utf-8")
        ld_s = tmp / "KauruData_bad_s.lean"
        s1_pos = real_lean_data.index("def sol1ClusterTree")
        ld_s.write_text(real_lean_data[:s1_pos] + real_lean_data[s1_pos:].replace("L 16", "L 15", 1), encoding="utf-8")
        # Tree-routing split-index mutations (leaves unchanged!)
        ld_route_w = tmp / "KauruData_bad_route_w.lean"
        ld_route_w.write_text(replace_once(real_lean_data, "N 1 (L 206500925120)", "N 0 (L 206500925120)"), encoding="utf-8")
        ld_route_top = tmp / "KauruData_bad_route_top.lean"
        ld_route_top.write_text(replace_once(real_lean_data, "N 256 (wBlk0)", "N 255 (wBlk0)"), encoding="utf-8")
        ld_route_a = tmp / "KauruData_bad_route_a.lean"
        ld_route_a.write_text(
            real_lean_data[:in_a_pos] + replace_once(real_lean_data[in_a_pos:], "N 11 (L 0) (L 1)", "N 10 (L 0) (L 1)"),
            encoding="utf-8",
        )
        ld_route_s = tmp / "KauruData_bad_route_s.lean"
        ld_route_s.write_text(
            real_lean_data[:s1_pos] + replace_once(real_lean_data[s1_pos:], "N 1 (L 16) (L 15)", "N 0 (L 16) (L 15)"),
            encoding="utf-8",
        )
        # Strict tokenizer, comment-stripping, multiline-continuation, and domain/narrowing mutations
        ld_bad_char = tmp / "KauruData_bad_char.lean"
        ld_bad_char.write_text(replace_once(real_lean_data, "(L 206500925120)", "(L -206500925120)"), encoding="utf-8")
        ld_multiline = tmp / "KauruData_multiline_cont.lean"
        kwt_pos = real_lean_data.index("def kauruWeightTree")
        kwt_end = real_lean_data.index("\n", kwt_pos)
        ld_multiline.write_text(
            real_lean_data[:kwt_end] + "\n  |> fun _ => L 0" + real_lean_data[kwt_end:],
            encoding="utf-8",
        )
        ld_narrow32 = tmp / "KauruData_incompa_narrow32.lean"
        ld_narrow32.write_text(
            real_lean_data[:in_a_pos] + replace_once(real_lean_data[in_a_pos:], "(L 1)", "(L 4294967297)"),
            encoding="utf-8",
        )
        ld_sol1_range = tmp / "KauruData_sol1_range.lean"
        ld_sol1_range.write_text(
            real_lean_data[:s1_pos] + replace_once(real_lean_data[s1_pos:], "(L 16)", "(L 41)"),
            encoding="utf-8",
        )
        ld_comment_a = tmp / "KauruData_comment_compA.lean"
        in_a_end = real_lean_data.index("\n", in_a_pos)
        ld_comment_a.write_text(
            real_lean_data[:in_a_pos]
            + "def  inCompATree : WTree := L 0\n/- "
            + real_lean_data[in_a_pos:in_a_end]
            + " -/"
            + real_lean_data[in_a_end:],
            encoding="utf-8",
        )
        ld_comment_w0 = tmp / "KauruData_comment_wblk0.lean"
        w0_end = real_lean_data.index("\n", w0_pos)
        ld_comment_w0.write_text(
            real_lean_data[:w0_pos] + "/- " + real_lean_data[w0_pos:w0_end] + " -/" + real_lean_data[w0_end:],
            encoding="utf-8",
        )
        # Closed Lean-data semantics, malformed/unexpected decls, unreachable bad leaf,
        # ASCII-only whitespace, and digit-cap tamper mutations (across A, B, and CM)
        ld_pairidx_shift = tmp / "KauruData_pairidx_shift.lean"
        ld_pairidx_shift.write_text(
            replace_once(
                real_lean_data,
                "u * 175 - u * (u + 1) / 2 + (v - u - 1)",
                "u * 175 - u * (u + 1) / 2 + (v - u - 1) + 1",
            ),
            encoding="utf-8",
        )
        ld_dup_malformed_scale = tmp / "KauruData_dup_malformed_scale.lean"
        ld_dup_malformed_scale.write_text(
            replace_once(real_lean_data, "end KauruData", "def SCALE : Nat :=\nend KauruData"),
            encoding="utf-8",
        )
        ld_unreachable_bad_leaf = tmp / "KauruData_unreachable_bad_leaf.lean"
        in_a_rhs_start = real_lean_data.index(":=", in_a_pos) + 2
        ld_unreachable_bad_leaf.write_text(
            real_lean_data[:in_a_rhs_start]
            + " N 0 (L 4294967296) ("
            + real_lean_data[in_a_rhs_start:in_a_end].strip()
            + ")"
            + real_lean_data[in_a_end:],
            encoding="utf-8",
        )
        ld_wtree_get_swap = tmp / "KauruData_wtree_get_swap.lean"
        ld_wtree_get_swap.write_text(
            replace_once(
                real_lean_data,
                "| true => l.get k | false => r.get k",
                "| true => r.get k | false => l.get k",
            ),
            encoding="utf-8",
        )
        ld_extra_notation = tmp / "KauruData_extra_notation.lean"
        ld_extra_notation.write_text(
            replace_once(real_lean_data, "def SCALE : Nat := 1000000000", 'notation "zz" => 5\ndef SCALE : Nat := 1000000000'),
            encoding="utf-8",
        )
        ld_nbsp_space = tmp / "KauruData_nbsp_space.lean"
        ld_nbsp_space.write_text(
            replace_once(real_lean_data, "(L 206500925120)", "(L\u00a0206500925120)"),
            encoding="utf-8",
        )
        ld_linesep_space = tmp / "KauruData_linesep_space.lean"
        ld_linesep_space.write_text(
            replace_once(real_lean_data, "(L 206500925120)", "(L\u2028206500925120)"),
            encoding="utf-8",
        )
        ld_5000_zeros = tmp / "KauruData_5000_leading_zeros.lean"
        ld_5000_zeros.write_text(
            replace_once(real_lean_data, "(L 206500925120)", "(L " + ("0" * 5000) + "206500925120)"),
            encoding="utf-8",
        )

        for tag, path_ld, exp, both in [
            ("lean_bad_weight", ld_w, ("LEAN_WEIGHTS_MISMATCH_RAW_MPS",), False),
            ("lean_bad_compA", ld_a, ("LEAN_COMPA_MISMATCH_RAW_MPS",), False),
            ("lean_bad_sol1", ld_s, ("LEAN_SOL1_MISMATCH_RAW_SOL1",), False),
            ("lean_bad_route_wblk", ld_route_w, ("LEAN_WEIGHTS_MISMATCH_RAW_MPS",), True),
            ("lean_bad_route_top", ld_route_top, ("LEAN_WEIGHTS_MISMATCH_RAW_MPS",), True),
            ("lean_bad_route_compA", ld_route_a, ("LEAN_COMPA_MISMATCH_RAW_MPS",), True),
            ("lean_bad_route_sol1", ld_route_s, ("LEAN_SOL1_MISMATCH_RAW_SOL1",), True),
            ("lean_bad_char_wblk", ld_bad_char, ("BAD_LEAN_WTREE",), True),
            ("lean_multiline_cont", ld_multiline, ("BAD_LEAN_WTREE",), True),
            ("lean_incompa_narrow32", ld_narrow32, ("LEAN_COMPA_MISMATCH_RAW_MPS",), True),
            ("lean_sol1_out_of_range", ld_sol1_range, ("LEAN_SOL1_MISMATCH_RAW_SOL1",), True),
            ("lean_commented_compA", ld_comment_a, ("LEAN_COMPA_MISMATCH_RAW_MPS", "MISSING_INCOMPATREE"), True),
            ("lean_commented_wblk", ld_comment_w0, ("OUT_OF_ORDER_WBLK", "EXPECTED_60_WBLK_DEFS"), True),
            ("lean_pairidx_shift", ld_pairidx_shift, ("BAD_LEAN_SEMANTICS_DECL",), True),
            ("lean_dup_malformed_scale", ld_dup_malformed_scale, ("UNEXPECTED_OR_MALFORMED_LEAN_DECL",), True),
            ("lean_unreachable_bad_leaf", ld_unreachable_bad_leaf, ("LEAN_COMPA_MISMATCH_RAW_MPS",), True),
            ("lean_wtree_get_swap", ld_wtree_get_swap, ("BAD_LEAN_SEMANTICS_DECL",), True),
            ("lean_extra_notation", ld_extra_notation, ("MISSING_OR_BAD_LEAN_SCALE", "BAD_LEAN_SEMANTICS_DECL"), True),
            ("lean_nbsp_space", ld_nbsp_space, ("BAD_LEAN_WTREE",), True),
            ("lean_linesep_space", ld_linesep_space, ("BAD_LEAN_WTREE",), True),
        ]:
            verifier_jobs.extend(run_verifiers(tag, data_dir, exp, allow_unpinned=False, custom_lean=str(path_ld), only_a=(not both)))

        # Digit-cap check (5,000 leading zeros) must reject cleanly in A, B, and CM with zero Traceback/ValueError
        neg_passed.append(
            expect_fail(
                "A:lean_5000_leading_zeros",
                "lean_5000_leading_zeros",
                [verify_a, "--data-dir", str(data_dir), "--lean-data", str(ld_5000_zeros), "--pins", pins_file],
                ("BAD_LEAN_WTREE",),
            )
        )
        neg_passed.append(
            expect_fail(
                "B:lean_5000_leading_zeros",
                "lean_5000_leading_zeros",
                verify_b + ["--data-dir", str(data_dir), "--lean-data", str(ld_5000_zeros), "--pins", pins_file],
                ("BAD_LEAN_WTREE",),
                forbidden_substrings=("Traceback", "ValueError"),
            )
        )
        neg_passed.append(
            expect_fail(
                "CM:lean_5000_leading_zeros",
                "lean_5000_leading_zeros",
                check_cm + ["--lean-data", str(ld_5000_zeros)],
                ("BAD_LEAN_WTREE",),
                forbidden_substrings=("Traceback", "ValueError"),
            )
        )

        # Strict UTF-8 validation BEFORE comment stripping in A, B, and CM (zero UnicodeDecodeError traceback)
        ld_invalid_utf8 = tmp / "KauruData_invalid_utf8.lean"
        ld_invalid_utf8.write_bytes(real_lean_data.encode("utf-8") + b"\n-- \xff\n")
        neg_passed.append(
            expect_fail(
                "A:lean_invalid_utf8_comment",
                "lean_invalid_utf8_comment",
                [verify_a, "--data-dir", str(data_dir), "--lean-data", str(ld_invalid_utf8), "--pins", pins_file],
                ("INVALID_UTF8_LEAN_DATA",),
            )
        )
        neg_passed.append(
            expect_fail(
                "B:lean_invalid_utf8_comment",
                "lean_invalid_utf8_comment",
                verify_b + ["--data-dir", str(data_dir), "--lean-data", str(ld_invalid_utf8), "--pins", pins_file],
                ("INVALID_UTF8_LEAN_DATA",),
                forbidden_substrings=("Traceback", "UnicodeDecodeError"),
            )
        )
        neg_passed.append(
            expect_fail(
                "CM:lean_invalid_utf8_comment",
                "lean_invalid_utf8_comment",
                check_cm + ["--lean-data", str(ld_invalid_utf8)],
                ("INVALID_UTF8_LEAN_DATA",),
                forbidden_substrings=("Traceback", "UnicodeDecodeError"),
            )
        )

        # Explicit parenthesis nesting depth cap (3,000 nested parens) in A, B, and CM (zero RecursionError)
        ld_nested_parens = tmp / "KauruData_nested_parens.lean"
        ld_nested_parens.write_text(
            replace_once(
                real_lean_data,
                "(L 206500925120)",
                "(" * 3000 + "L 206500925120" + ")" * 3000,
            ),
            encoding="utf-8",
        )
        neg_passed.append(
            expect_fail(
                "A:lean_nested_parens_3000",
                "lean_nested_parens_3000",
                [verify_a, "--data-dir", str(data_dir), "--lean-data", str(ld_nested_parens), "--pins", pins_file],
                ("LEAN_PAREN_DEPTH_EXCEEDED",),
            )
        )
        neg_passed.append(
            expect_fail(
                "B:lean_nested_parens_3000",
                "lean_nested_parens_3000",
                verify_b + ["--data-dir", str(data_dir), "--lean-data", str(ld_nested_parens), "--pins", pins_file],
                ("LEAN_PAREN_DEPTH_EXCEEDED",),
                forbidden_substrings=("Traceback", "RecursionError"),
            )
        )
        neg_passed.append(
            expect_fail(
                "CM:lean_nested_parens_3000",
                "lean_nested_parens_3000",
                check_cm + ["--lean-data", str(ld_nested_parens)],
                ("LEAN_PAREN_DEPTH_EXCEEDED",),
                forbidden_substrings=("Traceback", "RecursionError"),
            )
        )

        # Also test strict closed grammar, semantics, unreachable leaf & ASCII tokenization in check_cayley_menger.py
        for cm_tag, cm_ld, cm_exp in [
            ("lean_bad_char_wblk", ld_bad_char, ("BAD_LEAN_WTREE",)),
            ("lean_multiline_cont", ld_multiline, ("BAD_LEAN_WTREE",)),
            ("lean_commented_wblk", ld_comment_w0, ("OUT_OF_ORDER_WBLK", "INCOMPLETE_LEAN_WTREE", "BAD_LEAN_WTREE")),
            ("lean_pairidx_shift", ld_pairidx_shift, ("BAD_LEAN_SEMANTICS_DECL",)),
            ("lean_dup_malformed_scale", ld_dup_malformed_scale, ("UNEXPECTED_OR_MALFORMED_LEAN_DECL",)),
            ("lean_unreachable_bad_leaf", ld_unreachable_bad_leaf, ("LEAN_COMPA_MISMATCH_RAW_MPS",)),
            ("lean_wtree_get_swap", ld_wtree_get_swap, ("BAD_LEAN_SEMANTICS_DECL",)),
            ("lean_extra_notation", ld_extra_notation, ("MISSING_OR_BAD_LEAN_SCALE", "BAD_LEAN_SEMANTICS_DECL")),
            ("lean_nbsp_space", ld_nbsp_space, ("BAD_LEAN_WTREE",)),
            ("lean_linesep_space", ld_linesep_space, ("BAD_LEAN_WTREE",)),
        ]:
            verifier_jobs.append((
                f"CM:{cm_tag}",
                cm_tag,
                check_cm + ["--lean-data", str(cm_ld)],
                cm_exp,
            ))

        with ThreadPoolExecutor(max_workers=tamper_workers) as ex:
            neg_futs = [ex.submit(expect_fail, name, mid, cmd, exp) for name, mid, cmd, exp in verifier_jobs]
            pos_futs = [ex.submit(expect_pass, name, cmd, req) for name, cmd, req in pos_jobs]
            for fut in neg_futs:
                neg_passed.append(fut.result())
            for fut in pos_futs:
                pos_passed.append(fut.result())

        # ------------------------------------------------------------------
        # Group 5: Lean 4 kernel / lakefile / setup / AST / axiom attacks
        # ------------------------------------------------------------------
        def clone_root(tag):
            dst = tmp / f"root_{tag}"
            shutil.copytree(root, dst)
            for p in dst.rglob("*"):
                os.chmod(p, 0o755 if p.is_dir() else 0o644)
            os.chmod(dst, 0o755)
            return dst

        def clone_lean_build(tag):
            dst = tmp / f"lbuild_{tag}"
            shutil.copytree(out_dir / "lean", dst)
            return dst

        # Positive control: exporter constructor name-ID renumbering invariance (Nat.zero <-> Nat.succ)
        lb_renum = clone_lean_build("ndjson_renum_nat")
        nd_orig = (lb_renum / "core.ndjson").read_text(encoding="utf-8")
        (lb_renum / "core.ndjson").write_text(renumber_nat_ctors_ndjson(nd_orig), encoding="utf-8")
        pos_passed.append(expect_pass("pos_export_ctor_renumber_invariance", guard + ["export", str(root), str(lb_renum)], ("PASS export",)))

        lake_orig = (root / "lean/lakefile.toml").read_text(encoding="utf-8")
        for tag, txt, exp in [
            ("lake_drop_autoimp", lake_orig.replace('"-DautoImplicit=false"', '"-DautoImplicit=true"'), "UNLOCKED_MORE_LEAN_ARGS"),
            ("lake_drop_werror", lake_orig.replace('"-DwarningAsError=true"', '"-DwarningAsError=false"'), "UNLOCKED_MORE_LEAN_ARGS"),
            ("lake_extra_top", "precompileModules = true\n" + lake_orig, "UNEXPECTED_LAKEFILE_TOP_KEYS"),
            ("lake_lib_precompile", lake_orig + "\nprecompileModules = true\n", "UNEXPECTED_LEAN_LIB_KEYS"),
            ("lake_require", lake_orig + '\n[[require]]\nname = "mathlib"\n', "UNEXPECTED_LAKEFILE_TOP_KEYS"),
            ("lake_extra_lib", lake_orig + '\n[[lean_lib]]\nname = "Extra"\nmoreLeanArgs = ["-DwarningAsError=true", "-DautoImplicit=false"]\n', "EXPECTED_2_LEAN_LIBS"),
            ("lake_bad_name", lake_orig.replace("kauru_clustering_bounds", "other_pkg"), "BAD_LAKEFILE_NAME"),
            ("lake_bad_target", lake_orig.replace('["Kauru"]', '["KauruData"]'), "BAD_DEFAULT_TARGETS"),
            ("lake_lib_extra_key", lake_orig + 'plugins = ["evil"]\n', "UNEXPECTED_LEAN_LIB_KEYS"),
        ]:
            r = clone_root(tag)
            (r / "lean/lakefile.toml").write_text(txt, encoding="utf-8")
            neg_passed.append(expect_fail(tag, tag, guard + ["kernels", str(r)], exp))

        nano_orig = (root / "lean/nanoda.json").read_text(encoding="utf-8")
        for tag, txt, exp in [
            ("nano_classical", nano_orig.replace('["propext","Quot.sound"]', '["propext","Quot.sound","Classical.choice"]'), "BAD_NANODA_AXIOMS"),
            ("nano_no_hard_err", nano_orig.replace('"unpermitted_axiom_hard_error":true', '"unpermitted_axiom_hard_error":false'), "NANODA_MUST_HARD_ERROR"),
            ("nano_bad_path", nano_orig.replace('"core.ndjson"', '"other.ndjson"'), "BAD_NANODA_EXPORT_PATH"),
        ]:
            r = clone_root(tag)
            (r / "lean/nanoda.json").write_text(txt, encoding="utf-8")
            neg_passed.append(expect_fail(tag, tag, guard + ["kernels", str(r)], exp))

        tools_lines = (root / "lean/tools.tsv").read_text(encoding="utf-8").splitlines()
        for idx, tln in enumerate(tools_lines):
            tname = tln.split("\t")[0]
            r = clone_root(f"tool_{tname}")
            mut_lines = list(tools_lines)
            parts = mut_lines[idx].split("\t")
            parts[2] = ("0" if parts[2][0] != "0" else "1") + parts[2][1:]
            mut_lines[idx] = "\t".join(parts)
            (r / "lean/tools.tsv").write_text("\n".join(mut_lines) + "\n", encoding="utf-8")
            neg_passed.append(expect_fail(f"tool_sha_{tname}", f"tool_sha_{tname}", guard + ["kernels", str(r)], "TOOL_SHA256_MISMATCH"))

        kauru_src = (root / "lean/Kauru.lean").read_text(encoding="utf-8")
        for tag, inj, exp in [
            ("lean_sorry", "\ntheorem bad : False := sorry\n", "FORBIDDEN_LEAN_TOKEN"),
            ("lean_admit", "\ntheorem bad : False := by admit\n", "FORBIDDEN_LEAN_TOKEN"),
            ("lean_axiom", "\naxiom bad : False\n", "FORBIDDEN_LEAN_TOKEN"),
            ("lean_native_decide", "\ntheorem bad : True := by native_decide\n", "FORBIDDEN_LEAN_TOKEN"),
            ("lean_classical", "\nopen Classical\n", "FORBIDDEN_LEAN_TOKEN"),
            ("lean_set_option", "\nset_option maxRecDepth 99999\n", "FORBIDDEN_LEAN_TOKEN"),
            ("lean_unsafe", "\nunsafe def bad : Nat := 0\n", "FORBIDDEN_LEAN_TOKEN"),
            ("lean_extern", '\n@[extern "x"] opaque bad : Nat\n', "FORBIDDEN_LEAN_TOKEN"),
            ("lean_impl_by", "\n@[implemented_by id] def bad : Nat := 0\n", "FORBIDDEN_LEAN_TOKEN"),
            ("lean_bad_import", "import Mathlib\n", "UNEXPECTED_IMPORTS"),
        ]:
            r = clone_root(tag)
            new_src = (inj + kauru_src) if tag == "lean_bad_import" else (kauru_src + inj)
            (r / "lean/Kauru.lean").write_text(new_src, encoding="utf-8")
            neg_passed.append(expect_fail(tag, tag, guard + ["kernels", str(r)], exp))

        for mod in ("Kauru", "KauruData"):
            lb = clone_lean_build(f"setup_miss_{mod}")
            (lb / f".lake/build/ir/{mod}.setup.json").unlink()
            neg_passed.append(expect_fail(f"setup_missing_{mod}", f"setup_missing_{mod}", guard + ["export", str(root), str(lb)], "MISSING_SETUP_JSON"))

            lb2 = clone_lean_build(f"setup_plug_{mod}")
            sp = lb2 / f".lake/build/ir/{mod}.setup.json"
            so = json.loads(sp.read_text(encoding="utf-8"))
            so["plugins"] = ["/tmp/evil.dylib"]
            sp.write_text(json.dumps(so), encoding="utf-8")
            neg_passed.append(expect_fail(f"setup_plugin_{mod}", f"setup_plugin_{mod}", guard + ["export", str(root), str(lb2)], "DISALLOWED_PLUGINS_OR_DYNLIBS"))

            lb3 = clone_lean_build(f"setup_opt_{mod}")
            sp3 = lb3 / f".lake/build/ir/{mod}.setup.json"
            so3 = json.loads(sp3.read_text(encoding="utf-8"))
            so3["options"] = {"autoImplicit": True}
            sp3.write_text(json.dumps(so3), encoding="utf-8")
            neg_passed.append(expect_fail(f"setup_opt_{mod}", f"setup_opt_{mod}", guard + ["export", str(root), str(lb3)], "DISALLOWED_SETUP_OPTIONS"))

        lb_ax = clone_lean_build("env_classical")
        ea = (lb_ax / "env_audit.jsonl").read_text(encoding="utf-8")
        (lb_ax / "env_audit.jsonl").write_text(ea.replace('"axioms":[]', '"axioms":["Classical.choice"]', 1), encoding="utf-8")
        neg_passed.append(expect_fail("env_audit_classical", "env_audit_classical", guard + ["export", str(root), str(lb_ax)], "DISALLOWED_AXIOMS"))

        lb_axd = clone_lean_build("env_axdecl")
        (lb_axd / "env_audit.jsonl").write_text(ea.replace('"kind":"def"', '"kind":"axiom"', 1), encoding="utf-8")
        neg_passed.append(expect_fail("env_audit_axiom_decl", "env_audit_axiom_decl", guard + ["export", str(root), str(lb_axd)], "DISALLOWED_AXIOM_DECL"))

        lb_drop = clone_lean_build("env_drop")
        (lb_drop / "env_audit.jsonl").write_text("\n".join(ea.splitlines()[:-1]) + "\n", encoding="utf-8")
        neg_passed.append(expect_fail("env_audit_drop_const", "env_audit_drop_const", guard + ["export", str(root), str(lb_drop)], "COMPILED_CONSTANT_COUNT_MISMATCH"))

        lb_sha = clone_lean_build("env_sha_tamper")
        r_sha = clone_root("env_sha_pin")
        tp = json.loads((r_sha / "lean/type_pins.json").read_text(encoding="utf-8"))
        tp["env_audit_sha256"] = "0" * 64
        (r_sha / "lean/type_pins.json").write_text(json.dumps(tp, indent=2), encoding="utf-8")
        neg_passed.append(expect_fail("pin_env_audit_sha", "pin_env_audit_sha", guard + ["export", str(r_sha), str(lb_sha)], "ENV_AUDIT_SHA256_MISMATCH"))

        r_thm = clone_root("pin_thm_sha")
        tp2 = json.loads((r_thm / "lean/type_pins.json").read_text(encoding="utf-8"))
        tp2["Kauru.kauru_exact_optimality"] = "0" * 64
        (r_thm / "lean/type_pins.json").write_text(json.dumps(tp2, indent=2), encoding="utf-8")
        neg_passed.append(expect_fail("pin_thm_merkle_ast", "pin_thm_merkle_ast", guard + ["export", str(r_thm), str(lb_sha)], "MERKLE_AST_MISMATCH"))

        r_def = clone_root("pin_def_sha")
        tp3 = json.loads((r_def / "lean/type_pins.json").read_text(encoding="utf-8"))
        tp3["definitions"] = "0" * 64
        (r_def / "lean/type_pins.json").write_text(json.dumps(tp3, indent=2), encoding="utf-8")
        neg_passed.append(expect_fail("pin_defs_merkle_ast", "pin_defs_merkle_ast", guard + ["export", str(r_def), str(lb_sha)], "MERKLE_AST_MISMATCH"))

        lb_nd = clone_lean_build("ndjson_mut_nat")
        (lb_nd / "core.ndjson").write_text(nd_orig.replace('"natVal":"1398015685900"', '"natVal":"1398015685899"', 1), encoding="utf-8")
        neg_passed.append(expect_fail("ndjson_mut_thresh_nat", "ndjson_mut_thresh_nat", guard + ["export", str(root), str(lb_nd)], "MERKLE_AST_MISMATCH"))

        lb_nd2 = clone_lean_build("ndjson_mut_scale")
        (lb_nd2 / "core.ndjson").write_text(nd_orig.replace('"natVal":"1000000000"', '"natVal":"1000000001"', 1), encoding="utf-8")
        neg_passed.append(expect_fail("ndjson_mut_scale_nat", "ndjson_mut_scale_nat", guard + ["export", str(root), str(lb_nd2)], "MERKLE_AST_MISMATCH"))

        for tag, thm_k in (
            ("pin_forced_thm_ast", "Kauru.kauru_sharp_forced_cluster_optimality"),
            ("pin_param_thm_ast", "Kauru.kauru_parametric_exact_optimality"),
            ("pin_absslack_thm_ast", "Kauru.kauru_abs_slack_exact_optimality"),
            ("pin_swap_thm_ast", "Kauru.kauru_swap11_54_feasible"),
        ):
            r_t = clone_root(tag)
            tp_t = json.loads((r_t / "lean/type_pins.json").read_text(encoding="utf-8"))
            need(thm_k in tp_t, f"MISSING_PIN_KEY({thm_k})")
            tp_t[thm_k] = "0" * 64
            (r_t / "lean/type_pins.json").write_text(json.dumps(tp_t, indent=2), encoding="utf-8")
            neg_passed.append(expect_fail(tag, tag, guard + ["export", str(r_t), str(lb_sha)], "MERKLE_AST_MISMATCH"))

        lb_nd_u = clone_lean_build("ndjson_mut_u_nat")
        need('"natVal":"1426308115400"' in nd_orig, "MISSING_U_INT_IN_NDJSON")
        (lb_nd_u / "core.ndjson").write_text(nd_orig.replace('"natVal":"1426308115400"', '"natVal":"1426308115399"', 1), encoding="utf-8")
        neg_passed.append(expect_fail("ndjson_mut_u_nat", "ndjson_mut_u_nat", guard + ["export", str(root), str(lb_nd_u)], "MERKLE_AST_MISMATCH"))

        lb_nd_s2 = clone_lean_build("ndjson_mut_s2_nat")
        need('"natVal":"1392576168700"' in nd_orig, "MISSING_S2_INT_IN_NDJSON")
        (lb_nd_s2 / "core.ndjson").write_text(nd_orig.replace('"natVal":"1392576168700"', '"natVal":"1392576168699"', 1), encoding="utf-8")
        neg_passed.append(expect_fail("ndjson_mut_s2_nat", "ndjson_mut_s2_nat", guard + ["export", str(root), str(lb_nd_s2)], "MERKLE_AST_MISMATCH"))

        lb_nd3 = clone_lean_build("ndjson_drop_thm")
        all_nd = nd_orig.splitlines()
        last_thm = max(i for i, ln in enumerate(all_nd) if '{"thm":' in ln)
        all_nd.pop(last_thm)
        (lb_nd3 / "core.ndjson").write_text("\n".join(all_nd) + "\n", encoding="utf-8")
        neg_passed.append(expect_fail("ndjson_drop_thm", "ndjson_drop_thm", guard + ["export", str(root), str(lb_nd3)], "MISSING_EXPORTED_THMS"))

        # ------------------------------------------------------------------
        # Group 6: Inventory, MANIFEST, Control-Bytes, Asserts, Generic Hygiene & Full Parity
        # ------------------------------------------------------------------
        def refresh_manifest(r: Path):
            lines = []
            for p in sorted(r.rglob("*")):
                if p.is_file() and p.name != "MANIFEST.sha256":
                    rel = p.relative_to(r).as_posix()
                    h = hashlib.sha256(p.read_bytes()).hexdigest()
                    lines.append(f"{h}  {rel}")
            (r / "MANIFEST.sha256").write_text("\n".join(lines) + "\n", encoding="utf-8")

        r = clone_root("man_flip")
        mt = (r / "MANIFEST.sha256").read_text(encoding="utf-8")
        (r / "MANIFEST.sha256").write_text(("0" if mt[0] != "0" else "1") + mt[1:], encoding="utf-8")
        neg_passed.append(expect_fail("manifest_hash_flip", "manifest_hash_flip", guard + ["inventory", str(r)], "MANIFEST_SHA256_MISMATCH"))

        r = clone_root("man_extra")
        (r / "untracked.txt").write_text("hi\n", encoding="utf-8")
        neg_passed.append(expect_fail("manifest_untracked", "manifest_untracked", guard + ["inventory", str(r)], "MANIFEST_SET_MISMATCH"))

        r = clone_root("man_missing")
        (r / "CITATION.cff").unlink()
        neg_passed.append(expect_fail("manifest_missing_file", "manifest_missing_file", guard + ["inventory", str(r)], "MANIFEST_SET_MISMATCH"))

        r = clone_root("man_symlink")
        os.symlink("LICENSE", r / "link_license")
        neg_passed.append(expect_fail("manifest_symlink", "manifest_symlink", guard + ["inventory", str(r)], "SYMLINK_FORBIDDEN"))

        r = clone_root("man_vendored_mps")
        (r / "data/fake.mps.gz").write_bytes(b"fake")
        neg_passed.append(expect_fail("manifest_vendored_mps", "manifest_vendored_mps", guard + ["inventory", str(r)], "VENDORED_MIPLIB_FORBIDDEN"))

        r = clone_root("man_vendored_sol")
        (r / "data/fake.sol.gz").write_bytes(b"fake")
        neg_passed.append(expect_fail("manifest_vendored_sol", "manifest_vendored_sol", guard + ["inventory", str(r)], "VENDORED_MIPLIB_FORBIDDEN"))

        for tag, rel, ch in [
            ("ctrl_bel_readme", "README.md", "\x07"),
            ("ctrl_bel_tex", "paper/main.tex", "\x07"),
            ("ctrl_bel_py", "verify/verify_py.py", "\x07"),
            ("ctrl_nul_tsv", "data/results.tsv", "\x00"),
            ("ctrl_esc_readme", "README.md", "\x1b"),
            ("ctrl_del_tex", "paper/main.tex", "\x7f"),
        ]:
            r = clone_root(tag)
            fp = r / rel
            fp.write_bytes(fp.read_bytes() + ch.encode("latin1"))
            refresh_manifest(r)
            neg_passed.append(expect_fail(tag, tag, guard + ["inventory", str(r)], "DISALLOWED_CONTROL_BYTE"))

        for rel in (
            "verify/verify_py.py",
            "audit/guard.py",
            "audit/tamper.py",
            "scripts/check_cayley_menger.py",
            "scripts/run_highs_baseline.py",
        ):
            tag = "assert_" + Path(rel).stem
            r = clone_root(tag)
            fp = r / rel
            fp.write_text(fp.read_text(encoding="utf-8") + "\nif False:\n    assert True\n", encoding="utf-8")
            refresh_manifest(r)
            neg_passed.append(expect_fail(tag, tag, guard + ["inventory", str(r)], "FORBIDDEN_ASSERT"))

        # Generic structural hygiene probes (synthetic fixtures only; zero private names or folded marker tuples)
        unix_home_fixture = Path("/", "home", "example", "workspace").as_posix()
        mac_home_fixture = Path("/", "Users", "example", "project").as_posix()
        win_home_fixture = "\\".join(["C:", "Users", "example", "work"])
        rc_tok = "".join((chr(82), chr(67), str(9)))
        rc_marker_fixture = " ".join(("Build", rc_tok, "snapshot"))
        draft_marker_fixture = " ".join(("DRAFT", "ONLY"))
        py_home_fixture = Path("/", "home", "example", "const").as_posix()
        hygiene_probes = [
            ("hyg_unix_home_readme", "README.md", unix_home_fixture, "HOME_PATH_LEAK"),
            ("hyg_mac_home_tex", "paper/main.tex", mac_home_fixture, "HOME_PATH_LEAK"),
            ("hyg_win_home_tsv", "data/results.tsv", win_home_fixture, "HOME_PATH_LEAK"),
            ("hyg_rc_marker_readme", "README.md", rc_marker_fixture, "DRAFT_OR_RC_MARKER"),
            ("hyg_draft_marker_tex", "paper/main.tex", draft_marker_fixture, "DRAFT_OR_RC_MARKER"),
            ("hyg_py_const_home", "verify/verify_py.py", py_home_fixture, "HOME_PATH_LEAK"),
        ]
        for tag, rel, probe_txt, exp in hygiene_probes:
            r = clone_root(tag)
            fp = r / rel
            if rel.endswith(".py"):
                fp.write_text(fp.read_text(encoding="utf-8") + f"\n_DUMMY = {probe_txt!r}\n", encoding="utf-8")
            else:
                fp.write_text(fp.read_text(encoding="utf-8") + f"\n{probe_txt}\n", encoding="utf-8")
            refresh_manifest(r)
            neg_passed.append(expect_fail(tag, tag, guard + ["inventory", str(r)], exp))

        # Nested container compiled-constant hygiene probes across -O0, -O1, -O2
        r_nt = clone_root("hyg_py_nested_tuple")
        fp_nt = r_nt / "verify/verify_py.py"
        fp_nt.write_text(
            fp_nt.read_text(encoding="utf-8") + '\n_FIX = ("/ho" + "me/example/fixture",)\n',
            encoding="utf-8",
        )
        refresh_manifest(r_nt)
        for opt_lbl, flags_opt in (("O0", ["-IB"]), ("O1", ["-O", "-IB"]), ("O2", ["-OO", "-IB"])):
            neg_passed.append(
                expect_fail(
                    f"hyg_py_nested_tuple_{opt_lbl}",
                    "hyg_py_nested_tuple",
                    [py, *flags_opt, str(root / "audit/guard.py"), "inventory", str(r_nt)],
                    "HOME_PATH_LEAK",
                )
            )

        r_nf = clone_root("hyg_py_nested_frozenset")
        fp_nf = r_nf / "verify/verify_py.py"
        fp_nf.write_text(
            fp_nf.read_text(encoding="utf-8") + '\ndef _probe_fs(x):\n    return x in {"/ho" + "me/example/fset", "ok"}\n',
            encoding="utf-8",
        )
        refresh_manifest(r_nf)
        neg_passed.append(expect_fail("hyg_py_nested_frozenset", "hyg_py_nested_frozenset", guard + ["inventory", str(r_nf)], "HOME_PATH_LEAK"))

        # Structured Parity falsifications (covering all Verifier, TSV, README, TeX, HiGHS, CM checks)
        def clone_out(tag):
            d = tmp / f"out_{tag}"
            d.mkdir(parents=True, exist_ok=True)
            for fn in ("verify_A.json", "verify_B.json", "verify_SA.json", "cayley_menger.json"):
                if (out_dir / fn).is_file():
                    shutil.copy2(out_dir / fn, d / fn)
            return d

        for tag, fn, key, val, exp in [
            ("par_a_unpinned", "verify_A.json", "unpinned", True, "VERIFIER_A_NOT_PINNED_PASS"),
            ("par_b_status", "verify_B.json", "status", "DIAGNOSTIC_UNPINNED", "VERIFIER_B_NOT_PINNED_PASS"),
            ("par_sa_lean", "verify_SA.json", "lean_data_matched", False, "VERIFIER_SA_LEAN_DATA_UNMATCHED"),
            ("par_sa_id", "verify_SA.json", "verifier", "TAMPERED_SA", "BAD_VERIFIER_SA_ID"),
            ("par_zero_bool", "verify_B.json", "sol1_non_binary", False, "VERIFIER_MISMATCH"),
            ("par_active_a", "verify_B.json", "active_A", [11, 57, 60, 61, 62, 63], "VERIFIER_MISMATCH"),
            ("par_opt_mismatch", "verify_B.json", "opt_exact", "13980156858/10000000", "VERIFIER_MISMATCH"),
            ("par_minw_mismatch", "verify_B.json", "min_weight_decimal", "0.377891750", "VERIFIER_MISMATCH"),
            ("par_wsha_mismatch", "verify_B.json", "weights_sha256", "0" * 64, "VERIFIER_MISMATCH"),
            ("par_comp_mismatch", "verify_B.json", "comp_A", 47, "VERIFIER_MISMATCH"),
            ("par_edges_mismatch", "verify_B.json", "cross_edges_lt_T", 25, "VERIFIER_MISMATCH"),
            ("par_cliques_mismatch", "verify_B.json", "crossing_7cliques_count", 4, "VERIFIER_MISMATCH"),
            ("par_sol1_viol", "verify_B.json", "sol1_max_row_viol", "1/1000000", "VERIFIER_MISMATCH"),
            ("par_sol2_nb", "verify_B.json", "sol2_non_binary", 5, "VERIFIER_MISMATCH"),
            ("par_cm_zero", "cayley_menger.json", "zero_count", 1, "CM_FIELD_MISMATCH"),
            ("par_cm_den_pow10", "cayley_menger.json", "quad_0123_den_pow10", 53, "CM_FIELD_MISMATCH"),
            ("par_cm_pos_cnt", "cayley_menger.json", "positive_count", 23, "CM_FIELD_MISMATCH"),
            ("par_bad_elapsed_neg", "verify_SA.json", "elapsed_s", -5, "BAD_ELAPSED_S"),
            ("par_bad_elapsed_bool", "verify_B.json", "elapsed_s", False, "BAD_ELAPSED_S"),
            ("par_forced_thresh", "verify_B.json", "forced_threshold_exact", "7131540576/5000000", "VERIFIER_MISMATCH"),
            ("par_forced_pct", "verify_B.json", "forced_threshold_increase_pct", "2.023757%", "VERIFIER_MISMATCH"),
            ("par_forced_cluster", "verify_B.json", "forced_cluster", [11, 18, 54, 60, 61, 62, 63], "VERIFIER_MISMATCH"),
            ("par_second_max", "verify_B.json", "sol1_second_max_exact", "13925761686/10000000", "VERIFIER_MISMATCH"),
            ("par_swap_viol", "verify_B.json", "swap_11_54_max_row_viol", "1/1000000", "VERIFIER_MISMATCH"),
            ("par_swap_sep", "verify_B.json", "swap_11_54_separates_11_18", False, "VERIFIER_MISMATCH"),
        ]:
            od = clone_out(tag)
            obj = json.loads((od / fn).read_text(encoding="utf-8"))
            obj[key] = val
            (od / fn).write_text(json.dumps(obj), encoding="utf-8")
            neg_passed.append(expect_fail(tag, tag, guard + ["parity", str(root), str(od), "full"], exp))

        # Invalid parity mode & uniform multi-receipt null corruption
        neg_passed.append(
            expect_fail(
                "par_invalid_mode",
                "par_invalid_mode",
                guard + ["parity", str(root), str(out_dir), "fulL"],
                "INVALID_PARITY_MODE",
            )
        )
        for tag, ukey in (
            ("par_uniform_null_cols_binary", "cols_binary"),
            ("par_uniform_null_weights_sha", "weights_sha256"),
            ("par_uniform_null_forced_thresh", "forced_threshold_exact"),
            ("par_uniform_null_swap_obj", "swap_11_54_obj_exact"),
        ):
            od = clone_out(tag)
            for fn in ("verify_A.json", "verify_B.json", "verify_SA.json"):
                obj = json.loads((od / fn).read_text(encoding="utf-8"))
                obj[ukey] = None
                (od / fn).write_text(json.dumps(obj), encoding="utf-8")
            neg_passed.append(expect_fail(tag, tag, guard + ["parity", str(root), str(od), "full"], "VERIFIER_FIELD_MISMATCH"))

        for tag, rel, old, new, exp in [
            ("par_false_geom_readme", "README.md", "\n", "\nexact 2D Euclidean distance matrix\n", "FORBIDDEN_FALSE_GEOMETRY_CLAIM"),
            ("par_false_geom_tex", "paper/main.tex", "\\end{document}", "exact 2D Euclidean\n\\end{document}", "FORBIDDEN_FALSE_GEOMETRY_CLAIM"),
            ("par_priority_readme", "README.md", "\n", "\nfirst proof of exact optimality\n", "FORBIDDEN_PRIORITY_OVERCLAIM"),
            ("par_priority_tex", "paper/main.tex", "\\end{document}", "no prior optimality proof\n\\end{document}", "FORBIDDEN_PRIORITY_OVERCLAIM"),
            ("par_4kernel_readme", "README.md", "4-pass, 3-kernel", "4-kernel", "FORBIDDEN_INCONSISTENT_KERNEL_LABEL"),
            ("par_stale_minw_tex", "paper/main.tex", "37.789175051", "0.377891750", "FORBIDDEN_STALE_MIN_WEIGHT"),
            ("par_up_mps", "data/upstream_sha256.tsv", "e805d533", "00000000", "UPSTREAM_MPS_SHA_MISMATCH"),
            ("par_up_sol1", "data/upstream_sha256.tsv", "8131b40e", "00000000", "UPSTREAM_SOL1_SHA_MISMATCH"),
            ("par_up_sol2", "data/upstream_sha256.tsv", "e161345e", "00000000", "UPSTREAM_SOL2_SHA_MISMATCH"),
            ("par_up_url", "data/upstream_sha256.tsv", "https://miplib.zib.de/", "https://example.invalid/", "UPSTREAM_URL_MISMATCH"),
            ("par_highs_log_nodes", "data/highs_baseline.log", "  Nodes             0", "  Nodes             9", "HIGHS_LOG_MISMATCH"),
            ("par_highs_log_status", "data/highs_baseline.log", "  Status            Time limit reached", "  Status            Optimal", "HIGHS_LOG_MISMATCH"),
            ("par_highs_log_model", "data/highs_baseline.log", "  Model             neos-3634244-kauru", "  Model             neos-9999999-other", "HIGHS_LOG_MISMATCH"),
            ("par_highs_log_sol_status", "data/highs_baseline.log", "  Solution status   -", "  Solution status   Feasible", "HIGHS_LOG_MISMATCH"),
            ("par_highs_log_repair_lps", "data/highs_baseline.log", "  Repair LPs        0", "  Repair LPs        7", "HIGHS_LOG_MISMATCH"),
            ("par_ce_min", "data/crossing_edges.tsv", "12739745379/10000000", "12739745378/10000000", "CROSSING_EDGE_ROW_MISMATCH"),
            ("par_ce_rank2", "data/crossing_edges.tsv", "12942004717/10000000", "1/1", "CROSSING_EDGE_ROW_MISMATCH"),
            ("par_ce_rank12", "data/crossing_edges.tsv", "1707337337/1250000", "1707337339/1250000", "CROSSING_EDGE_ROW_MISMATCH"),
            ("par_ce_max", "data/crossing_edges.tsv", "13949549307/10000000", "13949549308/10000000", "CROSSING_EDGE_ROW_MISMATCH"),
            ("par_ce_tight", "data/crossing_edges.tsv", "\t11\t18\t", "\t11\t19\t", "CROSSING_EDGE_ROW_MISMATCH"),
            ("par_ce_rel", "data/crossing_edges.tsv", "eq_opt", "lt_opt", "EXPECTED_24_LT_OPT_EDGES"),
            ("par_sol1_tsv", "data/solutions.tsv", "13980156859/10000000", "13980156858/10000000", "SOLUTIONS_TSV_ROW_MISMATCH"),
            ("par_sol2_nb_tsv", "data/solutions.tsv", "\t6\t", "\t5\t", "SOLUTIONS_TSV_ROW_MISMATCH"),
            ("par_sol2_int_tsv", "data/solutions.tsv", "7.262995250800e-07", "9.999999999999e-07", "SOLUTIONS_TSV_ROW_MISMATCH"),
            ("par_sol2_row_tsv", "data/solutions.tsv", "3.333276439548e-09", "900", "SOLUTIONS_TSV_ROW_MISMATCH"),
            ("par_bermuda_tsv", "data/solutions.tsv", "6990064444343141/5000000000000", "6990064444343140/5000000000000", "SOLUTIONS_TSV_ROW_MISMATCH"),
            ("par_res_copt_lb", "data/results.tsv", "239.0446", "239.9999", "RESULTS_TSV_LB_MISMATCH"),
            ("par_res_copt_ub", "data/results.tsv", "1398.0157", "1.0000000", "RESULTS_TSV_UB_MISMATCH"),
            ("par_res_copt_gap", "data/results.tsv", "82.90%", "12.34%", "RESULTS_TSV_GAP_MISMATCH"),
            ("par_res_llm4mip_time", "data/results.tsv", "568.3s", "999.9s", "RESULTS_TSV_BUDGET_MISMATCH"),
            ("par_highs_json", "data/highs_baseline.json", "1889.828", "1800.0", "HIGHS_FIELD_MISMATCH"),
            ("par_highs_presolve_time", "data/highs_baseline.json", "1889.77", "5.0", "HIGHS_FIELD_MISMATCH"),
            ("par_highs_git_hash", "data/highs_baseline.json", "ae2dc9e", "fffffff", "HIGHS_FIELD_MISMATCH"),
            ("par_readme_opt", "README.md", "1398.0156859", "1398.0156858", "PARITY_TOKEN_MISSING"),
            ("par_readme_minw", "README.md", "37.789175051", "37.789175052", "PARITY_TOKEN_MISSING"),
            ("par_readme_copt_gap", "README.md", "82.90%", "12.34%", ("PARITY_TOKEN_MISSING", "README_RESULTS_GAP_MISMATCH")),
            ("par_readme_comp_gap", "README.md", "8.87%", "99.91%", ("PARITY_TOKEN_MISSING", "README_RESULTS_GAP_MISMATCH")),
            ("par_readme_copt_ub", "README.md", "1398.0157", "1398.9999", ("PARITY_TOKEN_MISSING", "README_RESULTS_UB_MISMATCH")),
            ("par_readme_llm4mip_time", "README.md", "568.3s", "999.9s", ("PARITY_TOKEN_MISSING", "README_RESULTS_BUDGET_MISMATCH")),
            ("par_readme_sol2_class", "README.md", "| Tolerance artifact |", "| Exact global optimum |", "README_SOL_ROW_MISMATCH"),
            ("par_readme_bermuda", "README.md", "1398.0128888686282", "1398.0128888686281", "PARITY_TOKEN_MISSING"),
            ("par_readme_sol2_int", "README.md", "7.263e-7", "9.999e-7", ("PARITY_TOKEN_MISSING", "README_SOL_ROW_MISMATCH")),
            ("par_tex_opt", "paper/main.tex", "1398.0156859", "1398.0156858", "PARITY_TOKEN_MISSING"),
            ("par_tex_copt_gap", "paper/main.tex", "82.90\\%", "12.34\\%", ("PARITY_TOKEN_MISSING", "TEX_RESULTS_GAP_MISMATCH")),
            ("par_tex_comp_gap", "paper/main.tex", "8.87\\%", "99.91\\%", ("PARITY_TOKEN_MISSING", "TEX_RESULTS_GAP_MISMATCH")),
            ("par_tex_copt_ub", "paper/main.tex", "1398.0157", "1398.9999", ("PARITY_TOKEN_MISSING", "TEX_RESULTS_UB_MISMATCH")),
            ("par_tex_llm4mip_time", "paper/main.tex", "568.3\\,s / 5M-set memory guard", "999.9\\,s / 5M-set memory guard", "TEX_RESULTS_BUDGET_MISMATCH"),
            ("par_tex_clique_k1", "paper/main.tex", "K_1 &= \\{56, 60, 61, 62, 63\\}", "K_1 &= \\{57, 60, 61, 62, 63\\}", "TEX_CLIQUE_MISMATCH"),
            ("par_tex_neg_clique_k1", "paper/main.tex", "K_1 &= \\{56, 60, 61, 62, 63\\}", "K_1 &= \\{-56, 60, 61, 62, 63\\}", "INVALID_VERTEX_TOKEN"),
            ("par_tex_clique_k3", "paper/main.tex", "K_3 &= \\{60, 63\\} \\cup \\{16, 18, 20, 36, 37\\}", "K_3 &= \\{60, 63\\} \\cup \\{16, 18, 20, 36, 99\\}", "TEX_CLIQUE_MISMATCH"),
            ("par_tex_cm_swap", "paper/main.tex", "17 positive, 23 negative, 0 zero", "19 positive, 23 negative, 0 zero", "CM_SIGN_COUNTS_PROSE_MISMATCH"),
            ("par_tex_card_a", "paper/main.tex", "$|A| = 48$", "$|A| = 47$", "CARD_A_PROSE_MISMATCH"),
            ("par_tex_cross_6097", "paper/main.tex", "6,096", "6,097", "BAD_CROSS_PAIR_COUNT"),
            ("par_tex_bermuda_date", "paper/main.tex", "Nov 25, 2026", "Nov 26, 2026", "BERMUDA_DATE_PROSE_MISMATCH"),
            ("par_tex_bermuda", "paper/main.tex", "1398.0128888686282", "1398.0128888686281", "PARITY_TOKEN_MISSING"),
            ("par_tex_sol2_int", "paper/main.tex", "7.263\\times 10^{-7}", "9.999\\times 10^{-7}", ("PARITY_TOKEN_MISSING", "TEX_SOL_ROW_MISMATCH")),
            ("par_readme_cm", "README.md", "132684190099136", "132684186099136", ("PARITY_TOKEN_MISSING", "CM_PROSE_MISMATCH")),
            ("par_tex_cm", "paper/main.tex", "132684190099136", "132684186099136", ("PARITY_TOKEN_MISSING", "CM_PROSE_MISMATCH")),
            ("par_readme_pair_rows", "README.md", "761,250", "761,242", ("PARITY_TOKEN_MISSING", "BAD_761K_ROW_COUNT")),
            ("par_tex_pair_rows", "paper/main.tex", "761,250", "761,242", "BAD_761K_ROW_COUNT"),
            ("par_readme_cross_gt", "README.md", "6,071", "6,070", "PARITY_TOKEN_MISSING"),
            ("par_tex_cross_gt", "paper/main.tex", "6,071", "6,070", "PARITY_TOKEN_MISSING"),
            ("par_readme_copt_nodes", "README.md", "136,667", "136,666", "PARITY_TOKEN_MISSING"),
            ("par_tex_copt_nodes", "paper/main.tex", "136,667", "136,666", "PARITY_TOKEN_MISSING"),
            ("par_readme_tamper_cnt", "README.md", f"`{EXPECTED_TAMPER_CHECKS}` negative rejection checks", "`250` negative rejection checks", "TAMPER_COUNT_PROSE_MISMATCH"),
            ("par_tex_tamper_cnt", "paper/main.tex", f"{EXPECTED_TAMPER_CHECKS} negative rejection checks", "250 negative rejection checks", "TAMPER_COUNT_PROSE_MISMATCH"),
            ("par_res_copt_src", "data/results.tsv", "result.json", "unknown.json", "RESULTS_TSV_NOTES_MISMATCH"),
            ("par_tex_abs_761451", "paper/main.tex", "761,450", "761,451", "ROLE_761K_MISMATCH"),
            ("par_tex_abs_761250", "paper/main.tex", "761,450", "761,250", "ROLE_761K_MISMATCH"),
            ("par_tex_first_6096_to_6071", "paper/main.tex", "6,096", "6,071", "ROLE_CROSS_PAIR_MISMATCH"),
            ("par_tex_144_pinned_thms", "paper/main.tex", "143 pinned theorems", "144 pinned theorems", ("PARITY_TOKEN_MISSING", "PINNED_THEOREM_COUNT_PROSE_MISMATCH")),
            ("par_tex_first_opt_num", "paper/main.tex", "13980156859", "13980156858", ("OPT_NUM_PROSE_MISMATCH", "HEADLINE_OPT_EQ_MISMATCH")),
            ("par_tex_first_opt_dec", "paper/main.tex", "1398.0156859", "1398.0156858", ("OPT_DEC_PROSE_MISMATCH", "HEADLINE_OPT_EQ_MISMATCH")),
            ("par_tex_claim_priority", "paper/main.tex", "do \\emph{not} claim priority", "do claim priority", "PRIORITY_QUALIFICATION_MISMATCH"),
            ("par_readme_claim_priority", "README.md", "do not claim priority", "do claim priority", "PRIORITY_QUALIFICATION_MISMATCH"),
            ("par_highs_log_timing", "data/highs_baseline.log", "  Timing            1889.79", "  Timing            1800.00", "HIGHS_LOG_MISMATCH"),
            ("par_highs_log_380825", "data/highs_baseline.log", "380825 rows", "380824 rows", "HIGHS_LOG_MISMATCH"),
            ("par_tex_uncomp_bytes", "paper/main.tex", "114,099,550", "114,099,551", "MPS_SIZE_PROSE_MISMATCH"),
            ("par_tex_offset_exp", "paper/main.tex", "10^{-13}", "10^{-12}", "SOL1_OFFSET_PROSE_MISMATCH"),
            ("par_tex_48_equiv_5", "paper/main.tex", "48 \\equiv 6", "48 \\equiv 5", "MOD7_CONGRUENCE_PROSE_MISMATCH"),
            ("par_readme_prose_8290", "README.md", "82.90%", "92.90%", "COPT_GAP_PROSE_MISMATCH"),
            ("par_tex_t2_caption", "paper/main.tex", "\\caption{Global bound comparison on \\texttt{neos-3634244-kauru}.}", "\\caption{Altered global bound comparison.}", "TEX_TABLE2_CAPTION_MISMATCH"),
            ("par_readme_heading_bench", "README.md", "## Benchmark Comparison (`data/results.tsv`)", "## Altered Comparison (`data/results.tsv`)", "README_RESULTS_HEADING_MISMATCH"),
            ("par_readme_u_dec", "README.md", "1426.3081154", "1426.3081155", ("PARITY_TOKEN_MISSING", "FORCED_THRESHOLD_PROSE_MISMATCH")),
            ("par_tex_u_dec", "paper/main.tex", "1426.3081154", "1426.3081155", ("PARITY_TOKEN_MISSING", "FORCED_THRESHOLD_PROSE_MISMATCH")),
            ("par_readme_u_pct", "README.md", "+2.023756%", "+2.023757%", "PARITY_TOKEN_MISSING"),
            ("par_tex_u_pct", "paper/main.tex", "+2.023756\\%", "+2.023757\\%", "PARITY_TOKEN_MISSING"),
            ("par_readme_s2_dec", "README.md", "1392.5761687", "1392.5761688", ("PARITY_TOKEN_MISSING", "PARAM_SECOND_MAX_PROSE_MISMATCH")),
            ("par_tex_s2_dec", "paper/main.tex", "1392.5761687", "1392.5761688", ("PARITY_TOKEN_MISSING", "PARAM_SECOND_MAX_PROSE_MISMATCH")),
            ("par_readme_u_inc", "README.md", "28.2924295", "28.2924296", "PARITY_TOKEN_MISSING"),
            ("par_tex_u_inc", "paper/main.tex", "28.2924295", "28.2924296", "PARITY_TOKEN_MISSING"),
            ("par_readme_row103", "README.md", "line 103", "row 103", "FORBIDDEN_STALE_ROW_103"),
            ("par_tex_row103", "paper/main.tex", "line 103", "row 103", "FORBIDDEN_STALE_ROW_103"),
        ]:
            r = clone_root(tag)
            fp = r / rel
            txt = fp.read_text(encoding="utf-8")
            if tag in ("par_false_geom_readme", "par_false_geom_tex", "par_priority_readme", "par_priority_tex"):
                fp.write_text(txt.replace(old, new, 1), encoding="utf-8")
            elif tag in (
                "par_readme_pair_rows", "par_tex_pair_rows", "par_tex_card_a", "par_tex_cross_6097",
                "par_tex_abs_761451", "par_tex_abs_761250", "par_tex_first_6096_to_6071",
                "par_tex_first_opt_num", "par_tex_first_opt_dec", "par_tex_48_equiv_5",
                "par_readme_prose_8290", "par_highs_log_380825",
            ):
                need(old in txt, f"PARITY_TEMPLATE_MISSING({tag}): {old!r}")
                fp.write_text(txt.replace(old, new, 1), encoding="utf-8")
            else:
                need(old in txt, f"PARITY_TEMPLATE_MISSING({tag}): {old!r}")
                fp.write_text(txt.replace(old, new), encoding="utf-8")
            neg_passed.append(expect_fail(tag, tag, guard + ["parity", str(r), str(out_dir), "full"], exp))

        # Tamper receipt mismatch checks (count mismatch + mode mismatch) with --require-tamper-receipts
        od_tr = clone_out("par_tamper_receipt")
        (od_tr / "tamper_std.json").write_text(
            json.dumps({"mode": "std", "negative_checks": 250, "distinct_mutations": 190, "positive_controls": EXPECTED_TAMPER_POS_CONTROLS}),
            encoding="utf-8",
        )
        (od_tr / "tamper_opt.json").write_text(
            json.dumps({"mode": "-O", "negative_checks": EXPECTED_TAMPER_CHECKS, "distinct_mutations": EXPECTED_TAMPER_MUTATIONS, "positive_controls": EXPECTED_TAMPER_POS_CONTROLS}),
            encoding="utf-8",
        )
        neg_passed.append(
            expect_fail(
                "par_tamper_receipt",
                "par_tamper_receipt",
                guard + ["parity", str(root), str(od_tr), "full", "--require-tamper-receipts"],
                "TAMPER_RECEIPT_COUNT_MISMATCH",
            )
        )

        od_tm = clone_out("par_tamper_opt_mode")
        (od_tm / "tamper_std.json").write_text(
            json.dumps({"mode": "std", "negative_checks": EXPECTED_TAMPER_CHECKS, "distinct_mutations": EXPECTED_TAMPER_MUTATIONS, "positive_controls": EXPECTED_TAMPER_POS_CONTROLS}),
            encoding="utf-8",
        )
        (od_tm / "tamper_opt.json").write_text(
            json.dumps({"mode": "std", "negative_checks": EXPECTED_TAMPER_CHECKS, "distinct_mutations": EXPECTED_TAMPER_MUTATIONS, "positive_controls": EXPECTED_TAMPER_POS_CONTROLS}),
            encoding="utf-8",
        )
        neg_passed.append(
            expect_fail(
                "par_tamper_opt_mode",
                "par_tamper_opt_mode",
                guard + ["parity", str(root), str(od_tm), "full", "--require-tamper-receipts"],
                "TAMPER_RECEIPT_MODE_MISMATCH",
            )
        )

        # PDF-only table & Lemma 3 mutations (retypeset altered PDFs while keeping main.tex intact)
        tex_orig = (root / "paper/main.tex").read_text(encoding="utf-8")
        copt_row_old = "COPT~\\cite{huang2026llm4mip,llm4mip2026kauru} & 10\\,h (published) & 239.0446 &"
        copt_row_new = "COPT~\\cite{huang2026llm4mip,llm4mip2026kauru} & 10\\,h (published) & 999.9999 &"
        copt_full_row = (
            "COPT~\\cite{huang2026llm4mip,llm4mip2026kauru} & 10\\,h (published) & 239.0446 & "
            "1398.0157 & 82.90\\% & Published MIP \\\\"
        )
        copt_dup_row = (
            "COPT~\\cite{huang2026llm4mip,llm4mip2026kauru} & 10\\,h (published) & 999.9999 & "
            "1398.0157 & 28.47\\% & Published MIP \\\\"
        )
        this_work_row = (
            "\\textbf{This work} & \\textbf{about 4\\,s / Lean 4} & \\textbf{1398.0156859} & "
            "\\textbf{1398.0156859} & \\textbf{0.00\\%} & \\textbf{Exact-$\\mathbb{Q}$ + Lean} \\\\"
        )
        bermuda_t1_row = (
            "BermudaScope v38 & 1398.0128888686282 & --- & $10^{-6}$ / end & $10^{-6}$ & Abs.\\ $10^{-6}$ formula \\\\"
        )
        fabricated_sol1_row = "Official MIPLIB Solution 1 & 1397 & 0 & 0 & 0 & Feasible \\\\"
        pdf_mut_specs = [
            ("par_pdf_copt_lb", copt_row_old, copt_row_new, "PDF_TABLE2_ROW_MISMATCH"),
            (
                "par_pdf_swapped_hdr",
                "Method & Budget & Lower Bound & Upper Bound & Gap & Verification \\\\",
                "Method & Budget & Upper Bound & Lower Bound & Gap & Verification \\\\",
                "PDF_TABLE2_HEADER_MISMATCH",
            ),
            (
                "par_pdf_dup_copt_row",
                copt_full_row,
                copt_full_row + "\n" + copt_dup_row,
                "PDF_TABLE2_ROW_MISMATCH",
            ),
            (
                "par_pdf_append_copt_row",
                this_work_row,
                this_work_row + "\n" + copt_dup_row,
                ("PDF_TABLE2_EXTRA_ROW_OR_BAD_BOUNDARY", "PDF_DUPLICATE_OR_STRAY_TABLE_ROW"),
            ),
            (
                "par_pdf_t1_append_sol1",
                bermuda_t1_row,
                bermuda_t1_row + "\n" + fabricated_sol1_row,
                "PDF_TABLE1_EXTRA_ROW_OR_BAD_BOUNDARY",
            ),
            (
                "par_pdf_t2_append_sol1",
                this_work_row,
                this_work_row + "\n" + fabricated_sol1_row,
                "PDF_TABLE2_EXTRA_ROW_OR_BAD_BOUNDARY",
            ),
            (
                "par_pdf_t1_append_num999",
                bermuda_t1_row,
                bermuda_t1_row + "\n999 & & & & & \\\\",
                "PDF_TABLE1_EXTRA_ROW_OR_BAD_BOUNDARY",
            ),
            (
                "par_pdf_t2_append_num999",
                this_work_row,
                this_work_row + "\n999 & & & & & \\\\",
                "PDF_TABLE2_EXTRA_ROW_OR_BAD_BOUNDARY",
            ),
            (
                "par_pdf_t1_caption",
                "\\caption{Exact-$\\mathbb{Q}$ audit of official MIPLIB solutions and explicit absolute-$10^{-6}$ slack formula.}",
                "\\caption{Altered audit caption for official MIPLIB solutions.}",
                "PDF_TABLE1_CAPTION_MISMATCH",
            ),
            (
                "par_pdf_k1_acount",
                "\\bigl(|K_1 \\cap A| = 5\\bigr)",
                "\\bigl(|K_1 \\cap A| = 6\\bigr)",
                "PDF_CLIQUE_ACOUNT_MISMATCH",
            ),
        ]
        for ptag, p_old, p_new, p_exp in pdf_mut_specs:
            need(p_old in tex_orig, f"PDF_MUT_TEMPLATE_NOT_FOUND({ptag}): {p_old!r}")
            pdir = tmp / ptag
            pdir.mkdir(parents=True, exist_ok=True)
            (pdir / "main.tex").write_text(tex_orig.replace(p_old, p_new, 1), encoding="utf-8")
            rc_tec, out_tec, err_tec = run_cmd(["tectonic", "-C", "main.tex"], timeout=120, cwd=pdir)
            need(rc_tec == 0 and (pdir / "main.pdf").is_file(), f"TECTONIC_PDF_MUT_FAILED({ptag}): {out_tec}\n{err_tec}")
            r_pdf = clone_root(ptag)
            shutil.copy2(pdir / "main.pdf", r_pdf / "paper/main.pdf")
            neg_passed.append(
                expect_fail(
                    ptag,
                    ptag,
                    guard + ["parity", str(r_pdf), str(out_dir), "full"],
                    p_exp,
                )
            )

        # Poppler -layout non-Darwin extraction regression fixtures (1 positive control + 4 negative controls)
        if sys.platform == "darwin":
            rc_p0, raw_pdf_out, err_p0 = run_cmd(
                ["swift", str(root / "audit/pdf.swift"), str((root / "paper/main.pdf").resolve())],
                timeout=60,
            )
            need(rc_p0 == 0, f"PDF_EXTRACT_FOR_POPPLER_FIXTURE_FAILED: {err_p0}")
            base_body = raw_pdf_out.split("\n=== PDF_META ===\n", 1)[0]
        else:
            rc_p0, base_body, err_p0 = run_cmd(
                ["pdftotext", "-layout", "-enc", "UTF-8", str((root / "paper/main.pdf").resolve()), "-"],
                timeout=60,
            )
            need(rc_p0 == 0, f"PDFTOTEXT_FOR_POPPLER_FIXTURE_FAILED: {err_p0}")

        pdfkit_frac = "OPT(neos-3634244-kauru) = 13980156859\n10000000 = 1398.0156859"
        poppler_frac = (
            "                                                       13980156859\n"
            "                    OPT(neos-3634244-kauru) =                      = 1398.0156859\n"
            "                                                         10000000"
        )
        pdfkit_cliques = (
            "K1 = {56, 60, 61, 62, 63} \u222a {18, 20} "
            "K2 = {60, 61, 63} \u222a {18, 20, 36, 37} "
            "K3 = {60, 63} \u222a {16, 18, 20, 36, 37} (|K1 \u2229 A| = 5),\n"
            "(|K2 \u2229 A| = 3),\n"
            "(|K3 \u2229 A| = 2)."
        )
        poppler_cliques = (
            "                                                                 (               )\n"
            "                K1 = {56, 60, 61, 62, 63} \u222a {18, 20}               |K1 \u2229 A| = 5 ,\n"
            "                                                                 (               )\n"
            "                K2 = {60, 61, 63} \u222a {18, 20, 36, 37}               |K2 \u2229 A| = 3 ,\n"
            "                                                                 (               )\n"
            "                K3 = {60, 63} \u222a {16, 18, 20, 36, 37}               |K3 \u2229 A| = 2 ."
        )
        poppler_body = base_body
        if pdfkit_frac in poppler_body:
            poppler_body = poppler_body.replace(pdfkit_frac, poppler_frac, 1)
        if pdfkit_cliques in poppler_body:
            poppler_body = poppler_body.replace(pdfkit_cliques, poppler_cliques, 1)
        pop_lines = poppler_body.splitlines(keepends=True)
        opt_mid_idxs = [
            i for i in range(1, len(pop_lines) - 1)
            if pop_lines[i - 1].strip() == "13980156859"
            and "OPT(neos-3634244-kauru)" in pop_lines[i]
            and "1398.0156859" in pop_lines[i]
            and pop_lines[i + 1].strip() == "10000000"
        ]
        need(
            len(opt_mid_idxs) == 1
            and "(|K1 \u2229 A| = 5)" not in poppler_body
            and "|K1 \u2229 A| = 5" in poppler_body,
            "POPPLER_FIXTURE_CONSTRUCTION_FAILED",
        )

        def run_poppler_parity_cmd(ftag: str, body_txt: str):
            fdir = tmp / f"popstub_{ftag}"
            fdir.mkdir(parents=True, exist_ok=True)
            body_file = fdir / "body.txt"
            body_file.write_text(body_txt, encoding="utf-8")
            p2t = fdir / "pdftotext"
            p2t.write_text(
                f"#!{py}\nimport sys\n"
                "if len(sys.argv) != 6 or sys.argv[1:4] != ['-layout', '-enc', 'UTF-8'] or sys.argv[5] != '-':\n"
                "    sys.exit(2)\n"
                f"sys.stdout.write(open({str(body_file)!r}, encoding='utf-8').read())\n",
                encoding="utf-8",
            )
            p2t.chmod(0o755)
            pinfo = fdir / "pdfinfo"
            pinfo.write_text(
                f"#!{py}\nimport sys\n"
                "sys.stdout.write('Title: Machine-Verified Exact Global Optimality\\nAuthor: Anders Houlberg\\nPages: 9\\n')\n",
                encoding="utf-8",
            )
            pinfo.chmod(0o755)
            penv = dict(os.environ)
            penv["PATH"] = f"{fdir}:{penv.get('PATH', '')}"
            runner = (
                "import runpy, sys; "
                "sys.platform = 'linux'; "
                "sys.argv = sys.argv[1:]; "
                "runpy.run_path(sys.argv[0], run_name='__main__')"
            )
            cmd = [py, *py_flags, "-c", runner, str(root / "audit/guard.py"), "parity", str(root), str(out_dir), "full"]
            return cmd, penv

        pop_pos_cmd, pop_pos_env = run_poppler_parity_cmd("pos_ok", poppler_body)
        pos_passed.append(
            expect_pass("pos_poppler_layout_parity", pop_pos_cmd, ("PASS parity",), env=pop_pos_env)
        )

        mid_i = opt_mid_idxs[0]
        pop_num_mut = "".join(
            pop_lines[:mid_i - 1]
            + [pop_lines[mid_i - 1].replace("13980156859", "13980156858", 1)]
            + pop_lines[mid_i:]
        )
        pop_den_mut = "".join(
            pop_lines[:mid_i + 1]
            + [pop_lines[mid_i + 1].replace("10000000", "10000001", 1)]
            + pop_lines[mid_i + 2:]
        )
        pop_k1_mut = poppler_body.replace("|K1 \u2229 A| = 5", "|K1 \u2229 A| = 6", 1)
        pop_t1_idx = [idx_l for idx_l, ln_l in enumerate(pop_lines) if "BermudaScope v38 1398.0128888686282" in ln_l]
        need(len(pop_t1_idx) == 1, f"POPPLER_T1_ROW_LOCATE_FAILED: {pop_t1_idx!r}")
        pop_num999_mut = "".join(
            pop_lines[:pop_t1_idx[0] + 1] + ["999\n"] + pop_lines[pop_t1_idx[0] + 1:]
        )

        pop_u_mut = poppler_body.replace("1426.3081154", "1426.3081155", 1)
        pop_s2_mut = poppler_body.replace("1392.5761687", "1392.5761688", 1)
        for pop_tag, pop_mut_txt, pop_exp in (
            ("par_poppler_headline_num", pop_num_mut, ("HEADLINE_OPT_EQ_MISMATCH", "OPT_NUM_PROSE_MISMATCH")),
            ("par_poppler_headline_den", pop_den_mut, ("HEADLINE_OPT_EQ_MISMATCH",)),
            ("par_poppler_k1_acount", pop_k1_mut, ("PDF_CLIQUE_ACOUNT_MISMATCH",)),
            ("par_poppler_t1_append_num999", pop_num999_mut, ("PDF_TABLE1_EXTRA_ROW_OR_BAD_BOUNDARY",)),
            ("par_poppler_u_dec", pop_u_mut, ("FORCED_THRESHOLD_PROSE_MISMATCH", "PARITY_TOKEN_MISSING")),
            ("par_poppler_s2_dec", pop_s2_mut, ("PARAM_SECOND_MAX_PROSE_MISMATCH", "PARITY_TOKEN_MISSING")),
        ):
            need(pop_mut_txt != poppler_body, f"POPPLER_MUT_NOOP({pop_tag})")
            pop_cmd, pop_env = run_poppler_parity_cmd(pop_tag, pop_mut_txt)
            neg_passed.append(expect_fail(pop_tag, pop_tag, pop_cmd, pop_exp, env=pop_env))

    opt_tag = f"-{'O' * sys.flags.optimize}" if sys.flags.optimize else "std"
    distinct_muts = len({mid for _, mid in neg_passed})
    need(
        distinct_muts == EXPECTED_TAMPER_MUTATIONS and len(neg_passed) == EXPECTED_TAMPER_CHECKS,
        f"UNEXPECTED_TAMPER_COUNT: got {len(neg_passed)} checks / {distinct_muts} mutations, "
        f"expected {EXPECTED_TAMPER_CHECKS} / {EXPECTED_TAMPER_MUTATIONS}",
    )
    need(len(pos_passed) == EXPECTED_TAMPER_POS_CONTROLS, f"UNEXPECTED_POS_COUNT: {len(pos_passed)}")
    receipt_name = "tamper_opt.json" if sys.flags.optimize else "tamper_std.json"
    (out_dir / receipt_name).write_text(
        json.dumps(
            {
                "mode": opt_tag,
                "negative_checks": len(neg_passed),
                "distinct_mutations": distinct_muts,
                "positive_controls": len(pos_passed),
            },
            indent=2,
            sort_keys=True,
        ) + "\n",
        encoding="utf-8",
    )
    print(
        f"PASS tamper ({opt_tag}): {len(neg_passed)}/{len(neg_passed)} negative checks "
        f"across {distinct_muts} distinct mutations rejected + "
        f"{len(pos_passed)}/{len(pos_passed)} positive controls passed"
    )


if __name__ == "__main__":
    try:
        main()
    except TamperFailure as exc:
        print(f"TAMPER FAIL: {exc}", file=sys.stderr)
        sys.exit(1)
