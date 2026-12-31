#!/usr/bin/env python3
"""Release integrity, Lean 4 kernel/Merkle-AST, hygiene, and parity guard.

Zero ast.Assert statements. Verifies:
  1. `inventory`: exact MANIFEST.sha256 match, 0 symlinks, 0 vendored MIPLIB
     files, 0 C0/DEL control bytes (incl. BEL), 0 ast.Assert nodes across all
     Python scripts, and generic hygiene (no personal home paths or draft/RC
     markers in text files or Python compiled constants).
  2. `kernels`: exact SHA-256 of all 6 pinned arm64 Lean kernel tools in
     lean/tools.tsv, strict tomllib-locked lean/lakefile.toml, pure import
     Init / KauruData hygiene (comment-stripped scan), and strict nanoda.json.
  3. `list-export-roots`: exact public theorem roots from compiled env_audit.
  4. `export`: all-constant compiled-environment axiom audit across BOTH
     KauruData and Kauru (axioms <= {propext, Quot.sound}), mandatory
     KauruData.setup.json and Kauru.setup.json (no plugins/dynlibs/options),
     exporter-ID-invariant canonical Merkle-AST hashes (including resolved
     inductive constructor names) against lean/type_pins.json.
  5. `parity`: strict mode enumeration (`full` or `quick`) and typed agreement
     across Verifier A, Verifier SA (in `full` mode), and Verifier B (all 67
     keys including pinned values, model-count identities, and finite
     nonnegative `elapsed_s`), all 8 Cayley-Menger receipt fields, all 22
     HiGHS baseline receipt fields + full Solving report log lines, tamper
     receipts (exact mode and counts when required), all rows/columns of
     data/*.tsv (including pinned upstream URLs), README table headings/
     headers/rows, TeX table captions/headers/rows, exact verbatim captions/
     headers/consecutive rows/post-table boundaries of extracted paper/main.pdf
     Tables 1-2 (across both macOS PDFKit and Poppler `pdftotext -layout`),
     TeX and PDF Lemma 3 crossing-clique vertex sets and A-counts, and
     selected prose consistency tests.
"""

import ast
import hashlib
import json
import math
import re
import shutil
import subprocess
import sys
import tomllib
import types
from decimal import Decimal, ROUND_HALF_UP
from functools import lru_cache
from pathlib import Path


EXPECTED_COMPILED_CONSTANTS = 777
EXPECTED_THEOREM_COUNT = 143
EXPECTED_PUBLIC_THEOREM_COUNT = 143
EXPECTED_PRIVATE_THEOREM_COUNT = 0
EXPECTED_TOP_LEVEL_RECORDS = 1070

PIN_META_KEYS = {"definitions", "env_audit_sha256"}

NO_ASSERT_FILES = (
    "verify/verify_py.py",
    "audit/guard.py",
    "audit/tamper.py",
    "scripts/check_cayley_menger.py",
    "scripts/run_highs_baseline.py",
)

TEXT_SUFFIXES = {
    ".py", ".cpp", ".h", ".sh", ".lean", ".toml", ".json",
    ".tsv", ".md", ".tex", ".cff", ".swift", ".sha256", ".log",
}

REQUIRED_KAURU_EXPORTS = (
    ("KauruData", "WTree"),
    ("KauruData", "kauruWeightTree"),
    ("KauruData", "inCompATree"),
    ("KauruData", "sol1ClusterTree"),
    ("Kauru", "Q"),
    ("Kauru", "ValidFeasible"),
    ("Kauru", "ValidFeasibleParam"),
    ("Kauru", "AbsSlackFeasible"),
    ("Kauru", "sol1X"),
    ("Kauru", "swap11_54X"),
    ("Kauru", "absSlackOpt"),
    ("Kauru", "absSlackWitnessX"),
)

# Generic structural hygiene patterns only (zero embedded private/model names).
GENERIC_HOME_UNIX_RE = re.compile(r"(?:^|[^A-Za-z0-9_])/(?:home|Users)/[A-Za-z0-9._-]+")
GENERIC_HOME_WIN_RE = re.compile(r"[A-Za-z]:\\Users\\[A-Za-z0-9._-]+")
GENERIC_RC_MARKER_RE = re.compile(r"\bRC[0-9]+\b", re.IGNORECASE)
GENERIC_DRAFT_RE = re.compile(r"\bDRAFT\s+ONLY\b", re.IGNORECASE)

SCALAR_DECL_KEYS = frozenset({
    "isUnsafe", "safety", "hints", "cidx", "numFields", "numParams",
    "numIndices", "numMinors", "numMotives", "numNested",
    "isRec", "isReflexive", "k", "kind",
})


class GuardError(RuntimeError):
    pass


def need(cond: bool, msg: str) -> None:
    if not cond:
        raise GuardError(msg)


def strict_equal(a, b) -> bool:
    """Recursive equality with exact type identity (rejects 0 == False)."""
    if type(a) is not type(b):
        return False
    if isinstance(a, list):
        return len(a) == len(b) and all(strict_equal(x, y) for x, y in zip(a, b))
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(strict_equal(a[k], b[k]) for k in a)
    return a == b


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _reject_dup_keys(pairs):
    out = {}
    for k, v in pairs:
        need(k not in out, f"DUPLICATE_JSON_KEY: {k!r}")
        out[k] = v
    return out


def loads_strict(text: str):
    return json.loads(text, object_pairs_hook=_reject_dup_keys)


def _check_generic_hygiene(text: str, label: str) -> None:
    need(GENERIC_HOME_UNIX_RE.search(text) is None, f"HOME_PATH_LEAK in {label}")
    need(GENERIC_HOME_WIN_RE.search(text) is None, f"HOME_PATH_LEAK in {label}")
    need(GENERIC_RC_MARKER_RE.search(text) is None, f"DRAFT_OR_RC_MARKER in {label}")
    need(GENERIC_DRAFT_RE.search(text) is None, f"DRAFT_OR_RC_MARKER in {label}")


def _check_no_control_chars(data: bytes, label: str) -> None:
    for idx, b in enumerate(data):
        if (b < 32 and b not in (9, 10, 13)) or b == 0x7F:
            raise GuardError(f"DISALLOWED_CONTROL_BYTE 0x{b:02x} in {label} at offset {idx}")


def _check_const_val(val, label: str) -> None:
    if isinstance(val, str):
        _check_generic_hygiene(val, f"{label}:co_consts")
    elif isinstance(val, bytes):
        _check_generic_hygiene(val.decode("latin1", "replace"), f"{label}:co_consts")
    elif isinstance(val, (tuple, list, set, frozenset)):
        for item in val:
            _check_const_val(item, label)
    elif isinstance(val, dict):
        for k, v in val.items():
            _check_const_val(k, label)
            _check_const_val(v, label)
    elif isinstance(val, types.CodeType) or hasattr(val, "co_consts"):
        _check_code_obj_consts(val, label)


def _check_code_obj_consts(code_obj, label: str) -> None:
    for c in code_obj.co_consts:
        _check_const_val(c, label)


def check_no_asserts_and_py_hygiene(root: Path) -> None:
    for rel in NO_ASSERT_FILES:
        p = root / rel
        need(p.is_file(), f"MISSING_SCRIPT: {rel}")
        src = p.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=rel)
        for node in ast.walk(tree):
            need(not isinstance(node, ast.Assert), f"FORBIDDEN_ASSERT in {rel}:{getattr(node, 'lineno', 0)}")
        code = compile(tree, rel, "exec")
        _check_code_obj_consts(code, rel)


def check_inventory(root: Path) -> None:
    manifest = root / "MANIFEST.sha256"
    need(manifest.is_file(), "MISSING_MANIFEST")
    listed = {}
    for ln in manifest.read_text(encoding="utf-8").splitlines():
        if not ln.strip():
            continue
        m = re.match(r"^([0-9a-f]{64})  (.+)$", ln)
        need(m is not None, f"MALFORMED_MANIFEST_LINE: {ln!r}")
        digest, rel = m.group(1), m.group(2)
        need(rel not in listed, f"DUPLICATE_MANIFEST_ENTRY: {rel}")
        need(rel != "MANIFEST.sha256", "MANIFEST_LISTS_SELF")
        listed[rel] = digest

    actual = set()
    for p in root.rglob("*"):
        need(not p.is_symlink(), f"SYMLINK_FORBIDDEN: {p}")
        if p.is_file():
            rel = p.relative_to(root).as_posix()
            need(
                not rel.endswith(".mps.gz")
                and not rel.endswith(".sol.gz")
                and not rel.endswith(".sol1.gz")
                and not rel.endswith(".sol2.gz"),
                f"VENDORED_MIPLIB_FORBIDDEN: {rel}",
            )
            if rel != "MANIFEST.sha256":
                actual.add(rel)

    need(
        actual == set(listed.keys()),
        f"MANIFEST_SET_MISMATCH: extra={sorted(actual - set(listed))} missing={sorted(set(listed) - actual)}",
    )

    for rel, exp in sorted(listed.items()):
        fp = root / rel
        got = sha256_file(fp)
        need(got == exp, f"MANIFEST_SHA256_MISMATCH: {rel} got {got} expected {exp}")
        if fp.suffix in TEXT_SUFFIXES or fp.name in ("LICENSE", "lean-toolchain"):
            raw = fp.read_bytes()
            _check_no_control_chars(raw, rel)
            txt = raw.decode("utf-8")
            _check_generic_hygiene(txt, rel)

    check_no_asserts_and_py_hygiene(root)
    print(f"PASS inventory ({len(listed)} files, 0 symlinks, 0 vendored MIPLIB, 0 control bytes, 0 asserts, hygiene clean)")


def _strip_lean_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i:i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i:i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            i += 1
    need(depth == 0, "UNCLOSED_LEAN_BLOCK_COMMENT")
    return "".join(out)


def _walk_toml_keys(obj, path=""):
    if isinstance(obj, dict):
        for k, v in obj.items():
            full = f"{path}.{k}" if path else k
            yield full, v
            yield from _walk_toml_keys(v, full)
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            yield from _walk_toml_keys(item, f"{path}[{idx}]")


def check_kernels(root: Path) -> None:
    lean_dir = root / "lean"
    tools_tsv = lean_dir / "tools.tsv"
    need(tools_tsv.is_file(), "MISSING_TOOLS_TSV")
    expected_tools = {"lean", "lake", "leanchecker", "leanexport", "nanoda_bin", "con-ron"}
    seen_tools = set()
    for ln in tools_tsv.read_text(encoding="utf-8").splitlines():
        if not ln.strip():
            continue
        parts = ln.split("\t")
        need(len(parts) == 3, f"BAD_TOOLS_TSV_ROW: {ln!r}")
        name, _ver, exp_sha = parts
        need(name in expected_tools and name not in seen_tools, f"UNEXPECTED_OR_DUP_TOOL: {name}")
        seen_tools.add(name)
        bin_path = shutil.which(name)
        need(bin_path is not None, f"MISSING_TOOL_ON_PATH: {name}")
        got_sha = sha256_file(Path(bin_path))
        need(got_sha == exp_sha, f"TOOL_SHA256_MISMATCH({name}): got {got_sha} expected {exp_sha}")
    need(seen_tools == expected_tools, f"INCOMPLETE_TOOLS_TSV: {sorted(expected_tools - seen_tools)}")

    lake_toml = lean_dir / "lakefile.toml"
    need(lake_toml.is_file(), "MISSING_LAKEFILE_TOML")
    cfg = tomllib.loads(lake_toml.read_text(encoding="utf-8"))
    need(
        set(cfg.keys()) == {"name", "version", "defaultTargets", "lean_lib"},
        f"UNEXPECTED_LAKEFILE_TOP_KEYS: {sorted(cfg.keys())}",
    )
    need(cfg["name"] == "kauru_clustering_bounds", f"BAD_LAKEFILE_NAME: {cfg['name']!r}")
    need(cfg["version"] == "1.0.0", f"BAD_LAKEFILE_VERSION: {cfg['version']!r}")
    need(cfg["defaultTargets"] == ["Kauru"], f"BAD_DEFAULT_TARGETS: {cfg['defaultTargets']!r}")
    libs = cfg["lean_lib"]
    need(isinstance(libs, list) and len(libs) == 2, f"EXPECTED_2_LEAN_LIBS: {libs!r}")
    lib_by_name = {}
    for entry in libs:
        need(isinstance(entry, dict), "NON_DICT_LEAN_LIB")
        need(set(entry.keys()) == {"name", "moreLeanArgs"}, f"UNEXPECTED_LEAN_LIB_KEYS: {sorted(entry.keys())}")
        need(
            entry["moreLeanArgs"] == ["-DwarningAsError=true", "-DautoImplicit=false"],
            f"UNLOCKED_MORE_LEAN_ARGS: {entry}",
        )
        lib_by_name[entry["name"]] = entry
    need(set(lib_by_name.keys()) == {"KauruData", "Kauru"}, f"UNEXPECTED_LEAN_LIB_NAMES: {sorted(lib_by_name.keys())}")
    for full_k, val in _walk_toml_keys(cfg):
        for bad in ("plugin", "dynlib", "precompile", "weakLean", "leanOption", "require", "extern", "unsafe"):
            need(bad.lower() not in full_k.lower(), f"FORBIDDEN_LAKEFILE_KEY: {full_k}")
            if isinstance(val, str):
                need(bad.lower() not in val.lower(), f"FORBIDDEN_LAKEFILE_VAL: {full_k}={val!r}")

    tc = (lean_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    need(tc == "leanprover/lean4:v4.36.0", f"UNEXPECTED_TOOLCHAIN: {tc!r}")
    nano = loads_strict((lean_dir / "nanoda.json").read_text(encoding="utf-8"))
    need(nano.get("export_file_path") == "core.ndjson", "BAD_NANODA_EXPORT_PATH")
    need(nano.get("permitted_axioms") == ["propext", "Quot.sound"], f"BAD_NANODA_AXIOMS: {nano.get('permitted_axioms')}")
    need(nano.get("unpermitted_axiom_hard_error") is True, "NANODA_MUST_HARD_ERROR")

    forbidden_pat = re.compile(
        r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|set_option|Classical|ofReduceBool|ofReduceNat)\b"
    )
    for fname, exp_imports in (("KauruData.lean", ["import Init"]), ("Kauru.lean", ["import KauruData"])):
        src = (lean_dir / fname).read_text(encoding="utf-8")
        clean = _strip_lean_comments(src)
        imports = [ln.strip() for ln in clean.splitlines() if ln.strip().startswith("import ")]
        need(imports == exp_imports, f"UNEXPECTED_IMPORTS({fname}): got {imports} expected {exp_imports}")
        m = forbidden_pat.search(clean)
        need(m is None, f"FORBIDDEN_LEAN_TOKEN({fname}): {m.group(0) if m else ''}")

    print("PASS kernels pre-check (6 tools SHA-pinned, lakefile.toml locked, nanoda.json strict, Lean hygiene clean)")


def _name_tuple_from_str(name_s: str):
    return tuple(int(seg) if seg.isdigit() else seg for seg in name_s.split("."))


def _single(d: dict):
    need(len(d) == 1, f"EXPECTED_SINGLE_KEY_OBJ: {list(d.keys())}")
    return next(iter(d.items()))


def _name_expr(nt):
    return "(" + " ".join(json.dumps(x) for x in nt) + ")"


def list_export_roots(root: Path, build_lean_dir: Path) -> None:
    env_audit = build_lean_dir / "env_audit.jsonl"
    need(env_audit.is_file(), "MISSING_ENV_AUDIT_JSONL")
    pins = loads_strict((root / "lean/type_pins.json").read_text(encoding="utf-8"))
    pinned_thms = {k for k in pins if k not in PIN_META_KEYS}
    compiled_pub_thms = set()
    for ln in env_audit.read_text(encoding="utf-8").splitlines():
        if not ln.strip():
            continue
        rec = loads_strict(ln)
        if rec["kind"] == "thm" and not rec["private"]:
            compiled_pub_thms.add(rec["name"])
    roots = sorted(nm for nm in pinned_thms if not nm.startswith("_private."))
    need(
        len(roots) == EXPECTED_PUBLIC_THEOREM_COUNT,
        f"PUBLIC_ROOT_COUNT_MISMATCH: got {len(roots)} expected {EXPECTED_PUBLIC_THEOREM_COUNT}",
    )
    missing = set(roots) - compiled_pub_thms
    need(not missing, f"MISSING_PUBLIC_ROOTS_IN_ENV: {sorted(missing)}")
    print(" ".join(roots))


def check_compiled_env_axioms(root: Path, build_lean_dir: Path):
    env_audit = build_lean_dir / "env_audit.jsonl"
    need(env_audit.is_file(), "MISSING_ENV_AUDIT_JSONL")
    pins = loads_strict((root / "lean/type_pins.json").read_text(encoding="utf-8"))
    pinned_thms = {k for k in pins if k not in PIN_META_KEYS}
    need(
        len(pinned_thms) == EXPECTED_THEOREM_COUNT,
        f"PINNED_THM_COUNT_MISMATCH: got {len(pinned_thms)} expected {EXPECTED_THEOREM_COUNT}",
    )
    need("env_audit_sha256" in pins, "MISSING_ENV_AUDIT_SHA256_PIN")

    allowed_axioms = {"propext", "Quot.sound"}
    seen = {}
    canon_recs = []
    for ln in env_audit.read_text(encoding="utf-8").splitlines():
        if not ln.strip():
            continue
        rec = loads_strict(ln)
        mod = rec.get("module")
        nm = rec.get("name")
        kind = rec.get("kind")
        need(mod in ("KauruData", "Kauru"), f"UNEXPECTED_MODULE: {mod!r}")
        need(isinstance(nm, str) and nm not in seen, f"DUP_OR_BAD_CONST: {nm!r}")
        need(kind != "axiom", f"DISALLOWED_AXIOM_DECL: {nm}")
        need(kind in ("def", "thm", "opaque", "quot", "induct", "ctor", "rec"), f"UNEXPECTED_KIND: {kind}")
        need(isinstance(rec.get("private"), bool), f"NON_BOOL_PRIVATE: {nm}")
        axs = set(rec["axioms"])
        need(axs <= allowed_axioms, f"DISALLOWED_AXIOMS({nm}): {sorted(axs - allowed_axioms)}")
        seen[nm] = rec
        canon_recs.append({"module": mod, "name": nm, "kind": kind, "private": rec["private"], "axioms": sorted(axs)})

    need(
        len(seen) == EXPECTED_COMPILED_CONSTANTS,
        f"COMPILED_CONSTANT_COUNT_MISMATCH: got {len(seen)} expected {EXPECTED_COMPILED_CONSTANTS}",
    )
    pub_thms = [nm for nm in pinned_thms if not nm.startswith("_private.")]
    priv_thms = [nm for nm in pinned_thms if nm.startswith("_private.")]
    need(
        len(pub_thms) == EXPECTED_PUBLIC_THEOREM_COUNT and len(priv_thms) == EXPECTED_PRIVATE_THEOREM_COUNT,
        f"THM_VISIBILITY_MISMATCH: pub={len(pub_thms)} priv={len(priv_thms)}",
    )
    for nm in pinned_thms:
        need(nm in seen and seen[nm]["kind"] == "thm", f"PINNED_THM_MISSING_IN_ENV: {nm}")

    canon_recs.sort(key=lambda x: (x["module"], x["name"]))
    payload = "\n".join(json.dumps(r, sort_keys=True, separators=(",", ":")) for r in canon_recs) + "\n"
    actual_sha = sha256_bytes(payload.encode("utf-8"))
    need(
        actual_sha == pins["env_audit_sha256"],
        f"ENV_AUDIT_SHA256_MISMATCH: got {actual_sha} expected {pins['env_audit_sha256']}",
    )

    for mod in ("KauruData", "Kauru"):
        setup_json = build_lean_dir / f".lake/build/ir/{mod}.setup.json"
        need(setup_json.is_file(), f"MISSING_SETUP_JSON: {setup_json}")
        so = loads_strict(setup_json.read_text(encoding="utf-8"))
        need(
            so.get("name") == mod and so.get("package") == "kauru_clustering_bounds",
            f"BAD_SETUP_IDENTITY({mod}): {so}",
        )
        need(
            so.get("plugins") == [] and so.get("dynlibs") == [],
            f"DISALLOWED_PLUGINS_OR_DYNLIBS({mod}): {so}",
        )
        need(so.get("options") == {}, f"DISALLOWED_SETUP_OPTIONS({mod}): {so.get('options')}")
    return seen


def check_export(root: Path, build_lean_dir: Path) -> None:
    check_compiled_env_axioms(root, build_lean_dir)

    expected_pins = loads_strict((root / "lean/type_pins.json").read_text(encoding="utf-8"))
    pinned_thm_names = sorted(k for k in expected_pins if k not in PIN_META_KEYS)
    targets = {_name_tuple_from_str(t) for t in pinned_thm_names}
    need(len(targets) == EXPECTED_THEOREM_COUNT, "TARGET_THM_COUNT_MISMATCH")

    ndjson_path = build_lean_dir / "core.ndjson"
    need(ndjson_path.is_file(), "MISSING_CORE_NDJSON")

    names = {0: ()}
    levels = {0: "0"}
    expr = {}
    axioms = set()
    declarations = {}
    bodies = []
    exports = set()

    def insert(table, idx, val):
        need(type(idx) is int and idx >= 0 and idx not in table, f"BAD_EXPORT_ID: {idx}")
        table[idx] = val

    with ndjson_path.open("r", encoding="utf-8") as stream:
        for line in stream:
            block = loads_strict(line)
            if "in" in block:
                idx = block.pop("in")
                kind, data = _single(block)
                need(kind in ("str", "num"), f"UNKNOWN_NAME_KIND: {kind}")
                x = data["str" if kind == "str" else "i"]
                need(type(x) is (str if kind == "str" else int), "BAD_NAME_COMP")
                insert(names, idx, names[data["pre"]] + (x,))
            elif "il" in block:
                idx = block.pop("il")
                kind, d = _single(block)
                if kind == "succ":
                    val = "(succ " + levels[d] + ")"
                elif kind == "param":
                    val = "(param " + _name_expr(names[d]) + ")"
                else:
                    need(kind in ("max", "imax") and len(d) == 2, "BAD_UNIV_LEVEL")
                    val = f"({kind} {levels[d[0]]} {levels[d[1]]})"
                insert(levels, idx, val)
            elif "ie" in block:
                idx = block.pop("ie")
                insert(expr, idx, _single(block))
            else:
                kind, d = _single(block)
                if kind in ("def", "inductive", "opaque", "quot", "axiom"):
                    bodies.append((kind, d))
                else:
                    need(kind in ("meta", "thm"), f"UNKNOWN_DECL_KIND: {kind}")
                if kind == "axiom":
                    nm = names[d["name"]]
                    need(nm not in axioms, f"DUP_EXPORT_AXIOM: {nm}")
                    axioms.add(nm)
                elif kind == "thm":
                    nm = names[d["name"]]
                    if nm in targets:
                        need(nm not in declarations, f"DUP_TARGET_THM: {nm}")
                        need(d["levelParams"] == [], f"UNEXPECTED_LEVEL_PARAMS: {nm}")
                        declarations[nm] = d["type"]

    need(axioms <= {("propext",), ("Quot", "sound")}, f"UNEXPECTED_EXPORT_AXIOMS: {axioms}")
    need(declarations.keys() == targets, f"MISSING_EXPORTED_THMS: {targets - declarations.keys()}")

    @lru_cache(None)
    def term(idx):
        k, d = expr[idx]
        if k == "const":
            args = [_name_expr(names[d["name"]]), "(" + " ".join(levels[u] for u in d["us"]) + ")"]
        elif k in ("forallE", "lam"):
            args = [d["binderInfo"], term(d["type"]), term(d["body"])]
        elif k == "app":
            args = [term(d["fn"]), term(d["arg"])]
        elif k == "proj":
            args = [_name_expr(names[d["typeName"]]), str(d["idx"]), term(d["struct"])]
        elif k == "letE":
            args = [json.dumps(d["nondep"]), term(d["type"]), term(d["value"]), term(d["body"])]
        elif k == "sort":
            args = [levels[d]]
        elif k in ("bvar", "natVal", "strVal"):
            args = [json.dumps(d)]
        else:
            raise GuardError(f"UNSUPPORTED_KERNEL_EXPR: {k}")
        return sha256_bytes(json.dumps([k, args], ensure_ascii=True, separators=(",", ":")).encode("ascii"))

    def canonical(decl):
        out = {}
        for key, val in decl.items():
            if key in ("name", "induct", "ctor"):
                out[key] = list(names[val])
            elif key in ("type", "value"):
                out[key] = term(val)
            elif key in ("levelParams", "all", "ctors"):
                out[key] = [list(names[u]) for u in val]
            elif key == "rules":
                out[key] = [
                    {"ctor": list(names[r["ctor"]]), "nfields": r["nfields"], "rhs": term(r["rhs"])}
                    for r in val
                ]
            elif key in SCALAR_DECL_KEYS:
                out[key] = val
            else:
                raise GuardError(f"UNKNOWN_DECL_KEY: {key}")
        return out

    records = []
    for kind, d in bodies:
        if kind == "inductive":
            need(set(d) == {"types", "ctors", "recs"}, "BAD_INDUCTIVE_SCHEMA")
            obj = {k: [canonical(v) for v in grp] for k, grp in d.items()}
            key = tuple(obj["types"][0]["name"])
        else:
            obj = canonical(d)
            key = tuple(obj["name"])
        need(key not in exports, f"DUP_EXPORT_BODY: {key}")
        exports.add(key)
        records.append(json.dumps([kind, obj], sort_keys=True, separators=(",", ":")))

    need(
        len(records) == EXPECTED_TOP_LEVEL_RECORDS,
        f"EXPORT_RECORD_COUNT_MISMATCH: got {len(records)} expected {EXPECTED_TOP_LEVEL_RECORDS}",
    )
    for req in REQUIRED_KAURU_EXPORTS:
        need(req in exports, f"MISSING_REQUIRED_EXPORT: {req}")

    computed = {
        ".".join(map(str, nm)): term(declarations[nm])
        for nm in sorted(targets, key=lambda t: ".".join(map(str, t)))
    }
    computed["definitions"] = sha256_bytes(("\n".join(sorted(records)) + "\n").encode("ascii"))

    expected_export_pins = {k: v for k, v in expected_pins.items() if k != "env_audit_sha256"}
    need(set(computed.keys()) == set(expected_export_pins.keys()), "TYPE_PINS_KEY_SET_MISMATCH")
    for k, exp_h in expected_export_pins.items():
        need(computed[k] == exp_h, f"MERKLE_AST_MISMATCH({k}): {computed[k]} != {exp_h}")
    print(
        f"PASS export Merkle-AST & compiled-env axiom audit "
        f"({EXPECTED_COMPILED_CONSTANTS} constants, {len(targets)} theorems "
        f"[{EXPECTED_PUBLIC_THEOREM_COUNT} pub + {EXPECTED_PRIVATE_THEOREM_COUNT} priv], "
        f"{len(records)} top-level export records)"
    )


PDF_META_SENTINEL = "\n=== PDF_META ===\n"


def _pdf_text(pdf_path: Path) -> str:
    if sys.platform == "darwin":
        return subprocess.check_output(
            ["swift", str(Path(__file__).with_name("pdf.swift")), str(pdf_path.resolve())],
            timeout=60,
            encoding="utf-8",
        )
    body = subprocess.check_output(
        ["pdftotext", "-layout", "-enc", "UTF-8", str(pdf_path), "-"],
        timeout=60,
        encoding="utf-8",
    )
    info = subprocess.check_output(
        ["pdfinfo", str(pdf_path)],
        timeout=60,
        encoding="utf-8",
    )
    return body + PDF_META_SENTINEL + info


def _extract_pdf_body_lines(pdf_raw: str):
    """Split PDF body from metadata and strip ONLY verified per-page footer numbers."""
    body = pdf_raw.split(PDF_META_SENTINEL, 1)[0] if PDF_META_SENTINEL in pdf_raw else pdf_raw
    chunks = body.split("\x0c")
    if chunks and not chunks[-1].strip():
        chunks.pop()
    need(len(chunks) >= 1, "EMPTY_PDF_PAGES")
    pdf_nonempty = []
    for p_idx, chunk in enumerate(chunks):
        plines = [_norm_pdf_line(ln) for ln in chunk.splitlines()]
        plines = [ln for ln in plines if ln]
        if plines and plines[-1] == str(p_idx + 1):
            plines.pop()
        pdf_nonempty.extend(plines)
    return body, pdf_nonempty


def _norm_pdf_line(ln: str) -> str:
    s = (
        ln.replace("\ufb00", "ff")
        .replace("\ufb01", "fi")
        .replace("\ufb02", "fl")
        .replace("\ufb03", "ffi")
        .replace("\ufb04", "ffl")
        .replace("\u2212", "-")
        .replace("\u2014", "---")
        .replace("\u00d7", "x")
        .replace("\u222a", "U")
        .replace("\u2229", "cap")
    )
    return re.sub(r"\s+", " ", s).strip()


def _parse_int_set(s: str):
    parts = [tok.strip() for tok in s.split(",")]
    need(len(parts) > 0, f"EMPTY_INT_SET: {s!r}")
    nums = []
    for tok in parts:
        need(re.fullmatch(r"[0-9]+", tok) is not None, f"INVALID_VERTEX_TOKEN: {tok!r} in {s!r}")
        v = int(tok)
        need(0 <= v < 175, f"VERTEX_OUT_OF_RANGE: {v} in {s!r}")
        nums.append(v)
    need(len(set(nums)) == len(nums), f"DUPLICATE_VERTEX_IN_SET: {s!r}")
    return sorted(nums)


def _read_tsv(path: Path):
    lines = path.read_text(encoding="utf-8").splitlines()
    need(len(lines) >= 2, f"EMPTY_TSV: {path}")
    header = lines[0].split("\t")
    rows = [ln.split("\t") for ln in lines[1:] if ln.strip()]
    for r in rows:
        need(len(r) == len(header), f"TSV_COL_MISMATCH in {path}: {r}")
    return header, rows


def _parse_md_tables(md_text: str):
    tables = []
    lines = md_text.splitlines()
    cur_heading = None
    i = 0
    while i < len(lines):
        stripped = lines[i].strip()
        if re.match(r"^#{1,6}\s+", stripped):
            cur_heading = stripped
            i += 1
            continue
        if (
            stripped.startswith("|")
            and i + 1 < len(lines)
            and re.match(r"^\s*\|[\s:\-|]+\|\s*$", lines[i + 1])
        ):
            hdr = [c.strip() for c in stripped.strip("|").split("|")]
            i += 2
            rows = []
            while i < len(lines) and lines[i].strip().startswith("|"):
                rows.append([c.strip() for c in lines[i].strip().strip("|").split("|")])
                i += 1
            tables.append((cur_heading, hdr, rows))
        else:
            i += 1
    return tables


def _extract_balanced_brace_arg(text: str, start_brace_idx: int) -> str:
    need(start_brace_idx < len(text) and text[start_brace_idx] == "{", "BAD_TEX_BRACE_ARG")
    depth = 0
    i = start_brace_idx
    while i < len(text):
        ch = text[i]
        if ch == "\\" and i + 1 < len(text):
            i += 2
            continue
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return text[start_brace_idx + 1:i]
        i += 1
    raise GuardError("UNCLOSED_TEX_BRACE_ARG")


def _parse_tex_table_captions(tex_text: str):
    captions = []
    for m in re.finditer(r"\\begin\{table\}.*?\\end\{table\}", tex_text, re.DOTALL):
        blk = m.group(0)
        cm = re.search(r"\\caption\{", blk)
        need(cm is not None, "MISSING_TEX_TABLE_CAPTION")
        captions.append(_extract_balanced_brace_arg(blk, cm.end() - 1).strip())
    return captions


def _strip_md(s: str) -> str:
    s = s.strip()
    s = re.sub(r"\*\*([^*]+)\*\*", r"\1", s)
    while (s.startswith("`") and s.endswith("`")) or (s.startswith("*") and s.endswith("*")):
        s = s[1:-1].strip()
    return s


def _clean_tex_cell(c: str) -> str:
    prev = None
    cur = c
    while prev != cur:
        prev = cur
        cur = re.sub(r"\\(?:textbf|texttt|emph|mathrm|mathbb)\{([^{}]*)\}", r"\1", cur)
    cur = re.sub(r"\\cite\{[^}]*\}", "", cur)
    cur = cur.replace("$", "").replace("\\,", "").replace("\\_", "_").replace("\\%", "%")
    cur = cur.replace("~", " ").replace("\\cdot", "*").replace("\\times", "x")
    cur = re.sub(r"\s+", " ", cur).strip()
    return cur


def _parse_tex_tables(tex_text: str):
    tables = []
    for m in re.finditer(r"\\begin\{tabular\}\{(?:[^{}]|\{[^{}]*\})*\}(.*?)\\end\{tabular\}", tex_text, re.DOTALL):
        body = m.group(1)
        rows = []
        for raw_row in body.split(r"\\"):
            r = re.sub(r"\\(toprule|midrule|bottomrule|hline)\b", "", raw_row)
            r = re.sub(r"(?<!\\)%[^\n]*", "", r).strip()
            if not r or "&" not in r:
                continue
            cells = [_clean_tex_cell(c) for c in r.split("&")]
            rows.append(cells)
        if rows:
            tables.append(rows)
    return tables


def _fmt_gap_pct(lb_dec: str, ub_dec: str) -> str:
    lb = Decimal(lb_dec)
    ub = Decimal(ub_dec)
    pct = (Decimal(100) * (ub - lb) / ub).quantize(Decimal("0.01"), rounding=ROUND_HALF_UP)
    return f"{pct}%"


def _fmt_sci3(sci12_str: str) -> str:
    val = Decimal(sci12_str)
    q = val.quantize(Decimal("1.000E-15") if val == 0 else Decimal(f"1.000E{val.adjusted()}"))
    mant, exp = f"{q:.3e}".split("e")
    return f"{mant}e{int(exp)}"


def _fmt_tex_sci3(sci12_str: str) -> str:
    mant, exp = _fmt_sci3(sci12_str).split("e")
    return f"{mant}x 10^{{{exp}}}"


def _extract_py_literal_const(path: Path, name: str):
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    for node in tree.body:
        if isinstance(node, ast.Assign):
            for tgt in node.targets:
                if isinstance(tgt, ast.Name) and tgt.id == name:
                    return ast.literal_eval(node.value)
    raise GuardError(f"MISSING_PY_CONST({path.name}): {name}")


def check_parity(root: Path, out_dir: Path, mode: str, require_tamper_receipts: bool = False) -> None:
    need(mode in ("full", "quick"), f"INVALID_PARITY_MODE: {mode!r}")

    rep_a = loads_strict((out_dir / "verify_A.json").read_text(encoding="utf-8"))
    rep_b = loads_strict((out_dir / "verify_B.json").read_text(encoding="utf-8"))
    need(strict_equal(rep_a.get("verifier"), "A_cpp_gmp_exact_Q"), f"BAD_VERIFIER_A_ID: {rep_a.get('verifier')!r}")
    need(strict_equal(rep_b.get("verifier"), "B_python_exact_Q"), f"BAD_VERIFIER_B_ID: {rep_b.get('verifier')!r}")
    reps = [("A", rep_a), ("B", rep_b)]
    if mode == "full":
        rep_sa = loads_strict((out_dir / "verify_SA.json").read_text(encoding="utf-8"))
        need(
            strict_equal(rep_sa.get("verifier"), "SA_cpp_gmp_asan_ubsan_exact_Q"),
            f"BAD_VERIFIER_SA_ID: {rep_sa.get('verifier')!r}",
        )
        reps.append(("SA", rep_sa))

    shared_keys = (
        "status", "unpinned", "mps_sha256", "sol1_sha256", "sol2_sha256",
        "weights_sha256", "rows_total_constraints", "rows_eq", "rows_cap",
        "rows_pair", "cols_total", "cols_binary", "pairs_unique",
        "min_weight_exact", "min_weight_decimal", "min_weight_pair",
        "max_weight_exact", "max_weight_decimal", "max_weight_pair",
        "comp_A", "comp_B", "cross_pairs_checked", "cross_edges_lt_T",
        "cross_edges_eq_T", "cross_edges_gt_T", "min_cross_weight",
        "max_cross_lt_T_weight", "crossing_edges", "active_A", "active_B",
        "crossing_7cliques_count", "crossing_7cliques",
        "crossing_7cliques_A_sizes", "opt_exact", "sol1_obj_exact",
        "sol1_max_row_viol", "sol1_non_binary", "sol1_tight_pair_rows",
        "sol2_obj_exact", "sol2_non_binary", "sol2_max_int_viol",
        "sol2_max_row_viol", "sol2_rounded_diam_exact",
        "bermuda_formula_exact", "forced_cluster",
        "forced_threshold_exact", "forced_threshold_decimal",
        "forced_threshold_increase_exact", "forced_threshold_increase_decimal",
        "forced_threshold_increase_pct", "forced_cross_edges_lt_U",
        "forced_cross_edges_eq_U", "forced_active_A_lt_U",
        "forced_v62_B_lt_U", "forced_v11_B_lt_U",
        "sol1_second_max_exact", "sol1_second_max_decimal",
        "sol1_second_max_pair", "swap_11_54_obj_exact",
        "swap_11_54_max_row_viol", "swap_11_54_non_binary",
        "swap_11_54_tight_pair_rows", "swap_11_54_bottleneck_pair",
        "swap_11_54_separates_11_18", "lean_data_matched",
    )
    expected_key_set = set(shared_keys) | {"verifier", "elapsed_s"}
    for tag, r in reps:
        need(set(r.keys()) == expected_key_set, f"VERIFIER_{tag}_KEYSET_MISMATCH: {sorted(set(r.keys()) ^ expected_key_set)}")
        need(strict_equal(r["status"], "PASS") and strict_equal(r["unpinned"], False), f"VERIFIER_{tag}_NOT_PINNED_PASS")
        need(strict_equal(r["lean_data_matched"], True), f"VERIFIER_{tag}_LEAN_DATA_UNMATCHED")
        el = r["elapsed_s"]
        need(type(el) in (int, float) and math.isfinite(el) and el >= 0, f"BAD_ELAPSED_S({tag}): {el!r}")
        for k in shared_keys:
            need(strict_equal(r[k], rep_a[k]), f"VERIFIER_MISMATCH({tag},{k}): {r[k]!r} != {rep_a[k]!r}")

    # Complete typed schema & exact value validation for ALL 65 shared verifier fields
    expected_mps_sha = "e805d533f2216a6ba683e186b730c517cbd22425f730077d51269ca9c03ad87f"
    expected_sol1_sha = "8131b40e68d59418025088becf21b24326a0d12f8ed9a8f482ee92515ff85589"
    expected_sol2_sha = "e161345eb7022159c2a8bda2ce70b8dd34d6856016d1a51281fcae3d0b2938a4"
    expected_weights_sha = "49d136a99883362c88ab3f3eac6625a5288b21700c3a7b4a645f5b8605816407"
    expected_cliques = [
        [16, 18, 20, 36, 37, 60, 63],
        [18, 20, 36, 37, 60, 61, 63],
        [18, 20, 56, 60, 61, 62, 63],
    ]
    expected_verifier_fields = {
        "status": "PASS",
        "unpinned": False,
        "mps_sha256": expected_mps_sha,
        "sol1_sha256": expected_sol1_sha,
        "sol2_sha256": expected_sol2_sha,
        "weights_sha256": expected_weights_sha,
        "rows_total_constraints": 761450,
        "rows_eq": 175,
        "rows_cap": 25,
        "rows_pair": 761250,
        "cols_total": 4376,
        "cols_binary": 4375,
        "pairs_unique": 15225,
        "min_weight_exact": "37789175051/1000000000",
        "min_weight_decimal": "37.789175051",
        "min_weight_pair": [157, 170],
        "max_weight_exact": "33453635701/10000000",
        "max_weight_decimal": "3345.363570100",
        "max_weight_pair": [79, 116],
        "comp_A": 48,
        "comp_B": 127,
        "cross_pairs_checked": 6096,
        "cross_edges_lt_T": 24,
        "cross_edges_eq_T": 1,
        "cross_edges_gt_T": 6071,
        "min_cross_weight": "12739745379/10000000",
        "max_cross_lt_T_weight": "13949549307/10000000",
        "active_A": [11, 56, 60, 61, 62, 63],
        "active_B": [16, 18, 20, 24, 36, 37, 40, 42],
        "crossing_7cliques_count": 3,
        "crossing_7cliques": expected_cliques,
        "crossing_7cliques_A_sizes": [2, 3, 5],
        "opt_exact": "13980156859/10000000",
        "sol1_obj_exact": "13980156859/10000000",
        "sol1_max_row_viol": "0",
        "sol1_non_binary": 0,
        "sol1_tight_pair_rows": 2,
        "sol2_obj_exact": "699007335259269/500000000000",
        "sol2_non_binary": 6,
        "sol2_max_int_viol": "7.262995250800e-07",
        "sol2_max_row_viol": "3.333276439548e-09",
        "sol2_rounded_diam_exact": "13980156859/10000000",
        "bermuda_formula_exact": "6990064444343141/5000000000000",
        "forced_cluster": [11, 18, 56, 60, 61, 62, 63],
        "forced_threshold_exact": "7131540577/5000000",
        "forced_threshold_decimal": "1426.3081154",
        "forced_threshold_increase_exact": "56584859/2000000",
        "forced_threshold_increase_decimal": "28.2924295",
        "forced_threshold_increase_pct": "2.023756%",
        "forced_cross_edges_lt_U": 30,
        "forced_cross_edges_eq_U": 1,
        "forced_active_A_lt_U": [11, 56, 60, 61, 62, 63],
        "forced_v62_B_lt_U": [18, 20],
        "forced_v11_B_lt_U": [18, 24, 36, 37, 40, 42],
        "sol1_second_max_exact": "13925761687/10000000",
        "sol1_second_max_decimal": "1392.5761687",
        "sol1_second_max_pair": [1, 146],
        "swap_11_54_obj_exact": "7131540577/5000000",
        "swap_11_54_max_row_viol": "0",
        "swap_11_54_non_binary": 0,
        "swap_11_54_tight_pair_rows": 2,
        "swap_11_54_bottleneck_pair": [18, 54],
        "swap_11_54_separates_11_18": True,
        "lean_data_matched": True,
    }
    for k, exp_v in expected_verifier_fields.items():
        need(strict_equal(rep_a[k], exp_v), f"VERIFIER_FIELD_MISMATCH({k}): {rep_a[k]!r} != {exp_v!r}")
    # Explicit model-count arithmetic identities
    need(
        rep_a["rows_eq"] + rep_a["rows_cap"] + rep_a["rows_pair"] == rep_a["rows_total_constraints"]
        and rep_a["cols_binary"] + 1 == rep_a["cols_total"]
        and rep_a["rows_pair"] == 2 * rep_a["rows_cap"] * rep_a["pairs_unique"]
        and rep_a["cross_edges_lt_T"] + rep_a["cross_edges_eq_T"] + rep_a["cross_edges_gt_T"] == rep_a["cross_pairs_checked"]
        and rep_a["comp_A"] * rep_a["comp_B"] == rep_a["cross_pairs_checked"],
        "MODEL_COUNT_IDENTITY_MISMATCH",
    )
    # Typed crossing_edges list validation (25 entries: [int, int, int, str, str, str])
    ce_live = rep_a["crossing_edges"]
    need(type(ce_live) is list and len(ce_live) == 25, "VERIFIER_CROSSING_EDGES_TYPE_OR_LEN")
    for idx_ce, item in enumerate(ce_live, start=1):
        need(
            type(item) is list and len(item) == 6
            and type(item[0]) is int and item[0] == idx_ce
            and type(item[1]) is int and 0 <= item[1] < 175
            and type(item[2]) is int and 0 <= item[2] < 175
            and type(item[3]) is str and type(item[4]) is str and type(item[5]) is str,
            f"VERIFIER_CROSSING_EDGE_SCHEMA(rank={idx_ce}): {item!r}",
        )
    need(
        ce_live[0][3] == rep_a["min_cross_weight"]
        and ce_live[23][3] == rep_a["max_cross_lt_T_weight"]
        and ce_live[24][3] == rep_a["opt_exact"],
        "VERIFIER_CROSSING_EDGE_BOUNDS_MISMATCH",
    )

    # Cayley-Menger live receipt: validate COMPLETE 8-key schema and every typed value
    cm_path = out_dir / "cayley_menger.json"
    need(cm_path.is_file(), "MISSING_CAYLEY_MENGER_RECEIPT")
    cm = loads_strict(cm_path.read_text(encoding="utf-8"))
    expected_cm = {
        "seed": 3634244,
        "quad_0123_num": "-17868700127974024092257132684190099136473074398430515200",
        "quad_0123_den_pow10": 54,
        "sampled_quads": 40,
        "nonzero_count": 40,
        "positive_count": 17,
        "negative_count": 23,
        "zero_count": 0,
    }
    need(set(cm.keys()) == set(expected_cm.keys()), f"CM_KEYSET_MISMATCH: {sorted(set(cm.keys()) ^ set(expected_cm.keys()))}")
    for k, exp_v in expected_cm.items():
        need(strict_equal(cm[k], exp_v), f"CM_FIELD_MISMATCH({k}): {cm[k]!r} != {exp_v!r}")

    # HiGHS baseline receipt, log, and replay-script schema match: validate ALL 22 keys and values
    hb = loads_strict((root / "data/highs_baseline.json").read_text(encoding="utf-8"))
    highs_script_keys = _extract_py_literal_const(root / "scripts/run_highs_baseline.py", "RECEIPT_KEYS")
    need(len(highs_script_keys) == 22, f"HIGHS_SCRIPT_KEYCOUNT_MISMATCH: {len(highs_script_keys)}")
    need(set(hb.keys()) == set(highs_script_keys), f"HIGHS_SCHEMA_DRIFT: {sorted(set(hb.keys()) ^ set(highs_script_keys))}")
    expected_hb = {
        "command": 'python3 scripts/run_highs_baseline.py --data-dir "$KAURU_DATA_DIR" --threads 4 --time-limit 1800',
        "hardware": "Apple M4 Max (arm64)",
        "highs_git_hash": "ae2dc9e",
        "highs_version": "1.16.1",
        "threads": 4,
        "nominal_time_limit_s": 1800.0,
        "observed_read_time_s": 1.606,
        "observed_solve_time_s": 1889.828,
        "observed_presolve_time_s": 1889.77,
        "mps_sha256": rep_a["mps_sha256"],
        "read_status": "HighsStatus.kOk",
        "run_status": "HighsStatus.kWarning",
        "model_status": "Time limit reached",
        "rows_removed_presolve": 380625,
        "mip_dual_bound": "-inf",
        "objective_function_value": "inf",
        "mip_gap": "inf",
        "mip_node_count": 0,
        "simplex_iteration_count": 0,
        "primal_solution_status": 0,
        "dual_solution_status": 0,
        "solver_log": "data/highs_baseline.log",
    }
    need(set(expected_hb.keys()) == set(highs_script_keys), "HIGHS_EXPECTED_KEYSET_DRIFT")
    for k, exp_v in expected_hb.items():
        need(strict_equal(hb[k], exp_v), f"HIGHS_FIELD_MISMATCH({k}): {hb[k]!r} != {exp_v!r}")
    hlog = (root / "data/highs_baseline.log").read_text(encoding="utf-8")
    git_m = re.search(r"\(git hash:\s*([0-9a-fA-F]+)\)", hlog)
    pres_t_m = re.search(r"([0-9]+(?:\.[0-9]+)?)\s+\(Presolve\)", hlog)
    pres_r_m = re.search(r"Presolve reductions:\s*rows\s+([0-9]+)\(-([0-9]+)\)", hlog)
    pres_line_m = re.search(r"^([0-9]+)\s+rows,\s+4376\s+cols,\s+1150625\s+nonzeros\s+1540s$", hlog, re.M)
    model_m = re.search(r"^\s*Model\s+(\S+)\s*$", hlog, re.M)
    status_m = re.search(r"^\s*Status\s+(.+?)\s*$", hlog, re.M)
    primal_m = re.search(r"^\s*Primal bound\s+(\S+)\s*$", hlog, re.M)
    dual_m = re.search(r"^\s*Dual bound\s+(\S+)\s*$", hlog, re.M)
    gap_m = re.search(r"^\s*Gap\s+(\S+)\s*$", hlog, re.M)
    pd_int_m = re.search(r"^\s*P-D integral\s+([0-9]+(?:\.[0-9]+)?)\s*$", hlog, re.M)
    sol_st_m = re.search(r"^\s*Solution status\s+(.+?)\s*$", hlog, re.M)
    timing_m = re.search(r"^\s*Timing\s+([0-9]+(?:\.[0-9]+)?)\s*$", hlog, re.M)
    solve_t_m = re.search(r"^\s*([0-9]+(?:\.[0-9]+)?)\s+\(Solve\)\s*$", hlog, re.M)
    post_t_m = re.search(r"^\s*([0-9]+(?:\.[0-9]+)?)\s+\(Postsolve\)\s*$", hlog, re.M)
    submip_m = re.search(r"^\s*Max sub-MIP depth\s+([0-9]+)\s*$", hlog, re.M)
    nodes_m = re.search(r"^\s*Nodes\s+([0-9]+)\s*$", hlog, re.M)
    repair_m = re.search(r"^\s*Repair LPs\s+([0-9]+)\s*$", hlog, re.M)
    lp_it_m = re.search(r"^\s*LP iterations\s+([0-9]+)\s*$", hlog, re.M)
    need(
        git_m is not None and git_m.group(1) == hb["highs_git_hash"]
        and pres_t_m is not None and float(pres_t_m.group(1)) == hb["observed_presolve_time_s"]
        and pres_r_m is not None
        and int(pres_r_m.group(1)) == 380825
        and int(pres_r_m.group(2)) == hb["rows_removed_presolve"]
        and pres_line_m is not None and int(pres_line_m.group(1)) == 380825
        and model_m is not None and model_m.group(1) == "neos-3634244-kauru"
        and status_m is not None and status_m.group(1) == hb["model_status"]
        and primal_m is not None and primal_m.group(1) == hb["objective_function_value"]
        and dual_m is not None and dual_m.group(1) == hb["mip_dual_bound"]
        and gap_m is not None and gap_m.group(1) == hb["mip_gap"]
        and pd_int_m is not None and pd_int_m.group(1) == "1889.79"
        and sol_st_m is not None and sol_st_m.group(1) == "-"
        and timing_m is not None and timing_m.group(1) == "1889.79"
        and solve_t_m is not None and solve_t_m.group(1) == "0.02"
        and post_t_m is not None and post_t_m.group(1) == "0.00"
        and submip_m is not None and int(submip_m.group(1)) == 0
        and nodes_m is not None and int(nodes_m.group(1)) == hb["mip_node_count"]
        and repair_m is not None and int(repair_m.group(1)) == 0
        and lp_it_m is not None and int(lp_it_m.group(1)) == hb["simplex_iteration_count"]
        and f"Running HiGHS {hb['highs_version']} (git hash: {hb['highs_git_hash']})" in hlog
        and "MIP neos-3634244-kauru has 761450 rows; 4376 cols; 2292500 nonzeros; 4375 integer variables (4375 binary)" in hlog
        and "1889.8s" in hlog,
        "HIGHS_LOG_MISMATCH",
    )

    # 1. upstream_sha256.tsv exact check (all 3 rows x 3 columns including pinned miplib.zib.de URLs)
    up_hdr, up_rows = _read_tsv(root / "data/upstream_sha256.tsv")
    need(up_hdr == ["file", "sha256", "url"] and len(up_rows) == 3, "BAD_UPSTREAM_TSV_SCHEMA")
    up_map = {r[0]: r[1] for r in up_rows}
    up_url_map = {r[0]: r[2] for r in up_rows}
    need(up_map.get("neos-3634244-kauru.mps.gz") == rep_a["mps_sha256"], "UPSTREAM_MPS_SHA_MISMATCH")
    need(up_map.get("neos-3634244-kauru.sol1.gz") == rep_a["sol1_sha256"], "UPSTREAM_SOL1_SHA_MISMATCH")
    need(up_map.get("neos-3634244-kauru.sol2.gz") == rep_a["sol2_sha256"], "UPSTREAM_SOL2_SHA_MISMATCH")
    expected_up_urls = {
        "neos-3634244-kauru.mps.gz": "https://miplib.zib.de/WebData/instances/neos-3634244-kauru.mps.gz",
        "neos-3634244-kauru.sol1.gz": "https://miplib.zib.de/downloads/solutions/neos-3634244-kauru/1/neos-3634244-kauru.sol.gz",
        "neos-3634244-kauru.sol2.gz": "https://miplib.zib.de/downloads/solutions/neos-3634244-kauru/2/neos-3634244-kauru.sol.gz",
    }
    for fname_u, exp_url in expected_up_urls.items():
        need(up_url_map.get(fname_u) == exp_url, f"UPSTREAM_URL_MISMATCH({fname_u}): {up_url_map.get(fname_u)!r} != {exp_url!r}")

    # 2. crossing_edges.tsv: ALL 25 rows x 6 columns exact cell-by-cell check against live verifiers
    ce_hdr, ce_rows = _read_tsv(root / "data/crossing_edges.tsv")
    need(
        ce_hdr == ["rank", "vertex_A", "vertex_B", "weight_exact_rat", "weight_decimal", "relation_to_opt"],
        "BAD_CROSSING_EDGES_HEADER",
    )
    need(len(ce_rows) == 25 and len(rep_a["crossing_edges"]) == 25, f"EXPECTED_25_CROSSING_EDGE_ROWS: got {len(ce_rows)}")
    need(sum(1 for r in ce_rows if r[5] == "lt_opt") == 24, "EXPECTED_24_LT_OPT_EDGES")
    need(sum(1 for r in ce_rows if r[5] == "eq_opt") == 1, "EXPECTED_1_EQ_OPT_EDGE")
    for idx, (tsv_r, live_r) in enumerate(zip(ce_rows, rep_a["crossing_edges"]), start=1):
        exp_row = [str(live_r[0]), str(live_r[1]), str(live_r[2]), live_r[3], live_r[4], live_r[5]]
        need(tsv_r == exp_row, f"CROSSING_EDGE_ROW_MISMATCH(rank={idx}): got {tsv_r} expected {exp_row}")

    # 3. solutions.tsv: ALL 3 rows x 8 columns exact cell-by-cell check against live verifiers
    sol_hdr, sol_rows = _read_tsv(root / "data/solutions.tsv")
    need(
        sol_hdr == [
            "source", "objective_exact", "objective_decimal", "non_binary_vars",
            "max_int_viol", "max_row_viol", "rounded_diam_exact", "status",
        ],
        "BAD_SOLUTIONS_TSV_HEADER",
    )
    expected_sol_rows = [
        [
            "MIPLIB_Sol_1", rep_a["sol1_obj_exact"], "1398.0156859", "0", "0", "0",
            rep_a["opt_exact"], "exact_optimal",
        ],
        [
            "MIPLIB_Sol_2", rep_a["sol2_obj_exact"], "1398.014670518538", "6",
            rep_a["sol2_max_int_viol"], rep_a["sol2_max_row_viol"],
            rep_a["sol2_rounded_diam_exact"], "tolerance_artifact",
        ],
        [
            "BermudaScope_v38_abs1e-6", rep_a["bermuda_formula_exact"], "1398.0128888686282",
            "NA", "1.0e-06_each_end", "1.0e-06", "NA",
            "abs_1e-6_slack_formula_T_1_minus_2e-6_minus_1e-6",
        ],
    ]
    need(len(sol_rows) == 3, "EXPECTED_3_SOLUTION_ROWS")
    for idx, (got_r, exp_r) in enumerate(zip(sol_rows, expected_sol_rows)):
        need(got_r == exp_r, f"SOLUTIONS_TSV_ROW_MISMATCH(row={idx}): got {got_r} expected {exp_r}")

    # 4. results.tsv: ALL 5 rows x ALL 7 columns exact check + arithmetic gap recomputation
    res_hdr, res_rows = _read_tsv(root / "data/results.tsv")
    need(
        res_hdr == ["method", "budget_hardware", "lower_bound", "upper_bound", "gap", "verification_grade", "notes"],
        "BAD_RESULTS_TSV_HEADER",
    )
    need(len(res_rows) == 5, f"EXPECTED_5_RESULTS_ROWS: got {len(res_rows)}")
    min_cross_dec = rep_a["crossing_edges"][0][4]
    expected_res_rows = [
        [
            "Raw HiGHS 1.16.1 (4 threads, this work)",
            "1800s nominal (1889.8s presolve), 4t Apple M4 Max",
            "-inf",
            "inf",
            "inf",
            "Numerical MIP baseline (data/highs_baseline.log)",
            "Time limit reached in presolve at 1889.8s (0 nodes, 0 LP iters, 380625 duplicate rows removed); SCIP not installed",
        ],
        [
            "COPT (Huang et al. 2026)",
            "10 hours (published)",
            "239.0446",
            "1398.0157",
            _fmt_gap_pct("239.0446", "1398.0157"),
            "Published MIP solver",
            "Dual bound 239.044636 in arXiv:2611.38194 Table 6; 36000s, 136667 nodes, and primal 1398.01569 in LLM4MIP result.json (copt_source_line)",
        ],
        [
            "LLM4MIP (Huang et al. 2026)",
            "568.3s / 700k nodes; 5M-set memory guard",
            "none",
            "1398.0156859",
            "open",
            "Published search (no global LB)",
            "Reconstructed clustering formulation from public incumbent 1398.0156859; >5M enumerated 7-sets (columns) hit memory guard",
        ],
        [
            "Component cut (d < 1200)",
            "<0.1s CPU",
            min_cross_dec,
            "1398.0156859",
            _fmt_gap_pct(min_cross_dec, "1398.0156859"),
            "Exact rational (Q)",
            f"Natural 48/127 component split ({rep_a['crossing_edges'][0][3]})",
        ],
        [
            "This work (Mod-7 + Lean 4.36.0)",
            "about 4s on Apple M4 Max (C++) / 4-pass 3-kernel Lean 4",
            "1398.0156859",
            "1398.0156859",
            _fmt_gap_pct("1398.0156859", "1398.0156859"),
            "Exact-Q (C++/GMP + Python) + 4-pass 3-kernel Lean 4",
            f"Exact OPT = {rep_a['opt_exact']} under exact integrality; weights {rep_a['min_weight_decimal']} to {rep_a['max_weight_decimal']}; Sol 1 zero violation across {rep_a['rows_total_constraints']} rows",
        ],
    ]
    for idx, (got_r, exp_r) in enumerate(zip(res_rows, expected_res_rows)):
        need(got_r[0] == exp_r[0], f"RESULTS_TSV_METHOD_MISMATCH(row={idx}): {got_r[0]!r} != {exp_r[0]!r}")
        need(got_r[1] == exp_r[1], f"RESULTS_TSV_BUDGET_MISMATCH(row={idx}): {got_r[1]!r} != {exp_r[1]!r}")
        need(got_r[2] == exp_r[2], f"RESULTS_TSV_LB_MISMATCH(row={idx}): {got_r[2]!r} != {exp_r[2]!r}")
        need(got_r[3] == exp_r[3], f"RESULTS_TSV_UB_MISMATCH(row={idx}): {got_r[3]!r} != {exp_r[3]!r}")
        need(got_r[4] == exp_r[4], f"RESULTS_TSV_GAP_MISMATCH(row={idx}): {got_r[4]!r} != {exp_r[4]!r}")
        need(got_r[5] == exp_r[5], f"RESULTS_TSV_GRADE_MISMATCH(row={idx}): {got_r[5]!r} != {exp_r[5]!r}")
        need(got_r[6] == exp_r[6], f"RESULTS_TSV_NOTES_MISMATCH(row={idx}): {got_r[6]!r} != {exp_r[6]!r}")

    # Exact tamper counts pinned in audit/tamper.py (and live receipts with exact mode & schema in full mode)
    exp_tamper_checks = _extract_py_literal_const(root / "audit/tamper.py", "EXPECTED_TAMPER_CHECKS")
    exp_tamper_muts = _extract_py_literal_const(root / "audit/tamper.py", "EXPECTED_TAMPER_MUTATIONS")
    exp_tamper_pos = _extract_py_literal_const(root / "audit/tamper.py", "EXPECTED_TAMPER_POS_CONTROLS")
    need(
        type(exp_tamper_checks) is int and type(exp_tamper_muts) is int and type(exp_tamper_pos) is int
        and exp_tamper_checks > 0 and exp_tamper_muts > 0 and exp_tamper_pos == 4,
        "BAD_TAMPER_CONSTANTS",
    )
    if require_tamper_receipts:
        tamper_keys = {"mode", "negative_checks", "distinct_mutations", "positive_controls"}
        for tfn, exp_mode in (("tamper_std.json", "std"), ("tamper_opt.json", "-O")):
            tp = out_dir / tfn
            need(tp.is_file(), f"MISSING_TAMPER_RECEIPT: {tfn}")
            tr = loads_strict(tp.read_text(encoding="utf-8"))
            need(set(tr.keys()) == tamper_keys, f"TAMPER_RECEIPT_KEYSET_MISMATCH({tfn}): {sorted(set(tr.keys()) ^ tamper_keys)}")
            need(strict_equal(tr["mode"], exp_mode), f"TAMPER_RECEIPT_MODE_MISMATCH({tfn}): {tr['mode']!r} != {exp_mode!r}")
            need(
                strict_equal(tr["negative_checks"], exp_tamper_checks)
                and strict_equal(tr["distinct_mutations"], exp_tamper_muts)
                and strict_equal(tr["positive_controls"], exp_tamper_pos),
                f"TAMPER_RECEIPT_COUNT_MISMATCH({tfn}): {tr!r} != ({exp_tamper_checks}, {exp_tamper_muts}, {exp_tamper_pos})",
            )

    # 5. Full row-by-row, column-by-column, clique-set, and prose parity across README.md, paper/main.tex, and paper/main.pdf
    readme = (root / "README.md").read_text(encoding="utf-8")
    tex = (root / "paper/main.tex").read_text(encoding="utf-8")
    pdf_raw = _pdf_text(root / "paper/main.pdf")

    _check_generic_hygiene(pdf_raw, "paper/main.pdf")
    pdf, pdf_nonempty = _extract_pdf_body_lines(pdf_raw)

    cm_abs = cm["quad_0123_num"].lstrip("-")
    rows_pair_s = f"{rep_a['rows_pair']:,}"
    rows_total_s = f"{rep_a['rows_total_constraints']:,}"
    rows_total_plus1_s = f"{rep_a['rows_total_constraints'] + 1:,}"
    rows_half_s = f"{rep_a['rows_pair'] // 2:,}"
    pairs_unique_s = f"{rep_a['pairs_unique']:,}"
    cross_pairs_s = f"{rep_a['cross_pairs_checked']:,}"
    cross_gt_s = f"{rep_a['cross_edges_gt_T']:,}"
    active_7subsets_s = f"{math.comb(len(rep_a['active_A']) + len(rep_a['active_B']), 7):,}"
    tamper_phrase = (
        f"{exp_tamper_checks} negative rejection checks across "
        f"{exp_tamper_muts} distinct mutations plus {exp_tamper_pos} positive controls"
    )

    forbidden_claims = (
        ("exact 2d euclidean", "FORBIDDEN_FALSE_GEOMETRY_CLAIM"),
        ("first proof of exact optimality", "FORBIDDEN_PRIORITY_OVERCLAIM"),
        ("first proof of exact global optimality", "FORBIDDEN_PRIORITY_OVERCLAIM"),
        ("no prior optimality proof", "FORBIDDEN_PRIORITY_OVERCLAIM"),
        ("0.377891750", "FORBIDDEN_STALE_MIN_WEIGHT"),
        ("4-kernel", "FORBIDDEN_INCONSISTENT_KERNEL_LABEL"),
        ("row 103", "FORBIDDEN_STALE_ROW_103"),
    )
    required_prose_tokens = (
        "13980156859",
        "1398.0156859",
        "1398.015685900000107722008",
        rows_total_s,
        rows_pair_s,
        rows_half_s,
        pairs_unique_s,
        cross_pairs_s,
        cross_gt_s,
        active_7subsets_s,
        cm_abs,
        str(cm["seed"]),
        str(cm["sampled_quads"]),
        str(cm["positive_count"]),
        str(cm["negative_count"]),
        rep_a["min_weight_decimal"],
        rep_a["max_weight_decimal"],
        rep_a["crossing_edges"][0][4],
        rep_a["crossing_edges"][23][4],
        "1398.014670518538",
        "1398.0128888686282",
        "239.0446",
        "239.044636",
        "1398.0157",
        "1398.01569",
        "36,000",
        "136,667",
        "568.3",
        "result.json",
        "82.90%",
        "8.87%",
        "0.00%",
        "7.263",
        "3.333",
        "1889.8",
        hb["highs_git_hash"],
        str(rep_a["comp_A"]),
        str(rep_a["comp_B"]),
        str(EXPECTED_THEOREM_COUNT),
        str(EXPECTED_COMPILED_CONSTANTS),
        "BermudaScope",
        "line 103",
        rep_a["forced_threshold_decimal"],
        rep_a["forced_threshold_increase_decimal"],
        f"+{rep_a['forced_threshold_increase_pct']}",
        rep_a["sol1_second_max_decimal"],
        "14263081154",
        "7131540577",
        "13925761687",
    )
    allowed_761 = {rows_pair_s, rows_total_s, rows_total_plus1_s}
    for label, txt in (("README.md", readme), ("paper/main.tex", tex), ("paper/main.pdf", pdf)):
        low = txt.lower()
        for bad_s, code in forbidden_claims:
            need(bad_s not in low, f"{code} in {label}")
        txt_norm = txt.replace("\\%", "%")
        txt_ws = re.sub(r"\s+", " ", txt_norm.replace("`", ""))
        txt_prose = re.sub(r"([A-Za-z])-\s+([a-z])", r"\1\2", txt_ws) if label == "paper/main.pdf" else txt_ws
        for tok in required_prose_tokens:
            need(tok in txt_norm or tok in txt_ws or tok in txt_prose, f"PARITY_TOKEN_MISSING({label}): {tok!r}")
        cm_hits = re.findall(r"17868700[0-9]+", txt_norm)
        need(
            len(cm_hits) >= 1 and all(h == cm_abs for h in cm_hits),
            f"CM_PROSE_MISMATCH({label}): {cm_hits!r} != {cm_abs!r}",
        )
        r761_hits = re.findall(r"\b761,[0-9]{3}\b", txt_norm)
        need(
            rows_pair_s in r761_hits and rows_total_s in r761_hits and all(h in allowed_761 for h in r761_hits),
            f"BAD_761K_ROW_COUNT({label}): {r761_hits!r}",
        )
        need(
            tamper_phrase in txt_ws or tamper_phrase in txt_prose,
            f"TAMPER_COUNT_PROSE_MISMATCH({label}): missing {tamper_phrase!r}",
        )
        # Selected context-sensitive prose consistency tests
        need(
            f"{cm['positive_count']} positive, {cm['negative_count']} negative, {cm['zero_count']} zero" in txt_ws,
            f"CM_SIGN_COUNTS_PROSE_MISMATCH({label})",
        )
        need("Proof first recorded Nov 25, 2026" in txt_ws, f"BERMUDA_DATE_PROSE_MISMATCH({label})")
        # All occurrences of the optimum numerator and decimal must match exactly
        opt_num_hits = re.findall(r"\b1398015685[0-9]\b", txt_norm)
        need(
            len(opt_num_hits) >= 6 and all(h == "13980156859" for h in opt_num_hits),
            f"OPT_NUM_PROSE_MISMATCH({label}): {opt_num_hits!r}",
        )
        opt_dec_hits = re.findall(r"\b1398\.015685[0-9]+\b", txt_norm)
        need(
            len(opt_dec_hits) >= 6
            and all(h in {"1398.0156859", "1398.015685900000107722008"} for h in opt_dec_hits),
            f"OPT_DEC_PROSE_MISMATCH({label}): {opt_dec_hits!r}",
        )
        # All occurrences of forced threshold U and Sol 1 second-largest S2 must match exactly
        u_dec_hits = re.findall(r"\b1426\.30811[0-9]+\b", txt_norm)
        need(
            len(u_dec_hits) >= 2 and all(h == rep_a["forced_threshold_decimal"] for h in u_dec_hits),
            f"FORCED_THRESHOLD_PROSE_MISMATCH({label}): {u_dec_hits!r}",
        )
        s2_dec_hits = re.findall(r"\b1392\.57616[0-9]+\b", txt_norm)
        need(
            len(s2_dec_hits) >= 1 and all(h == rep_a["sol1_second_max_decimal"] for h in s2_dec_hits),
            f"PARAM_SECOND_MAX_PROSE_MISMATCH({label}): {s2_dec_hits!r}",
        )
        # Exact pinned theorem and compiled constant counts
        thm_cnt_hits = re.findall(r"\b([0-9]+)\s+pinned theorems\b", txt_ws)
        need(
            len(thm_cnt_hits) >= 1 and all(int(x) == EXPECTED_THEOREM_COUNT for x in thm_cnt_hits),
            f"PINNED_THEOREM_COUNT_PROSE_MISMATCH({label}): {thm_cnt_hits!r}",
        )
        const_cnt_hits = re.findall(r"\b([0-9]+)\s+compiled constants\b", txt_ws)
        need(
            len(const_cnt_hits) >= 1 and all(int(x) == EXPECTED_COMPILED_CONSTANTS for x in const_cnt_hits),
            f"COMPILED_CONST_COUNT_PROSE_MISMATCH({label}): {const_cnt_hits!r}",
        )
        # Role-associated 761,450 vs 761,250 vs 761,451 checks
        r761_constr = re.findall(r"\b(761,[0-9]{3})\s+constraints\b", txt_ws)
        need(
            len(r761_constr) >= 3 and all(h == rows_total_s for h in r761_constr),
            f"ROLE_761K_MISMATCH({label}, constraints): {r761_constr!r}",
        )
        r761_all_rows = re.findall(r"\ball\s+(761,[0-9]{3})\s+(?:constraints|rows|raw MPS rows)\b", txt_ws)
        need(
            len(r761_all_rows) >= 3 and all(h == rows_total_s for h in r761_all_rows),
            f"ROLE_761K_MISMATCH({label}, all_rows): {r761_all_rows!r}",
        )
        r761_pair = re.findall(r"\b(761,[0-9]{3})\s+(?:pairwise|pair\b|L rows)", txt_ws)
        need(
            len(r761_pair) >= 1 and all(h == rows_pair_s for h in r761_pair),
            f"ROLE_761K_MISMATCH({label}, pair): {r761_pair!r}",
        )
        # Role-associated 6,096 vs 6,071 cross-pair checks
        c60_hits = re.findall(r"\b6,0[0-9]{2}\b", txt_norm)
        need(
            cross_pairs_s in c60_hits and cross_gt_s in c60_hits and all(h in {cross_pairs_s, cross_gt_s} for h in c60_hits),
            f"BAD_CROSS_PAIR_COUNT({label}): {c60_hits!r}",
        )
        c60_total_role = re.findall(r"(?:48\s*(?:\\times|×|x)\s*127\s*=[^0-9]*|all\s+)\b(6,0[0-9]{2})\b", txt_ws)
        need(
            len(c60_total_role) >= 2 and all(h == cross_pairs_s for h in c60_total_role),
            f"ROLE_CROSS_PAIR_MISMATCH({label}, total): {c60_total_role!r}",
        )
        c60_gt_role = re.findall(r"(?:remaining|count of|and)\s+\b(6,0[0-9]{2})\b", txt_ws)
        need(
            len(c60_gt_role) >= 2 and all(h == cross_gt_s for h in c60_gt_role),
            f"ROLE_CROSS_PAIR_MISMATCH({label}, gt_T): {c60_gt_role!r}",
        )
        # Explicit priority non-claim check
        need("do claim priority" not in low, f"PRIORITY_QUALIFICATION_MISMATCH({label})")
        # Mod-7 congruence 48 ≡ 6 (mod 7)
        mod7_hits = re.findall(r"\b48\s*(?:\\equiv|≡)\s*([0-9]+)", txt_ws)
        need(
            len(mod7_hits) >= 2 and all(int(x) == 6 for x in mod7_hits),
            f"MOD7_CONGRUENCE_PROSE_MISMATCH({label}): {mod7_hits!r}",
        )
        card_a_hits = re.findall(r"\|A\|\s*=\s*([0-9]+)(?![0-9]|\s*∑)", txt_ws)
        card_b_hits = re.findall(r"\|B\|\s*=\s*([0-9]+)(?![0-9])", txt_ws)
        need(
            len(card_a_hits) >= 2 and all(int(x) == rep_a["comp_A"] for x in card_a_hits),
            f"CARD_A_PROSE_MISMATCH({label}): {card_a_hits!r}",
        )
        need(
            len(card_b_hits) >= 2 and all(int(x) == rep_a["comp_B"] for x in card_b_hits),
            f"CARD_B_PROSE_MISMATCH({label}): {card_b_hits!r}",
        )

    # Joint headline rational=decimal equalities, priority qualification, COPT gap prose,
    # uncompressed MPS size, and Sol 1 =obj= offset exponent across README, TeX, and PDF
    readme_ws = re.sub(r"\s+", " ", readme.replace("`", ""))
    tex_ws = re.sub(r"\s+", " ", tex.replace("\\%", "%"))
    pdf_flat = " ".join(pdf_nonempty)
    pdf_ws = pdf_flat

    need(
        r"\frac{13980156859}{10000000} = 1398.0156859" in readme_ws
        and "13980156859/10000000 = 1398.0156859" in readme_ws,
        "HEADLINE_OPT_EQ_MISMATCH(README.md)",
    )
    need(
        r"\frac{13980156859}{10000000} = 1398.0156859" in tex_ws
        and "13980156859/10000000 = 1398.0156859" in tex_ws
        and tex_ws.count("13980156859 / 10000000 = 1398.0156859") == 2,
        "HEADLINE_OPT_EQ_MISMATCH(paper/main.tex)",
    )
    pdfkit_headline = "OPT(neos-3634244-kauru) = 13980156859 10000000 = 1398.0156859" in pdf_ws
    poppler_headline = any(
        pdf_nonempty[i] == "13980156859"
        and pdf_nonempty[i + 1] == "OPT(neos-3634244-kauru) = = 1398.0156859"
        and pdf_nonempty[i + 2] == "10000000"
        for i in range(len(pdf_nonempty) - 2)
    )
    need(
        (pdfkit_headline or poppler_headline)
        and pdf_ws.count("13980156859/10000000 = 1398.0156859") == 3,
        "HEADLINE_OPT_EQ_MISMATCH(paper/main.pdf)",
    )
    need(
        "We therefore do not claim priority over BermudaScope" in readme_ws,
        "PRIORITY_QUALIFICATION_MISMATCH(README.md)",
    )
    need(
        r"We do \emph{not} claim priority over BermudaScope" in tex_ws,
        "PRIORITY_QUALIFICATION_MISMATCH(paper/main.tex)",
    )
    need(
        "We do not claim priority over BermudaScope" in pdf_ws,
        "PRIORITY_QUALIFICATION_MISMATCH(paper/main.pdf)",
    )
    need(
        "closing the 82.90% COPT 10-hour optimality gap" in readme_ws,
        "COPT_GAP_PROSE_MISMATCH(README.md)",
    )
    need(
        "closing the 82.90% optimality gap" in tex_ws and "leaving an 82.90% gap" in tex_ws,
        "COPT_GAP_PROSE_MISMATCH(paper/main.tex)",
    )
    need(
        "closing the 82.90% optimality gap" in pdf_ws and "leaving an 82.90% gap" in pdf_ws,
        "COPT_GAP_PROSE_MISMATCH(paper/main.pdf)",
    )
    need(
        "114,099,550 uncompressed bytes, 3,819,785 lines" in tex_ws
        and "114,099,550 uncompressed bytes, 3,819,785 lines" in pdf_ws,
        "MPS_SIZE_PROSE_MISMATCH",
    )
    need(
        "offset 1.07722008e-13" in readme_ws
        and r"1.07722008 \times 10^{-13}" in tex_ws
        and "1.07722008 x 10-13" in pdf_ws,
        "SOL1_OFFSET_PROSE_MISMATCH",
    )
    need(
        "761,451 rows and 4,376 columns" in tex_ws and "761,451 rows and 4,376 columns" in pdf_ws,
        "ROLE_761K_MISMATCH(total_plus_obj)",
    )

    need(f"10^{cm['quad_0123_den_pow10']}" in readme, "README_CM_DEN_EXP_MISSING")
    need(f"10^{{{cm['quad_0123_den_pow10']}}}" in tex, "TEX_CM_DEN_EXP_MISSING")
    need("about 4 s on Apple M4 Max" in readme, "README_RUNTIME_WORDING_MISSING")
    need("about 4\\,s on Apple M4 Max" in tex, "TEX_RUNTIME_WORDING_MISSING")
    need("December 31, 2026" in tex and "December 31, 2026" in pdf, "RELEASE_DATE_PROSE_MISMATCH")
    presolve_comma_s = f"{hb['observed_presolve_time_s']:,.2f}"
    need(presolve_comma_s in tex or str(hb["observed_presolve_time_s"]) in tex, "TEX_HIGHS_PRESOLVE_TIME_MISSING")

    # Exact heading, header, row-by-row, and column-by-column README table parity
    md_tables = _parse_md_tables(readme)
    need(len(md_tables) == 2, f"EXPECTED_2_README_TABLES: got {len(md_tables)}")
    need(
        md_tables[0][0] == "## Benchmark Comparison (`data/results.tsv`)",
        f"README_RESULTS_HEADING_MISMATCH: {md_tables[0][0]!r}",
    )
    need(
        md_tables[1][0] == "## Official Solutions & Tolerance Audit (`data/solutions.tsv`)",
        f"README_SOL_HEADING_MISMATCH: {md_tables[1][0]!r}",
    )
    need(
        md_tables[0][1] == ["Method", "Budget / Hardware", "Lower Bound (Dual)", "Upper Bound (Primal)", "Gap", "Verification Grade"],
        f"README_RESULTS_HEADER_MISMATCH: {md_tables[0][1]!r}",
    )
    need(
        md_tables[1][1] == [
            "Source", "Exact Objective", "Decimal Objective", "Non-Binary Vars",
            "Max Int Viol", "Max Row Viol", "Rounded Diameter", "Classification",
        ],
        f"README_SOL_HEADER_MISMATCH: {md_tables[1][1]!r}",
    )
    md_res_rows = [[_strip_md(c) for c in r] for r in md_tables[0][2]]
    md_sol_rows = [[_strip_md(c) for c in r] for r in md_tables[1][2]]
    expected_md_res_rows = [
        [
            "Raw HiGHS 1.16.1 (4 threads, this work)",
            "1800s nominal (1889.8s presolve), 4t Apple M4 Max",
            res_rows[0][2],
            res_rows[0][3],
            res_rows[0][4],
            "Numerical MIP baseline (`data/highs_baseline.log`, 0 nodes, 0 LP iters)",
        ],
        [
            "COPT (Huang et al. 2026)",
            "10 hours (36,000 s, 136,667 nodes)",
            res_rows[1][2],
            res_rows[1][3],
            res_rows[1][4],
            "Published MIP (`arXiv:2611.38194` Table 6 + LLM4MIP `result.json`)",
        ],
        [
            "LLM4MIP (Huang et al. 2026)",
            "568.3s / 700k nodes; 5M-set memory guard",
            res_rows[2][2],
            res_rows[2][3],
            res_rows[2][4],
            "Published search (no global LB)",
        ],
        [
            "Component cut (`d < 1200`)",
            "`< 0.1s` CPU",
            res_rows[3][2],
            res_rows[3][3],
            res_rows[3][4],
            f"Exact rational (`{rep_a['crossing_edges'][0][3]}`)",
        ],
        [
            "This work (Mod-7 + Lean 4.36.0)",
            "about 4 s on Apple M4 Max (C++) / 4-pass, 3-kernel Lean 4",
            res_rows[4][2],
            res_rows[4][3],
            res_rows[4][4],
            "Exact-Q (C++/GMP + Python) + 4-pass, 3-kernel Lean 4",
        ],
    ]
    need(len(md_res_rows) == 5, f"EXPECTED_5_README_RESULTS_ROWS: got {len(md_res_rows)}")
    for idx, (md_r, exp_r) in enumerate(zip(md_res_rows, expected_md_res_rows)):
        need(len(md_r) == 6, f"README_RESULTS_COL_COUNT(row={idx})")
        need(md_r[0] == exp_r[0], f"README_RESULTS_METHOD_MISMATCH(row={idx}): {md_r[0]!r} != {exp_r[0]!r}")
        need(md_r[1] == exp_r[1], f"README_RESULTS_BUDGET_MISMATCH(row={idx}): {md_r[1]!r} != {exp_r[1]!r}")
        need(md_r[2] == exp_r[2], f"README_RESULTS_LB_MISMATCH(row={idx}): {md_r[2]!r} != {exp_r[2]!r}")
        need(md_r[3] == exp_r[3], f"README_RESULTS_UB_MISMATCH(row={idx}): {md_r[3]!r} != {exp_r[3]!r}")
        need(md_r[4] == exp_r[4], f"README_RESULTS_GAP_MISMATCH(row={idx}): {md_r[4]!r} != {exp_r[4]!r}")
        need(md_r[5] == exp_r[5], f"README_RESULTS_GRADE_MISMATCH(row={idx}): {md_r[5]!r} != {exp_r[5]!r}")

    sol2_int_short = _fmt_sci3(rep_a["sol2_max_int_viol"])
    sol2_row_short = _fmt_sci3(rep_a["sol2_max_row_viol"])
    expected_md_sol_rows = [
        ["Official MIPLIB Sol 1", sol_rows[0][1], sol_rows[0][2], "0", "0", "0", sol_rows[0][6], "Exact global optimum"],
        ["Official MIPLIB Sol 2", sol_rows[1][1], sol_rows[1][2], "6", sol2_int_short, sol2_row_short, sol_rows[1][6], "Tolerance artifact"],
        ["BermudaScope v38 (abs. `1e-6` formula)", sol_rows[2][1], sol_rows[2][2], "NA", "1e-6 each end", "1e-6", "NA", "Explicit `T*(1 - 2e-6) - 1e-6`"],
    ]
    need(len(md_sol_rows) == 3, f"EXPECTED_3_README_SOL_ROWS: got {len(md_sol_rows)}")
    for idx, (md_r, exp_r) in enumerate(zip(md_sol_rows, expected_md_sol_rows)):
        need(len(md_r) == 8, f"README_SOL_COL_COUNT(row={idx})")
        need(md_r == exp_r, f"README_SOL_ROW_MISMATCH(row={idx}): {md_r!r} != {exp_r!r}")

    # README active vertex sets check
    need("{11, 56, 60, 61, 62, 63}" in readme and "{16, 18, 20, 24, 36, 37, 40, 42}" in readme, "README_ACTIVE_SETS_MISMATCH")

    # Exact caption, header, row-by-row, and column-by-column paper/main.tex table parity
    tex_captions = _parse_tex_table_captions(tex)
    need(len(tex_captions) == 2, f"EXPECTED_2_TEX_TABLE_CAPTIONS: got {len(tex_captions)}")
    need(
        tex_captions[0] == r"Exact-$\mathbb{Q}$ audit of official MIPLIB solutions and explicit absolute-$10^{-6}$ slack formula.",
        f"TEX_TABLE1_CAPTION_MISMATCH: {tex_captions[0]!r}",
    )
    need(
        tex_captions[1] == r"Global bound comparison on \texttt{neos-3634244-kauru}.",
        f"TEX_TABLE2_CAPTION_MISMATCH: {tex_captions[1]!r}",
    )
    tex_tables = _parse_tex_tables(tex)
    need(len(tex_tables) == 2, f"EXPECTED_2_TEX_TABLES: got {len(tex_tables)}")
    need(
        tex_tables[0][0] == ["Source", "Objective (decimal)", "Non-bin.", "Max int.\\ viol.", "Max row viol.", "Classification"],
        f"TEX_SOL_HEADER_MISMATCH: {tex_tables[0][0]!r}",
    )
    need(
        tex_tables[1][0] == ["Method", "Budget", "Lower Bound", "Upper Bound", "Gap", "Verification"],
        f"TEX_RESULTS_HEADER_MISMATCH: {tex_tables[1][0]!r}",
    )
    tex_sol_rows = tex_tables[0][1:]
    tex_res_rows = tex_tables[1][1:]
    need(len(tex_sol_rows) == 3, f"EXPECTED_3_TEX_SOL_ROWS: got {len(tex_sol_rows)}")
    sol2_int_tex = _fmt_tex_sci3(rep_a["sol2_max_int_viol"])
    sol2_row_tex = _fmt_tex_sci3(rep_a["sol2_max_row_viol"])
    expected_tex_sol = [
        ["Official Sol 1", sol_rows[0][2], "0", "0", "0", "Exact global optimum"],
        ["Official Sol 2", sol_rows[1][2], "6", sol2_int_tex, sol2_row_tex, "Tolerance artifact"],
        ["BermudaScope v38", sol_rows[2][2], "---", "10^{-6} / end", "10^{-6}", "Abs.\\ 10^{-6} formula"],
    ]
    for idx, (tr, exp_r) in enumerate(zip(tex_sol_rows, expected_tex_sol)):
        need(len(tr) == 6, f"TEX_SOL_COL_COUNT(row={idx})")
        need(tr == exp_r, f"TEX_SOL_ROW_MISMATCH(row={idx}): {tr!r} != {exp_r!r}")

    expected_tex_res = [
        ["Raw HiGHS 1.16.1 (4t)", "1800s (1889.8s)", res_rows[0][2], res_rows[0][3], res_rows[0][4], "Numerical MIP"],
        ["COPT", "10h (published)", res_rows[1][2], res_rows[1][3], res_rows[1][4], "Published MIP"],
        ["LLM4MIP", "568.3s / 5M-set memory guard", res_rows[2][2], res_rows[2][3], res_rows[2][4], "Published search"],
        ["Component cut (d < 1200)", "<0.1s CPU", res_rows[3][2], res_rows[3][3], res_rows[3][4], "Exact Q"],
        ["This work", "about 4s / Lean 4", res_rows[4][2], res_rows[4][3], res_rows[4][4], "Exact-Q + Lean"],
    ]
    need(len(tex_res_rows) == 5, f"EXPECTED_5_TEX_RESULTS_ROWS: got {len(tex_res_rows)}")
    for idx, (tr, exp_r) in enumerate(zip(tex_res_rows, expected_tex_res)):
        need(len(tr) == 6, f"TEX_RESULTS_COL_COUNT(row={idx})")
        need(tr[0] == exp_r[0], f"TEX_RESULTS_METHOD_MISMATCH(row={idx}): {tr[0]!r} != {exp_r[0]!r}")
        need(tr[1] == exp_r[1], f"TEX_RESULTS_BUDGET_MISMATCH(row={idx}): {tr[1]!r} != {exp_r[1]!r}")
        need(tr[2] == exp_r[2], f"TEX_RESULTS_LB_MISMATCH(row={idx}): {tr[2]!r} != {exp_r[2]!r}")
        need(tr[3] == exp_r[3], f"TEX_RESULTS_UB_MISMATCH(row={idx}): {tr[3]!r} != {exp_r[3]!r}")
        need(tr[4] == exp_r[4], f"TEX_RESULTS_GAP_MISMATCH(row={idx}): {tr[4]!r} != {exp_r[4]!r}")
        need(tr[5] == exp_r[5], f"TEX_RESULTS_GRADE_MISMATCH(row={idx}): {tr[5]!r} != {exp_r[5]!r}")

    # TeX active sets, cluster 10, and Lemma 3 crossing 7-clique definitions
    m_act_a = re.search(r"A_\{\\mathrm\{act\}\}\s*=\s*\\\{([^}]+)\\\}", tex)
    m_act_b = re.search(r"B_\{\\mathrm\{act\}\}\s*=\s*\\\{([^}]+)\\\}", tex)
    need(m_act_a is not None and _parse_int_set(m_act_a.group(1)) == rep_a["active_A"], "TEX_ACTIVE_A_MISMATCH")
    need(m_act_b is not None and _parse_int_set(m_act_b.group(1)) == rep_a["active_B"], "TEX_ACTIVE_B_MISMATCH")
    need(r"\{11, 18, 56, 60, 61, 62, 63\}" in tex, "TEX_CLUSTER10_MISMATCH")

    tex_cliques = []
    tex_clique_a_sizes = []
    act_a_set = set(rep_a["active_A"])
    act_b_set = set(rep_a["active_B"])
    for idx_k in (1, 2, 3):
        pat = (
            rf"K_{idx_k}\s*&=\s*\\\{{([^}}]+)\\\}}\s*\\cup\s*\\\{{([^}}]+)\\\}}"
            rf"\s*&&\\bigl\(\|K_{idx_k}\s*\\cap\s*A\|\s*=\s*([0-9]+)\\bigr\)"
        )
        matches = re.findall(pat, tex)
        need(len(matches) == 1, f"TEX_CLIQUE_MISSING_OR_DUP(K_{idx_k}): count={len(matches)}")
        part_a = _parse_int_set(matches[0][0])
        part_b = _parse_int_set(matches[0][1])
        decl_sz = int(matches[0][2])
        need(set(part_a) <= act_a_set and set(part_b) <= act_b_set, f"TEX_CLIQUE_MISMATCH(K_{idx_k}): invalid partition")
        need(len(part_a) == decl_sz and len(part_a) + len(part_b) == 7, f"TEX_CLIQUE_MISMATCH(K_{idx_k}): bad size")
        tex_cliques.append(sorted(part_a + part_b))
        tex_clique_a_sizes.append(decl_sz)
    need(sorted(tex_cliques) == rep_a["crossing_7cliques"], f"TEX_CLIQUE_MISMATCH: {sorted(tex_cliques)} != {rep_a['crossing_7cliques']}")
    need(tex_clique_a_sizes == [5, 3, 2] and sorted(tex_clique_a_sizes) == rep_a["crossing_7cliques_A_sizes"], "TEX_CLIQUE_A_SIZES_MISMATCH")

    # 6. Exact PDF table headers, consecutive rows, row counts, non-tabular boundaries, and Lemma 3 cliques+A-counts
    need("1054" in pdf_flat, "PDF_CM_DEN_EXP_MISSING")
    need(presolve_comma_s in pdf_flat or str(hb["observed_presolve_time_s"]) in pdf_flat, "PDF_HIGHS_PRESOLVE_TIME_MISSING")
    need("about 4 s on Apple M4 Max" in pdf_flat, "PDF_RUNTIME_WORDING_MISSING")

    def _find_unique_line_idx(prefix: str, label: str) -> int:
        hits = [i for i, ln in enumerate(pdf_nonempty) if ln.startswith(prefix)]
        need(len(hits) == 1, f"{label}_COUNT_MISMATCH: {hits!r}")
        return hits[0]

    # Normalized non-tabular TeX prose (full-line matching to reject fabricated extra rows appended to PDF tables)
    tex_nontab = re.sub(r"\\begin\{tabular\}.*?\\end\{tabular\}", " ", tex, flags=re.DOTALL)
    tex_nontab = re.sub(r"\\(?:cite|label|ref)\{[^}]*\}", " ", tex_nontab)
    tex_nontab = tex_nontab.replace(r"\times", "x").replace(r"\cdot", "").replace(r"\approx", "").replace(r"\bmod", " mod ")
    tex_nontab = re.sub(r"\\[A-Za-z]+", " ", tex_nontab)
    tex_nontab_alnum = re.sub(r"[^a-z0-9]+", "", tex_nontab.lower())

    expected_t1_caption = "Table 1: Exact-Q audit of official MIPLIB solutions and explicit absolute-10-6 slack formula."
    expected_t2_caption = "Table 2: Global bound comparison on neos-3634244-kauru."

    def _check_post_table_boundary(next_idx: int, label: str, allow_t2_caption: bool = False) -> None:
        need(next_idx < len(pdf_nonempty), f"{label}_EXTRA_ROW_OR_BAD_BOUNDARY: EOF")
        nxt = pdf_nonempty[next_idx]
        if allow_t2_caption and nxt == expected_t2_caption:
            return
        # Strip numeric citation brackets [1, 2] and optional leading section number before full-line prose match
        nxt_clean = re.sub(r"\[[0-9,\s]+\]", " ", nxt)
        nxt_clean = re.sub(r"^[0-9]+\s+(?=[A-Z])", "", nxt_clean)
        alnum = re.sub(r"[^a-z0-9]+", "", nxt_clean.lower())
        need(len(alnum) >= 12 and alnum in tex_nontab_alnum, f"{label}_EXTRA_ROW_OR_BAD_BOUNDARY: {nxt!r}")

    t1_idx = _find_unique_line_idx("Table 1:", "PDF_TABLE1")
    need(
        pdf_nonempty[t1_idx] == expected_t1_caption,
        f"PDF_TABLE1_CAPTION_MISMATCH: got {pdf_nonempty[t1_idx]!r}",
    )
    t1_hdr_pat = r"^Source\s+Objective \(decimal\)\s+Non-bin\.\s+Max int\.\s+viol\.\s+Max row viol\.\s+Classification$"
    need(
        t1_idx + 4 < len(pdf_nonempty) and re.match(t1_hdr_pat, pdf_nonempty[t1_idx + 1]) is not None,
        f"PDF_TABLE1_HEADER_MISMATCH: {pdf_nonempty[t1_idx + 1:t1_idx + 3]!r}",
    )
    t1_expected_patterns = [
        r"^Official Sol 1\s+1398\.0156859\s+0\s+0\s+0\s+Exact global optimum$",
        r"^Official Sol 2\s+1398\.014670518538\s+6\s+7\.263\s*x\s*10-7\s+3\.333\s*x\s*10-9\s+Tolerance artifact$",
        r"^BermudaScope v38\s+1398\.0128888686282\s+---\s+10-6\s*/\s*end\s+10-6\s+Abs\.\s*10-6 formula$",
    ]
    for ridx, pat in enumerate(t1_expected_patterns):
        line_i = t1_idx + 2 + ridx
        need(
            re.match(pat, pdf_nonempty[line_i]) is not None,
            f"PDF_TABLE1_ROW_MISMATCH(row={ridx}): got {pdf_nonempty[line_i]!r}",
        )
    _check_post_table_boundary(t1_idx + 5, "PDF_TABLE1", allow_t2_caption=True)

    t2_idx = _find_unique_line_idx("Table 2:", "PDF_TABLE2")
    need(
        pdf_nonempty[t2_idx] == expected_t2_caption,
        f"PDF_TABLE2_CAPTION_MISMATCH: got {pdf_nonempty[t2_idx]!r}",
    )
    t2_hdr_pat = r"^Method\s+Budget\s+Lower Bound\s+Upper Bound\s+Gap\s+Verification$"
    need(
        t2_idx + 6 < len(pdf_nonempty) and re.match(t2_hdr_pat, pdf_nonempty[t2_idx + 1]) is not None,
        f"PDF_TABLE2_HEADER_MISMATCH: {pdf_nonempty[t2_idx + 1:t2_idx + 3]!r}",
    )
    t2_expected_patterns = [
        r"^Raw HiGHS 1\.16\.1 \(4t\)\s+1800\s*s \(1889\.8\s*s\)\s+-inf\s+inf\s+inf\s+Numerical MIP$",
        r"^COPT \[3, 4\]\s+10\s*h \(published\)\s+239\.0446\s+1398\.0157\s+82\.90%\s+Published MIP$",
        r"^LLM4MIP \[3, 4\]\s+568\.3\s*s / 5M-set memory guard\s+none\s+1398\.0156859\s+open\s+Published search$",
        rf"^Component cut \(d < 1200\)\s+<\s*0\.1\s*s CPU\s+{re.escape(min_cross_dec)}\s+1398\.0156859\s+8\.87%\s+Exact Q$",
        r"^This work\s+about 4\s*s / Lean 4\s+1398\.0156859\s+1398\.0156859\s+0\.00%\s+Exact-Q \+ Lean$",
    ]
    for ridx, pat in enumerate(t2_expected_patterns):
        line_i = t2_idx + 2 + ridx
        need(
            re.match(pat, pdf_nonempty[line_i]) is not None,
            f"PDF_TABLE2_ROW_MISMATCH(row={ridx}): got {pdf_nonempty[line_i]!r}",
        )
    _check_post_table_boundary(t2_idx + 7, "PDF_TABLE2", allow_t2_caption=False)

    # Reject duplicated or stray table rows anywhere outside the exact 3+5 verified table rows
    verified_table_idxs = set(range(t1_idx + 1, t1_idx + 5)) | set(range(t2_idx + 1, t2_idx + 7))
    row_dup_prefix_re = re.compile(
        r"^(?:Official Sol [12]|BermudaScope v38\s+1398\.|Raw HiGHS 1\.16\.1 \(4t\)|"
        r"COPT \[3, 4\]|LLM4MIP \[3, 4\]|Component cut \(d < 1200\)|This work\s+about 4|"
        r"Source\s+Objective \(decimal\)|Method\s+Budget\s+)"
    )
    row_dup_suffix_re = re.compile(
        r"(?:Exact global optimum|Tolerance artifact|Abs\.\s*10-6 formula|"
        r"Numerical MIP|Published MIP|Published search|Exact Q|Exact-Q \+ Lean)$"
    )
    for i, ln in enumerate(pdf_nonempty):
        if i in verified_table_idxs:
            continue
        need(row_dup_prefix_re.match(ln) is None, f"PDF_DUPLICATE_OR_STRAY_TABLE_ROW: {ln!r}")
        need(row_dup_suffix_re.search(ln) is None, f"PDF_DUPLICATE_OR_STRAY_TABLE_ROW: {ln!r}")

    # PDF Lemma 3 crossing 7-cliques (K1, K2, K3) exact set match AND displayed A-counts (5, 3, 2)
    # Supports both macOS PDFKit inline parentheses and Poppler -layout multiline enlarged delimiters.
    pdf_cliques = []
    pdf_clique_a_sizes = []
    for idx_k in (1, 2, 3):
        k_matches = re.findall(rf"K{idx_k}\s*=\s*\{{([^}}]+)\}}\s*U\s*\{{([^}}]+)\}}", pdf_flat)
        need(len(k_matches) == 1, f"PDF_CLIQUE_MISSING_OR_DUP(K{idx_k}): count={len(k_matches)}")
        pa = _parse_int_set(k_matches[0][0])
        pb = _parse_int_set(k_matches[0][1])
        need(set(pa) <= act_a_set and set(pb) <= act_b_set and len(pa) + len(pb) == 7, f"PDF_CLIQUE_MISMATCH(K{idx_k})")
        total_ac_mentions = len(re.findall(rf"\|K{idx_k}\s*cap\s*A\|", pdf_flat))
        need(total_ac_mentions == 1, f"PDF_CLIQUE_ACOUNT_MISSING_OR_DUP(K{idx_k}): mentions={total_ac_mentions}")
        ac_paren = re.findall(rf"\(\s*\|K{idx_k}\s*cap\s*A\|\s*=\s*([^)]+)\)", pdf_flat)
        ac_poppler = []
        poppler_ac_re = re.compile(
            rf"^K{idx_k}\s*=\s*\{{[^}}]+\}}\s*U\s*\{{[^}}]+\}}\s+\|K{idx_k}\s*cap\s*A\|\s*=\s*([^,.;)]+?)\s*[,.;]?$"
        )
        for j in range(1, len(pdf_nonempty)):
            if pdf_nonempty[j - 1] == "( )":
                m_pop = poppler_ac_re.match(pdf_nonempty[j])
                if m_pop is not None:
                    ac_poppler.append(m_pop.group(1))
        ac_matches = ac_paren if ac_paren else ac_poppler
        need(
            len(ac_matches) == 1 and not (ac_paren and ac_poppler),
            f"PDF_CLIQUE_ACOUNT_MISSING_OR_DUP(K{idx_k}): {ac_matches!r}",
        )
        raw_ac = ac_matches[0].strip()
        need(re.fullmatch(r"[0-9]+", raw_ac) is not None, f"PDF_CLIQUE_ACOUNT_INVALID(K{idx_k}): {raw_ac!r}")
        decl_ac = int(raw_ac)
        need(decl_ac == len(pa), f"PDF_CLIQUE_ACOUNT_MISMATCH(K{idx_k}): got {decl_ac} expected {len(pa)}")
        pdf_cliques.append(sorted(pa + pb))
        pdf_clique_a_sizes.append(decl_ac)
    need(sorted(pdf_cliques) == rep_a["crossing_7cliques"], f"PDF_CLIQUE_MISMATCH: {sorted(pdf_cliques)} != {rep_a['crossing_7cliques']}")
    need(pdf_clique_a_sizes == [5, 3, 2] and sorted(pdf_clique_a_sizes) == rep_a["crossing_7cliques_A_sizes"], "PDF_CLIQUE_A_SIZES_MISMATCH")

    tamper_scope = "tamper_std+tamper_opt receipts (mode+counts)" if require_tamper_receipts else "tamper constants"
    print(
        f"PASS parity (mode={mode}, {len(reps)} verifiers x 67 typed keys, "
        f"8/8 CM fields, 22/22 HiGHS fields+full Solving report log, {tamper_scope}, "
        f"3/3 upstream hashes+URLs, 25/25 crossing edges, 3/3 solutions, 5/5 baselines, "
        f"README table headings+headers+rows, TeX table captions+headers+rows, "
        f"PDF table captions+headers+consecutive rows+post-table boundaries, "
        f"TeX+PDF Lemma 3 cliques+A-counts, and selected prose consistency tests)"
    )


def main() -> None:
    need(len(sys.argv) >= 2, "USAGE: guard.py <inventory|kernels|list-export-roots|export|parity> ...")
    cmd = sys.argv[1]
    if cmd == "inventory":
        need(len(sys.argv) == 3, "USAGE: guard.py inventory <root>")
        check_inventory(Path(sys.argv[2]))
    elif cmd == "kernels":
        need(len(sys.argv) == 3, "USAGE: guard.py kernels <root>")
        check_kernels(Path(sys.argv[2]))
    elif cmd == "list-export-roots":
        need(len(sys.argv) == 4, "USAGE: guard.py list-export-roots <root> <build_lean_dir>")
        list_export_roots(Path(sys.argv[2]), Path(sys.argv[3]))
    elif cmd == "export":
        need(len(sys.argv) == 4, "USAGE: guard.py export <root> <build_lean_dir>")
        check_export(Path(sys.argv[2]), Path(sys.argv[3]))
    elif cmd == "parity":
        need(len(sys.argv) in (5, 6), "USAGE: guard.py parity <root> <out_dir> <mode> [--require-tamper-receipts]")
        req_tamper = False
        if len(sys.argv) == 6:
            need(sys.argv[5] == "--require-tamper-receipts", f"UNKNOWN_PARITY_FLAG: {sys.argv[5]}")
            req_tamper = True
        check_parity(Path(sys.argv[2]), Path(sys.argv[3]), sys.argv[4], require_tamper_receipts=req_tamper)
    else:
        raise GuardError(f"UNKNOWN_COMMAND: {cmd}")


if __name__ == "__main__":
    try:
        main()
    except GuardError as exc:
        print(f"GUARD FAIL: {exc}", file=sys.stderr)
        sys.exit(1)
