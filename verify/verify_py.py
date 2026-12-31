#!/usr/bin/env python3
"""Independent solver-free exact-Q verifier (Verifier B, pure Python stdlib).

Zero external dependencies, zero ast.Assert statements, strict fail-closed
single-read SHA-256 pinning, strict LF-only printable-ASCII MPS/SOL grammar
identical to Verifier A, exact rational verification of all 761,450 rows,
mod-7 crossing-clique obstruction (dual 14-vertex + 175-vertex enumeration),
Official Sol 1 and Sol 2 audits, and full WTree AST routing evaluation
against lean/KauruData.lean.
"""

import argparse
import collections
import hashlib
import itertools
import json
import math
import re
import sys
import time
import zlib
from fractions import Fraction


PINNED_SHA256 = {
    "neos-3634244-kauru.mps.gz": "e805d533f2216a6ba683e186b730c517cbd22425f730077d51269ca9c03ad87f",
    "neos-3634244-kauru.sol1.gz": "8131b40e68d59418025088becf21b24326a0d12f8ed9a8f482ee92515ff85589",
    "neos-3634244-kauru.sol2.gz": "e161345eb7022159c2a8bda2ce70b8dd34d6856016d1a51281fcae3d0b2938a4",
}

NUM_RE = re.compile(
    r"^[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE]([+-]?[0-9]+))?$"
)
MAX_NUM_TOKEN_LEN = 256
MAX_EXPONENT_MAG = 100000
ALLOWED_SECTIONS = {"NAME", "ROWS", "COLUMNS", "RHS", "BOUNDS", "ENDATA"}
SECTION_ORDER = ["NAME", "ROWS", "COLUMNS", "RHS", "BOUNDS", "ENDATA"]
ALLOWED_SENSES = {"N", "E", "L", "G"}
ALLOWED_BOUNDS = {"UP", "LO", "FX", "FR", "MI", "PL", "BV", "LI", "UI"}
T_OPT = Fraction(13980156859, 10000000)
SCALE = 1000000000


class VerificationError(RuntimeError):
    pass


def need(cond, msg):
    if not cond:
        raise VerificationError(msg)


def fmt_fraction_safe(q):
    if q == 0:
        return "0"
    num = q.numerator
    den = q.denominator
    if num.bit_length() <= 12000 and den.bit_length() <= 12000:
        return f"{num}/{den}" if den != 1 else str(num)
    sign = "-" if num < 0 else ""
    an = abs(num)
    nb = an.bit_length()
    db = den.bit_length()
    k = 64
    n_top = (an >> (nb - k)) if nb > k else (an << (k - nb))
    d_top = (den >> (db - k)) if db > k else (den << (k - db))
    log10_val = math.log10(n_top / d_top) + (nb - db) * math.log10(2.0)
    exp10 = math.floor(log10_val)
    mant = 10.0 ** (log10_val - exp10)
    return f"~{sign}{mant:.6f}e{exp10:+d}"


HEX64_RE = re.compile(r"^[0-9a-f]{64}$")


def load_pins(pins_path):
    if pins_path is None:
        return dict(PINNED_SHA256)
    need(pins_path != "", "EMPTY_PINS_PATH")
    try:
        with open(pins_path, "rb") as f:
            raw = f.read()
    except OSError as exc:
        raise VerificationError(f"CANNOT_OPEN_PINS: {pins_path}: {exc}") from exc
    need(len(raw) > 0, "BAD_PINS_HEADER")
    need(b"\r" not in raw, "BAD_PINS_CR")
    for b in raw:
        need(b in (0x09, 0x0A) or (0x20 <= b <= 0x7E), f"BAD_PINS_CHAR: 0x{b:02x}")
    text = raw.decode("ascii")
    lines = text.split("\n")[:-1] if text.endswith("\n") else text.split("\n")
    need(len(lines) >= 2 and lines[0] == "file\tsha256\turl", "BAD_PINS_HEADER")
    pins = {}
    for ln in lines[1:]:
        need(ln != "", "BAD_PINS_ROW")
        parts = ln.split("\t")
        need(len(parts) == 3, f"BAD_PINS_ROW: {ln!r}")
        fname, digest, url = parts
        need(fname != "" and " " not in fname, f"BAD_PINS_ROW: {ln!r}")
        need(url != "" and " " not in url, f"BAD_PINS_URL: {url!r}")
        need(HEX64_RE.match(digest) is not None, f"BAD_PINS_SHA256: {fname}")
        need(fname not in pins, f"DUPLICATE_PINS_FILE: {fname}")
        pins[fname] = digest
    need(set(pins.keys()) == set(PINNED_SHA256.keys()), "INCOMPLETE_OR_EXTRA_PINS_FILES")
    return pins


def read_and_gunzip_strict(path, expected_sha, allow_unpinned, label):
    with open(path, "rb") as f:
        raw = f.read()
    actual_sha = hashlib.sha256(raw).hexdigest()
    unpinned = False
    if actual_sha != expected_sha:
        if not allow_unpinned:
            raise VerificationError(
                f"SHA256_MISMATCH({label}): got {actual_sha}, expected {expected_sha}"
            )
        unpinned = True
    try:
        dec = zlib.decompressobj(16 + zlib.MAX_WBITS)
        data = dec.decompress(raw)
        tail = dec.flush()
    except zlib.error as exc:
        raise VerificationError(f"GZIP_DECOMPRESS_ERROR({label}): {exc}") from exc
    data = data + tail
    need(dec.eof, f"GZIP_TRUNCATED({label})")
    need(len(dec.unused_data) == 0, f"GZIP_TRAILING_BYTES({label}): {len(dec.unused_data)} bytes")
    return data, actual_sha, unpinned


def validate_strict_ascii_lf(data, label, require_final_lf=True):
    need(len(data) > 0, f"EMPTY_FILE({label})")
    need(b"\r" not in data, f"CR_FORBIDDEN({label})")
    if require_final_lf:
        need(data.endswith(b"\n"), f"MISSING_FINAL_LF({label})")
    for idx, b in enumerate(data):
        if b != 0x0A and not (0x20 <= b <= 0x7E):
            raise VerificationError(f"NON_PRINTABLE_ASCII({label}): byte 0x{b:02x} at offset {idx}")
    text = data.decode("ascii")
    return text.split("\n")[:-1] if text.endswith("\n") else text.split("\n")


def parse_exact_fraction(tok, ctx):
    if not tok or len(tok) > MAX_NUM_TOKEN_LEN:
        raise VerificationError(f"INVALID_NUMERIC_LITERAL({ctx}): length {len(tok)}")
    m = NUM_RE.match(tok)
    if m is None:
        raise VerificationError(f"INVALID_NUMERIC_LITERAL({ctx}): {tok!r}")
    exp_s = m.group(1)
    if exp_s is not None:
        exp_val = abs(int(exp_s))
        if exp_val >= MAX_EXPONENT_MAG:
            raise VerificationError(f"INVALID_NUMERIC_LITERAL({ctx}): {tok!r}")
    return Fraction(tok)


def parse_mps_strict(lines):
    sec = None
    sec_idx = -1
    seen_sections = set()
    ended = False

    sense = {}
    row_order = []
    cols = collections.defaultdict(dict)
    col_order = []
    seen_cols = set()
    current_col = None
    in_int = False
    int_vars = set()
    col_int_state = {}

    rhs = {}
    rhs_name = None

    bounds = {}
    bnd_name = None
    model_name = None

    for lno, line in enumerate(lines, start=1):
        if line == "":
            raise VerificationError(f"BLANK_LINE_IN_MPS: line {lno}")
        if line[0] == "*":
            continue
        if ended:
            raise VerificationError(f"TRAILING_AFTER_ENDATA: line {lno}")
        if line[0] != " ":
            parts = line.split()
            need(len(parts) >= 1, f"EMPTY_HEADER: line {lno}")
            hdr = parts[0]
            if hdr not in ALLOWED_SECTIONS:
                raise VerificationError(f"DISALLOWED_SECTION: {hdr} at line {lno}")
            need(hdr not in seen_sections, f"DUPLICATE_SECTION: {hdr} at line {lno}")
            expected_idx = SECTION_ORDER.index(hdr)
            need(expected_idx == sec_idx + 1, f"OUT_OF_ORDER_SECTION: {hdr} at line {lno}")
            if sec == "COLUMNS":
                need(not in_int, f"UNCLOSED_INTORG_AT_END_OF_COLUMNS: line {lno}")
            sec = hdr
            sec_idx = expected_idx
            seen_sections.add(hdr)
            if hdr == "NAME":
                need(len(parts) == 2, f"BAD_NAME_LINE: line {lno}")
                model_name = parts[1]
            else:
                need(len(parts) == 1, f"EXTRA_TOKENS_ON_SECTION_HEADER: {hdr} at line {lno}")
            if hdr == "ENDATA":
                ended = True
            continue

        parts = line.split()
        need(len(parts) > 0, f"WHITESPACE_ONLY_LINE: line {lno}")

        if sec == "ROWS":
            need(len(parts) == 2, f"BAD_ROW_LINE: line {lno}")
            s, rname = parts
            need(s in ALLOWED_SENSES, f"INVALID_ROW_SENSE: {s!r} at line {lno}")
            need(rname not in sense, f"DUPLICATE_ROW: {rname!r} at line {lno}")
            sense[rname] = s
            row_order.append(rname)

        elif sec == "COLUMNS":
            if len(parts) == 3 and parts[1] == "'MARKER'":
                mval = parts[2]
                need(mval in ("'INTORG'", "'INTEND'"), f"UNKNOWN_MARKER: {mval!r} at line {lno}")
                if mval == "'INTORG'":
                    need(not in_int, f"NESTED_INTORG: line {lno}")
                    in_int = True
                else:
                    need(in_int, f"UNMATCHED_INTEND: line {lno}")
                    in_int = False
                current_col = None
                continue
            need(len(parts) in (3, 5), f"BAD_COLUMNS_LINE: line {lno}")
            cname = parts[0]
            if cname != current_col:
                need(cname not in seen_cols, f"NON_CONTIGUOUS_COLUMN: {cname!r} at line {lno}")
                seen_cols.add(cname)
                col_order.append(cname)
                current_col = cname
                col_int_state[cname] = in_int
                if in_int:
                    int_vars.add(cname)
            else:
                need(col_int_state[cname] == in_int, f"MIXED_MARKER_STATE_FOR_COLUMN: {cname!r} at line {lno}")
            for i in range(1, len(parts), 2):
                rname, val_s = parts[i], parts[i + 1]
                need(rname in sense, f"UNDECLARED_ROW_IN_COLUMNS: {rname!r} at line {lno}")
                need(rname not in cols[cname], f"DUPLICATE_COEFF: ({cname!r}, {rname!r}) at line {lno}")
                cols[cname][rname] = parse_exact_fraction(val_s, f"COLUMNS:{lno}")

        elif sec == "RHS":
            need(len(parts) in (3, 5), f"BAD_RHS_LINE: line {lno}")
            rlabel = parts[0]
            if rhs_name is None:
                rhs_name = rlabel
            else:
                need(rlabel == rhs_name, f"MULTIPLE_RHS_VECTORS: {rlabel!r} vs {rhs_name!r} at line {lno}")
            for i in range(1, len(parts), 2):
                rname, val_s = parts[i], parts[i + 1]
                need(rname in sense, f"UNDECLARED_ROW_IN_RHS: {rname!r} at line {lno}")
                need(sense[rname] != "N", f"RHS_ON_OBJECTIVE_ROW: {rname!r} at line {lno}")
                need(rname not in rhs, f"DUPLICATE_RHS: {rname!r} at line {lno}")
                rhs[rname] = parse_exact_fraction(val_s, f"RHS:{lno}")

        elif sec == "BOUNDS":
            need(len(parts) in (3, 4), f"BAD_BOUNDS_LINE: line {lno}")
            btype, blabel, cname = parts[0], parts[1], parts[2]
            need(btype in ALLOWED_BOUNDS, f"UNKNOWN_BOUND_TYPE: {btype!r} at line {lno}")
            if bnd_name is None:
                bnd_name = blabel
            else:
                need(blabel == bnd_name, f"MULTIPLE_BOUND_VECTORS: {blabel!r} vs {bnd_name!r} at line {lno}")
            need(cname in seen_cols, f"UNDECLARED_COL_IN_BOUNDS: {cname!r} at line {lno}")
            key = (btype, cname)
            need(key not in bounds, f"DUPLICATE_BOUND: {key!r} at line {lno}")
            if btype in ("FR", "MI", "PL", "BV"):
                need(len(parts) == 3, f"UNEXPECTED_BOUND_VAL: {btype} at line {lno}")
                bounds[key] = None
            else:
                need(len(parts) == 4, f"MISSING_BOUND_VAL: {btype} at line {lno}")
                bounds[key] = parse_exact_fraction(parts[3], f"BOUNDS:{lno}")
        else:
            raise VerificationError(f"DATA_OUTSIDE_SECTION: line {lno}")

    need(ended and seen_sections == ALLOWED_SECTIONS, "INCOMPLETE_MPS_SECTIONS")
    return {
        "model_name": model_name,
        "sense": sense,
        "row_order": row_order,
        "cols": cols,
        "col_order": col_order,
        "int_vars": int_vars,
        "rhs": rhs,
        "bounds": bounds,
    }


def parse_sol_strict(lines, valid_cols, label):
    vals = {}
    for lno, line in enumerate(lines, start=1):
        parts = line.split()
        if not parts:
            continue
        if parts[0].startswith("#"):
            continue
        if parts[0] == "=obj=":
            need(len(parts) == 2, f"BAD_SOL_LINE({label}): line {lno}")
            parse_exact_fraction(parts[1], f"{label}:{lno}")
            continue
        need(len(parts) == 2, f"BAD_SOL_LINE({label}): line {lno}")
        cname, val_s = parts
        need(cname in valid_cols, f"UNKNOWN_SOL_COL({label}): {cname!r} at line {lno}")
        need(cname not in vals, f"DUPLICATE_SOL_COL({label}): {cname!r} at line {lno}")
        vals[cname] = parse_exact_fraction(val_s, f"{label}:{lno}")
    return vals


def audit_solution(sol_vals, rows, sense, rhs, int_vars, vert, cl, D, label):
    max_row_viol = Fraction(0)
    max_viol_row = None
    tight_pair_rows = []
    for rname, s in sense.items():
        if s == "N":
            continue
        lhs = Fraction(0)
        for v, a in rows[rname]:
            xv = sol_vals.get(v, Fraction(0))
            if xv != 0:
                lhs += a * xv
        rv = rhs.get(rname, Fraction(0))
        if s == "E":
            viol = abs(lhs - rv)
        elif s == "L":
            viol = lhs - rv
        else:
            viol = rv - lhs
        if viol > max_row_viol:
            max_row_viol = viol
            max_viol_row = rname
        if s == "L" and viol == 0 and any(v == "C0001" for v, _ in rows[rname]):
            tight_pair_rows.append(rname)

    non_binary = []
    ones = 0
    clusters_rounded = collections.defaultdict(list)
    for v in int_vars:
        xv = sol_vals.get(v, Fraction(0))
        if xv == 1:
            ones += 1
            clusters_rounded[cl[v]].append(vert[v])
        elif xv == 0:
            pass
        else:
            need(0 <= xv <= 1, f"OUT_OF_BOUNDS_BINARY({label}): {v}={fmt_fraction_safe(xv)}")
            non_binary.append((v, xv))
            if xv > Fraction(1, 2):
                clusters_rounded[cl[v]].append(vert[v])

    max_int_viol = Fraction(0)
    for _, xv in non_binary:
        iv = min(xv, 1 - xv)
        if iv > max_int_viol:
            max_int_viol = iv

    c_sizes = sorted(len(clusters_rounded[c]) for c in range(25))
    rounded_diam = Fraction(0)
    if c_sizes == [7] * 25:
        for c in range(25):
            vs = clusters_rounded[c]
            for u, w in itertools.combinations(vs, 2):
                d = D[(min(u, w), max(u, w))]
                if d > rounded_diam:
                    rounded_diam = d

    return {
        "objective": sol_vals.get("C0001", Fraction(0)),
        "max_row_viol": max_row_viol,
        "max_viol_row": max_viol_row,
        "num_non_binary": len(non_binary),
        "max_int_viol": max_int_viol,
        "exact_ones": ones,
        "tight_pair_rows": len(tight_pair_rows),
        "rounded_cluster_sizes_ok": (c_sizes == [7] * 25),
        "rounded_diam": rounded_diam,
        "clusters": {c: sorted(clusters_rounded[c]) for c in range(25)},
    }


WTREE_SCAN_RE = re.compile(r"[ \t\n]+|(\(|\)|[A-Za-z_][A-Za-z0-9_]*|[0-9]+)", re.ASCII)
MAX_LEAN_NAT_DIGITS = 32
INT64_MAX = (1 << 63) - 1

LEAN_PREFIX_DECLS = (
    "import Init",
    "namespace KauruData",
    "inductive WTree where | leaf (v : Nat) | node (mid : Nat) (l r : WTree)",
    "abbrev L := WTree.leaf",
    "abbrev N := WTree.node",
    "def WTree.get : WTree \u2192 Nat \u2192 Nat | .leaf v, _ => v | .node m l r, k => match Nat.blt k m with | true => l.get k | false => r.get k",
    "def SCALE : Nat := 1000000000",
    "def THRESH_INT : Nat := 1398015685900",
    "def pairIdx (u v : Nat) : Nat := u * 175 - u * (u + 1) / 2 + (v - u - 1)",
)

LEAN_SUFFIX_DECLS = (
    "def weightIntNat (u v : Nat) : Nat := match Nat.blt u v with | true => kauruWeightTree.get (pairIdx u v) | false => match Nat.blt v u with | true => kauruWeightTree.get (pairIdx v u) | false => 0",
    "def weightInt (u v : Fin 175) : Nat := weightIntNat u.val v.val",
    "def inANat (v : Nat) : Bool := inCompATree.get v == 1",
    "def inA (v : Fin 175) : Bool := inANat v.val",
    "def sol1ClusterNat (v : Nat) : Nat := sol1ClusterTree.get v % 25",
    "def sol1Cluster (v : Fin 175) : Fin 25 := \u27e8sol1ClusterNat v.val, Nat.mod_lt _ (by decide)\u27e9",
    "end KauruData",
)


def strip_lean_comments(src):
    need("\r" not in src, "CR_FORBIDDEN_IN_LEAN_DATA")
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
            if depth == 0:
                out.append(" ")
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    need(depth == 0, "UNCLOSED_LEAN_BLOCK_COMMENT")
    return "".join(out)


def normalize_lean_ws(s):
    return re.sub(r"[ \t\n]+", " ", s).strip(" \t\n")


def tokenize_wtree(expr_text):
    tokens = []
    pos = 0
    n = len(expr_text)
    while pos < n:
        m = WTREE_SCAN_RE.match(expr_text, pos)
        need(m is not None, f"BAD_LEAN_WTREE: unexpected char {expr_text[pos]!r} at offset {pos}")
        if m.group(1) is not None:
            tokens.append(m.group(1))
        pos = m.end()
    return tokens


def parse_wtree_nat(tok):
    need(len(tok) > 0 and len(tok) <= MAX_LEAN_NAT_DIGITS, "BAD_LEAN_WTREE: nat literal too long")
    need(tok.isascii() and tok.isdigit(), f"BAD_LEAN_WTREE: expected Nat got {tok!r}")
    return int(tok)


MAX_LEAN_PAREN_DEPTH = 64


def parse_wtree_expr(expr_text, env, used_env=None):
    tokens = tokenize_wtree(expr_text)
    pos = 0
    n = len(tokens)

    def parse_atom(allow_bare_node, paren_depth=0):
        nonlocal pos
        need(pos < n, "BAD_LEAN_WTREE: unexpected EOF")
        tok = tokens[pos]
        if tok == "(":
            need(paren_depth < MAX_LEAN_PAREN_DEPTH, "LEAN_PAREN_DEPTH_EXCEEDED")
            pos += 1
            node = parse_atom(allow_bare_node=True, paren_depth=paren_depth + 1)
            need(pos < n and tokens[pos] == ")", "BAD_LEAN_WTREE: missing ')'")
            pos += 1
            return node
        if tok == "L":
            need(allow_bare_node, "BAD_LEAN_WTREE: unparenthesized L")
            pos += 1
            need(pos < n, "BAD_LEAN_WTREE: expected Nat after L")
            val = parse_wtree_nat(tokens[pos])
            pos += 1
            return ("L", val)
        if tok == "N":
            need(allow_bare_node, "BAD_LEAN_WTREE: unparenthesized N")
            pos += 1
            need(pos < n, "BAD_LEAN_WTREE: expected mid Nat after N")
            mid = parse_wtree_nat(tokens[pos])
            pos += 1
            left = parse_atom(allow_bare_node=False, paren_depth=paren_depth)
            right = parse_atom(allow_bare_node=False, paren_depth=paren_depth)
            return ("N", mid, left, right)
        if tok in env:
            if used_env is not None:
                used_env.add(tok)
            pos += 1
            return env[tok]
        raise VerificationError(f"BAD_LEAN_WTREE: unexpected token {tok!r}")

    tree = parse_atom(allow_bare_node=True, paren_depth=0)
    need(pos == n, f"BAD_LEAN_WTREE: trailing tokens {tokens[pos:pos+4]!r}")
    return tree


def validate_wtree_structure(tree, expected_domain_size, min_leaf, max_leaf, max_depth, err_tag):
    """Exhaustive AST validation independent of reachability."""
    leaf_count = 0

    def dfs(nd, lo, hi, depth):
        nonlocal leaf_count
        need(depth <= max_depth, f"{err_tag}: WTREE_DEPTH_EXCEEDED")
        if nd[0] == "L":
            v = nd[1]
            need(min_leaf <= v <= max_leaf, f"{err_tag}: WTREE_LEAF_DOMAIN")
            need(lo + 1 == hi, f"{err_tag}: WTREE_BST_INTERVAL")
            leaf_count += 1
            return
        mid = nd[1]
        need(lo < mid < hi, f"{err_tag}: WTREE_UNREACHABLE_OR_BAD_MID")
        dfs(nd[2], lo, mid, depth + 1)
        dfs(nd[3], mid, hi, depth + 1)

    dfs(tree, 0, expected_domain_size, 0)
    need(leaf_count == expected_domain_size, f"{err_tag}: WTREE_LEAF_COUNT_MISMATCH")


def eval_wtree(tree, key):
    cur = tree
    while cur[0] == "N":
        if key < cur[1]:
            cur = cur[2]
        else:
            cur = cur[3]
    return cur[1]


LEAN_TOPLEVEL_KWS = frozenset({
    "def", "theorem", "structure", "inductive", "abbrev",
    "namespace", "end", "import", "module", "section",
    "private", "public", "notation", "macro", "syntax",
    "open", "axiom", "opaque", "class", "instance",
    "local", "scoped", "attribute",
})


def is_lean_toplevel_starter(trimmed):
    if trimmed.startswith("@["):
        return True
    m = re.match(r"^([A-Za-z_][A-Za-z0-9_]*)(?:[ \t]|$)", trimmed, re.ASCII)
    return m is not None and m.group(1) in LEAN_TOPLEVEL_KWS


def split_lean_declarations(clean_text):
    decls = []
    for raw_line in clean_text.split("\n"):
        trimmed = raw_line.strip(" \t")
        if not trimmed:
            continue
        if is_lean_toplevel_starter(trimmed):
            decls.append(trimmed)
        else:
            need(len(decls) > 0, f"BAD_LEAN_TOPLEVEL: unexpected leading continuation {trimmed[:40]!r}")
            decls[-1] = decls[-1] + "\n" + trimmed
    return decls


DEF_TREE_RE = re.compile(r"^def[ \t\n]+([A-Za-z_][A-Za-z0-9_]*)[ \t\n]*:[ \t\n]*WTree[ \t\n]*:=[ \t\n]*(.+)$", re.DOTALL | re.ASCII)


def parse_and_eval_lean_data(lean_data_path):
    try:
        with open(lean_data_path, "rb") as f:
            raw_bytes = f.read()
    except OSError as exc:
        raise VerificationError(f"CANNOT_OPEN_LEAN_DATA: {lean_data_path}: {exc}") from exc
    try:
        raw_text = raw_bytes.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise VerificationError(f"INVALID_UTF8_LEAN_DATA: {exc}") from exc
    text = strip_lean_comments(raw_text)
    decls = split_lean_declarations(text)

    di = 0
    for pi, expected_decl in enumerate(LEAN_PREFIX_DECLS):
        need(di < len(decls), "INCOMPLETE_LEAN_DATA_DECLS")
        norm = normalize_lean_ws(decls[di])
        if pi == 6:
            need(norm == expected_decl, "MISSING_OR_BAD_LEAN_SCALE")
        elif pi == 7:
            need(norm == expected_decl, "MISSING_OR_BAD_LEAN_THRESH_INT")
        else:
            need(norm == expected_decl, f"BAD_LEAN_SEMANTICS_DECL: prefix {pi}")
        di += 1

    blocks = {}
    for blk_idx in range(60):
        need(di < len(decls), "EXPECTED_60_WBLK_DEFS")
        m = DEF_TREE_RE.fullmatch(decls[di])
        need(m is not None, f"BAD_WBLK_LINE: {decls[di][:40]!r}")
        name, rhs_expr = m.group(1), m.group(2)
        need(name.startswith("wBlk"), f"EXPECTED_60_WBLK_DEFS: got {name!r}")
        idx_s = name[4:]
        need(len(idx_s) > 0 and len(idx_s) <= 4 and idx_s.isascii() and idx_s.isdigit(), f"BAD_WBLK_LINE: {name!r}")
        idx = int(idx_s)
        need(idx == blk_idx, f"OUT_OF_ORDER_WBLK: got {idx} expected {blk_idx}")
        blocks[name] = parse_wtree_expr(rhs_expr, {})
        di += 1

    need(di < len(decls), "MISSING_KAURUWEIGHTTREE")
    m_wt = DEF_TREE_RE.fullmatch(decls[di])
    need(m_wt is not None and m_wt.group(1) == "kauruWeightTree", f"BAD_KAURUWEIGHTTREE_LINE: {decls[di][:40]!r}")
    used_blocks = set()
    weight_tree = parse_wtree_expr(m_wt.group(2), blocks, used_env=used_blocks)
    need(len(used_blocks) == 60, f"UNUSED_WBLK_DEF: used {len(used_blocks)}/60")
    di += 1

    need(di < len(decls), "MISSING_INCOMPATREE")
    m_ia = DEF_TREE_RE.fullmatch(decls[di])
    need(m_ia is not None and m_ia.group(1) == "inCompATree", f"BAD_INCOMPATREE_LINE: {decls[di][:40]!r}")
    in_a_tree = parse_wtree_expr(m_ia.group(2), {})
    di += 1

    need(di < len(decls), "MISSING_SOL1CLUSTERTREE")
    m_s1 = DEF_TREE_RE.fullmatch(decls[di])
    need(m_s1 is not None and m_s1.group(1) == "sol1ClusterTree", f"BAD_SOL1CLUSTERTREE_LINE: {decls[di][:40]!r}")
    sol1_tree = parse_wtree_expr(m_s1.group(2), {})
    di += 1

    for si, expected_decl in enumerate(LEAN_SUFFIX_DECLS):
        need(di < len(decls), "UNEXPECTED_OR_MALFORMED_LEAN_DECL")
        norm = normalize_lean_ws(decls[di])
        need(norm == expected_decl, f"UNEXPECTED_OR_MALFORMED_LEAN_DECL: suffix {si}")
        di += 1
    need(di == len(decls), "UNEXPECTED_OR_MALFORMED_LEAN_DECL: trailing declarations")

    # Exhaustive structural tree & leaf-domain validation independent of reachability.
    validate_wtree_structure(weight_tree, 15225, 1, INT64_MAX, 20, "LEAN_WEIGHTS_MISMATCH_RAW_MPS")
    validate_wtree_structure(in_a_tree, 175, 0, 1, 16, "LEAN_COMPA_MISMATCH_RAW_MPS")
    validate_wtree_structure(sol1_tree, 175, 0, 24, 16, "LEAN_SOL1_MISMATCH_RAW_SOL1")

    weights = []
    for u in range(175):
        for v in range(u + 1, 175):
            k = u * 175 - (u * (u + 1)) // 2 + (v - u - 1)
            wv = eval_wtree(weight_tree, k)
            need(wv > 0, "LEAN_WEIGHTS_MISMATCH_RAW_MPS")
            weights.append(wv)
    in_a = []
    sol1 = []
    for v in range(175):
        av = eval_wtree(in_a_tree, v)
        need(av in (0, 1), "LEAN_COMPA_MISMATCH_RAW_MPS")
        in_a.append(av)
        sv = eval_wtree(sol1_tree, v)
        need(0 <= sv <= 24, "LEAN_SOL1_MISMATCH_RAW_SOL1")
        sol1.append(sv)
    return weights, in_a, sol1


def format_scaled9(val_int, decimals=9):
    q, r = divmod(val_int, SCALE)
    frac9 = f"{r:09d}"
    if decimals == 9:
        return f"{q}.{frac9}"
    need(frac9[decimals:] == "0" * (9 - decimals), f"NONZERO_TRUNCATION: {val_int}")
    return f"{q}.{frac9[:decimals]}"


def main():
    t0 = time.monotonic()
    ap = argparse.ArgumentParser()
    ap.add_argument("--data-dir", required=True)
    ap.add_argument("--lean-data", required=True)
    ap.add_argument("--pins", default=None)
    ap.add_argument("--allow-unpinned", action="store_true")
    ap.add_argument("--out-json", default=None)
    args = ap.parse_args()

    pins = load_pins(args.pins)
    any_unpinned = False

    mps_bytes, mps_sha, u1 = read_and_gunzip_strict(
        f"{args.data_dir}/neos-3634244-kauru.mps.gz",
        pins["neos-3634244-kauru.mps.gz"],
        args.allow_unpinned,
        "mps",
    )
    sol1_bytes, sol1_sha, u2 = read_and_gunzip_strict(
        f"{args.data_dir}/neos-3634244-kauru.sol1.gz",
        pins["neos-3634244-kauru.sol1.gz"],
        args.allow_unpinned,
        "sol1",
    )
    sol2_bytes, sol2_sha, u3 = read_and_gunzip_strict(
        f"{args.data_dir}/neos-3634244-kauru.sol2.gz",
        pins["neos-3634244-kauru.sol2.gz"],
        args.allow_unpinned,
        "sol2",
    )
    any_unpinned = u1 or u2 or u3

    mps_lines = validate_strict_ascii_lf(mps_bytes, "mps")
    sol1_lines = validate_strict_ascii_lf(sol1_bytes, "sol1", require_final_lf=False)
    sol2_lines = validate_strict_ascii_lf(sol2_bytes, "sol2", require_final_lf=False)

    mps = parse_mps_strict(mps_lines)
    sense = mps["sense"]
    cols = mps["cols"]
    col_order = mps["col_order"]
    int_vars = mps["int_vars"]
    rhs = mps["rhs"]
    bounds = mps["bounds"]

    rows = collections.defaultdict(list)
    for cname in col_order:
        for rname, coeff in cols[cname].items():
            rows[rname].append((cname, coeff))

    # 1. Verify exact dimensions, bounds, objective
    n_rows = [r for r in mps["row_order"] if sense[r] == "N"]
    e_rows = [r for r in mps["row_order"] if sense[r] == "E"]
    l_rows = [r for r in mps["row_order"] if sense[r] == "L"]
    g_rows = [r for r in mps["row_order"] if sense[r] == "G"]

    need(len(n_rows) == 1, f"EXPECTED_1_OBJ_ROW: got {len(n_rows)}")
    need(len(e_rows) == 175, f"EXPECTED_175_EQ_ROWS: got {len(e_rows)}")
    need(len(l_rows) == 761275, f"EXPECTED_761275_L_ROWS: got {len(l_rows)}")
    need(len(g_rows) == 0, f"EXPECTED_0_G_ROWS: got {len(g_rows)}")
    need(len(col_order) == 4376, f"EXPECTED_4376_COLS: got {len(col_order)}")
    need(len(int_vars) == 4375, f"EXPECTED_4375_INT_VARS: got {len(int_vars)}")

    cont_vars = [c for c in col_order if c not in int_vars]
    need(cont_vars == ["C0001"], f"UNEXPECTED_CONT_VARS: {cont_vars!r}")
    obj_r = n_rows[0]
    if rows[obj_r] != [("C0001", Fraction(1))]:
        obj_desc = [(c, fmt_fraction_safe(v)) for c, v in rows[obj_r]]
        raise VerificationError(f"UNEXPECTED_OBJ_ROW: {obj_desc!r}")
    need(obj_r not in rhs, "OBJ_ROW_HAS_RHS")

    need(len(bounds) == 4375, f"EXPECTED_4375_BOUNDS: got {len(bounds)}")
    for v in int_vars:
        need(("UP", v) in bounds and bounds[("UP", v)] == Fraction(1), f"BAD_BINARY_BOUND: {v}")
    need(all(c != "C0001" for _, c in bounds), "UNEXPECTED_BOUND_ON_C0001")

    # 2. Structural reduction from row incidence
    vert = {}
    for i, r in enumerate(e_rows):
        need(rhs.get(r, Fraction(0)) == Fraction(1), f"BAD_ASSIGN_RHS: {r}")
        need(len(rows[r]) == 25, f"BAD_ASSIGN_LEN: {r}")
        for v, a in rows[r]:
            need(v in int_vars and a == Fraction(1), f"BAD_ASSIGN_ENTRY: {r} {v} {fmt_fraction_safe(a)}")
            need(v not in vert, f"DUPLICATE_VERTEX_ASSIGN: {v}")
            vert[v] = i

    cap_rows = []
    pair_rows = []
    for r in l_rows:
        has_t = any(v == "C0001" for v, _ in rows[r])
        if has_t:
            pair_rows.append(r)
        else:
            cap_rows.append(r)

    need(len(cap_rows) == 25, f"EXPECTED_25_CAP_ROWS: got {len(cap_rows)}")
    need(len(pair_rows) == 761250, f"EXPECTED_761250_PAIR_ROWS: got {len(pair_rows)}")

    cl = {}
    for c, r in enumerate(cap_rows):
        need(rhs.get(r, Fraction(0)) == Fraction(7), f"BAD_CAP_RHS: {r}")
        need(len(rows[r]) == 175, f"BAD_CAP_LEN: {r}")
        for v, a in rows[r]:
            need(v in int_vars and a == Fraction(1), f"BAD_CAP_ENTRY: {r} {v} {fmt_fraction_safe(a)}")
            need(v not in cl, f"DUPLICATE_CLUSTER_CAP: {v}")
            cl[v] = c

    need(set(vert.keys()) == int_vars and set(cl.keys()) == int_vars, "BIJECTION_DOMAIN_MISMATCH")
    need(len({(vert[v], cl[v]) for v in int_vars}) == 4375, "BIJECTION_COLLISION")

    D = {}
    mult = collections.Counter()
    for r in pair_rows:
        need(len(rows[r]) == 3, f"BAD_PAIR_ROW_LEN: {r}")
        q = dict(rows[r])
        need("C0001" in q and q["C0001"] == Fraction(-1), f"BAD_T_COEFF: {r}")
        del q["C0001"]
        (u, a), (w, b) = list(q.items())
        rv = rhs.get(r, Fraction(0))
        need(u in int_vars and w in int_vars, f"NON_BIN_IN_PAIR_ROW: {r}")
        need(cl[u] == cl[w] and vert[u] != vert[w], f"BAD_PAIR_INDICES: {r}")
        need(a == b == rv and a > 0, f"ASYMMETRIC_OR_BAD_WEIGHT: {r}")
        e = (min(vert[u], vert[w]), max(vert[u], vert[w]))
        if e in D:
            need(D[e] == a, f"INCONSISTENT_WEIGHT_FOR_PAIR: {e}")
        else:
            D[e] = a
        mult[(e[0], e[1], cl[u])] += 1

    need(len(D) == 15225, f"EXPECTED_15225_PAIRS: got {len(D)}")
    need(len(mult) == 25 * 15225 and all(cnt == 2 for cnt in mult.values()), "BAD_PAIR_MULTIPLICITY")

    scaled_weights = []
    min_w_int = None
    max_w_int = None
    min_w_pair = None
    max_w_pair = None
    for u in range(175):
        for v in range(u + 1, 175):
            sw = D[(u, v)] * SCALE
            need(sw.denominator == 1 and sw.numerator > 0, f"NON_SCALED9_WEIGHT: {(u, v)} {fmt_fraction_safe(D[(u, v)])}")
            val_int = sw.numerator
            scaled_weights.append(val_int)
            if min_w_int is None or val_int < min_w_int:
                min_w_int = val_int
                min_w_pair = [u, v]
            if max_w_int is None or val_int > max_w_int:
                max_w_int = val_int
                max_w_pair = [u, v]
    min_w_rat = Fraction(min_w_int, SCALE)
    max_w_rat = Fraction(max_w_int, SCALE)

    # 3. Component split (< 1200) and ALL 48 x 127 = 6,096 cross-pairs in exact Q
    parent = list(range(175))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for (u, v), w in D.items():
        if w < 1200:
            parent[find(u)] = find(v)
    comp_map = collections.defaultdict(list)
    for v in range(175):
        comp_map[find(v)].append(v)
    comps = sorted(comp_map.values(), key=len)
    need(len(comps) == 2 and len(comps[0]) == 48 and len(comps[1]) == 127,
         f"UNEXPECTED_COMPONENT_SPLIT: {[len(c) for c in comps]}")
    A = set(comps[0])
    B = set(comps[1])
    need(len(A) % 7 == 6, "MOD7_PRECONDITION_FAILED")

    cross_checked = 0
    cross_lt = []
    cross_eq = []
    cross_gt = 0
    for a in sorted(A):
        for b in sorted(B):
            w = D[(min(a, b), max(a, b))]
            cross_checked += 1
            if w < T_OPT:
                cross_lt.append((w, a, b))
            elif w == T_OPT:
                cross_eq.append((w, a, b))
            else:
                cross_gt += 1

    need(cross_checked == 6096, f"CROSS_COUNT_MISMATCH: {cross_checked}")
    need(len(cross_lt) == 24, f"EXPECTED_24_CROSS_EDGES_LT_T: got {len(cross_lt)}")
    need(len(cross_eq) == 1 and cross_eq[0] == (T_OPT, 11, 18), f"UNEXPECTED_EQ_EDGE: {cross_eq}")
    need(cross_gt == 6071, f"EXPECTED_6071_CROSS_EDGES_GT_T: got {cross_gt}")

    cross_le_sorted = sorted(cross_lt + cross_eq, key=lambda item: (item[0], item[1], item[2]))
    crossing_edges_out = []
    for rank, (w, a, b) in enumerate(cross_le_sorted, start=1):
        sw_int = (w * SCALE).numerator
        rel = "lt_opt" if w < T_OPT else "eq_opt"
        crossing_edges_out.append([
            rank, a, b, f"{w.numerator}/{w.denominator}", format_scaled9(sw_int, 7), rel
        ])

    act_a = sorted({a for _, a, _ in cross_lt})
    act_b = sorted({b for _, _, b in cross_lt})
    act_all = sorted(act_a + act_b)
    need(act_a == [11, 56, 60, 61, 62, 63], f"UNEXPECTED_ACT_A: {act_a}")
    need(act_b == [16, 18, 20, 24, 36, 37, 40, 42], f"UNEXPECTED_ACT_B: {act_b}")

    # 4. Dual independent crossing 7-clique enumeration (< T)
    cliques_14 = set()
    subsets_checked = 0
    for S in itertools.combinations(act_all, 7):
        subsets_checked += 1
        ca = sum(1 for v in S if v in A)
        if ca == 0 or ca == 7:
            continue
        if all(D[(min(x, y), max(x, y))] < T_OPT for x, y in itertools.combinations(S, 2)):
            cliques_14.add(S)
    need(subsets_checked == 3432, "BAD_SUBSET_COUNT")

    adj_full = {i: set() for i in range(175)}
    for (u, v), w in D.items():
        if w < T_OPT:
            adj_full[u].add(v)
            adj_full[v].add(u)
    cliques_175 = set()

    def grow(cur, cand):
        if len(cur) == 7:
            cliques_175.add(tuple(sorted(cur)))
            return
        rem = sorted(cand)
        need_k = 7 - len(cur)
        for idx, v in enumerate(rem):
            if len(rem) - idx < need_k:
                break
            nxt_cand = {u for u in rem[idx + 1:] if u in adj_full[v]}
            grow(cur + [v], nxt_cand)

    for _, a, b in cross_lt:
        grow([a, b], adj_full[a] & adj_full[b])

    need(cliques_14 == cliques_175, f"CLIQUE_ENUM_MISMATCH: {len(cliques_14)} vs {len(cliques_175)}")
    need(len(cliques_14) == 3, f"EXPECTED_3_CROSSING_7CLIQUES: got {len(cliques_14)}")
    a_sizes = sorted(sum(1 for v in K if v in A) for K in cliques_14)
    need(a_sizes == [2, 3, 5], f"UNEXPECTED_CLIQUE_A_SIZES: {a_sizes}")
    need(all(60 in K for K in cliques_14), "VERTEX_60_NOT_IN_ALL_CLIQUES")
    need(all((k % 7) != 6 for k in [0, 2, 3, 5]), "MOD7_CONTRADICTION_FAILED")

    # 5. Exact-Q audit of Official Sol 1 & Sol 2
    valid_cols = set(col_order)
    sol1_vals = parse_sol_strict(sol1_lines, valid_cols, "sol1")
    sol2_vals = parse_sol_strict(sol2_lines, valid_cols, "sol2")
    s1 = audit_solution(sol1_vals, rows, sense, rhs, int_vars, vert, cl, D, "sol1")
    s2 = audit_solution(sol2_vals, rows, sense, rhs, int_vars, vert, cl, D, "sol2")

    need(s1["objective"] == T_OPT, f"SOL1_OBJ_MISMATCH: {fmt_fraction_safe(s1['objective'])}")
    need(s1["max_row_viol"] == 0, f"SOL1_ROW_VIOLATION: {fmt_fraction_safe(s1['max_row_viol'])}")
    need(s1["num_non_binary"] == 0, f"SOL1_FRACTIONAL_BINARIES: {s1['num_non_binary']}")
    need(s1["exact_ones"] == 175, f"SOL1_ONES_MISMATCH: {s1['exact_ones']}")
    need(s1["tight_pair_rows"] == 2, f"SOL1_TIGHT_ROWS_MISMATCH: {s1['tight_pair_rows']}")
    need(s1["rounded_cluster_sizes_ok"] and s1["rounded_diam"] == T_OPT, "SOL1_CLUSTER_AUDIT_FAILED")

    need(s2["objective"] == Fraction(699007335259269, 500000000000), f"SOL2_OBJ_MISMATCH: {fmt_fraction_safe(s2['objective'])}")
    need(s2["num_non_binary"] == 6, f"SOL2_NONBIN_MISMATCH: {s2['num_non_binary']}")
    need(s2["rounded_cluster_sizes_ok"] and s2["rounded_diam"] == T_OPT, "SOL2_ROUNDED_DIAM_MISMATCH")

    # Exact absolute-1e-6 slack formula matching BermudaScope v38 CSV (13 decimals)
    bermuda_exact = T_OPT * (1 - Fraction(2, 1000000)) - Fraction(1, 1000000)
    bermuda_pub = Fraction("1398.0128888686282")
    need(bermuda_exact == bermuda_pub, "BERMUDA_FORMULA_MISMATCH")

    # 5b. Forced crossing-cluster threshold U, second-largest Sol 1 pair, and exact 11<->54 swap audit
    U_FORCED = Fraction(14263081154, 10000000)
    need(D[(18, 54)] == U_FORCED, "U_FORCED_WEIGHT_MISMATCH")
    cross_lt_U = []
    cross_eq_U = []
    for a in A:
        for b in B:
            w = D[(min(a, b), max(a, b))]
            if w < U_FORCED:
                cross_lt_U.append((w, a, b))
            elif w == U_FORCED:
                cross_eq_U.append((w, a, b))
    forced_act_a = sorted({a for _, a, _ in cross_lt_U})
    forced_v62_b = sorted({b for _, a, b in cross_lt_U if a == 62})
    forced_v11_b = sorted({b for _, a, b in cross_lt_U if a == 11})
    need(len(cross_lt_U) == 30, f"UNEXPECTED_CROSS_LT_U: {len(cross_lt_U)}")
    need(len(cross_eq_U) == 1 and (cross_eq_U[0][1], cross_eq_U[0][2]) == (54, 18), "UNEXPECTED_CROSS_EQ_U")
    need(forced_act_a == [11, 56, 60, 61, 62, 63], f"UNEXPECTED_FORCED_ACT_A: {forced_act_a}")
    need(forced_v62_b == [18, 20], f"UNEXPECTED_FORCED_V62_B: {forced_v62_b}")
    need(forced_v11_b == [18, 24, 36, 37, 40, 42], f"UNEXPECTED_FORCED_V11_B: {forced_v11_b}")
    forced_cluster = sorted(forced_act_a + [18])
    need(forced_cluster == [11, 18, 56, 60, 61, 62, 63], "BAD_FORCED_CLUSTER")
    u_minus_t = U_FORCED - T_OPT
    u_int = int(U_FORCED * 10**9)
    t_int = int(T_OPT * 10**9)
    inc_int = u_int - t_int
    inc_pct_scaled6 = (2 * 100 * inc_int * 1000000 + t_int) // (2 * t_int)
    inc_pct_str = f"{inc_pct_scaled6 // 1000000}.{inc_pct_scaled6 % 1000000:06d}%"
    need(inc_pct_str == "2.023756%", f"UNEXPECTED_U_INC_PCT: {inc_pct_str}")

    # Exact second-largest within-cluster pair in Official Solution 1
    sol1_noncrit_max = Fraction(-1)
    sol1_noncrit_pair = None
    for c in range(25):
        vs = sorted(s1["clusters"][c])
        for u_v, w_v in itertools.combinations(vs, 2):
            if (u_v, w_v) == (11, 18):
                continue
            d = D[(u_v, w_v)]
            if d > sol1_noncrit_max:
                sol1_noncrit_max = d
                sol1_noncrit_pair = [u_v, w_v]
    need(sol1_noncrit_max == Fraction(13925761687, 10000000), f"SOL1_SECOND_MAX_MISMATCH: {sol1_noncrit_max}")
    need(sol1_noncrit_pair == [1, 146], f"SOL1_SECOND_MAX_PAIR_MISMATCH: {sol1_noncrit_pair}")
    s2_max_int = int(sol1_noncrit_max * 10**9)

    # Exact raw-MPS 761,450-row audit of the 11 <-> 54 swapped Official Solution 1
    col_by_vc = {(vert[v], cl[v]): v for v in int_vars}
    swap_vals = dict(sol1_vals)
    swap_vals["C0001"] = U_FORCED
    for c in range(25):
        c11 = col_by_vc[(11, c)]
        c54 = col_by_vc[(54, c)]
        v11 = sol1_vals.get(c11, Fraction(0))
        v54 = sol1_vals.get(c54, Fraction(0))
        swap_vals[c11] = v54
        swap_vals[c54] = v11
    s_swap = audit_solution(swap_vals, rows, sense, rhs, int_vars, vert, cl, D, "swap_11_54")
    need(s_swap["objective"] == U_FORCED, f"SWAP_OBJ_MISMATCH: {fmt_fraction_safe(s_swap['objective'])}")
    need(s_swap["max_row_viol"] == 0, f"SWAP_ROW_VIOLATION: {fmt_fraction_safe(s_swap['max_row_viol'])}")
    need(s_swap["num_non_binary"] == 0, f"SWAP_FRACTIONAL_BINARIES: {s_swap['num_non_binary']}")
    need(s_swap["exact_ones"] == 175, f"SWAP_ONES_MISMATCH: {s_swap['exact_ones']}")
    need(s_swap["tight_pair_rows"] == 2, f"SWAP_TIGHT_ROWS_MISMATCH: {s_swap['tight_pair_rows']}")
    need(s_swap["rounded_cluster_sizes_ok"] and s_swap["rounded_diam"] == U_FORCED, "SWAP_CLUSTER_AUDIT_FAILED")
    swap_bottleneck = None
    swap_c11 = swap_c18 = -1
    for c, vs in s_swap["clusters"].items():
        if 11 in vs:
            swap_c11 = c
        if 18 in vs:
            swap_c18 = c
        for u_v, w_v in itertools.combinations(sorted(vs), 2):
            if D[(u_v, w_v)] == U_FORCED:
                need(swap_bottleneck is None, "SWAP_MULTIPLE_BOTTLENECKS")
                swap_bottleneck = [u_v, w_v]
    swap_separates = (swap_c11 != swap_c18)
    need(swap_separates, "SWAP_DOES_NOT_SEPARATE_11_18")
    need(swap_bottleneck == [18, 54], f"SWAP_BOTTLENECK_MISMATCH: {swap_bottleneck}")

    # 6. Cross-verify lean/KauruData.lean by full WTree binary-search evaluation
    lean_w, lean_ina, lean_sol1 = parse_and_eval_lean_data(args.lean_data)
    need(lean_w == scaled_weights, "LEAN_WEIGHTS_MISMATCH_RAW_MPS")
    expected_ina = [1 if v in A else 0 for v in range(175)]
    need(lean_ina == expected_ina, "LEAN_COMPA_MISMATCH_RAW_MPS")
    expected_sol1 = [-1] * 175
    for c, vs in s1["clusters"].items():
        for v in vs:
            expected_sol1[v] = c
    need(lean_sol1 == expected_sol1, "LEAN_SOL1_MISMATCH_RAW_SOL1")

    w_sha = hashlib.sha256(("\n".join(str(x) for x in scaled_weights) + "\n").encode("ascii")).hexdigest()
    elapsed = round(time.monotonic() - t0, 3)

    report = {
        "verifier": "B_python_exact_Q",
        "status": "DIAGNOSTIC_UNPINNED" if any_unpinned else "PASS",
        "unpinned": any_unpinned,
        "mps_sha256": mps_sha,
        "sol1_sha256": sol1_sha,
        "sol2_sha256": sol2_sha,
        "weights_sha256": w_sha,
        "rows_total_constraints": len(e_rows) + len(l_rows) + len(g_rows),
        "rows_eq": len(e_rows),
        "rows_cap": len(cap_rows),
        "rows_pair": len(pair_rows),
        "cols_total": len(col_order),
        "cols_binary": len(int_vars),
        "pairs_unique": len(D),
        "min_weight_exact": f"{min_w_rat.numerator}/{min_w_rat.denominator}",
        "min_weight_decimal": format_scaled9(min_w_int, 9),
        "min_weight_pair": min_w_pair,
        "max_weight_exact": f"{max_w_rat.numerator}/{max_w_rat.denominator}",
        "max_weight_decimal": format_scaled9(max_w_int, 9),
        "max_weight_pair": max_w_pair,
        "comp_A": len(A),
        "comp_B": len(B),
        "cross_pairs_checked": cross_checked,
        "cross_edges_lt_T": len(cross_lt),
        "cross_edges_eq_T": len(cross_eq),
        "cross_edges_gt_T": cross_gt,
        "min_cross_weight": str(min(w for w, _, _ in cross_lt)),
        "max_cross_lt_T_weight": str(max(w for w, _, _ in cross_lt)),
        "crossing_edges": crossing_edges_out,
        "active_A": act_a,
        "active_B": act_b,
        "crossing_7cliques_count": len(cliques_14),
        "crossing_7cliques": [list(k) for k in sorted(cliques_14)],
        "crossing_7cliques_A_sizes": a_sizes,
        "opt_exact": f"{T_OPT.numerator}/{T_OPT.denominator}",
        "sol1_obj_exact": f"{s1['objective'].numerator}/{s1['objective'].denominator}",
        "sol1_max_row_viol": str(s1["max_row_viol"]),
        "sol1_non_binary": s1["num_non_binary"],
        "sol1_tight_pair_rows": s1["tight_pair_rows"],
        "sol2_obj_exact": f"{s2['objective'].numerator}/{s2['objective'].denominator}",
        "sol2_non_binary": s2["num_non_binary"],
        "sol2_max_int_viol": f"{float(s2['max_int_viol']):.12e}",
        "sol2_max_row_viol": f"{float(s2['max_row_viol']):.12e}",
        "sol2_rounded_diam_exact": f"{s2['rounded_diam'].numerator}/{s2['rounded_diam'].denominator}",
        "bermuda_formula_exact": f"{bermuda_exact.numerator}/{bermuda_exact.denominator}",
        "forced_cluster": forced_cluster,
        "forced_threshold_exact": f"{U_FORCED.numerator}/{U_FORCED.denominator}",
        "forced_threshold_decimal": format_scaled9(u_int, 7),
        "forced_threshold_increase_exact": f"{u_minus_t.numerator}/{u_minus_t.denominator}",
        "forced_threshold_increase_decimal": format_scaled9(inc_int, 7),
        "forced_threshold_increase_pct": inc_pct_str,
        "forced_cross_edges_lt_U": len(cross_lt_U),
        "forced_cross_edges_eq_U": len(cross_eq_U),
        "forced_active_A_lt_U": forced_act_a,
        "forced_v62_B_lt_U": forced_v62_b,
        "forced_v11_B_lt_U": forced_v11_b,
        "sol1_second_max_exact": f"{sol1_noncrit_max.numerator}/{sol1_noncrit_max.denominator}",
        "sol1_second_max_decimal": format_scaled9(s2_max_int, 7),
        "sol1_second_max_pair": sol1_noncrit_pair,
        "swap_11_54_obj_exact": f"{s_swap['objective'].numerator}/{s_swap['objective'].denominator}",
        "swap_11_54_max_row_viol": str(s_swap["max_row_viol"]),
        "swap_11_54_non_binary": s_swap["num_non_binary"],
        "swap_11_54_tight_pair_rows": s_swap["tight_pair_rows"],
        "swap_11_54_bottleneck_pair": swap_bottleneck,
        "swap_11_54_separates_11_18": swap_separates,
        "lean_data_matched": True,
        "elapsed_s": elapsed,
    }
    if args.out_json:
        with open(args.out_json, "w", encoding="utf-8") as f:
            json.dump(report, f, indent=2, sort_keys=True)
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except VerificationError as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        sys.exit(1)
