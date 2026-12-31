#!/usr/bin/env python3
"""Deterministic exact-integer Cayley-Menger non-planarity check (Remark 1).

Zero external dependencies, zero ast.Assert statements. Evaluates exact 5x5
Cayley-Menger determinants over integer squared scaled weights (10^9 scale)
read directly via WTree binary-search evaluation of lean/KauruData.lean:
  1. Explicit quadruple (0, 1, 2, 3) (single certificate excluding exact 2D).
  2. 40 deterministic vertex quadruples sampled with seed 3634244.
"""

import argparse
import json
import random
import re
import sys
from pathlib import Path


WTREE_SCAN_RE = re.compile(r"[ \t\n]+|(\(|\)|[A-Za-z_][A-Za-z0-9_]*|[0-9]+)", re.ASCII)
MAX_LEAN_NAT_DIGITS = 32
MAX_LEAN_PAREN_DEPTH = 64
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


class CheckError(RuntimeError):
    pass


def need(cond, msg):
    if not cond:
        raise CheckError(msg)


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


def parse_wtree_expr(expr_text, env, used_env=None):
    tokens = tokenize_wtree(expr_text)
    pos = 0
    n = len(tokens)

    def parse_atom(allow_bare, paren_depth=0):
        nonlocal pos
        need(pos < n, "BAD_LEAN_WTREE: unexpected EOF")
        tok = tokens[pos]
        if tok == "(":
            need(paren_depth < MAX_LEAN_PAREN_DEPTH, "LEAN_PAREN_DEPTH_EXCEEDED")
            pos += 1
            nd = parse_atom(True, paren_depth + 1)
            need(pos < n and tokens[pos] == ")", "BAD_LEAN_WTREE: missing ')'")
            pos += 1
            return nd
        if tok == "L":
            need(allow_bare, "BAD_LEAN_WTREE: unparenthesized L")
            pos += 1
            need(pos < n, "BAD_LEAN_WTREE: expected Nat after L")
            val = parse_wtree_nat(tokens[pos])
            pos += 1
            return ("L", val)
        if tok == "N":
            need(allow_bare, "BAD_LEAN_WTREE: unparenthesized N")
            pos += 1
            need(pos < n, "BAD_LEAN_WTREE: expected mid Nat after N")
            mid = parse_wtree_nat(tokens[pos])
            pos += 1
            return ("N", mid, parse_atom(False, paren_depth), parse_atom(False, paren_depth))
        need(tok in env, f"BAD_LEAN_WTREE: unexpected token {tok!r}")
        if used_env is not None:
            used_env.add(tok)
        pos += 1
        return env[tok]

    tree = parse_atom(True, 0)
    need(pos == n, "BAD_LEAN_WTREE: trailing tokens")
    return tree


def validate_wtree_structure(tree, expected_domain_size, min_leaf, max_leaf, max_depth, err_tag):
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
        cur = cur[2] if key < cur[1] else cur[3]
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


def load_weight_tree(lean_data_path):
    try:
        with open(lean_data_path, "rb") as f:
            raw_bytes = f.read()
    except OSError as exc:
        raise CheckError(f"CANNOT_OPEN_LEAN_DATA: {lean_data_path}: {exc}") from exc
    try:
        raw_text = raw_bytes.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise CheckError(f"INVALID_UTF8_LEAN_DATA: {exc}") from exc
    clean = strip_lean_comments(raw_text)
    decls = split_lean_declarations(clean)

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
        need(di < len(decls), "INCOMPLETE_LEAN_WTREE")
        m_blk = DEF_TREE_RE.fullmatch(decls[di])
        need(m_blk is not None, f"BAD_WBLK_LINE: {decls[di][:40]!r}")
        bname, rhs_expr = m_blk.group(1), m_blk.group(2)
        need(bname.startswith("wBlk"), f"INCOMPLETE_LEAN_WTREE: got {bname!r}")
        idx_s = bname[4:]
        need(len(idx_s) > 0 and len(idx_s) <= 4 and idx_s.isascii() and idx_s.isdigit(), f"BAD_WBLK_LINE: {bname!r}")
        idx = int(idx_s)
        need(idx == blk_idx, f"OUT_OF_ORDER_WBLK: got {idx} expected {blk_idx}")
        blocks[bname] = parse_wtree_expr(rhs_expr, {})
        di += 1

    need(di < len(decls), "INCOMPLETE_LEAN_WTREE")
    m_wt = DEF_TREE_RE.fullmatch(decls[di])
    need(m_wt is not None and m_wt.group(1) == "kauruWeightTree", f"BAD_KAURUWEIGHTTREE_LINE: {decls[di][:40]!r}")
    used_blocks = set()
    wtree = parse_wtree_expr(m_wt.group(2), blocks, used_env=used_blocks)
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

    validate_wtree_structure(wtree, 15225, 1, INT64_MAX, 20, "NONPOSITIVE_LEAN_WEIGHT")
    validate_wtree_structure(in_a_tree, 175, 0, 1, 16, "LEAN_COMPA_MISMATCH_RAW_MPS")
    validate_wtree_structure(sol1_tree, 175, 0, 24, 16, "LEAN_SOL1_MISMATCH_RAW_SOL1")

    for k in range(15225):
        need(eval_wtree(wtree, k) > 0, f"NONPOSITIVE_LEAN_WEIGHT: idx={k}")
    return wtree


def exact_det_5x5(mat):
    """Exact fraction-free Bareiss algorithm for a 5x5 integer matrix."""
    a = [list(row) for row in mat]
    sign = 1
    prev_pivot = 1
    n = 5
    for k in range(n - 1):
        if a[k][k] == 0:
            piv = None
            for i in range(k + 1, n):
                if a[i][k] != 0:
                    piv = i
                    break
            if piv is None:
                return 0
            a[k], a[piv] = a[piv], a[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = a[i][j] * a[k][k] - a[i][k] * a[k][j]
                need(num % prev_pivot == 0, "BAREISS_DIVISIBILITY_FAIL")
                a[i][j] = num // prev_pivot
        prev_pivot = a[k][k]
    return sign * a[n - 1][n - 1]


def cayley_menger_num(wtree, quad):
    """Exact integer numerator of Cayley-Menger det (true det = num / 10^54)."""
    def w2(u, v):
        if u == v:
            return 0
        if u > v:
            u, v = v, u
        k = u * 175 - (u * (u + 1)) // 2 + (v - u - 1)
        w = eval_wtree(wtree, k)
        return w * w

    m = [[0] * 5 for _ in range(5)]
    for i in range(1, 5):
        m[0][i] = 1
        m[i][0] = 1
    for i in range(4):
        for j in range(4):
            m[i + 1][j + 1] = w2(quad[i], quad[j])
    return exact_det_5x5(m)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean-data", required=True)
    ap.add_argument("--out-json", default=None)
    args = ap.parse_args()

    wtree = load_weight_tree(args.lean_data)
    q0123_num = cayley_menger_num(wtree, (0, 1, 2, 3))
    need(q0123_num != 0, "QUAD_0123_ZERO_DET")

    rng = random.Random(3634244)
    quads = set()
    ordered_quads = []
    while len(ordered_quads) < 40:
        q = tuple(sorted(rng.sample(range(175), 4)))
        if q not in quads:
            quads.add(q)
            ordered_quads.append(q)

    pos_cnt = 0
    neg_cnt = 0
    zero_cnt = 0
    for q in ordered_quads:
        d = cayley_menger_num(wtree, q)
        if d > 0:
            pos_cnt += 1
        elif d < 0:
            neg_cnt += 1
        else:
            zero_cnt += 1

    need(zero_cnt == 0 and pos_cnt + neg_cnt == 40, f"UNEXPECTED_ZERO_CM_DET: {zero_cnt}")
    out = {
        "seed": 3634244,
        "quad_0123_num": str(q0123_num),
        "quad_0123_den_pow10": 54,
        "sampled_quads": 40,
        "nonzero_count": pos_cnt + neg_cnt,
        "positive_count": pos_cnt,
        "negative_count": neg_cnt,
        "zero_count": zero_cnt,
    }
    if args.out_json:
        Path(args.out_json).write_text(json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except CheckError as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        sys.exit(1)
