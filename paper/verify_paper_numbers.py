#!/usr/bin/env python3
"""Whole-block positional number, equation, theorem/proof, table, figure, Markdown, and Lean gate.

Stdlib-only, fail-closed (zero assert, zero float), zero disk writes during verification
or --mutate in-memory mutation testing.

Usage:
  python -B -X utf8 paper/verify_paper_numbers.py                  # verify against manifest
  python -B -X utf8 paper/verify_paper_numbers.py --mutate         # verify + in-memory mutations
  python -B -X utf8 paper/verify_paper_numbers.py --write-manifest # regenerate number_manifest.json
  python -B -X utf8 paper/verify_paper_numbers.py --paper-dir DIR  # verify an immutable staged copy
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

PAPER_DIR = Path(__file__).resolve().parent
REPO_ROOT = PAPER_DIR.parent
SECTIONS_DIR = PAPER_DIR / "sections"
MANIFEST_PATH = PAPER_DIR / "number_manifest.json"
PAPER_MD_PATH = PAPER_DIR / "paper.md"
README_PATH = REPO_ROOT / "README.md"
FACT_SUMMARY_PATH = REPO_ROOT / "verification" / "certificates" / "fact_summary.json"
AXCHECK_LEAN_PATH = REPO_ROOT / "lean" / "lowcharrank" / "axcheck.lean"
AXCHECK_LOG_PATH = REPO_ROOT / "lean" / "lowcharrank" / "axcheck.log"
LEAN_DIR = REPO_ROOT / "lean" / "lowcharrank"

AX_ORDER = {"0": 0, "P": 1, "Q": 2, "PQ": 3}
VALID_STATUSES = {"K", "K+T", "T+R", "R"}
LEAN_NAMESPACE = "LowCharRank."

# Frozen Lean totals (locked to lean/lowcharrank/axcheck.log & Wave-4 modules)
EXPECTED_AX_TOTAL = 788
EXPECTED_AX_COUNTS = {"0": 258, "P": 57, "Q": 38, "PQ": 435}
EXPECTED_SUB_LINES = 13707
EXPECTED_ROOT_LINES = 9
EXPECTED_SWEEP_LINE = (
    "ENV_SWEEP_PASS: total_declarations=2364, public_listed=788 "
    "(534 theorems, 254 defs/types), disallowed=0, axioms_used=[Quot.sound, propext]"
)

# Recursive fact_summary.json boolean gate counts
DESCRIPTIVE_BOOL_KEYS = frozenset({"has_nc_l"})
EXPECTED_DESCRIPTIVE_BOOLS = 23
EXPECTED_PASS_BOOLS = 160

MATH_RESULT_ENVS = ("theorem", "proposition", "corollary", "lemma", "definition", "remark", "fact")
ALL_LABELED_ENVS = MATH_RESULT_ENVS + ("equation", "align")

TABLE_SPECS: list[tuple[str, str, tuple[str, ...]]] = [
    ("01_introduction.tex", "tab:sota", ("table",)),
    ("02_preliminaries.tex", "tab:notation", ("table",)),
    ("04_alternating_and_small_format.tex", "tab:extremal_spectrum", ("table",)),
    ("07_nonclassical_quartics.tex", "tab:s4_and_fusion", ("table",)),
    ("A_artifact_map.tex", "tab:lean_crosswalk", ("longtable",)),
    ("A_artifact_map.tex", "tab:replays", ("table",)),
]

FIGURE_SPECS: list[tuple[str, str]] = [
    ("03_trilinear_bound.tex", "fig:trilinear_q"),
    ("05_order_four_tensor.tex", "fig:order4_pipeline"),
    ("08_weyl_spectral_bridge.tex", "fig:spectral_bridge"),
]

ORDERED_CLAIMS: list[tuple[str, str, list[str]]] = [
    (
        "abstract-core",
        "00_title_abstract.tex",
        [
            r"|\mathcal{M}|\cover(\mathcal{M}) \le 2\sum_{A \in \mathcal{M}} \rank(A)",
            r"|Z|^3 q^{\sr(T)} \le (|A||B|)^3",
            r"\pr_{\FF_{16}}(T) \le 114\,\ar_{\FF_{16}}(T)",
            r"\pr_{\FF_2}(T) \le 2736\,\ar_{\FF_2}(T)",
            r"R_4(P) \le \frac{23}{3}\pr_{\FF_2}(T_P) + 1",
            r"20976\,\ar(T_P) + 1 \le 167808\,b(P) + 1",
        ],
    ),
    (
        "intro-theorems",
        "01_introduction.tex",
        [
            r"|Z|^3 \, q^{\sr(T)} \le (|A|\,|B|)^3,",
            r"\left(\frac{2q-1}{q^2}\right)^3,\; \frac{q^3 + q^2 - 1}{q^5}",
            r"\pr_{\FF_{16}}(T) \le 114\,\ar_{\FF_{16}}(T).",
            r"\pr_{\FF_2}(T) \le 2736\,\ar_{\FF_2}(T).",
            r"566{,}091{,}751{,}333{,}933 / 4{,}976{,}640{,}000{,}000 < 114",
            r"c_p\,\ar(T_P) \le R_3(P) \le 2\tau(T_P) + 1 \le 6\,\ar(T_P) + 1 \le 24\,b(P) + 1,",
            r"R_4(P) \le \frac{23}{3}\pr_{\FF_2}(T_P) + 1, \qquad R_4^{\mathrm{atom}}(P) \le \frac{23}{6}\pr_{\FF_2}(T_P) + 1,",
            r"\frac{1}{12}\,\ar_{\FF_2}(T_P) \le R_4(P) \le 20976\,\ar_{\FF_2}(T_P) + 1 \le 167808\,b(P) + 1.",
            r"p^{-\ar(T_P)} = \EE_{h_1,\dots,h_{d-2} \in \FF_p^n} A\bigl(e(\Delta_{h_1}\cdots\Delta_{h_{d-2}} P)\bigr)^{-2}.",
            r"\log_2 A\bigl((-1)^C\bigr) \ge \max\left\{\frac{1}{2}\,\ar(T_C),\; \frac{1}{4}\max_{h \in \FF_2^n} \rank T_C(h)\right\}.",
        ],
    ),
    (
        "prelim-sharp-bias",
        "02_preliminaries.tex",
        [
            r"\ar(T_P) \le 2^{d-1} b_{<d}(P) \le 2^{d-1} b(P)",
            r"b_{<d}(P) \le \frac{h}{2} R_d(P)",
            r"\ar(T_P) \le 2^{d-2} h R_d(P)",
        ],
    ),
    (
        "trilinear-cover-amgm",
        "03_trilinear_bound.tex",
        [
            r"\rank(A + B) \ge \rank(A) + \rank(B) - c(A, B) - r(A, B).",
            r"|\mathcal{M}| \cdot \cover(\mathcal{M}) \le 2 \sum_{A \in \mathcal{M}} \rank(A).",
            r"M^M \prod_{i=1}^M u_i \le \left(\sum_{i=1}^M u_i\right)^M,",
            r"|Z|\,\sr(T) \le \sum_{b \in B} |L_b|\,s_b + 2 \sum_{a \in A} |K_a|\,r_a.",
        ],
    ),
    (
        "alt-small-census",
        "04_alternating_and_small_format.tex",
        [
            r"\sr(T) \ge \min\bigl\{n,\; \tau(T) + \rho_{\min}(T)\bigr\}.",
            r"\sr(S) = 3\,\tau(S) = 3\,\sr(T).",
            r"\bias(T) = 95/2048",
            r"134{,}217{,}728",
            r"2.409421",
            r"1.947333",
            r"0.677179",
            r"107/8192",
            r"815/32",
            r"1807/262144",
            r"467/16",
        ],
    ),
    (
        "order4-budget-descent",
        "05_order_four_tensor.tex",
        [
            r"\rank M(x, y) \le 4(\ell + c).",
            r"[uv]R(u, v) = D_3 - C_1 B'_2 - C_2 B'_1,",
            r"\rank M'(x, y) \le \left(\frac{2}{q} + \frac{2}{q - 1}\right) B.",
            r"\rho = \frac{1}{8} + 204\left(\frac{31}{120}\right)^7 = \frac{4{,}200{,}194{,}439{,}887}{29{,}859{,}840{,}000{,}000}.",
            r"(33 + 48\Sigma_7) + 114\rho = \frac{566{,}091{,}751{,}333{,}933}{4{,}976{,}640{,}000{,}000} < 114,",
            r"1{,}245{,}208{,}666{,}067 / 4{,}976{,}640{,}000{,}000",
            r"4 \cdot 6 = 24",
            r"\pr_{\FF_2}(T) \le 4 \cdot 114 \cdot 6\,\ar_{\FF_2}(T) = 2736\,\ar_{\FF_2}(T).",
        ],
    ),
    (
        "nc-cubics-p23",
        "06_nonclassical_cubics.tex",
        [
            r"P(x) = P(\pi x) + \sum_{i=1}^k \iota(\ell_i(x))\, (\Delta_{v_i} P)(L_i x).",
            r"\frac{1}{4}\,\ar(T_P) \le R_3(P) \le 2\tau(T_P) + 1 \le 6\,\ar(T_P) + 1 \le 24\,b(P) + 1,",
            r"R_3^{\mathrm{atom}}(P) \le \tau(T_P) \le 3\,\ar(T_P) \le 12\,b(P).",
            r"\frac{1}{2}\,\ar(T_P) \le R_3(P) \le 2\tau(T_P) + 1 \le 6\,\ar(T_P) + 1 \le 24\,b(P) + 1,",
            r"\bias(T_P) = 7/27",
        ],
    ),
    (
        "nc-quartics-s4",
        "07_nonclassical_quartics.tex",
        [
            r"\codim_V(U) \le a + b + c",
            r"\Delta_{x}\Delta_{y}\Delta_{z}\Delta_{w}\!\left(\frac{\iota(q)}{4}\right) = \frac{1}{2}\iota\bigl(\Pf_2(B)(x, y, z, w)\bigr) \pmod 1.",
            r"\frac{\iota(q_1)}{4} + \frac{\iota(q_2)}{4} \equiv \frac{\iota(q_1 \oplus q_2)}{4} + \frac{1}{2}\iota(q_1 q_2) \pmod 1.",
            r"R_4(P) \le 2k + t + 1 \le \frac{23}{3}\pr_{\FF_2}(T_P) + 1,",
            r"\frac{N^2 + 35 N - 28}{8 N^2},",
            r"l + m \ge \frac{1}{4}\rank(B) - \frac{1}{2}.",
        ],
    ),
    (
        "spectral-separations",
        "08_weyl_spectral_bridge.tex",
        [
            r"A\bigl(e(Q)\bigr) = p^{r/2}, \qquad M\bigl(e(Q)\bigr) = p^{-r/2}.",
            r"\Delta_{\min}(\mathcal{T}_W; N) = N^2 \|K_W\|_1 - N \|W\|_1.",
            r"A(f)^2 \|f\|_{U^2}^4",
            r"M(f_m) = \frac{1}{2}, \qquad A(f_m) = 1 + 2^m, \qquad R_3(P_m) = 1",
            r"|\widehat{f}_C(u, v)| = 2^{-m}",
        ],
    ),
]


def fail(msg: str) -> None:
    raise RuntimeError(msg)


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def load_sections(sections_dir: Path = SECTIONS_DIR) -> dict[str, str]:
    out: dict[str, str] = {}
    for p in sorted(sections_dir.glob("*.tex")):
        out[p.name] = p.read_text(encoding="utf-8")
    if not out:
        fail(f"No section files found in {sections_dir}")
    return out


def load_lean_source_digests(lean_dir: Path = LEAN_DIR) -> dict[str, str]:
    out: dict[str, str] = {}
    root_f = lean_dir / "LowCharRank.lean"
    if not root_f.is_file():
        fail(f"Missing Lean root file: {root_f}")
    out["LowCharRank.lean"] = sha256_text(root_f.read_text(encoding="utf-8"))
    for p in sorted((lean_dir / "LowCharRank").glob("*.lean")):
        out[f"LowCharRank/{p.name}"] = sha256_text(p.read_text(encoding="utf-8"))
    if len(out) != 10:
        fail(f"Expected 10 Lean library source files, found {len(out)}")
    return out


def extract_env_block(tex: str, label: str, env_names: tuple[str, ...]) -> str:
    idx = tex.find(f"\\label{{{label}}}")
    if idx < 0:
        fail(f"Label not found: {label}")
    best_start = -1
    best_env = ""
    for env in env_names:
        token = f"\\begin{{{env}}}"
        pos = tex.rfind(token, 0, idx)
        if pos > best_start:
            best_start = pos
            best_env = env
    if best_start < 0:
        fail(f"Enclosing environment {env_names} not found for label {label}")
    end_tok = f"\\end{{{best_env}}}"
    end_pos = tex.find(end_tok, idx)
    if end_pos < 0:
        fail(f"Closing {end_tok} not found for label {label}")
    return tex[best_start : end_pos + len(end_tok)]


def extract_all_math_blocks(sections: dict[str, str]) -> dict[str, str]:
    blocks: dict[str, str] = {}
    env_pat = re.compile(
        r"\\begin\{(" + "|".join(ALL_LABELED_ENVS) + r")\}(.*?)\\end\{\1\}",
        re.DOTALL,
    )
    proof_pat = re.compile(r"\\begin\{proof\}(.*?)\\end\{proof\}", re.DOTALL)

    for fname, tex in sorted(sections.items()):
        for m in env_pat.finditer(tex):
            env = m.group(1)
            full = m.group(0)
            lbl_m = re.search(r"\\label\{([^}]+)\}", full)
            if not lbl_m:
                fail(f"Unlabeled \\begin{{{env}}} in {fname}")
            lbl = lbl_m.group(1)
            key = f"{fname}::{env}::{lbl}"
            if key in blocks:
                fail(f"Duplicate block key: {key}")
            blocks[key] = sha256_text(full)
        for idx, pm in enumerate(proof_pat.finditer(tex), 1):
            key = f"{fname}::proof::{idx:02d}"
            blocks[key] = sha256_text(pm.group(0))
        blocks[f"{fname}::whole"] = sha256_text(tex)
    return blocks


def parse_booktabs_table(block: str) -> tuple[list[str], list[list[str]]]:
    top = block.find("\\toprule")
    mid = block.find("\\midrule", top)
    if top < 0 or mid < 0:
        fail("Missing booktabs header rules (\\toprule/\\midrule)")
    header_raw = block[top + len("\\toprule") : mid].strip()

    if "\\endlastfoot" in block:
        foot_idx = block.find("\\endlastfoot")
        end_idx = block.find("\\end{longtable}", foot_idx)
        if end_idx < 0:
            fail("Missing \\end{longtable} after \\endlastfoot")
        body_raw = block[foot_idx + len("\\endlastfoot") : end_idx].strip()
        fh_idx = block.find("\\endfirsthead")
        eh_idx = block.find("\\endhead")
        if fh_idx < 0 or eh_idx < 0 or eh_idx <= fh_idx:
            fail("Missing \\endfirsthead / \\endhead in longtable")
        cont_block = block[fh_idx:eh_idx]
        c_top = cont_block.find("\\toprule")
        c_mid = cont_block.find("\\midrule", c_top)
        if c_top < 0 or c_mid < 0:
            fail("Missing \\toprule/\\midrule in longtable continuation header")
        cont_hdr_raw = cont_block[c_top + len("\\toprule") : c_mid].strip()
    else:
        bot = block.find("\\bottomrule", mid)
        if bot < 0:
            fail("Missing \\bottomrule")
        body_raw = block[mid + len("\\midrule") : bot].strip()
        cont_hdr_raw = None

    def split_rows(chunk: str) -> list[list[str]]:
        rows: list[list[str]] = []
        cleaned = re.sub(r"\\addlinespace(?:\[[^\]]*\])?", "", chunk)
        for raw_row in cleaned.split("\\\\"):
            line = " ".join(raw_row.strip().split())
            if (
                not line
                or line.startswith("\\multicolumn")
                or line.startswith("\\endfirsthead")
                or line.startswith("\\endhead")
                or line.startswith("\\endfoot")
                or line.startswith("\\endlastfoot")
            ):
                continue
            cells = [" ".join(c.strip().split()) for c in re.split(r"(?<!\\)&", line)]
            rows.append(cells)
        return rows

    h_rows = split_rows(header_raw)
    if not h_rows:
        fail("Empty table header")
    if cont_hdr_raw is not None:
        ch_rows = split_rows(cont_hdr_raw)
        if not ch_rows or ch_rows[0] != h_rows[0]:
            fail(f"longtable continuation header mismatch: {ch_rows} != {h_rows}")
    b_rows = split_rows(body_raw)
    if not b_rows:
        fail("Empty table body")
    return h_rows[0], b_rows


def extract_ordered_tokens(text: str, ordered_patterns: list[str], context: str) -> list[str]:
    pos = 0
    matched: list[str] = []
    for pat in ordered_patterns:
        idx = text.find(pat, pos)
        if idx < 0:
            fail(f"[{context}] Ordered token not found after pos {pos}: {pat!r}")
        matched.append(pat)
        pos = idx + len(pat)
    return matched


def extract_figure_signature(tex: str, label: str) -> dict[str, object]:
    block = extract_env_block(tex, label, ("figure",))
    tikz_m = re.search(r"\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}", block, re.DOTALL)
    if not tikz_m:
        fail(f"No tikzpicture inside figure {label}")
    tikz = tikz_m.group(0)
    coords = re.findall(r"coordinates\s*\{([^}]+)\}", tikz)
    nodes = re.findall(
        r"\\node(?:\[[^\]]*\])?(?:\s*\([^)]*\))?(?:\s*at\s*\([^)]*\))?\s*\{([^{}]*(?:\{[^{}]*\}[^{}]*)*)\}",
        tikz,
    )
    plots = re.findall(r"\\addplot(?:\[[^\]]*\])?\s*\{([^}]+)\}", tikz)
    legends = re.findall(r"\\addlegendentry\{([^}]+)\}", tikz)
    domains = re.findall(r"domain=([^,\]\s]+)", tikz)
    caption_m = re.search(r"\\caption\{(.*?)\}\\label\{" + re.escape(label) + r"\}", block, re.DOTALL)
    caption = caption_m.group(1) if caption_m else ""
    sig_payload = json.dumps(
        {
            "label": label,
            "tikz_norm": tikz,
            "coords": coords,
            "plots": plots,
            "nodes": nodes,
            "legends": legends,
            "domains": domains,
            "caption": caption,
        },
        sort_keys=True,
    )
    return {
        "label": label,
        "coords_count": len(coords),
        "plots_count": len(plots),
        "nodes_count": len(nodes),
        "legends_count": len(legends),
        "domains_count": len(domains),
        "digest": sha256_text(sig_payload),
    }


def extract_lean_crosswalk_rows(tex: str) -> tuple[list[str], list[dict[str, object]]]:
    block = extract_env_block(tex, "tab:lean_crosswalk", ("longtable",))
    _, rows = parse_booktabs_table(block)
    all_decls: list[str] = []
    parsed_rows: list[dict[str, object]] = []
    for cells in rows:
        if len(cells) != 5:
            fail(f"Malformed tab:lean_crosswalk row (expected 5 cols, got {len(cells)}): {cells}")
        res_col, mod_col, decl_col, status_col, ax_col = cells
        if status_col not in VALID_STATUSES:
            fail(f"Invalid status tag {status_col!r} in tab:lean_crosswalk row {res_col!r}")
        raw_ids = re.findall(r"\\id\{([^}]+)\}", decl_col)
        row_decls: list[str] = []
        for raw in raw_ids:
            clean = raw.replace("\\_", "_")
            if clean.endswith(".py") or clean in {"0", "P", "Q", "PQ", "K", "K+T", "T+R", "R", "n/a"}:
                continue
            row_decls.append(clean)
            all_decls.append(clean)
        parsed_rows.append(
            {
                "result": res_col,
                "module": mod_col,
                "decls": row_decls,
                "status": status_col,
                "axioms": ax_col,
            }
        )
    return all_decls, parsed_rows


def parse_axcheck_lean(ax_lean_text: str) -> list[str]:
    """Parse axcheck.lean #print axioms directives and listedPublic inventory; enforce exact equality."""
    if not re.search(r"^import\s+LowCharRank\b", ax_lean_text, re.MULTILINE):
        fail("axcheck.lean missing 'import LowCharRank'")
    if "Lean.collectAxioms" not in ax_lean_text:
        fail("axcheck.lean missing dynamic Lean.collectAxioms environment sweep")

    print_syms: list[str] = []
    seen_print: set[str] = set()
    for raw in ax_lean_text.splitlines():
        line = raw.strip()
        m = re.match(r"^#print\s+axioms\s+([A-Za-z0-9_.']+)$", line)
        if m:
            sym = m.group(1)
            if not sym.startswith(LEAN_NAMESPACE):
                fail(f"Unexpected namespace in axcheck.lean #print axioms: {sym!r}")
            if sym in seen_print:
                fail(f"Duplicate #print axioms symbol in axcheck.lean: {sym!r}")
            seen_print.add(sym)
            print_syms.append(sym)
    if len(print_syms) != EXPECTED_AX_TOTAL:
        fail(f"axcheck.lean #print axioms count {len(print_syms)} != expected {EXPECTED_AX_TOTAL}")

    m_list = re.search(r"let\s+listedPublic\s*:\s*List\s+Name\s*:=\s*\[(.*?)\]", ax_lean_text, re.DOTALL)
    if not m_list:
        fail("axcheck.lean missing listedPublic inventory")
    listed_syms = re.findall(r"`([A-Za-z0-9_.']+)", m_list.group(1))
    if len(set(listed_syms)) != len(listed_syms):
        fail("Duplicate symbol in axcheck.lean listedPublic")
    if listed_syms != print_syms:
        fail(
            f"axcheck.lean listedPublic ({len(listed_syms)}) != #print axioms ({len(print_syms)})"
        )
    return print_syms


def parse_axcheck_log(ax_text: str) -> tuple[list[str], dict[str, str]]:
    """Parse Lean #print axioms output preserving order; fail closed on Classical.choice, sorryAx, or bad namespace."""
    for forbidden in ("Classical.choice", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
        if forbidden in ax_text:
            fail(f"Forbidden axiom/trust marker in axcheck.log: {forbidden}")
    ax_order: list[str] = []
    ax_map: dict[str, str] = {}
    sweep_found = False
    re_none = re.compile(r"^'([A-Za-z0-9_.']+)' does not depend on any axioms$")
    re_deps = re.compile(r"^'([A-Za-z0-9_.']+)' depends on axioms: \[([^\]]*)\]$")
    for raw in ax_text.splitlines():
        line = raw.strip()
        if not line or line.startswith("--"):
            continue
        if line.startswith("ENV_SWEEP_PASS:"):
            if line != EXPECTED_SWEEP_LINE:
                fail(f"axcheck.log ENV_SWEEP_PASS mismatch: {line!r} != {EXPECTED_SWEEP_LINE!r}")
            sweep_found = True
            continue
        m0 = re_none.match(line)
        if m0:
            name = m0.group(1)
            if not name.startswith(LEAN_NAMESPACE):
                fail(f"Unexpected namespace in axcheck.log: {name!r}")
            if name in ax_map:
                fail(f"Duplicate declaration in axcheck.log: {name!r}")
            ax_order.append(name)
            ax_map[name] = "0"
            continue
        m1 = re_deps.match(line)
        if m1:
            name = m1.group(1)
            if not name.startswith(LEAN_NAMESPACE):
                fail(f"Unexpected namespace in axcheck.log: {name!r}")
            if name in ax_map:
                fail(f"Duplicate declaration in axcheck.log: {name!r}")
            deps = [d.strip() for d in m1.group(2).split(",") if d.strip()]
            dep_set = set(deps)
            if not dep_set.issubset({"propext", "Quot.sound"}):
                fail(f"Disallowed axioms for {name!r}: {deps}")
            code = ("P" if "propext" in dep_set else "") + ("Q" if "Quot.sound" in dep_set else "")
            ax_order.append(name)
            ax_map[name] = code or "0"
            continue
        fail(f"Unrecognized line in axcheck.log: {line!r}")

    if not sweep_found:
        fail("axcheck.log missing expected ENV_SWEEP_PASS dynamic sweep line")
    if len(ax_map) != EXPECTED_AX_TOTAL:
        fail(f"axcheck.log decl count {len(ax_map)} != expected {EXPECTED_AX_TOTAL}")
    counts = {k: 0 for k in AX_ORDER}
    for code in ax_map.values():
        counts[code] += 1
    if counts != EXPECTED_AX_COUNTS:
        fail(f"axcheck.log axiom profile {counts} != expected {EXPECTED_AX_COUNTS}")
    return ax_order, ax_map


def validate_paper_md(md_text: str, crosswalk_rows: list[dict[str, object]]) -> str:
    if "| — |" in md_text or "| – |" in md_text:
        fail("paper.md contains non-ASCII dash inside GFM table separator")
    if "–verify" in md_text or "—verify" in md_text or "–mutate" in md_text or "–compile" in md_text:
        fail("paper.md contains non-ASCII dash inside CLI flag")

    raw_macro_re = re.compile(
        r"\\(?:sr|pr|ar|FF|TT|EE|CC|ZZ|NN|RR|RM|Poly|qwlin|cover|bias|row|im|Pf|Sym|codim|supp|rad|gr|CR)\b"
    )
    m_raw = raw_macro_re.search(md_text)
    if m_raw:
        fail(f"paper.md contains raw unexpanded custom TeX macro: {m_raw.group(0)!r}")

    for lineno, line in enumerate(md_text.splitlines(), 1):
        if line.startswith("|") and line.endswith("|"):
            for math_seg in re.findall(r"\$([^$]+)\$", line):
                if "|" in math_seg:
                    fail(f"paper.md:{lineno} unescaped '|' inside inline math in GFM table row: {math_seg!r}")

    required_cmds = [
        "cd lean/lowcharrank && lake build && lake env lean axcheck.lean",
        "PYTHONOPTIMIZE=1 python -B -X utf8 -W error verification/run_all.py --verify",
        "PYTHONOPTIMIZE=1 python -B -X utf8 -W error verification/independent/rebuild_facts.py",
        "python -B -X utf8 paper/verify_paper_numbers.py --mutate",
        "python -B -X utf8 paper/build_paper.py --self-test",
        "python -B -X utf8 paper/build_paper.py --compile-only",
    ]
    for cmd in required_cmds:
        if cmd not in md_text:
            fail(f"paper.md missing exact reproduction command: {cmd!r}")

    for row in crosswalk_rows:
        for decl in row["decls"]:
            if f"`{decl}`" not in md_text:
                fail(f"paper.md missing crosswalk declaration `{decl}`")
        status = str(row["status"])
        ax = str(row["axioms"])
        if f"| {status} | {ax} |" not in md_text:
            fail(f"paper.md missing crosswalk status/axiom tuple '| {status} | {ax} |'")

    return sha256_text(md_text)


def validate_readme(readme_text: str) -> str:
    required_tokens = [
        "Dual-Rail Carrier Program",
        "10.5281/zenodo.24722581",
        "10.5281/zenodo.25030209",
        "10.5281/zenodo.25265366",
        "2736",
        "167808",
        "566{,}091{,}751{,}333{,}933",
        "paper/verify_paper_numbers.py --mutate",
        "paper/build_paper.py --self-test",
        "paper/build_paper.py --compile-only",
    ]
    for tok in required_tokens:
        if tok not in readme_text:
            fail(f"README.md missing required token: {tok!r}")
    if re.search(r"Companion\s+(?:Release\s+)?#?(?:25|26)\b", readme_text):
        fail("README.md must not hardcode a series index (#25/#26)")
    return sha256_text(readme_text)


def build_snapshot(
    sections: dict[str, str],
    paper_md_text: str,
    readme_text: str,
    paper_tex_text: str,
    refs_bib_text: str,
    lean_source_digests: dict[str, str],
    axcheck_lean_text: str,
    axcheck_log_text: str,
) -> dict[str, object]:
    tables: dict[str, dict[str, object]] = {}
    for fname, lbl, envs in TABLE_SPECS:
        block = extract_env_block(sections[fname], lbl, envs)
        hdr, rows = parse_booktabs_table(block)
        tables[lbl] = {"file": fname, "header": hdr, "rows": rows}

    figures: dict[str, dict[str, object]] = {}
    for fname, lbl in FIGURE_SPECS:
        figures[lbl] = extract_figure_signature(sections[fname], lbl)

    claims: dict[str, list[str]] = {}
    for cid, fname, pats in ORDERED_CLAIMS:
        claims[cid] = extract_ordered_tokens(sections[fname], pats, cid)

    crosswalk_decls, crosswalk_rows = extract_lean_crosswalk_rows(sections["A_artifact_map.tex"])
    math_blocks = extract_all_math_blocks(sections)
    md_sha = validate_paper_md(paper_md_text, crosswalk_rows)
    readme_sha = validate_readme(readme_text)
    lean_print_syms = parse_axcheck_lean(axcheck_lean_text)

    return {
        "tables": tables,
        "figures": figures,
        "claims": claims,
        "math_blocks": math_blocks,
        "crosswalk_decls": crosswalk_decls,
        "crosswalk_rows": crosswalk_rows,
        "paper_md_sha256": md_sha,
        "readme_sha256": readme_sha,
        "paper_tex_sha256": sha256_text(paper_tex_text),
        "references_bib_sha256": sha256_text(refs_bib_text),
        "lean_source_sha256": lean_source_digests,
        "axcheck_lean_sha256": sha256_text(axcheck_lean_text),
        "axcheck_log_sha256": sha256_text(axcheck_log_text),
        "axcheck_decl_inventory": lean_print_syms,
    }


def _strip_dollar(cell: str) -> str:
    return cell.strip().strip("$").strip()


def audit_fact_booleans_recursive(facts_obj: object) -> tuple[int, int]:
    """Recursively enforce val is True on EVERY pass-valued boolean in fact_summary.json,
    excluding only the explicit DESCRIPTIVE_BOOL_KEYS allowlist.
    """
    pass_count = 0
    desc_count = 0

    def walk(obj: object, path: str, leaf_key: str) -> None:
        nonlocal pass_count, desc_count
        if isinstance(obj, dict):
            for k, v in obj.items():
                walk(v, f"{path}.{k}" if path else str(k), str(k))
        elif isinstance(obj, list):
            for idx, v in enumerate(obj):
                walk(v, f"{path}[{idx}]", leaf_key)
        elif isinstance(obj, bool):
            if leaf_key in DESCRIPTIVE_BOOL_KEYS:
                desc_count += 1
            else:
                if obj is not True:
                    fail(f"fact_summary.json recursive boolean check failed: {path} = {obj!r}")
                pass_count += 1

    walk(facts_obj, "facts", "")
    if desc_count != EXPECTED_DESCRIPTIVE_BOOLS:
        fail(
            f"fact_summary.json descriptive boolean count {desc_count} != expected {EXPECTED_DESCRIPTIVE_BOOLS}"
        )
    if pass_count != EXPECTED_PASS_BOOLS:
        fail(
            f"fact_summary.json pass boolean count {pass_count} != expected {EXPECTED_PASS_BOOLS}"
        )
    return pass_count, desc_count


def verify_against_sources(
    snap: dict[str, object],
    axcheck_text: str | None = None,
    axcheck_lean_text: str | None = None,
    fact_summary: dict[str, object] | None = None,
) -> None:
    # 1. Verify frozen Lean axcheck.lean <-> axcheck.log exact symbol equality & line counts (fail-closed)
    if not AXCHECK_LOG_PATH.is_file():
        fail(f"Missing frozen axcheck.log: {AXCHECK_LOG_PATH}")
    if axcheck_lean_text is None:
        if not AXCHECK_LEAN_PATH.is_file():
            fail(f"Missing frozen axcheck.lean: {AXCHECK_LEAN_PATH}")
        axcheck_lean_text = AXCHECK_LEAN_PATH.read_text(encoding="utf-8")
    lean_print_syms = parse_axcheck_lean(axcheck_lean_text)

    sub_lines = sum(
        len(p.read_text(encoding="utf-8").splitlines())
        for p in sorted((LEAN_DIR / "LowCharRank").glob("*.lean"))
    )
    root_lines = len((LEAN_DIR / "LowCharRank.lean").read_text(encoding="utf-8").splitlines())
    if sub_lines != EXPECTED_SUB_LINES or root_lines != EXPECTED_ROOT_LINES:
        fail(
            f"Lean line-count mismatch: submodules={sub_lines} (expected {EXPECTED_SUB_LINES}), "
            f"root={root_lines} (expected {EXPECTED_ROOT_LINES})"
        )
    if axcheck_text is None:
        axcheck_text = AXCHECK_LOG_PATH.read_text(encoding="utf-8")
    log_syms, ax_map = parse_axcheck_log(axcheck_text)
    if lean_print_syms != log_syms:
        fail(
            f"axcheck.lean <-> axcheck.log symbol-set mismatch "
            f"(lean={len(lean_print_syms)}, log={len(log_syms)})"
        )
    short_to_full: dict[str, list[str]] = {}
    for full_name in ax_map:
        short = full_name.split(".")[-1]
        short_to_full.setdefault(short, []).append(full_name)
    for row in snap["crosswalk_rows"]:
        if row["status"] in {"R", "T+R"}:
            continue
        expected_ax = str(row["axioms"])
        allowed_codes = {c.strip() for c in expected_ax.split(",")}
        row_codes: set[str] = set()
        for decl in row["decls"]:
            matches = short_to_full.get(decl, [])
            if not matches:
                fail(f"Crosswalk Lean declaration not found in axcheck.log: {decl!r}")
            for fn in matches:
                row_codes.add(ax_map[fn])
        if row_codes and row_codes != allowed_codes:
            fail(
                f"Crosswalk axiom mismatch for {row['result']!r}: "
                f"axcheck.log has {sorted(row_codes)}, table claims {sorted(allowed_codes)}"
            )

    # 2. Verify against verification/certificates/fact_summary.json (ALL 160 booleans + Table 4 live binding!)
    if fact_summary is None:
        if not FACT_SUMMARY_PATH.is_file():
            fail(f"Missing frozen fact_summary.json: {FACT_SUMMARY_PATH}")
        fact_summary = json.loads(FACT_SUMMARY_PATH.read_text(encoding="utf-8"))
    facts = fact_summary.get("facts", {})
    f1 = facts.get("fact_1", {})
    f2 = facts.get("fact_2", {})
    f3 = facts.get("fact_3", {})
    f5 = facts.get("fact_5", {})
    f6 = facts.get("fact_6", {})

    # 2a. Recursive fail-closed pass-boolean gate over ALL 160 pass flags in fact_summary.json
    audit_fact_booleans_recursive(facts)

    if f1.get("grand_theorem_b1", {}).get("nonzero_2x2x2_strict_count") != 255:
        fail("fact_summary.json nonzero_2x2x2_strict_count != 255")

    # 2b. Core exact numeric invariants
    bud = f3.get("f16_schur_interp_and_budget", {})
    if bud.get("proj_step_factor") != "31/120":
        fail("fact_summary.json proj_step_factor mismatch")
    if bud.get("proj_rho") != "4200194439887/29859840000000":
        fail("fact_summary.json proj_rho mismatch")
    if bud.get("proj_budget_lhs") != "566091751333933/4976640000000":
        fail("fact_summary.json proj_budget_lhs mismatch")
    if bud.get("proj_budget_margin") != "1245208666067/4976640000000":
        fail("fact_summary.json proj_budget_margin mismatch")
    if bud.get("f16_pr_const") != 114 or bud.get("f2_pr_const") != 2736:
        fail("fact_summary.json f16/f2 pr const mismatch")
    gibbs_map = f3.get("gibbs_and_uniformization", {})
    if sum(int(v.get("uniformization_checks", 0)) for v in gibbs_map.values()) != 21301:
        fail("fact_summary.json uniformization_checks sum != 21301")
    if f3.get("f16_rank24_and_descent", {}).get("f16_triple_rank24_verified") != 4096:
        fail("fact_summary.json f16_triple_rank24_verified mismatch")
    if f2.get("census_3x3x3_f2", {}).get("total_orbits") != 28 or f2.get("census_3x3x3_f2", {}).get("triples_scanned") != 9144:
        fail("fact_summary.json 3x3x3 census mismatch")
    if f2.get("alternating_orbits_and_golay", {}).get("burnside_alt_nonzero_counts_n3_to_7") != [1, 1, 2, 5, 11]:
        fail("fact_summary.json Burnside alternating orbit counts mismatch")
    if f2.get("alternating_orbits_and_golay", {}).get("o710_witness", {}).get("bias") != "95/2048":
        fail("fact_summary.json O_7.10 bias mismatch")
    if f2.get("alternating_orbits_and_golay", {}).get("golay_g22", {}).get("A_mass") != "815/32":
        fail("fact_summary.json Golay g22 A_mass mismatch")
    if f2.get("alternating_orbits_and_golay", {}).get("golay_G24", {}).get("A_mass") != "467/16":
        fail("fact_summary.json Golay G24 A_mass mismatch")
    if f5.get("z16_and_lemmas_7_8", {}).get("pairing_perm_covariance_checks") != 3136:
        fail("fact_summary.json pairing_perm_covariance_checks != 3136")
    if f5.get("fusion_and_carry_leakage", {}).get("fusion_cases_verified") != 7:
        fail("fact_summary.json fusion_cases_verified mismatch")
    if f5.get("s4_decomposition_and_separation", {}).get("intrinsic_pr_T_S4_n_ge_4") != 3:
        fail("fact_summary.json intrinsic_pr_T_S4_n_ge_4 != 3")
    if f5.get("theorem_parameters_d4", {}).get("r4_tz_le_167808b_plus_1") != [167808, 1]:
        fail("fact_summary.json r4_tz_le_167808b_plus_1 mismatch")
    if f5.get("theorem_parameters_d4", {}).get("r4_tz_le_23_3_pr_plus_1") != [23, 3, 1]:
        fail("fact_summary.json r4_tz_le_23_3_pr_plus_1 mismatch")
    if f6.get("binary_cubic_collision_defect_bridge", {}).get("total_derivatives_verified") != 4888:
        fail("fact_summary.json total_derivatives_verified mismatch")

    # 2c. Live-bind EVERY cell of ALL 8 rows of Table 4 (tab:s4_and_fusion) to fact_summary.json!
    tab4_rows = snap["tables"]["tab:s4_and_fusion"]["rows"]
    if len(tab4_rows) != 8:
        fail(f"Expected 8 rows in tab:s4_and_fusion, got {len(tab4_rows)}")
    w_by_name = {w["name"]: w for w in f5.get("fusion_and_carry_leakage", {}).get("fusion_witnesses", [])}
    clean_s4_w = w_by_name.get("cl_S4_clean_n=6")
    if clean_s4_w is None:
        fail("Missing cl_S4_clean_n=6 fusion witness in fact_summary.json")
    clean_s4_tuple = f"({clean_s4_w['k_final']}, {clean_s4_w['t_U']}, {clean_s4_w['eps']}, {clean_s4_w['s_prime']})"

    s4_by_n = {r["n"]: r for r in f5.get("s4_decomposition_and_separation", {}).get("s4_table_n4_to_14", [])}
    for row_idx, n_val in enumerate((4, 6, 7, 8)):
        row = tab4_rows[row_idx]
        rec = s4_by_n.get(n_val)
        if rec is None:
            fail(f"Missing S_4 n={n_val} in fact_summary.json")
        if _strip_dollar(row[1]) != str(clean_s4_w["phase_depth"]):
            fail(f"Table 4 S_4 n={n_val} depth mismatch: printed {row[1]!r} != {clean_s4_w['phase_depth']!r}")
        if _strip_dollar(row[2]) != str(rec["intrinsic_pr_T_S4"]):
            fail(f"Table 4 S_4 n={n_val} pr mismatch: printed {row[2]!r} != {rec['intrinsic_pr_T_S4']}")
        if _strip_dollar(row[3]) != clean_s4_tuple:
            fail(f"Table 4 S_4 n={n_val} tuple mismatch: printed {row[3]!r} != {clean_s4_tuple!r}")
        if _strip_dollar(row[4]) != str(clean_s4_w["atoms_built"]):
            fail(f"Table 4 S_4 n={n_val} atoms mismatch: printed {row[4]!r} != {clean_s4_w['atoms_built']}")
        if _strip_dollar(row[5]) != str(rec["nonclassical_R4"]):
            fail(f"Table 4 S_4 n={n_val} R4 mismatch: printed {row[5]!r} != {rec['nonclassical_R4']}")
        s_cl = abs(int(rec["S_cl"]))
        denom = 1 << n_val
        if s_cl == 0:
            exp_bias = "0"
        else:
            from math import gcd
            g = gcd(s_cl, denom)
            exp_bias = f"{s_cl // g}/{denom // g}"
        if _strip_dollar(row[6]) != exp_bias:
            fail(f"Table 4 S_4 n={n_val} bias mismatch: printed {row[6]!r} != {exp_bias!r}")

    witness_map = [
        (4, "cl_S4+nonsym_V_gauge_n=6"),
        (5, "ALL4DEPTH_S4+CCS+CT+R4"),
        (6, "ALL4DEPTH_2xDivSq_collapse"),
        (7, "S4+(1/16)|x0|_inside_22"),
    ]
    for row_idx, wname in witness_map:
        row = tab4_rows[row_idx]
        w = w_by_name.get(wname)
        if w is None:
            fail(f"Missing fusion witness {wname!r} in fact_summary.json")
        if _strip_dollar(row[1]) != str(w["phase_depth"]):
            fail(f"Table 4 witness {wname} depth mismatch: printed {row[1]!r} != {w['phase_depth']!r}")
        if _strip_dollar(row[2]) != str(w["r_witness"]):
            fail(f"Table 4 witness {wname} input r mismatch: printed {row[2]!r} != {w['r_witness']}")
        exp_tuple = f"({w['k_final']}, {w['t_U']}, {w['eps']}, {w['s_prime']})"
        if _strip_dollar(row[3]) != exp_tuple:
            fail(f"Table 4 witness {wname} tuple mismatch: printed {row[3]!r} != {exp_tuple!r}")
        if _strip_dollar(row[4]) != str(w["atoms_built"]):
            fail(f"Table 4 witness {wname} atoms mismatch: printed {row[4]!r} != {w['atoms_built']}")
        if _strip_dollar(row[5]) != str(w["factors_built"]):
            fail(f"Table 4 witness {wname} factors mismatch: printed {row[5]!r} != {w['factors_built']}")
        if _strip_dollar(row[6]) != str(w["bias_table_str"]):
            fail(f"Table 4 witness {wname} bias mismatch: printed {row[6]!r} != {w['bias_table_str']!r}")


def verify_snapshot_against_manifest(
    sections: dict[str, str],
    manifest: dict[str, object],
    paper_md_text: str,
    readme_text: str,
    paper_tex_text: str,
    refs_bib_text: str,
    lean_source_digests: dict[str, str],
    axcheck_text: str | None = None,
    axcheck_lean_text: str | None = None,
    fact_summary: dict[str, object] | None = None,
) -> None:
    required_keys = (
        "tables",
        "figures",
        "claims",
        "math_blocks",
        "crosswalk_decls",
        "crosswalk_rows",
        "paper_md_sha256",
        "readme_sha256",
        "paper_tex_sha256",
        "references_bib_sha256",
        "lean_source_sha256",
        "axcheck_lean_sha256",
        "axcheck_log_sha256",
        "axcheck_decl_inventory",
    )
    for k in required_keys:
        if k not in manifest:
            fail(f"Manifest missing required key: {k!r}")

    ax_lean_use = AXCHECK_LEAN_PATH.read_text(encoding="utf-8") if axcheck_lean_text is None else axcheck_lean_text
    ax_log_use = AXCHECK_LOG_PATH.read_text(encoding="utf-8") if axcheck_text is None else axcheck_text

    snap = build_snapshot(
        sections,
        paper_md_text=paper_md_text,
        readme_text=readme_text,
        paper_tex_text=paper_tex_text,
        refs_bib_text=refs_bib_text,
        lean_source_digests=lean_source_digests,
        axcheck_lean_text=ax_lean_use,
        axcheck_log_text=ax_log_use,
    )
    verify_against_sources(
        snap,
        axcheck_text=ax_log_use,
        axcheck_lean_text=ax_lean_use,
        fact_summary=fact_summary,
    )

    for k in required_keys:
        if snap[k] != manifest[k]:
            fail(f"Manifest mismatch in {k!r}")


def run_mutations(
    sections: dict[str, str],
    manifest: dict[str, object],
    paper_md_text: str,
    readme_text: str,
    paper_tex_text: str,
    refs_bib_text: str,
    lean_source_digests: dict[str, str],
) -> None:
    ax_orig = AXCHECK_LOG_PATH.read_text(encoding="utf-8")
    ax_lean_orig = AXCHECK_LEAN_PATH.read_text(encoding="utf-8")
    fact_orig = json.loads(FACT_SUMMARY_PATH.read_text(encoding="utf-8"))

    text_mutations: list[tuple[str, str, str, str]] = [
        ("thm1-exp-3-to-4", "01_introduction.tex", r"|Z|^3 \, q^{\sr(T)} \le (|A|\,|B|)^3,", r"|Z|^4 \, q^{\sr(T)} \le (|A|\,|B|)^3,"),
        ("thm2-f16-114-to-115", "01_introduction.tex", r"\pr_{\FF_{16}}(T) \le 114\,\ar_{\FF_{16}}(T).", r"\pr_{\FF_{16}}(T) \le 115\,\ar_{\FF_{16}}(T)."),
        ("thm2-f2-2736-to-2737", "01_introduction.tex", r"\pr_{\FF_2}(T) \le 2736\,\ar_{\FF_2}(T).", r"\pr_{\FF_2}(T) \le 2737\,\ar_{\FF_2}(T)."),
        ("thm3-167808-to-167809", "01_introduction.tex", r"167808\,b(P) + 1.", r"167809\,b(P) + 1."),
        ("thm4-ineq-flip", "01_introduction.tex", r"\log_2 A\bigl((-1)^C\bigr) \ge \max", r"\log_2 A\bigl((-1)^C\bigr) \le \max"),
        ("tab1-sota-swap", "01_introduction.tex", r"$\sr \le 3\ar$ (strict for $T\neq 0$)", r"$\sr \le 4\ar$ (strict for $T\neq 0$)"),
        ("lem26-exp-2dm1", "02_preliminaries.tex", r"\ar(T_P) \le 2^{d-1} b_{<d}(P)", r"\ar(T_P) \le 2^{d} b_{<d}(P)"),
        ("thm32-const-2-to-3", "03_trilinear_bound.tex", r"|\mathcal{M}| \cdot \cover(\mathcal{M}) \le 2 \sum_{A \in \mathcal{M}} \rank(A).", r"|\mathcal{M}| \cdot \cover(\mathcal{M}) \le 3 \sum_{A \in \mathcal{M}} \rank(A)."),
        ("fig1-coord-flip", "03_trilinear_bound.tex", "(2,2.4094)", "(2,2.5094)"),
        ("fig1-legend-flip", "03_trilinear_bound.tex", r"\addlegendentry{Theorem~\ref{thm:main_trilinear} (strict upper bound): $3$}", r"\addlegendentry{Theorem~\ref{thm:main_trilinear} (strict upper bound): $4$}"),
        ("tab3-rounding-flip", "04_alternating_and_small_format.tex", "$2.409421$", "$2.409429$"),
        ("prop43-bias-flip", "04_alternating_and_small_format.tex", r"\bias(T) = 95/2048", r"\bias(T) = 97/2048"),
        ("order4-budget-num", "05_order_four_tensor.tex", r"566{,}091{,}751{,}333{,}933", r"566{,}091{,}751{,}333{,}939"),
        ("order4-rank24-to-25", "05_order_four_tensor.tex", "4 \\cdot 6 = 24", "4 \\cdot 6 = 25"),
        ("nc-cubic-c2-flip", "06_nonclassical_cubics.tex", r"\frac{1}{4}\,\ar(T_P) \le R_3(P)", r"\frac{1}{3}\,\ar(T_P) \le R_3(P)"),
        ("nc-quartic-23-3-flip", "07_nonclassical_quartics.tex", r"\frac{23}{3}\pr_{\FF_2}(T_P) + 1", r"\frac{25}{3}\pr_{\FF_2}(T_P) + 1"),
        ("s4-lb-ineq-flip", "07_nonclassical_quartics.tex", r"l + m \ge \frac{1}{4}\rank(B) - \frac{1}{2}.", r"l + m \le \frac{1}{4}\rank(B) - \frac{1}{2}."),
        ("tab4-s4-n4-pr-corrupt", "07_nonclassical_quartics.tex", "$S_4$ ($n = 4$) & $1/2$ & $3$", "$S_4$ ($n = 4$) & $1/2$ & $1$"),
        ("tab4-s4-n4-depth-corrupt", "07_nonclassical_quartics.tex", "$S_4$ ($n = 4$) & $1/2$ & $3$", "$S_4$ ($n = 4$) & $1/4$ & $3$"),
        ("tab4-s4-n4-tuple-corrupt", "07_nonclassical_quartics.tex", "$S_4$ ($n = 4$) & $1/2$ & $3$ & $(0, 1, 1, 0)$", "$S_4$ ($n = 4$) & $1/2$ & $3$ & $(1, 1, 1, 0)$"),
        ("tab4-s4-n4-atoms-corrupt", "07_nonclassical_quartics.tex", "$S_4$ ($n = 4$) & $1/2$ & $3$ & $(0, 1, 1, 0)$ & $1$", "$S_4$ ($n = 4$) & $1/2$ & $3$ & $(0, 1, 1, 0)$ & $2$"),
        ("tab4-witness-r-corrupt", "07_nonclassical_quartics.tex", r"$\mathrm{ALL4DEPTH\_2xDivSq\_collapse}$ & $1/16$ & $11$", r"$\mathrm{ALL4DEPTH\_2xDivSq\_collapse}$ & $1/16$ & $8$"),
        ("tab4-witness-depth-corrupt", "07_nonclassical_quartics.tex", r"$\mathrm{ALL4DEPTH\_2xDivSq\_collapse}$ & $1/16$ & $11$", r"$\mathrm{ALL4DEPTH\_2xDivSq\_collapse}$ & $1/8$ & $11$"),
        ("tab4-witness-bias-corrupt", "07_nonclassical_quartics.tex", r"$\mathrm{ALL4DEPTH\_2xDivSq\_collapse}$ & $1/16$ & $11$ & $(2, 2, 1, 1)$ & $4$ & $7$ & nonzero", r"$\mathrm{ALL4DEPTH\_2xDivSq\_collapse}$ & $1/16$ & $11$ & $(2, 2, 1, 1)$ & $4$ & $7$ & $0$"),
        ("fig3-domain-flip", "08_weyl_spectral_bridge.tex", "domain=1.0:7.5", "domain=1.0:8.5"),
        ("sep1-A-flip", "08_weyl_spectral_bridge.tex", r"A(f_m) = 1 + 2^m", r"A(f_m) = 2 + 2^m"),
        ("crosswalk-cont-hdr-swap", "A_artifact_map.tex", "Manuscript result & Module & Declarations / scripts & Status & Ax.", "Module & Manuscript result & Declarations / scripts & Status & Ax."),
        ("crosswalk-status-flip", "A_artifact_map.tex", r"\id{weighted_amgm_nat_strict} & K & PQ", r"\id{weighted_amgm_nat_strict} & K+T & PQ"),
        ("crosswalk-ax-flip", "A_artifact_map.tex", r"\id{weighted_amgm_nat_strict} & K & PQ", r"\id{weighted_amgm_nat_strict} & K & P"),
    ]

    total = 0
    for kind, fname, old, new in text_mutations:
        total += 1
        if old not in sections[fname]:
            fail(f"Mutation setup error ({kind}): target string missing from {fname}")
        mutated = dict(sections)
        mutated[fname] = sections[fname].replace(old, new, 1)
        rejected = False
        try:
            verify_snapshot_against_manifest(
                mutated, manifest, paper_md_text=paper_md_text, readme_text=readme_text,
                paper_tex_text=paper_tex_text, refs_bib_text=refs_bib_text,
                lean_source_digests=lean_source_digests,
                axcheck_text=ax_orig, axcheck_lean_text=ax_lean_orig, fact_summary=fact_orig,
            )
        except RuntimeError:
            rejected = True
        if not rejected:
            fail(f"Mutation FAILED TO REJECT: {kind}")

    # Genuine figure swap between Fig 1 and Fig 3
    total += 1
    f1_sec = sections["03_trilinear_bound.tex"]
    f3_sec = sections["08_weyl_spectral_bridge.tex"]
    m1 = re.search(r"\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}", f1_sec, re.DOTALL)
    m3 = re.search(r"\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}", f3_sec, re.DOTALL)
    if not m1 or not m3:
        fail("Mutation setup error (genuine-figure-swap): missing tikzpicture")
    mutated = dict(sections)
    mutated["03_trilinear_bound.tex"] = f1_sec[: m1.start()] + m3.group(0) + f1_sec[m1.end() :]
    mutated["08_weyl_spectral_bridge.tex"] = f3_sec[: m3.start()] + m1.group(0) + f3_sec[m3.end() :]
    rejected = False
    try:
        verify_snapshot_against_manifest(
            mutated, manifest, paper_md_text=paper_md_text, readme_text=readme_text,
            paper_tex_text=paper_tex_text, refs_bib_text=refs_bib_text,
            lean_source_digests=lean_source_digests,
            axcheck_text=ax_orig, axcheck_lean_text=ax_lean_orig, fact_summary=fact_orig,
        )
    except RuntimeError:
        rejected = True
    if not rejected:
        fail("Mutation FAILED TO REJECT: genuine-figure-swap")

    # Manifest key deletion
    total += 1
    mut_manifest = dict(manifest)
    mut_manifest.pop("math_blocks", None)
    rejected = False
    try:
        verify_snapshot_against_manifest(
            sections, mut_manifest, paper_md_text=paper_md_text, readme_text=readme_text,
            paper_tex_text=paper_tex_text, refs_bib_text=refs_bib_text,
            lean_source_digests=lean_source_digests,
            axcheck_text=ax_orig, axcheck_lean_text=ax_lean_orig, fact_summary=fact_orig,
        )
    except RuntimeError:
        rejected = True
    if not rejected:
        fail("Mutation FAILED TO REJECT: manifest-delete-math_blocks")

    # axcheck.log & axcheck.lean adversarial mutations
    ax_tests = [
        ("axcheck-classical-choice", ax_orig + "'LowCharRank.bad' depends on axioms: [propext, Classical.choice]\n"),
        ("axcheck-sorryax", ax_orig + "'LowCharRank.bad' depends on axioms: [sorryAx]\n"),
        ("axcheck-bad-namespace", "'Nonexistent.bad' does not depend on any axioms\n"),
    ]
    for kind, bad_ax in ax_tests:
        total += 1
        rejected = False
        try:
            parse_axcheck_log(bad_ax)
        except RuntimeError:
            rejected = True
        if not rejected:
            fail(f"Mutation FAILED TO REJECT: {kind}")

    total += 1
    rejected = False
    try:
        verify_snapshot_against_manifest(
            sections, manifest, paper_md_text=paper_md_text, readme_text=readme_text,
            paper_tex_text=paper_tex_text, refs_bib_text=refs_bib_text,
            lean_source_digests=lean_source_digests,
            axcheck_text=ax_orig, axcheck_lean_text=ax_lean_orig.replace("import LowCharRank", "-- removed", 1),
            fact_summary=fact_orig,
        )
    except RuntimeError:
        rejected = True
    if not rejected:
        fail("Mutation FAILED TO REJECT: axcheck-lean-missing-import")

    # P2-F3: fabricated minimal axcheck.lean containing only 'import LowCharRank'
    total += 1
    rejected = False
    try:
        verify_snapshot_against_manifest(
            sections, manifest, paper_md_text=paper_md_text, readme_text=readme_text,
            paper_tex_text=paper_tex_text, refs_bib_text=refs_bib_text,
            lean_source_digests=lean_source_digests,
            axcheck_text=ax_orig, axcheck_lean_text="import LowCharRank\n",
            fact_summary=fact_orig,
        )
    except RuntimeError:
        rejected = True
    if not rejected:
        fail("Mutation FAILED TO REJECT: axcheck-lean-fabricated-minimal")

    # P2-F3: renamed declaration in axcheck.log not matching axcheck.lean
    total += 1
    rejected = False
    try:
        verify_snapshot_against_manifest(
            sections, manifest, paper_md_text=paper_md_text, readme_text=readme_text,
            paper_tex_text=paper_tex_text, refs_bib_text=refs_bib_text,
            lean_source_digests=lean_source_digests,
            axcheck_text=ax_orig.replace("LowCharRank.FinField.eq_neg_of_add_eq_zero", "LowCharRank.FinField.fake", 1),
            axcheck_lean_text=ax_lean_orig,
            fact_summary=fact_orig,
        )
    except RuntimeError:
        rejected = True
    if not rejected:
        fail("Mutation FAILED TO REJECT: axcheck-log-renamed-decl")

    # Lean source SHA-256 tamper mutation
    total += 1
    bad_lean_digests = dict(lean_source_digests)
    bad_lean_digests["LowCharRank/Order4Schur.lean"] = "0" * 64
    rejected = False
    try:
        verify_snapshot_against_manifest(
            sections, manifest, paper_md_text=paper_md_text, readme_text=readme_text,
            paper_tex_text=paper_tex_text, refs_bib_text=refs_bib_text,
            lean_source_digests=bad_lean_digests,
            axcheck_text=ax_orig, axcheck_lean_text=ax_lean_orig, fact_summary=fact_orig,
        )
    except RuntimeError:
        rejected = True
    if not rejected:
        fail("Mutation FAILED TO REJECT: lean-source-sha-tamper")

    # fact_summary.json recursive boolean tamper mutations covering EVERY previously unguarded family (P2-F3)
    def _mutate_fact_flag(tag: str, mutator) -> None:
        nonlocal total
        total += 1
        bf = json.loads(json.dumps(fact_orig))
        mutator(bf["facts"])
        rej = False
        try:
            verify_snapshot_against_manifest(
                sections, manifest, paper_md_text=paper_md_text, readme_text=readme_text,
                paper_tex_text=paper_tex_text, refs_bib_text=refs_bib_text,
                lean_source_digests=lean_source_digests,
                axcheck_text=ax_orig, axcheck_lean_text=ax_lean_orig, fact_summary=bf,
            )
        except RuntimeError:
            rej = True
        if not rej:
            fail(f"Mutation FAILED TO REJECT: {tag}")

    _mutate_fact_flag("fact-bool-zero-carry-false", lambda f: f["fact_5"]["fusion_and_carry_leakage"].__setitem__("zero_deg5_carry_leakage", False))
    _mutate_fact_flag("fact-bool-sharp-4b-false", lambda f: f["fact_4"]["d3_p2_z8"]["records"][0].__setitem__("sharp_4b_holds", False))
    _mutate_fact_flag("fact-bool-bridge-exact-false", lambda f: f["fact_6"]["binary_cubic_collision_defect_bridge"]["records"][0].__setitem__("bridge_exact", False))
    _mutate_fact_flag("fact-bool-bound-holds-false", lambda f: next(iter(f["fact_1"]["matrix_cover_avg_rank"]["named_spaces"].values())).__setitem__("bound_holds", False))
    _mutate_fact_flag("fact-bool-strict-b1-false", lambda f: next(iter(f["fact_1"]["grand_theorem_b1"]["structured_fp_tensors"].values())).__setitem__("strict_b1_holds", False))
    _mutate_fact_flag("fact-bool-descent-holds-false", lambda f: next(iter(f["fact_3"]["f16_rank24_and_descent"]["descent_2x2x2x2"].values())).__setitem__("descent_holds", False))
    _mutate_fact_flag("fact-bool-uniformization-false", lambda f: next(iter(f["fact_3"]["gibbs_and_uniformization"].values())).__setitem__("uniformization_holds", False))
    _mutate_fact_flag("fact-bool-unselected-fusion-false", lambda f: f["fact_5"]["fusion_and_carry_leakage"]["fusion_witnesses"][0].__setitem__("exact_64pt_match", False))
    _mutate_fact_flag("fact-bool-same-mag-false", lambda f: f["fact_6"]["separation_witnesses"]["separation_II_xy_plus_C"][0].__setitem__("identical_fourier_magnitudes", False))
    _mutate_fact_flag("fact-bool-intrinsic-s4-pr-false", lambda f: f["fact_5"]["z16_and_lemmas_7_8"].__setitem__("intrinsic_pr_T_S4_eq_3_verified", False))
    _mutate_fact_flag("fact-bool-perm-cov-false", lambda f: f["fact_5"]["z16_and_lemmas_7_8"].__setitem__("pairing_perm_covariance_passed", False))
    _mutate_fact_flag("fact-bool-orbit-hist-false", lambda f: f["fact_2"]["alternating_orbits_and_golay"].__setitem__("orbit_histograms_distinct_per_dim", False))

    # paper.md mutations
    md_mutations = [
        ("md-table-emdash", "| --- | --- |", "| — | — |"),
        ("md-unescaped-pipe", r"$T\rvert_{U^d} = 0$", r"$T|_{U^d} = 0$"),
        ("md-raw-sr-macro", r"\operatorname{sr}(T)", r"\sr(T)"),
        ("md-endash-verify", "run_all.py --verify", "run_all.py –verify"),
        ("md-repro-compile-trunc", "paper/build_paper.py --compile-only", "paper/build_paper.py --compile"),
    ]
    for kind, old, new in md_mutations:
        total += 1
        if old not in paper_md_text:
            fail(f"Mutation setup error ({kind}): target string missing from paper.md")
        md_mut = paper_md_text.replace(old, new, 1)
        rejected = False
        try:
            verify_snapshot_against_manifest(
                sections, manifest, paper_md_text=md_mut, readme_text=readme_text,
                paper_tex_text=paper_tex_text, refs_bib_text=refs_bib_text,
                lean_source_digests=lean_source_digests,
                axcheck_text=ax_orig, axcheck_lean_text=ax_lean_orig, fact_summary=fact_orig,
            )
        except RuntimeError:
            rejected = True
        if not rejected:
            fail(f"Mutation FAILED TO REJECT: {kind}")

    # README.md mutations
    readme_mutations = [
        ("readme-doi-corrupt", "10.5281/zenodo.25265366", "10.5281/zenodo.99999999"),
        ("readme-series-index-leak", "Dual-Rail Carrier Program — Companion Release", "Dual-Rail Carrier Program — Companion Release #25"),
    ]
    for kind, old, new in readme_mutations:
        total += 1
        if old not in readme_text:
            fail(f"Mutation setup error ({kind}): target string missing from README.md")
        rm_mut = readme_text.replace(old, new, 1)
        rejected = False
        try:
            verify_snapshot_against_manifest(
                sections, manifest, paper_md_text=paper_md_text, readme_text=rm_mut,
                paper_tex_text=paper_tex_text, refs_bib_text=refs_bib_text,
                lean_source_digests=lean_source_digests,
                axcheck_text=ax_orig, axcheck_lean_text=ax_lean_orig, fact_summary=fact_orig,
            )
        except RuntimeError:
            rejected = True
        if not rejected:
            fail(f"Mutation FAILED TO REJECT: {kind}")

    # paper.tex & references.bib mutations
    total += 1
    rejected = False
    try:
        verify_snapshot_against_manifest(
            sections, manifest, paper_md_text=paper_md_text, readme_text=readme_text,
            paper_tex_text=paper_tex_text + "\n% mutated\n", refs_bib_text=refs_bib_text,
            lean_source_digests=lean_source_digests,
            axcheck_text=ax_orig, axcheck_lean_text=ax_lean_orig, fact_summary=fact_orig,
        )
    except RuntimeError:
        rejected = True
    if not rejected:
        fail("Mutation FAILED TO REJECT: paper-tex-tamper")

    total += 1
    rejected = False
    try:
        verify_snapshot_against_manifest(
            sections, manifest, paper_md_text=paper_md_text, readme_text=readme_text,
            paper_tex_text=paper_tex_text, refs_bib_text=refs_bib_text.replace("10.5281/zenodo.25265366", "10.5281/zenodo.00000000", 1),
            lean_source_digests=lean_source_digests,
            axcheck_text=ax_orig, axcheck_lean_text=ax_lean_orig, fact_summary=fact_orig,
        )
    except RuntimeError:
        rejected = True
    if not rejected:
        fail("Mutation FAILED TO REJECT: references-bib-doi-tamper")

    print(f"IN-MEMORY MUTATIONS: {total}/{total} REJECTED (zero disk writes)")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-manifest", action="store_true")
    parser.add_argument("--mutate", action="store_true")
    parser.add_argument(
        "--paper-dir",
        type=Path,
        default=PAPER_DIR,
        help="Paper directory containing sections/, number_manifest.json, and paper.md",
    )
    args = parser.parse_args()

    paper_dir = args.paper_dir.resolve()
    sections_dir = paper_dir / "sections"
    manifest_path = paper_dir / "number_manifest.json"
    paper_md_path = paper_dir / "paper.md"

    sections = load_sections(sections_dir)
    paper_md_text = paper_md_path.read_text(encoding="utf-8")
    readme_text = README_PATH.read_text(encoding="utf-8")
    paper_tex_text = (paper_dir / "paper.tex").read_text(encoding="utf-8")
    refs_bib_text = (paper_dir / "references.bib").read_text(encoding="utf-8")
    lean_source_digests = load_lean_source_digests()
    axcheck_lean_text = AXCHECK_LEAN_PATH.read_text(encoding="utf-8")
    axcheck_log_text = AXCHECK_LOG_PATH.read_text(encoding="utf-8")

    if args.write_manifest:
        snap = build_snapshot(
            sections,
            paper_md_text=paper_md_text,
            readme_text=readme_text,
            paper_tex_text=paper_tex_text,
            refs_bib_text=refs_bib_text,
            lean_source_digests=lean_source_digests,
            axcheck_lean_text=axcheck_lean_text,
            axcheck_log_text=axcheck_log_text,
        )
        verify_against_sources(snap, axcheck_text=axcheck_log_text, axcheck_lean_text=axcheck_lean_text)
        manifest_path.write_text(json.dumps(snap, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
        print(
            f"Wrote {manifest_path} ({len(snap['tables'])} tables, {len(snap['math_blocks'])} math_blocks, "
            f"{len(snap['claims'])} claims, {len(snap['figures'])} figures, "
            f"{len(snap['crosswalk_decls'])} Lean decls, {len(snap['crosswalk_rows'])} crosswalk rows, "
            f"{len(snap['lean_source_sha256'])} Lean source digests, "
            f"{len(snap['axcheck_decl_inventory'])} axcheck symbols)"
        )
        return 0

    if not manifest_path.exists():
        fail(f"Missing manifest: {manifest_path} (run with --write-manifest first)")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    verify_snapshot_against_manifest(
        sections,
        manifest,
        paper_md_text=paper_md_text,
        readme_text=readme_text,
        paper_tex_text=paper_tex_text,
        refs_bib_text=refs_bib_text,
        lean_source_digests=lean_source_digests,
    )
    print(
        f"NUMBER GATE PASS: {len(manifest['tables'])} tables, {len(manifest['math_blocks'])} math_blocks, "
        f"{len(manifest['claims'])} ordered claims, {len(manifest['figures'])} figure digests, "
        f"{len(manifest['crosswalk_decls'])} Lean crosswalk decls, {len(manifest['lean_source_sha256'])} Lean source digests"
    )
    if args.mutate:
        run_mutations(
            sections,
            manifest,
            paper_md_text=paper_md_text,
            readme_text=readme_text,
            paper_tex_text=paper_tex_text,
            refs_bib_text=refs_bib_text,
            lean_source_digests=lean_source_digests,
        )
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except RuntimeError as exc:
        print(f"NUMBER GATE FAIL: {exc}", file=sys.stderr)
        raise SystemExit(1)
