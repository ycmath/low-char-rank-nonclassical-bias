"""Master deterministic replay, AST hygiene gate, and frozen-output verification runner.

Usage:
  PYTHONOPTIMIZE=1 python -B -X utf8 -W error verification/run_all.py --freeze
      Audits all verification Python sources via the hardened AST/hygiene gate, runs all 6
      standalone verification scripts with PYTHONOPTIMIZE=1 -B -X utf8 -W error, writes
      LF-normalized outputs to verification/frozen/<stem>_RESULTS.out, and writes
      verification/certificates/fact_summary.json with SHA-256 digests and Facts 1-6.

  PYTHONOPTIMIZE=1 python -B -X utf8 -W error verification/run_all.py --verify
      Audits all verification Python sources, runs all 6 standalone verification scripts,
      and verifies byte-for-byte agreement with verification/frozen/<stem>_RESULTS.out
      and verification/certificates/fact_summary.json.

Pure Python stdlib ONLY, ZERO floats, ZERO assert.
"""

from __future__ import annotations

import ast
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from typing import Dict, List, Set, Tuple


SCRIPTS = [
    "verify_matrix_cover_and_3ar.py",
    "verify_3x3x3_and_extremal.py",
    "verify_order4_f16_descent.py",
    "verify_nonclassical_d3_p23.py",
    "verify_nonclassical_d4_p2.py",
    "verify_weyl_defect_bridge.py",
]

FACT_PREFIXES = {
    "FACT1_JSON: ": "fact_1",
    "FACT2_JSON: ": "fact_2",
    "FACT3_JSON: ": "fact_3",
    "FACT4_JSON: ": "fact_4",
    "FACT5_JSON: ": "fact_5",
    "FACT6_JSON: ": "fact_6",
}

ALLOWED_STDLIB_MODULES: Set[str] = {
    "__future__",
    "ast",
    "collections",
    "fractions",
    "hashlib",
    "itertools",
    "json",
    "math",
    "os",
    "pathlib",
    "random",
    "subprocess",
    "sys",
    "time",
    "typing",
}

ALLOWED_MATH_ATTRS: Set[str] = {
    "comb",
    "factorial",
    "gcd",
    "isqrt",
    "lcm",
    "perm",
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"RUNNER FAILURE: {msg}")


def audit_verification_hygiene(verif_dir: Path) -> int:
    """Hardened fail-closed AST & repository hygiene audit over verification/.

    Enforces:
    - ZERO .pyc files or __pycache__ directories
    - ZERO CRLF bytes across all files in verification/
    - ZERO assert statements
    - ZERO float literals, ZERO float builtin references
    - ZERO augmented true-division (/=)
    - ZERO negative exponents (e.g. 2 ** -1)
    - ZERO int-constant true-division (e.g. x / 2, 1 / 2)
    - ZERO math aliases (import math as m) and math.* restricted to exact integer ops
    - ZERO sibling imports or non-stdlib dependencies
    """
    for p in sorted(verif_dir.rglob("*")):
        if p.is_dir() and p.name == "__pycache__":
            raise RuntimeError(f"HYGIENE FAILURE: __pycache__ directory present: {p.relative_to(verif_dir)}")
        if p.is_file() and p.suffix == ".pyc":
            raise RuntimeError(f"HYGIENE FAILURE: .pyc file present: {p.relative_to(verif_dir)}")

    py_files = sorted(verif_dir.rglob("*.py"))
    for p in sorted(verif_dir.rglob("*")):
        if p.is_file():
            raw = p.read_bytes()
            if b"\r" in raw:
                raise RuntimeError(f"HYGIENE FAILURE: CRLF detected in {p.relative_to(verif_dir)}")

    for py_path in py_files:
        rel = py_path.relative_to(verif_dir)
        text = py_path.read_text(encoding="utf-8")
        tree = ast.parse(text, filename=str(rel))
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                raise RuntimeError(f"HYGIENE FAILURE: assert in {rel}:{node.lineno}")
            if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
                raise RuntimeError(f"HYGIENE FAILURE: float literal in {rel}:{node.lineno}")
            if isinstance(node, ast.Name) and node.id == "float":
                raise RuntimeError(f"HYGIENE FAILURE: float builtin reference in {rel}:{node.lineno}")
            if isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
                raise RuntimeError(f"HYGIENE FAILURE: augmented true-division (/=) in {rel}:{node.lineno}")
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
                rhs = node.right
                if isinstance(rhs, ast.UnaryOp) and isinstance(rhs.op, ast.USub):
                    raise RuntimeError(f"HYGIENE FAILURE: negative exponent in {rel}:{node.lineno}")
                if isinstance(rhs, ast.Constant) and isinstance(rhs.value, int) and rhs.value < 0:
                    raise RuntimeError(f"HYGIENE FAILURE: negative exponent in {rel}:{node.lineno}")
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
                rhs = node.right
                if isinstance(rhs, ast.Constant) and isinstance(rhs.value, int):
                    raise RuntimeError(f"HYGIENE FAILURE: true-division by int constant in {rel}:{node.lineno}")
                if isinstance(node.left, ast.Constant) and isinstance(node.left.value, int):
                    raise RuntimeError(f"HYGIENE FAILURE: true-division with int literal LHS in {rel}:{node.lineno}")
            if isinstance(node, ast.Import):
                for alias in node.names:
                    top = alias.name.split(".")[0]
                    if top not in ALLOWED_STDLIB_MODULES:
                        raise RuntimeError(f"HYGIENE FAILURE: disallowed import {alias.name!r} in {rel}:{node.lineno}")
                    if top == "math" and alias.asname is not None:
                        raise RuntimeError(f"HYGIENE FAILURE: aliased math import in {rel}:{node.lineno}")
            if isinstance(node, ast.ImportFrom):
                if node.level != 0 or node.module is None:
                    raise RuntimeError(f"HYGIENE FAILURE: relative import in {rel}:{node.lineno}")
                top = node.module.split(".")[0]
                if top not in ALLOWED_STDLIB_MODULES:
                    raise RuntimeError(f"HYGIENE FAILURE: disallowed from-import {node.module!r} in {rel}:{node.lineno}")
                if top == "math":
                    for alias in node.names:
                        if alias.name not in ALLOWED_MATH_ATTRS:
                            raise RuntimeError(f"HYGIENE FAILURE: disallowed math.{alias.name} in {rel}:{node.lineno}")
            if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and node.value.id == "math":
                if node.attr not in ALLOWED_MATH_ATTRS:
                    raise RuntimeError(f"HYGIENE FAILURE: disallowed math.{node.attr} in {rel}:{node.lineno}")
    return len(py_files)


def fmt_ms(elapsed_ns: int) -> str:
    ms = elapsed_ns // 1_000_000
    secs, rem_ms = divmod(ms, 1000)
    return f"{secs}.{rem_ms:03d}s"


def run_script(repo_root: Path, script_path: Path) -> Tuple[bytes, int]:
    t0 = time.monotonic_ns()
    env = dict(os.environ)
    env["PYTHONOPTIMIZE"] = "1"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    proc = subprocess.run(
        [sys.executable, "-B", "-X", "utf8", "-W", "error", str(script_path)],
        cwd=str(repo_root),
        env=env,
        capture_output=True,
        check=False,
    )
    elapsed_ns = time.monotonic_ns() - t0
    if proc.returncode != 0:
        sys.stderr.write(f"[FAIL] {script_path.name} exited with code {proc.returncode}\n")
        if proc.stdout:
            sys.stderr.write(proc.stdout.decode("utf-8", errors="replace"))
        if proc.stderr:
            sys.stderr.write(proc.stderr.decode("utf-8", errors="replace"))
        sys.exit(proc.returncode or 1)
    if proc.stderr:
        sys.stderr.write(f"[FAIL] {script_path.name} emitted unexpected stderr:\n")
        sys.stderr.write(proc.stderr.decode("utf-8", errors="replace"))
        sys.exit(1)
    text = proc.stdout.decode("utf-8")
    normalized = text.replace("\r\n", "\n").replace("\r", "\n")
    return normalized.encode("utf-8"), elapsed_ns


def extract_facts(text: str, facts_out: Dict[str, object]) -> None:
    for line in text.splitlines():
        for prefix, key in FACT_PREFIXES.items():
            if line.startswith(prefix):
                payload = json.loads(line[len(prefix):])
                require(key not in facts_out, f"Duplicate fact key {key}")
                facts_out[key] = payload


def report_first_diff(name: str, expected: bytes, actual: bytes) -> None:
    exp_lines = expected.decode("utf-8").splitlines()
    act_lines = actual.decode("utf-8").splitlines()
    n = max(len(exp_lines), len(act_lines))
    for idx in range(n):
        e = exp_lines[idx] if idx < len(exp_lines) else "<EOF>"
        a = act_lines[idx] if idx < len(act_lines) else "<EOF>"
        if e != a:
            sys.stderr.write(
                f"[MISMATCH] {name} differs at line {idx + 1}:\n"
                f"  frozen: {e}\n"
                f"  actual: {a}\n"
            )
            return
    sys.stderr.write(
        f"[MISMATCH] {name} byte lengths differ: frozen={len(expected)}, actual={len(actual)}\n"
    )


def main() -> None:
    args = sys.argv[1:]
    if args == ["--freeze"]:
        freeze_mode = True
    elif args in ([], ["--verify"]):
        freeze_mode = False
    else:
        sys.stderr.write("Usage: PYTHONOPTIMIZE=1 python -B -X utf8 -W error verification/run_all.py [--freeze|--verify]\n")
        sys.exit(2)

    verif_dir = Path(__file__).resolve().parent
    repo_root = verif_dir.parent
    frozen_dir = verif_dir / "frozen"
    cert_dir = verif_dir / "certificates"
    if freeze_mode:
        frozen_dir.mkdir(parents=True, exist_ok=True)
        cert_dir.mkdir(parents=True, exist_ok=True)
    summary_path = cert_dir / "fact_summary.json"

    n_audited = audit_verification_hygiene(verif_dir)
    mode_label = "FREEZE" if freeze_mode else "VERIFY"
    print(f"=== Low-Characteristic Rank & Non-Classical Bias Verification Suite ({mode_label}) ===")
    print(f"[HYGIENE] Hardened AST & tree audit passed on {n_audited} Python scripts (0 floats, 0 assert, 0 CRLF, 0 .pyc)")

    script_entries: List[Dict[str, object]] = []
    facts: Dict[str, object] = {}
    total_ns = 0

    for script_name in SCRIPTS:
        script_path = verif_dir / script_name
        if not script_path.is_file():
            sys.stderr.write(f"[FAIL] Missing verification script: {script_name}\n")
            sys.exit(1)
        out_bytes, elapsed_ns = run_script(repo_root, script_path)
        total_ns += elapsed_ns
        out_text = out_bytes.decode("utf-8")
        extract_facts(out_text, facts)

        frozen_name = f"{script_path.stem}_RESULTS.out"
        frozen_path = frozen_dir / frozen_name
        digest = hashlib.sha256(out_bytes).hexdigest()
        line_count = len(out_text.splitlines())

        if freeze_mode:
            frozen_path.write_bytes(out_bytes)
            print(f"[FROZEN] {script_name:<34s} {fmt_ms(elapsed_ns):>8s}  sha256={digest[:16]}  bytes={len(out_bytes)}")
        else:
            if not frozen_path.is_file():
                sys.stderr.write(f"[FAIL] Missing frozen output: frozen/{frozen_name}\n")
                sys.exit(1)
            expected_bytes = frozen_path.read_bytes()
            if out_bytes != expected_bytes:
                report_first_diff(script_name, expected_bytes, out_bytes)
                sys.exit(1)
            print(f"[MATCH ] {script_name:<34s} {fmt_ms(elapsed_ns):>8s}  sha256={digest[:16]}  bytes={len(out_bytes)}")

        script_entries.append({
            "bytes": len(out_bytes),
            "frozen_file": f"frozen/{frozen_name}",
            "lines": line_count,
            "script": script_name,
            "sha256": digest,
        })

    expected_keys = sorted(FACT_PREFIXES.values())
    if sorted(facts.keys()) != expected_keys:
        sys.stderr.write(f"[FAIL] Missing facts: got {sorted(facts.keys())}, expected {expected_keys}\n")
        sys.exit(1)

    ledger = {
        "facts": facts,
        "scripts": script_entries,
    }
    ledger_bytes = (json.dumps(ledger, indent=2, sort_keys=True) + "\n").encode("utf-8")

    if freeze_mode:
        summary_path.write_bytes(ledger_bytes)
        print(f"Wrote deterministic ledger: certificates/fact_summary.json ({len(ledger_bytes)} bytes)")
    else:
        if not summary_path.is_file():
            sys.stderr.write("[FAIL] Missing ledger: certificates/fact_summary.json\n")
            sys.exit(1)
        stored_bytes = summary_path.read_bytes()
        if stored_bytes != ledger_bytes:
            sys.stderr.write("[FAIL] certificates/fact_summary.json does not match clean replay ledger!\n")
            sys.exit(1)
        print("Verified deterministic ledger: certificates/fact_summary.json (byte-for-byte EXACT)")

    print(f"ALL {len(SCRIPTS)} VERIFICATION SCRIPTS PASSED ({fmt_ms(total_ns)} total)")


if __name__ == "__main__":
    main()
