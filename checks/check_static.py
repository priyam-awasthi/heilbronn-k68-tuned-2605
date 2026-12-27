#!/usr/bin/env python3
"""Static verifier-readiness audit for the heilbronn-triangle Lean package.

Checks everything that can be verified without running `lake`/`lean`:
  - Exact SHA-256 and Git blob SHA-1 of Submission/HeilbronnStatement.lean
  - Exact lean-toolchain and Mathlib manifest pin matching bigospeedrun/verifier
  - Exact Race.bound signature, reduced fraction in (0, 5/6], <= 300 digits
  - No sorry / admit / axiom / unsafe / implemented_by / extern / native_decide
  - No stale K68 exponent constants (2613, 2615, r^602) in active tuned files
  - No symlinks, compiled binaries, __pycache__, or stray .git directories
  - Balanced parentheses/delimiters in all modified Lean files
"""
import hashlib
import json
import math
import re
from pathlib import Path
try:
    import tomllib
except ModuleNotFoundError:
    tomllib = None

ROOT = Path(__file__).resolve().parent.parent
EXPECTED_STMT_SHA256 = "efc9772011b2104ba2cb51bd672e1bb974ab1a29f2384922e1c62f54307e32cb"
EXPECTED_STMT_BLOB = "bff8ba7bc805b881893123eb9b26e348b2bb6ee8"
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.34.1"
EXPECTED_MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"

FORBIDDEN = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"(?m)^\s*axiom\s+", "axiom declaration"),
    (r"(?m)^\s*unsafe\s+", "unsafe"),
    (r"@\[implemented_by", "implemented_by"),
    (r"@\[extern", "extern"),
    (r"\bnative_decide\b", "native_decide"),
]

MODIFIED = [
    "Submission.lean",
    "Submission/GiraudinPrimeParameters.lean",
    "Submission/GiraudinMomentApplication.lean",
    "Submission/GiraudinSlabBounds.lean",
    "Submission/GiraudinScales.lean",
    "Submission/GiraudinCardinality.lean",
    "Submission/GiraudinSampleLaw.lean",
    "Submission/GiraudinConfiguration.lean",
    "Submission/Interpolation.lean",
    "Submission/GiraudinFamily.lean",
]


def strip_lean_comments(text: str) -> str:
    # Remove nested block comments /- ... -/ and line comments -- ...
    out = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if text[i] == "\\" and i + 1 < n:
                i += 2
            elif text[i] == '"':
                in_str = False
                i += 1
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if text.startswith("/-", i):
                depth = 1
                i += 2
            elif text.startswith("--", i):
                while i < n and text[i] != "\n":
                    i += 1
            elif text[i] == '"':
                in_str = True
                i += 1
            else:
                out.append(text[i])
                i += 1
    assert depth == 0, "Unclosed block comment"
    assert not in_str, "Unclosed string literal"
    return "".join(out)


def check_delimiters(rel: str, code: str) -> None:
    pairs = {")": "(", "]": "[", "}": "{"}
    stack = []
    for line_no, line in enumerate(code.splitlines(), 1):
        for ch in line:
            if ch in "([{":
                stack.append((ch, line_no))
            elif ch in pairs:
                if not stack or stack[-1][0] != pairs[ch]:
                    raise AssertionError(f"{rel}:{line_no}: unmatched {ch}")
                stack.pop()
    assert not stack, f"{rel}: unclosed delimiter {stack[-1]}"


def main() -> None:
    # 1. Statement integrity
    stmt_bytes = (ROOT / "Submission/HeilbronnStatement.lean").read_bytes()
    sha256 = hashlib.sha256(stmt_bytes).hexdigest()
    blob = hashlib.sha1(f"blob {len(stmt_bytes)}\0".encode() + stmt_bytes).hexdigest()
    assert sha256 == EXPECTED_STMT_SHA256, f"Statement SHA-256 mismatch: {sha256}"
    assert blob == EXPECTED_STMT_BLOB, f"Statement Git blob mismatch: {blob}"

    # 2. Toolchain & Mathlib pin
    tc = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    assert tc == EXPECTED_TOOLCHAIN, f"Toolchain mismatch: {tc}"
    lake_text = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    lock = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    if tomllib is not None:
        lake = tomllib.loads(lake_text)
        assert [x["rev"] for x in lake["require"] if x["name"] == "mathlib"] == [EXPECTED_MATHLIB]
        sub_lib = next(x for x in lake["lean_lib"] if x["name"] == "Submission")
        assert sub_lib.get("leanOptions", {}).get("autoImplicit") is False
    else:
        assert f'rev = "{EXPECTED_MATHLIB}"' in lake_text
        assert "autoImplicit = false" in lake_text
    assert [x["rev"] for x in lock["packages"] if x["name"] == "mathlib"] == [EXPECTED_MATHLIB]

    # 3. Race.bound target regex
    src = (ROOT / "Submission.lean").read_text(encoding="utf-8")
    m = re.search(
        r"theorem\s+Race\.bound\s*:\s*BigOSpeedrun\.HeilbronnTriangle\.Bound\s*"
        r"\(\s*\(\s*([1-9][0-9]{0,299})\s*:\s*ℚ\s*\)\s*/\s*([1-9][0-9]{0,299})\s*\)\s*:=",
        src,
    )
    assert m, "Race.bound does not match verifier regex"
    p, q = map(int, m.groups())
    assert math.gcd(p, q) == 1 and 0 < p and 6 * p <= 5 * q
    assert (p, q) == (4000000000000, 2605000000000001)

    # 4. Forbidden tokens across all Lean files
    lean_files = sorted([ROOT / "Submission.lean"] + list((ROOT / "Submission").rglob("*.lean")))
    for path in lean_files:
        rel = path.relative_to(ROOT).as_posix()
        raw = path.read_text(encoding="utf-8")
        code = strip_lean_comments(raw)
        for pat, label in FORBIDDEN:
            assert not re.search(pat, code), f"Forbidden {label} in {rel}"
        if rel in MODIFIED:
            check_delimiters(rel, code)

    # 5. No stale 2613 / r^602 constants in active tuned files
    for rel in [
        "Submission/Interpolation.lean",
        "Submission/GiraudinSlabBounds.lean",
        "Submission/GiraudinCardinality.lean",
        "Submission/GiraudinFamily.lean",
    ]:
        code = strip_lean_comments((ROOT / rel).read_text(encoding="utf-8"))
        for stale in ("2613", "r^602", "x^602", "4 / 2615", "4 / 2617"):
            assert stale not in code, f"Stale constant '{stale}' found in {rel}"

    # 6. Hygiene: no symlinks, nested .git, __pycache__, .olean (allow top-level .git checkout)
    for path in ROOT.rglob("*"):
        rel_parts = path.relative_to(ROOT).parts
        if rel_parts and rel_parts[0] == ".git":
            continue
        assert not path.is_symlink(), f"Symlink found: {path}"
        assert path.name not in (".git", "__pycache__"), f"Junk entry: {path}"
        assert path.suffix not in (".olean", ".pyc", ".o"), f"Build artifact: {path}"

    print(
        f"OK: static audit passed ({len(lean_files)} Lean files, "
        f"statement SHA-256={sha256[:16]}..., bound={p}/{q})."
    )


if __name__ == "__main__":
    main()
