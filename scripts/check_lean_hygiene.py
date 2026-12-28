#!/usr/bin/env python3
"""Reject proof loopholes in tracked Lean sources.

Lean's built-in axiom audit catches `sorry` in compiled declarations, but a
source scan gives an earlier and clearer failure message. This intentionally
ignores comments and string literals, so prose such as "no `sorry`" remains
allowed.
"""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

FORBIDDEN = {
    "sorry": re.compile(r"\bsorry\b"),
    "admit": re.compile(r"\badmit\b"),
    "native_decide": re.compile(r"\bnative_decide\b"),
    "ofReduceBool": re.compile(r"\bofReduceBool\b"),
    "trustCompiler": re.compile(r"\btrustCompiler\b"),
    "implemented_by": re.compile(r"\bimplemented_by\b"),
    "extern": re.compile(r"\bextern\b"),
    "unsafe": re.compile(r"\bunsafe\b"),
    "opaque": re.compile(r"\bopaque\b"),
    "run_cmd": re.compile(r"\brun_cmd\b"),
    "initialize": re.compile(r"\binitialize\b"),
    "#eval": re.compile(r"#eval\b"),
    "axiom declaration": re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b"),
}


def strip_lean(text: str) -> str:
    """Blank out comments and ordinary string literals, preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_line_comment = False
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append(ch)
            else:
                out.append(" ")
            i += 1
            continue
        if block_depth:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.extend((" ", " "))
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if in_string:
            if ch == "\\" and i + 1 < n:
                out.extend((" ", "\n" if nxt == "\n" else " "))
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.extend((" ", " "))
            i += 2
        elif ch == "-" and nxt == "-":
            in_line_comment = True
            out.extend((" ", " "))
            i += 2
        elif ch == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def lean_files() -> list[Path]:
    try:
        raw = subprocess.check_output(
            ["git", "ls-files", "-z", "--", "*.lean"], stderr=subprocess.DEVNULL
        )
        return [Path(p.decode()) for p in raw.split(b"\0") if p]
    except (OSError, subprocess.CalledProcessError):
        return sorted(Path(".").rglob("*.lean"))


def main() -> int:
    problems: list[str] = []
    files = [p for p in lean_files() if ".lake" not in p.parts]
    for path in files:
        try:
            text = path.read_text(encoding="utf-8")
        except OSError as exc:
            problems.append(f"{path}: cannot read: {exc}")
            continue
        clean = strip_lean(text)
        for name, pattern in FORBIDDEN.items():
            for match in pattern.finditer(clean):
                line = clean.count("\n", 0, match.start()) + 1
                problems.append(f"{path}:{line}: forbidden Lean construct: {name}")
    if problems:
        print("\n".join(problems), file=sys.stderr)
        return 1
    print(f"Lean source hygiene passed for {len(files)} files.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
