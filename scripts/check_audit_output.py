#!/usr/bin/env python3
"""Strict parser and verifier for Lean `#print axioms` output.

Replaces the regex filter criticized in audit findings R5-03 / R6-04:
- Extracts the exact ordered set of targets from `Audit.lean`.
- Parses every emitted axiom block (supporting single-line and multi-line wrapping).
- Fails with exit code 1 on ANY unexpected axiom, ANY missing/extra target,
  or ANY unparseable line.
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

TARGET_RE = re.compile(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$")
NO_AXIOMS_RE = re.compile(r"^'([^']+)'\s+does not depend on any axioms\s*$")
DEP_START_RE = re.compile(r"^'([^']+)'\s+depends on axioms:\s*\[(.*)$")


def load_expected_targets(audit_lean: Path) -> list[str]:
    targets: list[str] = []
    for raw in audit_lean.read_text(encoding="utf-8").splitlines():
        m = TARGET_RE.match(raw)
        if m:
            targets.append(m.group(1))
    if not targets:
        raise ValueError(f"No `#print axioms` targets found in {audit_lean}")
    return targets


def parse_axiom_output(text: str) -> dict[str, set[str]]:
    results: dict[str, set[str]] = {}
    lines = text.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i].strip()
        i += 1
        if not line:
            continue
        m_none = NO_AXIOMS_RE.match(line)
        if m_none:
            name = m_none.group(1)
            if name in results:
                raise ValueError(f"Duplicate axiom report for {name}")
            results[name] = set()
            continue
        m_dep = DEP_START_RE.match(line)
        if not m_dep:
            raise ValueError(f"Unparseable audit output line: {line!r}")
        name = m_dep.group(1)
        rest = m_dep.group(2)
        chunks = [rest]
        while "]" not in chunks[-1]:
            if i >= len(lines):
                raise ValueError(f"Unterminated axiom list for {name}")
            chunks.append(lines[i].strip())
            i += 1
        combined = " ".join(chunks)
        if not combined.endswith("]"):
            raise ValueError(f"Trailing text after ']' for {name}: {combined!r}")
        body = combined[:-1].strip()
        if not body:
            axioms: set[str] = set()
        else:
            axioms = {tok.strip() for tok in body.split(",") if tok.strip()}
            if not axioms:
                raise ValueError(f"Empty parsed axioms for {name}: {combined!r}")
        if name in results:
            raise ValueError(f"Duplicate axiom report for {name}")
        results[name] = axioms
    return results


def verify(audit_lean: Path, output_text: str) -> None:
    expected = load_expected_targets(audit_lean)
    parsed = parse_axiom_output(output_text)

    expected_set = set(expected)
    parsed_set = set(parsed.keys())
    missing = [t for t in expected if t not in parsed_set]
    extra = sorted(parsed_set - expected_set)
    if missing:
        raise ValueError(f"Missing {len(missing)} expected target(s): {missing[:5]}")
    if extra:
        raise ValueError(f"Unexpected extra target(s) in audit output: {extra[:5]}")

    bad: list[tuple[str, list[str]]] = []
    for name in expected:
        unknown = sorted(parsed[name] - ALLOWED_AXIOMS)
        if unknown:
            bad.append((name, unknown))
    if bad:
        detail = "; ".join(f"{n}: {u}" for n, u in bad[:10])
        raise ValueError(f"Disallowed axiom(s) detected: {detail}")

    print(
        f"AUDIT_PARSE_OK: verified {len(expected)}/{len(expected)} headline theorems; "
        f"all axioms subset of {sorted(ALLOWED_AXIOMS)}"
    )


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--audit-lean", type=Path, required=True)
    ap.add_argument("--input", type=Path, help="Read output from file instead of stdin")
    args = ap.parse_args()
    text = args.input.read_text(encoding="utf-8") if args.input else sys.stdin.read()
    try:
        verify(args.audit_lean, text)
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
