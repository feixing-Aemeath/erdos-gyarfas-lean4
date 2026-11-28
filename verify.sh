#!/usr/bin/env bash
set -euo pipefail

# Usage:
#   ./verify.sh          # Full serial verification of all 381 modules (Rounds 1-7)
#   ./verify.sh --audit  # Skip build; run static scan + full axiom & signature gates on existing .olean cache

AUDIT_ONLY=0
if [[ "${1:-}" == "--audit" ]]; then
  AUDIT_ONLY=1
fi

echo "==> [1/4] Code-level scan for forbidden Lean primitives and kernel bypasses..."
python3 - <<'PY'
from pathlib import Path
import re, sys

pat = re.compile(
    r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|skipKernelTC)\b"
    r"|maxHeartbeats\s+0\b|set_option\s+debug\."
)
targets = sorted(Path("ErdosGyarfas").glob("*.lean")) + [Path("ErdosGyarfas.lean"), Path("Audit.lean")]
hits = []
for p in targets:
    txt = p.read_text(encoding="utf-8")
    # Strip block comments (/- ... -/) and line comments (-- ...)
    txt = re.sub(r"/-.*?-/", " ", txt, flags=re.S)
    txt = re.sub(r"--[^\n]*", " ", txt)
    for m in pat.finditer(txt):
        hits.append((str(p), m.group(0)))
if hits:
    print("ERROR: Forbidden primitive(s) detected in code:", hits[:20], file=sys.stderr)
    sys.exit(1)
print(f"OK: Scanned {len(targets)} Lean source files; zero forbidden primitives.")
PY

if [[ "$AUDIT_ONLY" -eq 0 ]]; then
  echo "==> [2/4] Topologically compiling ALL Lean 4 modules strictly serially (-M 3072 -j 2)..."
  python3 - <<'PY'
from pathlib import Path
import re, subprocess, sys

root_dir = Path(".").resolve()
olean_root = root_dir / ".lake/build/lib/lean"
olean_root.mkdir(parents=True, exist_ok=True)

import_re = re.compile(r"^\s*import\s+(ErdosGyarfas(?:\.[A-Za-z0-9_]+)*)\s*$", re.M)

def mod_to_src(mod: str) -> Path:
    if mod == "ErdosGyarfas":
        return root_dir / "ErdosGyarfas.lean"
    return root_dir / (mod.replace(".", "/") + ".lean")

def mod_to_olean(mod: str) -> Path:
    return olean_root / (mod.replace(".", "/") + ".olean")

visited: set[str] = set()
order: list[str] = []

def dfs(mod: str) -> None:
    if mod in visited:
        return
    visited.add(mod)
    src = mod_to_src(mod)
    if not src.exists():
        raise FileNotFoundError(f"Missing Lean source for module {mod}: {src}")
    for dep in import_re.findall(src.read_text(encoding="utf-8")):
        dfs(dep)
    order.append(mod)

dfs("ErdosGyarfas")
print(f"Resolved topological build order: {len(order)} modules.")

env_check = subprocess.run(["lake", "env", "which", "lean"], check=True, capture_output=True, text=True)
lean_bin = env_check.stdout.strip()
lean_path_proc = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], check=False, capture_output=True, text=True)
base_lp = lean_path_proc.stdout.strip()
lean_path = f"{olean_root}:{base_lp}" if base_lp else str(olean_root)

import os
env = os.environ.copy()
env["LEAN_PATH"] = lean_path

for idx, mod in enumerate(order, 1):
    src = mod_to_src(mod)
    out = mod_to_olean(mod)
    out.parent.mkdir(parents=True, exist_ok=True)
    if out.exists() and out.stat().st_mtime >= src.stat().st_mtime:
        # Rebuild if any direct dependency olean is newer
        deps = import_re.findall(src.read_text(encoding="utf-8"))
        if all(mod_to_olean(d).exists() and out.stat().st_mtime >= mod_to_olean(d).stat().st_mtime for d in deps):
            continue
    print(f"  [{idx}/{len(order)}] Building {mod} ...", flush=True)
    res = subprocess.run(
        [lean_bin, "-M", "3072", "-j", "2", "-o", str(out), str(src)],
        env=env,
    )
    if res.returncode != 0:
        sys.exit(res.returncode)
print(f"OK: All {len(order)} Lean 4 modules compiled cleanly.")
PY
fi

echo "==> [3/4] Running official Lean.collectAxioms & raw-signature gate across ALL declarations (VerifyAllAxioms.lean)..."
LEAN_PATH=".lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}" lake env lean -M 3072 -j 2 VerifyAllAxioms.lean

echo "==> [4/4] Running strict headline axiom audit (Audit.lean + scripts/check_audit_output.py)..."
AUDIT_OUT="$(LEAN_PATH=".lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}" lake env lean -M 3072 -j 2 Audit.lean)"
printf '%s\n' "$AUDIT_OUT" | python3 scripts/check_audit_output.py --audit-lean Audit.lean

echo "==> All Lean 4 modules, signatures, and axiom gates PASSED!"
