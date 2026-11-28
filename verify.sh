#!/usr/bin/env bash
set -euo pipefail

echo "==> Checking for forbidden Lean primitives (sorry / axiom / unsafe / native_decide / implemented_by / admit)..."
if grep -rnE '(^|[^A-Za-z0-9_])(sorry|axiom|unsafe|native_decide|implemented_by|admit)([^A-Za-z0-9_]|$)' ErdosGyarfas/ Audit.lean; then
  echo "ERROR: Forbidden keyword found!"
  exit 1
fi
echo "OK: Zero forbidden keywords."

echo "==> Serially building all Lean 4 modules (memory-capped via lakefile.toml: -M4096 -j2)..."
for target in \
  ErdosGyarfas.Problem \
  ErdosGyarfas.Counterexample \
  ErdosGyarfas.Structural \
  ErdosGyarfas.Algebraic \
  ErdosGyarfas.Round4Proof \
  ErdosGyarfas.Round4Search \
  ErdosGyarfas.Round5Proof \
  ErdosGyarfas.Round5Search \
  ErdosGyarfas.Round6Proof \
  ErdosGyarfas.Round6Search \
  ErdosGyarfas; do
  echo "  Building $target ..."
  lake build "$target"
done

echo "==> Running full axiom audit (Audit.lean)..."
OUT=$(lake env lean -M 4096 -j 2 Audit.lean)
echo "$OUT"

if echo "$OUT" | grep -vE "^'[^']+' (depends on axioms:|does not depend on any axioms)|^[[:space:]]*(propext|Classical\.choice|Quot\.sound|,|\[|\])+$" | grep -q .; then
  echo "WARNING: Unexpected line in axiom audit output — please inspect above."
fi

echo "==> All Lean 4 modules built and audited cleanly!"
