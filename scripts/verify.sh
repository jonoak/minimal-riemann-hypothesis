#!/usr/bin/env bash
# One-command verification: static audit, cache, build, axiom check.
# Covers MinimalRH, Verify, PlanarCrossingOnly, Examples and every file under Examples/.
# Usage: bash scripts/verify.sh [--skip-cache]
# VERIFY_JOBS=N sets how many files the axiom check runs at once (default 4).
set -euo pipefail

SKIP_CACHE=0
for arg in "$@"; do
  case "$arg" in
    --skip-cache) SKIP_CACHE=1 ;;
    -h|--help) echo "usage: bash scripts/verify.sh [--skip-cache]"; exit 0 ;;
    *) echo "error: unknown argument: $arg" >&2; exit 2 ;;
  esac
done

cd "$(dirname "${BASH_SOURCE[0]}")/.."

workdir="$(mktemp -d)"
trap 'rm -rf "$workdir"' EXIT
entries=(MinimalRH.lean Verify.lean PlanarCrossingOnly.lean)
files=("${entries[@]}")
while IFS= read -r file; do files+=("$file"); done < <(find Examples -name '*.lean' | LC_ALL=C sort)

echo "== Step 1/4: static escape-hatch audit =="
python3 scripts/audit_escapes.py --root GaussianModel
echo "-- Examples and entry points"
python3 scripts/audit_escapes.py --root Examples
mkdir "$workdir/entries"
# Examples.lean only imports, so it is audited here but has no axiom report to check.
cp "${entries[@]}" Examples.lean "$workdir/entries/"
python3 scripts/audit_escapes.py --root "$workdir/entries"

echo "== Step 2/4: toolchain and cache =="
for tool in lake lean; do
  command -v "$tool" >/dev/null 2>&1 || { echo "error: '$tool' not found (install elan)" >&2; exit 1; }
done
[[ -f lean-toolchain ]] || { echo "error: lean-toolchain file is missing" >&2; exit 1; }
toolchain="$(tr -d '[:space:]' < lean-toolchain)"
version="${toolchain##*:v}"
lean_version="$(lake env lean --version)"
echo "lean-toolchain: $toolchain"
echo "$lean_version"
if [[ "$lean_version" != *"version $version"* ]]; then
  echo "error: active Lean does not match lean-toolchain ($toolchain)" >&2
  exit 1
fi
if [[ "$SKIP_CACHE" -eq 0 ]]; then
  lake exe cache get
else
  echo "skipping 'lake exe cache get' (--skip-cache)"
fi

echo "== Step 3/4: build =="
lake build MinimalRH Verify PlanarCrossingOnly Examples

echo "== Step 4/4: axiom check =="
logdir="$workdir/logs"
mkdir "$logdir"
export logdir
# Each file gets a log, plus a .ok marker when Lean accepts it.
printf '%s\0' "${files[@]}" | xargs -0 -n 1 -P "${VERIFY_JOBS:-4}" bash -c '
  log="$logdir/${1//\//_}.log"
  if lake env lean "$1" >"$log" 2>&1; then touch "$log.ok"; fi
' _
checks=()
failed=0
for file in "${files[@]}"; do
  log="$logdir/${file//\//_}.log"
  echo "-- lake env lean $file"
  cat "$log"
  if [[ ! -e "$log.ok" ]]; then
    echo "error: elaboration of $file failed" >&2
    failed=1
  fi
  checks+=("$file" "$log")
done
[[ "$failed" -eq 0 ]] || exit 1

python3 - "${checks[@]}" <<'PY'
import re
import sys
from pathlib import Path

sys.path.insert(0, "scripts")
from audit_escapes import strip_lean

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DEPENDS = re.compile(r"'([^\n]+?)' depends on axioms:\s*\[([^\]]*)\]")
NONE = re.compile(r"'([^\n]+?)' does not depend on any axioms")
COMMAND = re.compile(r"#print\s+axioms\b")

failures = []
total = 0
args = sys.argv[1:]
for source, log in zip(args[::2], args[1::2]):
    text = Path(log).read_text(encoding="utf-8", errors="replace")
    expected = len(COMMAND.findall(strip_lean(Path(source).read_text(encoding="utf-8"))))
    reports = [(name, {a.strip() for a in body.split(",") if a.strip()})
               for name, body in DEPENDS.findall(text)]
    reports += [(name, set()) for name in NONE.findall(text)]
    if expected == 0:
        failures.append(f"{source}: no '#print axioms' command, so its theorems are not checked")
    if "sorryAx" in text:
        failures.append(f"{source}: output mentions sorryAx")
    if len(reports) < expected:
        failures.append(f"{source}: {expected} '#print axioms' commands but {len(reports)} reports")
    for name, axioms in reports:
        if extra := axioms - ALLOWED:
            failures.append(f"{source}: '{name}' uses disallowed axioms: {', '.join(sorted(extra))}")
    total += len(reports)

if total == 0:
    failures.append("no '#print axioms' output found, so nothing was verified")
if failures:
    print("FAIL:", *failures, sep="\n  ", file=sys.stderr)
    sys.exit(1)
print(f"PASS: {total} axiom report(s) from {len(args) // 2} files, all within {{{', '.join(sorted(ALLOWED))}}}")
PY

echo "Verification complete."
