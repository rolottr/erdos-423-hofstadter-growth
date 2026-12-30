#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
export GIT_OPTIONAL_LOCKS=0
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

MODULES=(
  Hofstadter
  Hofstadter.Core
  Hofstadter.Count
  Hofstadter.Escape
  Hofstadter.Gaps
  Hofstadter.Growth
  Hofstadter.Moves
  Hofstadter.Periodic
  Hofstadter.Power
  Hofstadter.Scales
  Hofstadter.Window
  Hofstadter.Witnesses
)

THEOREMS=(
  Erdos423.nonvacuous
  Erdos423.IsHofstadterSeq.occurs
  Erdos423.IsHofstadterSeq.local_power
  Erdos423.IsHofstadterSeq.growth_nat
  Erdos423.growth_seven_fifths
  Erdos423.exponent_lt_sqrt_two
  Erdos423.IsHofstadterSeq.prefix_step
  Erdos423.IsHofstadterSeq.forward
  Erdos423.IsHofstadterSeq.gaps
  Hofstadter.dyadicCounterexample
  Hofstadter.image_iff
  Erdos423.Escape.obstruction_in_interval
  Erdos423.Escape.no_tail
  Erdos423.Escape.greedy_no_tail
)

echo "== 1. Scanning Lean sources for forbidden tokens"
python3 -I -B - <<'PY'
import re
import sys
from pathlib import Path

FORBIDDEN = re.compile(
    r"\b(sorry|admit|axiom|unsafe|implemented_by|extern|native_decide|decide_cbv|dbg_trace|partial|set_option)\b"
)

def strip_comments_and_strings(text: str) -> str:
    out = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        if in_str:
            if text[i] == "\\" and i + 1 < n:
                i += 2
            elif text[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
            continue
        if depth > 0:
            if text[i:i+2] == "/-":
                depth += 1
                i += 2
            elif text[i:i+2] == "-/":
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if text[i:i+2] == "--":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if text[i:i+2] == "/-":
            depth = 1
            i += 2
            continue
        if text[i] == '"':
            in_str = True
            i += 1
            continue
        out.append(text[i])
        i += 1
    return "".join(out)

lean_files = [Path("Hofstadter.lean")] + sorted(Path("Hofstadter").glob("*.lean"))
assert len(lean_files) == 12, f"expected 12 Lean files, found {len(lean_files)}"
bad = []
for path in lean_files:
    cleaned = strip_comments_and_strings(path.read_text(encoding="utf-8"))
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        m = FORBIDDEN.search(line)
        if m:
            bad.append(f"{path}:{lineno}: forbidden token {m.group(1)!r}")
if bad:
    for item in bad:
        print(f"FAIL: {item}", file=sys.stderr)
    sys.exit(1)
print(f"PASS: source scan clean ({len(lean_files)} Lean files)")
PY

echo "== 2. Checking pinned revisions in lake-manifest.json"
python3 -I -B - <<'PY'
import json
import re
import sys
from pathlib import Path

manifest = json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))
pkgs = manifest.get("packages", [])
assert pkgs, "lake-manifest.json has no packages"
for pkg in pkgs:
    rev = pkg.get("rev", "")
    if not re.fullmatch(r"[0-9a-f]{40}", rev):
        print(f"FAIL: package {pkg.get('name')} has unpinned rev {rev!r}", file=sys.stderr)
        sys.exit(1)
print(f"PASS: lake-manifest.json pins all {len(pkgs)} packages to 40-char commit SHAs")
PY

if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  echo "== 3. Fetching Mathlib build cache"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi

echo "== 4. Building Lean 4 library (Hofstadter)"
LEAN_NUM_THREADS="$LEAN_NUM_THREADS" lake build Hofstadter

echo "== 5. Running kernel replay (leanchecker, serial) across all ${#MODULES[@]} modules"
for mod in "${MODULES[@]}"; do
  echo "  leanchecker ${mod}"
  LEAN_NUM_THREADS="$LEAN_NUM_THREADS" lake env leanchecker "$mod"
done
echo "PASS: leanchecker verified all ${#MODULES[@]} modules"

echo "== 6. Running out-of-band axiom audit across ${#THEOREMS[@]} exported theorems"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

{
  echo "import Hofstadter"
  for thm in "${THEOREMS[@]}"; do
    echo "#print axioms ${thm}"
  done
} > "$tmp/Audit.lean"

LEAN_NUM_THREADS="$LEAN_NUM_THREADS" lake env lean "$tmp/Audit.lean" > "$tmp/axioms.log" 2>&1
cat "$tmp/axioms.log"

python3 -I -B - "$tmp/axioms.log" "${THEOREMS[@]}" <<'PY'
import re
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
log_text = Path(sys.argv[1]).read_text(encoding="utf-8")
expected = sys.argv[2:]
found = {}

for line in log_text.splitlines():
    m1 = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]\s*$", line.strip())
    if m1:
        name = m1.group(1)
        axs = {a.strip() for a in m1.group(2).split(",") if a.strip()}
        found[name] = axs
        continue
    m2 = re.match(r"^'([^']+)' does not depend on any axioms\s*$", line.strip())
    if m2:
        found[m2.group(1)] = set()

for name in expected:
    if name not in found:
        print(f"FAIL: missing axiom report for {name}", file=sys.stderr)
        sys.exit(1)
    extra = found[name] - ALLOWED
    if extra:
        print(f"FAIL: {name} uses disallowed axioms {sorted(extra)}", file=sys.stderr)
        sys.exit(1)
print(f"PASS: all {len(expected)} theorems use only standard axioms ({sorted(ALLOWED)})")
PY

echo "RESULT: PASS"
