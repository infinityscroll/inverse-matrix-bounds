#!/bin/sh
# Start with a fresh import directory. No local olean is used.
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
trap 'exit 1' HUP INT TERM
cache=.lake/packages
if [ "$#" -eq 1 ]; then cache=$1; fi
if [ "$#" -gt 1 ] || [ ! -d "$cache/mathlib" ]; then
  echo 'Usage: ./verify.sh [path-to-pinned-lake-packages]' >&2
  echo 'See README.md for the dependency setup.' >&2
  exit 2
fi
lean --version | grep -F 'version 4.19.0,'
bin=$(command -v lean)
case "$bin" in
  */.elan/*) bin=$(elan which lean) ;;
esac
LEAN_PATH=$(python3 -B - "$cache" "$work" <<'PY'
from pathlib import Path
from subprocess import check_output
import json
import os
import re
import sys

cache, work = (Path(v).resolve() for v in sys.argv[1:])
paths = [work]
for p in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    path = cache / p["name"]
    sha = check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
    if sha != p["rev"]:
        raise SystemExit("Different commit in " + p["name"])
    paths.append(path / ".lake" / "build" / "lib" / "lean")
if not (cache / "mathlib" / ".lake" / "build" / "lib" / "lean" / "Mathlib").is_dir():
    raise SystemExit("Missing mathlib build. See README.md.")
mods = Path("modules.txt").read_text().splitlines()
done = set()
for name in mods:
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9]*', name) or name in done:
        raise SystemExit("Invalid module list")
    src = Path(name + ".lean")
    txt = src.read_text()
    if re.search(r'\b(sorry|sorryAx|admit|axiom|native_decide|unsafe)\b', txt):
        raise SystemExit("Unexpected shortcut in " + str(src))
    for dep in re.findall(r'^import\s+([A-Za-z0-9_.]+)',txt, re.M):
        if dep not in done and not dep.startswith("Mathlib."):
            raise SystemExit("Unexpected import in " + str(src) + ": " + dep)
    done.add(name)
    (work / src.name).write_bytes(src.read_bytes())
print(os.pathsep.join(map(str, paths)))
PY
)
export LEAN_PATH
while IFS= read -r mod; do
  echo "Checking $mod"
  (cd "$work" && "$bin" -j1 -DwarningAsError=true -o "$mod.olean" "$mod.lean") > "$work/$mod.log" 2>&1 ||
    { cat "$work/$mod.log";exit 1; }
  cmp "$mod.log" "$work/$mod.log"
  cat "$work/$mod.log"
done < modules.txt
python3 -B - "$work" <<'PY'
from pathlib import Path
import re
import sys
modules = Path("modules.txt").read_text().splitlines()
names = set()
for m in modules:
    for l in (Path(sys.argv[1])/(m + ".log")).read_text().splitlines():
        g = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", l)
        if not g or set(g[2].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit("Unexpected output: " + l)
        names.add(g[1])
for t in "integer_matrix interlaced seeds weighing powers ternary_257 Bin.binary Bin.conference Bin.binary_powers Bin.binary_262".split():
    if "Cyclic." + t not in names:
        raise SystemExit("Missing axiom check for " + t)
print("PASS. Rebuilt %d modules and matched %d distinct axiom reports." % (len(modules),len(names)))
PY
