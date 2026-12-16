#!/bin/sh
set -eu
cd "$(dirname "$0")"
root="$PWD"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/large-inverse.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
"${CXX:-c++}" -O3 -std=c++17 checks/direct.cpp -o "$tmp/direct"
"$tmp/direct" > "$tmp/direct.log"
cmp "$tmp/direct.log" checks/direct.log
cat "$tmp/direct.log"
python3 -EB "$root/checks/dual_product.py" >"$tmp/dual_product.log"
cmp "$tmp/dual_product.log" "$root/checks/dual_product.log"
cat "$tmp/dual_product.log"
python3 -EB - "$root" <<'PYTABLE'
from pathlib import Path
from runpy import run_path
import sys
root=Path(sys.argv[1])
cases=run_path(str(root/"checks/dual_product.py"))["cases"]
tex=(root/"small-certificates.tex").read_text()
for i,case in enumerate(cases,1):
    row=str(i)+" & "+" & ".join("$"+",".join(map(str,x))+"$" for x in case)
    if tex.count(row)!=1:raise RuntimeError(f"certificate table row {i} differs")
print("All nine signed product witnesses match the manuscript table.")
PYTABLE
if [ "${1:-full}" = direct ]; then exit 0; fi
cd "$tmp"
python3 -EB "$root/checks/verify_shear.py" > binary.log
python3 -EB "$root/checks/verify_integer.py" > integer.log
for a in "$root"/examples/*; do cmp "$a" "$(basename "$a")"; done
for a in binary integer; do
    # Floating-point log summaries are for orientation only.
    sed 's/ loss_bits=.*//' "$a.log" > "$a.test"
    sed 's/ loss_bits=.*//' "$root/checks/$a.log" > "$a.fixed"
    cmp "$a.fixed" "$a.test"
    test "$(wc -l < "$a.log")" -eq 8
done
echo "All 16 arithmetic tests and all 8 example files agree."
python3 -EB "$root/checks/check_low.py" >low.log
cmp low.log "$root/checks/low.log"
cat low.log
python3 -EB "$root/checks/verify_rows.py" > row.log
test "$(wc -l < row.log)" -eq 5
python3 -EB "$root/checks/make_gate.py" > gates.log
python3 -EB "$root/checks/check_gate.py" gate*.json >>gates.log
cmp gates.log "$root/checks/gates.log"
tail -3 gates.log
for a in "$root"/certificates/*; do cmp "$a" "$(basename "$a")"; done
echo "All five dense selector tests, three dual certificates and nine data files agree."
python3 -EB "$root/checks/check_denominators.py" dense*.txt >denominators.log
cmp denominators.log "$root/checks/denominators.log"
echo 'All three denominator and circuit calculations agree.'
python3 -EB "$root/checks/check_integer.py" integer*.txt > integer-mass.log
cmp integer-mass.log "$root/checks/integer-mass.log"
python3 -EB "$root/checks/small.py" > small.log
cmp small.log "$root/checks/small.log"
echo 'Both integer circuits and the three small weighing enumerations agree.'
