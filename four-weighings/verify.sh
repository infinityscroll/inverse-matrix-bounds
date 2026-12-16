#!/bin/sh
set -eu
cd "$(dirname "$0")"
t=$(mktemp -d ./replay.XXXXXX)
trap 'rm -rf "$t"' EXIT
python3 -EB small.py > "$t/small.log"
cmp small.log "$t/small.log"
python3 -EB bases.py "$t/seeds.txt" > "$t/bases.log"
cmp seeds.txt "$t/seeds.txt"
cmp bases.log "$t/bases.log"
c++ -std=c++20 -O3 -ftrapv expand.cpp -o "$t/expand"
"$t/expand" "$t/seeds.txt" > "$t/expand.log"
cmp expand.log "$t/expand.log"
python3 -EB circuits.py "$t/expand.log" > "$t/circuits.log"
cmp circuits.log "$t/circuits.log"
cat "$t/small.log" "$t/bases.log" "$t/expand.log" "$t/circuits.log"
