#!/bin/bash
# all runs; about 4 hours on 4 cores, 15 GB of memory
set -e -o pipefail
mkdir -p tab
for x in dist join dump; do g++ -O3 -march=native -fopenmp $x.cpp -o $x; done
./dump > gens.txt
./dist all > tab/dist.log
python3 orders.py > tab/orders.log      # needs sympy
r(){ n=$1; shift; ./join "$@" resume tab/$n.res dump tab/$n.left cert 1000 tab/$n.txt > tab/$n.log 2>&1; }
r 6to4_18 3f 1f f 18
for d in 13 12 11 10; do r 4to2_26_d$d f 7 3 26 flip 0 1 tlow 11 only $d; done
r 8to6_19 ff 7f 3f 19
r 12to8_15 fff 1ff ff 15
# the four first-stage positions that hit the search cap
for x in 101086 101087 123927 82943; do ./join ff 7f 3f 19 x $x > tab/x$x.log; done
# comparisons with exact searches
./join f 7 3 6 flip 0 1 skip 0 c00 c00 300 exact | grep -v '^  x ' > tab/test_flips_1edge.log
./join f 7 3 7 flip 0 1 skip 0 c00 e00 300 exact | grep -v '^  x ' > tab/test_flips_only.log
./join f 7 3 8 skip 0 0 e00 200 exact | grep -v '^  x ' > tab/test_corners.log
