#!/bin/bash
# the fifth-turn runs; about 2 hours on 4 cores
set -e -o pipefail
mkdir -p tab
for x in dist join; do g++ -O3 -march=native -fopenmp $x.cpp -o $x; done
./dist all > tab/dist.log
r(){ n=$1; shift; ./join "$@" fifth resume tab/$n.res dump tab/$n.left cert 1000 tab/$n.cert > tab/$n.log 2>&1; }
for d in 17 16 15 14; do r 4to2_34_d$d f 7 3 34 flip 0 1 tlow 14 only $d; done
r 6to4_25 3f 1f f 25
r 12to8_22 fff 1ff ff 22
r 8to6_27 ff 7f 3f 27
