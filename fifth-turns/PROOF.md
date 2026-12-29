# Megaminx: at most 142 fifth turns

Here a move is a turn of one face by one fifth, either way. A turn by two fifths counts as two moves. The previously listed bound is 162, by ichcubegerne in [the same thread](https://www.speedsolving.com/threads/development-of-a-megaminx-solver.93202/) as for face turns (post 57), using Ben Whitmore's 34. All credits are on [the front page](../README.md#credits).

**Status.** This is a computer proof. All four of our own steps were run in full by two separately written programs, and neither left a position over its limit. The last 34 is a published result that was not rerun. Nobody outside has reviewed this. The programs and this text were written with an AI system.

The argument is the one in [the proof for face turns](../face-turns/PROOF.md): turn fewer and fewer faces, and search neighbouring stages together. Only the way of counting moves differs.

| Step | Separate maxima | Searched together | Log in `logs/` |
|---|---|---|---|
| 12 to 8 faces | 13 + 14 | 22 | `12_to_8_within_22.log` |
| 8 to 6 faces | 14 + 19 | 27 | `8_to_6_within_27.log` |
| 6 to 4 faces | 12 + 18 | 25 | `6_to_4_within_25.log` |
| 4 to 2 faces, with edge flips | 17 + 21 | 34 | `4_to_2_within_34.log` |
| 2 faces | 34 | 34 | published, see below |

22 + 27 + 25 + 34 + 34 = 142.

- The separate maxima are in `logs/stages.log`.
- **The last 34 is Ben Whitmore's result and was not rerun here.** It comes from [a full table of all 7,999,675,084,800 two-face positions](https://www.speedsolving.com/threads/gods-algorithm-for-megaminx-u-r.93480/), post 2, where 724 positions need 34. It uses no third face.
- Each log ends with 0 positions left over. The first pass leaves some positions open, and a second pass with more tries closes them all.
- One part of the 4 to 2 face step failed on its first try and was started again.

## Comparison with exact searches

The search program was compared with exact searches in fifth turns on two small cases, with five limits in all (`logs/exact_tests.log`). No position over the limit was missed. Two more runs on a third case ran out of time. None of these cases includes edge flips, which the 4 to 2 face step does. The second program below was tested with edge flips.

## Second program

A second program reran all four steps in full. It is the fifth-turn version of the one described in [RECHECK.md](../face-turns/RECHECK.md), and shares no code or tables with the first. Its files are in `recheck/`. It was written in the same project with the same AI system, so it is not an outside review.

| Step | Limit | First-stage positions searched | Positions over the limit | Log in `recheck/logs/` |
|---|---|---|---|---|
| 12 to 8 faces | 22 | 9,595,726 | 0 | `12to8_22.log` |
| 8 to 6 faces | 27 | 90,501 | 0 | `8to6_27.log` |
| 6 to 4 faces | 25 | 55,881 | 0 | `6to4_25.log` |
| 4 to 2 faces, with edge flips | 34 | 7,007,946 | 0 | `4to2_34_d14.log` to `4to2_34_d17.log` |

- All other first-stage positions need no search, because their distance plus the worst second stage is already within the limit.
- The 4 to 2 step was run in four parts, one for each distance of the first stage from 14 to 17. That is why those logs say "PARTIAL RUN".
- Two runs were interrupted and continued. Their logs show how many positions were already finished, and the two counts add up to the whole.
- On three small cases, two of them with edge flips, the number of positions left over equals the count from an exact search (`recheck/logs/test_*.log`). The lines for single positions were removed from these three logs to save space.
- For up to 1,000 hard positions per run (112 at distance 17) the solutions were written out in `recheck/certificates/` and replayed on this program's own model of the puzzle. All end solved within the limit.
- For the published 34, only the first ten counts of the table were compared with our own count (`recheck/twoface.py`). They are the same, so both count moves in the same way. The table's total equals the size of the whole two-face group. Its deeper levels were not checked. **The 142 is right only if the published 34 is.**

## Running it

    cd ../search
    mkdir -p tab res
    for x in fj resolve; do g++ -O3 -march=skylake-avx512 -w $x.cpp -o $x -lpthread; done
    CAP=1000 ./job.sh 1 fff,1ff,0ff 22 4 1 1ff 4ff 2ff 8ff     # 12 to 8 faces
    CAP=1000 ./job.sh 1 0ff,07f,03f 27 4 1 07f 0bf             # 8 to 6
    CAP=1000 ./job.sh 1 03f,01f,00f 25 1 1 01f 02f             # 6 to 4
    CAP=1000 TM=1 ./job.sh 1 00f,007,003 34 8 1 007            # 4 to 2

The second program, from this folder: `cd recheck && ./run.sh`, about 2 hours on 4 cores. To replay the saved solutions of one run:

    cd recheck
    xz -dk certificates/*.xz
    python3 replay.py certificates/12to8_22.cert 0,1,2,3,4,5,6,7 0 22 fifth
    python3 replay.py certificates/8to6_27.cert 0,1,2,3,4,5 0 27 fifth
    python3 replay.py certificates/6to4_25.cert 0,1,2,3 0 25 fifth
    python3 replay.py certificates/4to2_34_d14.cert 0,1 1 34 fifth

`python3 check_logs.py` checks that every part of the logs of both programs finished with nothing left. It does not repeat the search.

Nothing about fifth turns is checked in Lean.
