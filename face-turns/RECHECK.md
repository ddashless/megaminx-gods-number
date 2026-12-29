# Independent recheck of the 102

**No error was found.** A second program ran all four of our own steps again in full. This second program did **not** rerun the published 24 for the last two faces. The [Lean proof](lean/README.md) now covers that step.

"Second program" means separately written code that shares no code or tables with the first one, and was written without reading it. It builds the puzzle from the geometry of the dodecahedron. It was also written with an AI system, and nobody outside has reviewed it. Both programs use the same general idea: join two stages and try many first-stage solutions.

| Step | Limit | First-stage positions searched | Over the limit | Log in `recheck/logs/` |
|---|---|---|---|---|
| 12 to 8 faces | 15 | 9,739,603 | 0 | `12to8_15.log` |
| 8 to 6 faces | 19 | 114,202 | 0, see below | `8to6_19.log` and the four `x*.log` |
| 6 to 4 faces | 18 | 56,385 | 0 | `6to4_18.log` |
| 4 to 2 faces, with edge flips | 26 | 14,496,336 | 0 | `4to2_26_d10.log` to `d13.log` |
| 2 faces | 24 | not rerun | | published |

All other first-stage positions are close enough that their distance plus the longest second stage is within the limit.
Each of the four 4 to 2 logs says PARTIAL RUN because it covers one first-stage distance. Together they cover distances 10 to 13, which is all that is needed.

**The 8 to 6 log ends with "states left 7 in 4 x".** Its search stopped early on four first-stage positions, because the program had a limit on search length. They are listed in `8to6_19_node_cap.txt`. Each was then searched again without that limit, and all seven positions were solved within 19 (`x101086.log`, `x101087.log`, `x123927.log`, `x82943.log`).
The 8 to 6 run was stopped and resumed twice, so its log has three parts. The last line of counts adds up to all 114,202.

## What else was checked

- **Stage sizes and longest cases:** all eight single stages agree with the first program (`dist.log`).
- **The stages fit together:** the size of the group left after each stage was computed with sympy. Each ratio equals the stage size, and the full group has the size of the whole puzzle (`orders.log`).
- **The search itself:** on three smaller cases, two of them with edge flips, the number of positions left over equals the exact count (`test_*.log`). This covers the edge-flip case that the first program was not tested on.
- **Solutions:** up to 1,000 random hard positions per run were written out with their solutions and replayed by a separate script, including edge flips. All 7,117 ended solved within the limit. The script uses this recheck's own model of the puzzle.

## Which version ran what

`join.cpp` is the final version. The four `x*.log` files came from it. The other logs came from two earlier versions, whose source was not kept. Resuming, more log lines and the separate search of one position were added in between. The author reports that the search itself was not changed.

As a check, the final version then ran every step again in full, and also the three comparisons with exact searches and the four `x` positions. The results were the same: 0 positions over the limit, except the same 7 positions in the 8 to 6 step that hit the search cap and are covered by the `x*.log` files. The logs of the steps are in `logs/final_version/`.

## The published 24

Ben Whitmore's [full search](https://www.speedsolving.com/threads/gods-algorithm-for-megaminx-u-r.93480/) of the two-face group has a longest case of 26, with 7,595 positions at 25 and 16 at 26. In the [solver thread](https://www.speedsolving.com/threads/development-of-a-megaminx-solver.93202/), Tomas Rokicki reports solving the 16 in 24 by also turning a third face (post 38), and 1,199 representatives of the 7,595 in 24 or fewer (post 41).

The representatives were reduced by symmetry and inversion. Some of those symmetries swap the third face for another face. That is allowed here because every face of the full puzzle turns.

We read these posts but did not repeat that search or replay those solutions. The [Lean proof](lean/README.md) reaches 24 with a new search and its own sequences, so the 102 no longer depends on these two published results.

## Running it

    cd recheck
    xz -dk certificates/*.xz
    python3 replay.py certificates/12to8_15.txt 0,1,2,3,4,5,6,7 0 15
    python3 replay.py certificates/8to6_19.txt 0,1,2,3,4,5 0 19
    python3 replay.py certificates/6to4_18.txt 0,1,2,3 0 18
    python3 replay.py certificates/4to2_26_d13.txt 0,1 1 26
    ./run.sh        # everything again, about 4 hours on 4 cores
