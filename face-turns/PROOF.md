# Megaminx: at most 102 face turns

Any turn of a face counts as one move. Names and sources are in the [credits](../README.md#credits).

**Status.** Computer proof. Nobody outside has reviewed it.

- **The 102 is proved in Lean 4 with no search result assumed.** The searches run as compiled code through `native_decide`, so the proof also trusts Lean's compiler. It covers the last two faces as well, with a search of its own. The nine runs took about 16 hours and were done once. See [lean/README.md](lean/README.md).
- Before that, the first four steps were found by one program and **rerun in full by a second, separately written program**, which found no position over the limit. See [RECHECK.md](RECHECK.md).
- **The 24 for the last two faces was first found by others.** Ben Whitmore's [full search of the two-face group](https://www.speedsolving.com/threads/gods-algorithm-for-megaminx-u-r.93480/) gives 26, and Tomas Rokicki solved the positions at 25 and 26 in 24 by also turning a third face (November 2025, posts 38 and 41 of the [solver thread](https://www.speedsolving.com/threads/development-of-a-megaminx-solver.93202/)). The programs outside `lean/` take it from there and do not rerun it.

## Argument

Turn fewer and fewer faces. Each stage solves every piece that the remaining faces cannot reach.
Two neighbouring stages are searched together: a position is settled when one of its first-stage solutions leaves a short second stage.

| Step | Positions | Separate maxima | Searched together | Log |
|---|---|---|---|---|
| 12 to 8 faces | 1.9e12 | 10 + 9 | 15 | `logs/12_to_8_within_15.log` |
| 8 to 6 faces | 2.7e13 | 9 + 14 | 19 | `logs/8_to_6_within_19.log`, last 30 in `certificates/` |
| 6 to 4 faces | 4.4e12 | 8 + 13 | 18 | `logs/6_to_4_and_8_to_6_solved.log`, last 384,546 in `certificates/` |
| 4 to 2 faces, with edge flips | 5.7e16 | 13 + 17 | 26 | `logs/4_to_2_within_26.log` |
| 2 faces | 8.0e12 | 26 | 24 | published, see above; searched again in `lean/` |

15 + 19 + 18 + 26 + 24 = 102.

## Checks

These are the checks of the first program. [RECHECK.md](RECHECK.md) describes the second one.

- Stage sizes: `search/ind.py` builds the puzzle again from 3D coordinates. The group order matches, and the sizes of the stages multiply to it.
- Leftovers: `search/replay.py`, with its own model of the puzzle, replays a written-out solution for each of the 384,546 + 30 leftover positions. All end solved within the limit.
  The log `8_to_6_within_19.log` ends at 30 left; a search in random turn order then solved those 30.
- The joining program was compared with exact searches on smaller cases without edge flips, and no position was missed. The case with edge flips, which the 4 to 2 face step uses, was not compared this way for this program. The second program was compared on that case and agreed.

## Running it

    cd ../search
    python3 ind.py                                  # needs sympy
    xz -dk ../face-turns/certificates/cert_03f_00f_18.txt.xz
    python3 replay.py ../face-turns/certificates/*.txt      # under a minute

    mkdir tab
    for x in fj resolve cert; do g++ -O3 -march=native -pthread $x.cpp -o $x; done
    TM=1 ./job.sh 0 00f,007,003 26 8 1 007          # 4 to 2 faces

`job.sh` states its arguments in its first line. Face sets are hexadecimal masks: `fff` is all 12 faces, `0ff` eight, `03f` six, `00f` four, `007` three, `003` two. Face numbers are in `search/stage.h`.
In `logs/stages*.log` each line is: start faces, end faces, 0 for face turns, number of positions, a flag, the maximum, then the number of positions at each distance.
