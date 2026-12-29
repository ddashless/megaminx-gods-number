# Lean proof: every Megaminx position can be solved in 102 face turns

One move turns one face by any amount.

    theorem Megaminx.at_most_102 : SolvableWithin all all 102

The theorem has no hypotheses: **no search result is assumed**, not even the published one for the last two faces.

## What has to be trusted

The searches are too large for Lean's kernel, so this is **not** a kernel-only proof.
They are checked with `native_decide`: Lean compiles the program, runs it, and accepts the answer. Some small tables are checked the same way.

So the result relies on Lean's kernel and also on Lean's compiler, its runtime (with the GMP number library), and the C compiler that comes with Lean.
Lean reports this as the axiom `Lean.ofReduceBool`. The other axioms are the three standard ones: `propext`, `Classical.choice` and `Quot.sound`.
There is no `sorry` and no axiom of our own.

That the search programs are right (if the program says yes, the bound holds) is proved in Lean: `bound` for the first four steps and `Two.two_faces` for the last one.
These proofs use the small tables above, but not the searches.

A reader also has to check that `Megaminx/Defs.lean` describes the real puzzle.

## How it works

Each step leads to a position that fewer faces can solve.

| Step | Moves | Run |
|---|---|---|
| 12 faces to 8 | 15 | `Twelve0` to `Twelve3` |
| 8 faces to 6 | 19 | `Eight0`, `Eight1` |
| 6 faces to 4 | 18 | `Six0` |
| 4 faces to 2, with all edge flips solved | 26 | `Four0` |
| the last 2 faces, with help from other faces | 24 | `Two0` |

15 + 19 + 18 + 26 + 24 = 102.

**The first four steps.** Each step joins two smaller ones, such as 12 to 9 and 9 to 8 faces, and searches both together, so its bound is smaller than the sum of the two.

**The last two faces.** Two faces have about 8 trillion positions.
1. Corner positions are grouped by turns at both ends and by symmetry, which leaves 444,535 cases.
2. For each case the program marks the edge positions that a short sequence of the two faces reaches, and joins the marks.
3. 2,318 hard positions are left, up to inverse, mirror image and swapping the faces as our search listed them. `Words.lean` lists a sequence of at most 24 turns, using other faces too, for each of them and its images. Lean tests every sequence that it uses.

## Credits

- **Ben Whitmore** first searched all positions of two Megaminx faces: [God's Algorithm for Megaminx <U,R>](https://www.speedsolving.com/threads/gods-algorithm-for-megaminx-u-r.93480/). The last step here is a new search, but the result to aim for came from there.
- **Tomas Rokicki** had the idea of solving the hardest two-face positions with a third face, and showed that 24 moves are then enough: [Development of a Megaminx solver](https://www.speedsolving.com/threads/development-of-a-megaminx-solver.93202/). The idea is used here. The sequences in `Words.lean` were found by our own program.
- The idea of solving the puzzle in steps with fewer and fewer faces is also from that thread.

## Files

| File | Content |
|---|---|
| `Defs.lean` | the puzzle, and what "solvable within n moves" means |
| `Engine.lean` | the program for the first four steps |
| `Bits`, `Geo`, `Digits`, `Perm`, `Index`, `Elem`, `Parity` | tables, numbering of positions, and what they mean |
| `Sound`, `Join`, `Plain`, `Flip`, `Run` | the first program is right |
| `Pair.lean` | the program for the last two faces |
| `Cells`, `Ops`, `OpsRun`, `Meaning`, `Rows`, `Marks`, `Solve` | the second program is right |
| `Words.lean` | the sequences for the hard positions |
| `Runs/` | the nine runs |
| `Bound.lean`, `Main.lean` | adding up, and the final theorem |
| `lakefile.lean` | build settings; the runs are kept uncompiled there, because loading a compiled run would repeat its search |

## Is it the same puzzle as in our programs?

This was tested, not proved. All 12 face turns agree with `search/stage.h` on all 120 stickers. After `lake build`, with `stage.h` in `search/` at the top of this repository:

    lake env lean check/turns.lean > a.txt
    g++ -O1 -I ../../search check/turns.cpp -o turns && ./turns > b.txt
    python3 -c "import json; print(json.load(open('a.txt')) == json.load(open('b.txt')))"

## Build

Install [Lean](https://lean-lang.org) through `elan`, then build the runs one at a time, because they share the memory:

    bash build.sh

The nine runs took about 16 hours and 15 minutes on 4 processors with 15 GB of memory. They were done once. Afterwards only the build settings were changed, not the Lean files. From a clean copy, everything except the eight longer runs and the final theorem was built again. No library is needed.
The version is fixed in `lean-toolchain` (4.10.0); newer versions have not been tried.
