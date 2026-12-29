# Megaminx: upper bounds for God's number

In face turns, any turn of a face counts as one move. In fifth turns, a turn by two fifths counts as two. The puzzle has 100,669,616,553,523,347,122,516,032,313,645,505,168,688,116,411,019,768,627,200,000,000,000 positions.

| Metric | Bound | Previously listed | Here | Proof | In Lean 4 |
|---|---|---|---|---|---|
| Face turns | upper | 114 | **102** | [face-turns/PROOF.md](face-turns/PROOF.md) | yes, no search result assumed; Lean's compiler is trusted too ([lean](face-turns/lean/README.md)) |
| Fifth turns | upper | 162 | **142** | [fifth-turns/PROOF.md](fifth-turns/PROOF.md) | no |

We have no new lower bound.

**Status.** Computer proofs. Nobody outside has reviewed them. The programs, the Lean files and this text were written with an AI system. Each step of ours was run in full by two separately written programs. The last step of the 142 is a published result that was not rerun.

The previous bounds are stage maxima added up by ichcubegerne and Tomas Rokicki, in [this thread](https://www.speedsolving.com/threads/development-of-a-megaminx-solver.93202/). The order of the steps follows Ben Whitmore's proposal there. See [Credits](#credits).

| Folder | Content |
|---|---|
| `face-turns/` | proof, logs, saved solutions, the second program (`recheck/`) and the Lean proof (`lean/`) |
| `fifth-turns/` | proof, logs and the second program (`recheck/`) |
| `search/` | the first program, used for both |

## Credits

Names are the ones shown on the posts. None of these people took part in this work or has reviewed it.

- **Ben Whitmore**: the idea of turning fewer and fewer faces, down to 8, 6, 4, 3 and 2, with the edge flips fixed before the last step ([solver thread](https://www.speedsolving.com/threads/development-of-a-megaminx-solver.93202/), post 10, August 2024). The steps here use those face counts. Also the [full search of the two-face group](https://www.speedsolving.com/threads/gods-algorithm-for-megaminx-u-r.93480/), a longest case of 26 in face turns and 34 in fifth turns.
- **Tomas Rokicki** (rokicki): the 24 for the last two faces, using a third face (solver thread, posts 38 and 41, November 2025), which also gave the previously listed 114.
- **ichcubegerne**: the solver in stages that the listed bounds come from, and searching two of its phases as one (posts 1, 14 and 22), and the previously listed 162 for fifth turns (post 57, January 2026).
- **ananasclassic**: searching two phases together under one limit, in a [4x4x4 bound](https://www.speedsolving.com/threads/4x4x4-obtm-wtm-upper-bound-improved-from-55-to-54.97372/) that we had read before.
- Solving a puzzle in stages through smaller and smaller groups goes back to **Morwen Thistlethwaite** and **Herbert Kociemba**, on the 3x3x3.

The exact face sets, the way two steps are searched together, and all programs were made for this project. No code or tables were copied.
