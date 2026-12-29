import Lake
open Lake DSL

package megaminx where
  moreLeancArgs := #["-O3"]

-- The programs and the proofs that they are right. Compiled, so that the searches run fast.
@[default_target]
lean_lib Programs where
  roots := #[`Megaminx.Defs, `Megaminx.Engine, `Megaminx.Bits, `Megaminx.Geo, `Megaminx.Digits, `Megaminx.Perm,
    `Megaminx.Index, `Megaminx.Elem, `Megaminx.Parity, `Megaminx.Sound, `Megaminx.Join, `Megaminx.Plain, `Megaminx.Flip,
    `Megaminx.Run, `Megaminx.Bound, `Megaminx.Pair, `Megaminx.Cells, `Megaminx.Ops, `Megaminx.OpsRun, `Megaminx.Meaning,
    `Megaminx.Rows, `Megaminx.Marks, `Megaminx.Solve, `Megaminx.Words]
  precompileModules := true

-- The nine searches and the final theorem. Not precompiled: loading a compiled run would repeat its search.
@[default_target]
lean_lib Megaminx where
  roots := #[`Megaminx.Main]
  globs := #[.one `Megaminx.Main, .submodules `Megaminx.Runs]
