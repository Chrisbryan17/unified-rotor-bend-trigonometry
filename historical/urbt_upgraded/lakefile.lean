import Lake
open Lake DSL

package «urbt» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"

@[default_target]
lean_lib Rotor where

@[default_target]
lean_exe urbt where
  root := `Main
