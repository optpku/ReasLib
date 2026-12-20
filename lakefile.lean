/-
Project repository: https://github.com/optpku/ReasLib
-/

import Lake
open Lake DSL

package ReasLib where
  leanOptions := #[⟨`relaxedAutoImplicit, false⟩, ⟨`maxSynthPendingDepth, .ofNat 3⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

require LeanArchitect from git
  "https://github.com/hanwenzhu/LeanArchitect.git" @ "9f3bb53916b9d6fa05b7777389e1844f82b1c9a6"

require PrimeCert from git
  "https://github.com/b-mehta/PrimeCert" @ "5c55752a2fcdf49b8d67f93484414d5f79231295"

require leancert from git
  "https://github.com/alerad/leancert.git" @ "d3e7f686eb6bfdcbb987eeb931c0bab953e8f43e"

@[default_target]
lean_lib ReasLib where
  roots := #[`ReasLib]
  globs := #[.one `ReasLib, .submodules `ReasLib]
  moreLeanArgs := #["--tstack=400000"]
