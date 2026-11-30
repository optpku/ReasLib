import Lake
open Lake DSL

package ReasLib where
  leanOptions := #[⟨`relaxedAutoImplicit, false⟩, ⟨`maxSynthPendingDepth, .ofNat 3⟩]

require check_recall_tag from git
  "https://github.com/imathwy/check_recall_tag.git" @ "32f364c5c74fda7630e14d3593ff2e7a5319adee"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

@[default_target]
lean_lib ReasLib where
  roots := #[`ReasLib]
  globs := #[.one `ReasLib, .submodules `ReasLib]
