import Lake
open Lake DSL

package ReasLib where
  leanOptions := #[⟨`relaxedAutoImplicit, false⟩, ⟨`maxSynthPendingDepth, .ofNat 3⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "81a5d257c8e410db227a6665ed08f64fea08e997"

require check_recall_tag from git
  "https://github.com/imathwy/check_recall_tag.git" @ "32f364c5c74fda7630e14d3593ff2e7a5319adee"

@[default_target]
lean_lib ReasLib where
  roots := #[`ReasLib]
  globs := #[.one `ReasLib, .submodules `ReasLib]
