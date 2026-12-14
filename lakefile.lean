import Lake
open Lake DSL

package ReasLib where
  leanOptions := #[⟨`relaxedAutoImplicit, false⟩, ⟨`maxSynthPendingDepth, .ofNat 3⟩]

require check_recall_tag from git
  "https://github.com/imathwy/check_recall_tag.git" @ "32f364c5c74fda7630e14d3593ff2e7a5319adee"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

require LeanArchitect from git
  "https://github.com/hanwenzhu/LeanArchitect.git" @ "468e8f58fb4ad6e6ad672a08da6d0d0531e95a97"

require PrimeCert from git
  "https://github.com/b-mehta/PrimeCert" @ "916ee9c35a57af128d5089a69172415051e700ca"

require leancert from git
  "https://github.com/alerad/leancert.git" @ "6320a15be41a27701fabb3b49e73cc187f76f37d"

@[default_target]
lean_lib ReasLib where
  roots := #[`ReasLib]
  globs := #[.one `ReasLib, .submodules `ReasLib]
  moreLeanArgs := #["--tstack=400000"]
