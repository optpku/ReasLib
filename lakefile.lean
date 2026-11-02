import Lake
open Lake DSL

package ReasLib where
  leanOptions := #[⟨`relaxedAutoImplicit, false⟩, ⟨`maxSynthPendingDepth, .ofNat 3⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "81a5d257c8e410db227a6665ed08f64fea08e997"

lean_lib IntroductiontoRealAnalysisVolumeI_JiriLebl_2025 where
  srcDir := "Books"

lean_lib FirstOrderMethodsOptimization_Beck_2017 where
  srcDir := "Books"

lean_lib ReasLib where

@[default_target]
lean_lib ReasLibExperiment where
  roots := #[`ReasLib]

lean_lib Analysis2_Tao_2022 where
  srcDir := "Books"

require check_recall_tag from git
  "https://github.com/imathwy/check_recall_tag.git" @ "32f364c5c74fda7630e14d3593ff2e7a5319adee"

@[default_target]
lean_lib stacks_project where
  roots := #[`stacks_project]
  globs := #[.submodules `stacks_project]
