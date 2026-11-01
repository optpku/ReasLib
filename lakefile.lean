import Lake
open Lake DSL

package ReasLib where
  leanOptions := #[⟨`relaxedAutoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "c5ea00351c28e24afc9f0f84379aa41082b1188f"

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

-- Backend-generated targets for preserved branch source modules.
lean_lib OnlineBranchMerge_a1f2ae76fece where
  srcDir := "."
  globs := #[.one `BranchFrozenDefinitions, .one `BranchFrozenDefinitions.source0_group_13aec0ac35d4, .one `BranchFrozenDefinitions.source0_group_a2641257e4d8, .one `BranchFrozenDefinitions.source0_group_f62374bdc1fb, .one `BranchMergeRecovery, .one `MergeContentCheck]
