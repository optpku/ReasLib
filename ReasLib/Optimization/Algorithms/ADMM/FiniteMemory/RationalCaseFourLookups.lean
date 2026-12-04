/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseData

/-! Exact rational lookup rules for the memory-eight ADMM certificate. -/

@[expose] public section

set_option maxRecDepth 4096

namespace ADMM.FiniteMemory.Reconstruction

/-- The lower parameter bound of the memory-eight rational ADMM certificate is `47 / 25`. -/
@[simp] theorem caseFour_gammaLower :
    caseFour.gammaLower = (47 / 25) := rfl

/-- The upper parameter bound of the memory-eight rational ADMM certificate is `377 / 200`. -/
@[simp] theorem caseFour_gammaUpper :
    caseFour.gammaUpper = (377 / 200) := rfl

/-- The memory-eight rational ADMM certificate has parameter `ω = 283707 / 500000000`. -/
@[simp] theorem caseFour_omega :
    caseFour.omega = (283707 / 500000000) := rfl

/-- The memory-eight rational ADMM certificate has parameter `ε = 1 / 50000`. -/
@[simp] theorem caseFour_epsilon :
    caseFour.epsilon = (1 / 50000) := rfl

/-- The memory-eight rational ADMM certificate has parameter `ζ = 1 / 50000`. -/
@[simp] theorem caseFour_zeta :
    caseFour.zeta = (1 / 50000) := rfl

/-- The lower endpoint selected from the memory-eight rational ADMM certificate is `47 / 25`. -/
@[simp] theorem caseFour_endpointGamma_lower :
    endpointGamma caseFour .lower = (47 / 25) := rfl

/-- Exact upper-endpoint parameter selected from the memory-eight rational ADMM data. -/
@[simp] theorem caseFour_endpointGamma_upper :
    endpointGamma caseFour .upper = (377 / 200) := rfl

/-- The negative-direction lag coefficient in block `F` of `caseFour` at index `0`. -/
@[simp] theorem caseFour_lagMinusValue_F_0 :
    lagMinusValue caseFour .F 0 = (41 / 10000000000) := rfl

/-- The negative-direction lag coefficient in block `F` of `caseFour` at index `1`. -/
@[simp] theorem caseFour_lagMinusValue_F_1 :
    lagMinusValue caseFour .F 1 = (1146317252 / 10000000000) := rfl

/-- The negative-direction lag coefficient in block `F` of `caseFour` at index `2`. -/
@[simp] theorem caseFour_lagMinusValue_F_2 :
    lagMinusValue caseFour .F 2 = (39 / 10000000000) := rfl

/-- The negative-direction lag coefficient in block `F` of `caseFour` at index `3`. -/
@[simp] theorem caseFour_lagMinusValue_F_3 :
    lagMinusValue caseFour .F 3 = (141594734 / 10000000000) := rfl

/-- The negative-direction lag coefficient in block `F` of `caseFour` at index `4`. -/
@[simp] theorem caseFour_lagMinusValue_F_4 :
    lagMinusValue caseFour .F 4 = (67 / 10000000000) := rfl

/-- The negative-direction lag coefficient in block `F` of `caseFour` at index `5`. -/
@[simp] theorem caseFour_lagMinusValue_F_5 :
    lagMinusValue caseFour .F 5 = (22702006 / 10000000000) := rfl

/-- The negative-direction lag coefficient in block `F` of `caseFour` at index `6`. -/
@[simp] theorem caseFour_lagMinusValue_F_6 :
    lagMinusValue caseFour .F 6 = (114 / 10000000000) := rfl

/-- The negative-direction lag coefficient in block `F` of `caseFour` at index `7`. -/
@[simp] theorem caseFour_lagMinusValue_F_7 :
    lagMinusValue caseFour .F 7 = (14787442 / 10000000000) := rfl

/-- The positive-direction lag coefficient in block `F` of `caseFour` at index `0`. -/
@[simp] theorem caseFour_lagPlusValue_F_0 :
    lagPlusValue caseFour .F 0 = (96 / 10000000000) := rfl

/-- The positive-direction lag coefficient in block `F` of `caseFour` at index `1`. -/
@[simp] theorem caseFour_lagPlusValue_F_1 :
    lagPlusValue caseFour .F 1 = (1083402730 / 10000000000) := rfl

/-- The positive-direction lag coefficient in block `F` of `caseFour` at index `2`. -/
@[simp] theorem caseFour_lagPlusValue_F_2 :
    lagPlusValue caseFour .F 2 = (161226617 / 10000000000) := rfl

/-- The positive-direction lag coefficient in block `F` of `caseFour` at index `3`. -/
@[simp] theorem caseFour_lagPlusValue_F_3 :
    lagPlusValue caseFour .F 3 = (28646686 / 10000000000) := rfl

/-- The positive-direction lag coefficient in block `F` of `caseFour` at index `4`. -/
@[simp] theorem caseFour_lagPlusValue_F_4 :
    lagPlusValue caseFour .F 4 = (25827187 / 10000000000) := rfl

/-- The positive-direction lag coefficient in block `F` of `caseFour` at index `5`. -/
@[simp] theorem caseFour_lagPlusValue_F_5 :
    lagPlusValue caseFour .F 5 = (32239 / 10000000000) := rfl

/-- The positive-direction lag coefficient in block `F` of `caseFour` at index `6`. -/
@[simp] theorem caseFour_lagPlusValue_F_6 :
    lagPlusValue caseFour .F 6 = (9866220 / 10000000000) := rfl

/-- The positive-direction lag coefficient in block `F` of `caseFour` at index `7`. -/
@[simp] theorem caseFour_lagPlusValue_F_7 :
    lagPlusValue caseFour .F 7 = (18875370 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `none` and column `0`. -/
@[simp] theorem caseFour_packedMuValue_F_0_0 :
    packedMuValue caseFour .F none 0 = (29435905 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `none` and column `1`. -/
@[simp] theorem caseFour_packedMuValue_F_0_1 :
    packedMuValue caseFour .F none 1 = (41790871 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `none` and column `2`. -/
@[simp] theorem caseFour_packedMuValue_F_0_2 :
    packedMuValue caseFour .F none 2 = (19345827 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `none` and column `3`. -/
@[simp] theorem caseFour_packedMuValue_F_0_3 :
    packedMuValue caseFour .F none 3 = (12316666 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `none` and column `4`. -/
@[simp] theorem caseFour_packedMuValue_F_0_4 :
    packedMuValue caseFour .F none 4 = (7163305 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `none` and column `5`. -/
@[simp] theorem caseFour_packedMuValue_F_0_5 :
    packedMuValue caseFour .F none 5 = (3264942 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `none` and column `6`. -/
@[simp] theorem caseFour_packedMuValue_F_0_6 :
    packedMuValue caseFour .F none 6 = (2733050 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `none` and column `7`. -/
@[simp] theorem caseFour_packedMuValue_F_0_7 :
    packedMuValue caseFour .F none 7 = (2316424 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 0` and column `0`. -/
@[simp] theorem caseFour_packedMuValue_F_1_0 :
    packedMuValue caseFour .F (some 0) 0 = 0 := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 0` and column `1`. -/
@[simp] theorem caseFour_packedMuValue_F_1_1 :
    packedMuValue caseFour .F (some 0) 1 = (258506318 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 0` and column `2`. -/
@[simp] theorem caseFour_packedMuValue_F_1_2 :
    packedMuValue caseFour .F (some 0) 2 = (28284670 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 0` and column `3`. -/
@[simp] theorem caseFour_packedMuValue_F_1_3 :
    packedMuValue caseFour .F (some 0) 3 = (8282814 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 0` and column `4`. -/
@[simp] theorem caseFour_packedMuValue_F_1_4 :
    packedMuValue caseFour .F (some 0) 4 = (7346803 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 0` and column `5`. -/
@[simp] theorem caseFour_packedMuValue_F_1_5 :
    packedMuValue caseFour .F (some 0) 5 = (2231146 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 0` and column `6`. -/
@[simp] theorem caseFour_packedMuValue_F_1_6 :
    packedMuValue caseFour .F (some 0) 6 = (2316783 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 0` and column `7`. -/
@[simp] theorem caseFour_packedMuValue_F_1_7 :
    packedMuValue caseFour .F (some 0) 7 = (1319290 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 1` and column `0`. -/
@[simp] theorem caseFour_packedMuValue_F_2_0 :
    packedMuValue caseFour .F (some 1) 0 = (183359378 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 1` and column `1`. -/
@[simp] theorem caseFour_packedMuValue_F_2_1 :
    packedMuValue caseFour .F (some 1) 1 = 0 := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 1` and column `2`. -/
@[simp] theorem caseFour_packedMuValue_F_2_2 :
    packedMuValue caseFour .F (some 1) 2 = (185857970 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 1` and column `3`. -/
@[simp] theorem caseFour_packedMuValue_F_2_3 :
    packedMuValue caseFour .F (some 1) 3 = (41481194 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 1` and column `4`. -/
@[simp] theorem caseFour_packedMuValue_F_2_4 :
    packedMuValue caseFour .F (some 1) 4 = (17482186 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 1` and column `5`. -/
@[simp] theorem caseFour_packedMuValue_F_2_5 :
    packedMuValue caseFour .F (some 1) 5 = (6949018 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 1` and column `6`. -/
@[simp] theorem caseFour_packedMuValue_F_2_6 :
    packedMuValue caseFour .F (some 1) 6 = (3054029 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 1` and column `7`. -/
@[simp] theorem caseFour_packedMuValue_F_2_7 :
    packedMuValue caseFour .F (some 1) 7 = (5134342 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 2` and column `0`. -/
@[simp] theorem caseFour_packedMuValue_F_3_0 :
    packedMuValue caseFour .F (some 2) 0 = (99476008 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 2` and column `1`. -/
@[simp] theorem caseFour_packedMuValue_F_3_1 :
    packedMuValue caseFour .F (some 2) 1 = (21713506 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 2` and column `2`. -/
@[simp] theorem caseFour_packedMuValue_F_3_2 :
    packedMuValue caseFour .F (some 2) 2 = 0 := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 2` and column `3`. -/
@[simp] theorem caseFour_packedMuValue_F_3_3 :
    packedMuValue caseFour .F (some 2) 3 = (21734036 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 2` and column `4`. -/
@[simp] theorem caseFour_packedMuValue_F_3_4 :
    packedMuValue caseFour .F (some 2) 4 = (26851158 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 2` and column `5`. -/
@[simp] theorem caseFour_packedMuValue_F_3_5 :
    packedMuValue caseFour .F (some 2) 5 = (4408902 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 2` and column `6`. -/
@[simp] theorem caseFour_packedMuValue_F_3_6 :
    packedMuValue caseFour .F (some 2) 6 = (2593142 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 2` and column `7`. -/
@[simp] theorem caseFour_packedMuValue_F_3_7 :
    packedMuValue caseFour .F (some 2) 7 = (1709154 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 3` and column `0`. -/
@[simp] theorem caseFour_packedMuValue_F_4_0 :
    packedMuValue caseFour .F (some 3) 0 = (19957831 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 3` and column `1`. -/
@[simp] theorem caseFour_packedMuValue_F_4_1 :
    packedMuValue caseFour .F (some 3) 1 = (135010903 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 3` and column `2`. -/
@[simp] theorem caseFour_packedMuValue_F_4_2 :
    packedMuValue caseFour .F (some 3) 2 = (3450112 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 3` and column `3`. -/
@[simp] theorem caseFour_packedMuValue_F_4_3 :
    packedMuValue caseFour .F (some 3) 3 = 0 := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 3` and column `4`. -/
@[simp] theorem caseFour_packedMuValue_F_4_4 :
    packedMuValue caseFour .F (some 3) 4 = (3702403 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 3` and column `5`. -/
@[simp] theorem caseFour_packedMuValue_F_4_5 :
    packedMuValue caseFour .F (some 3) 5 = (13508803 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 3` and column `6`. -/
@[simp] theorem caseFour_packedMuValue_F_4_6 :
    packedMuValue caseFour .F (some 3) 6 = (7298518 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 3` and column `7`. -/
@[simp] theorem caseFour_packedMuValue_F_4_7 :
    packedMuValue caseFour .F (some 3) 7 = (2317552 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 4` and column `0`. -/
@[simp] theorem caseFour_packedMuValue_F_5_0 :
    packedMuValue caseFour .F (some 4) 0 = (11886793 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 4` and column `1`. -/
@[simp] theorem caseFour_packedMuValue_F_5_1 :
    packedMuValue caseFour .F (some 4) 1 = (6102910 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 4` and column `2`. -/
@[simp] theorem caseFour_packedMuValue_F_5_2 :
    packedMuValue caseFour .F (some 4) 2 = (13074810 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 4` and column `3`. -/
@[simp] theorem caseFour_packedMuValue_F_5_3 :
    packedMuValue caseFour .F (some 4) 3 = (1600753 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 4` and column `4`. -/
@[simp] theorem caseFour_packedMuValue_F_5_4 :
    packedMuValue caseFour .F (some 4) 4 = 0 := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 4` and column `5`. -/
@[simp] theorem caseFour_packedMuValue_F_5_5 :
    packedMuValue caseFour .F (some 4) 5 = (1555613 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 4` and column `6`. -/
@[simp] theorem caseFour_packedMuValue_F_5_6 :
    packedMuValue caseFour .F (some 4) 6 = (10993327 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 4` and column `7`. -/
@[simp] theorem caseFour_packedMuValue_F_5_7 :
    packedMuValue caseFour .F (some 4) 7 = (2115736 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 5` and column `0`. -/
@[simp] theorem caseFour_packedMuValue_F_6_0 :
    packedMuValue caseFour .F (some 5) 0 = (8966716 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 5` and column `1`. -/
@[simp] theorem caseFour_packedMuValue_F_6_1 :
    packedMuValue caseFour .F (some 5) 1 = (16622485 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 5` and column `2`. -/
@[simp] theorem caseFour_packedMuValue_F_6_2 :
    packedMuValue caseFour .F (some 5) 2 = (1475718 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 5` and column `3`. -/
@[simp] theorem caseFour_packedMuValue_F_6_3 :
    packedMuValue caseFour .F (some 5) 3 = (10089504 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 5` and column `4`. -/
@[simp] theorem caseFour_packedMuValue_F_6_4 :
    packedMuValue caseFour .F (some 5) 4 = (709911 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 5` and column `5`. -/
@[simp] theorem caseFour_packedMuValue_F_6_5 :
    packedMuValue caseFour .F (some 5) 5 = 0 := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 5` and column `6`. -/
@[simp] theorem caseFour_packedMuValue_F_6_6 :
    packedMuValue caseFour .F (some 5) 6 = (914465 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 5` and column `7`. -/
@[simp] theorem caseFour_packedMuValue_F_6_7 :
    packedMuValue caseFour .F (some 5) 7 = (3012491 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 6` and column `0`. -/
@[simp] theorem caseFour_packedMuValue_F_7_0 :
    packedMuValue caseFour .F (some 6) 0 = (2695082 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 6` and column `1`. -/
@[simp] theorem caseFour_packedMuValue_F_7_1 :
    packedMuValue caseFour .F (some 6) 1 = (2974350 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 6` and column `2`. -/
@[simp] theorem caseFour_packedMuValue_F_7_2 :
    packedMuValue caseFour .F (some 6) 2 = (2636849 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 6` and column `3`. -/
@[simp] theorem caseFour_packedMuValue_F_7_3 :
    packedMuValue caseFour .F (some 6) 3 = (731270 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 6` and column `4`. -/
@[simp] theorem caseFour_packedMuValue_F_7_4 :
    packedMuValue caseFour .F (some 6) 4 = (4074595 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 6` and column `5`. -/
@[simp] theorem caseFour_packedMuValue_F_7_5 :
    packedMuValue caseFour .F (some 6) 5 = (393903 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 6` and column `6`. -/
@[simp] theorem caseFour_packedMuValue_F_7_6 :
    packedMuValue caseFour .F (some 6) 6 = 0 := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 6` and column `7`. -/
@[simp] theorem caseFour_packedMuValue_F_7_7 :
    packedMuValue caseFour .F (some 6) 7 = (426857 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 7` and column `0`. -/
@[simp] theorem caseFour_packedMuValue_F_8_0 :
    packedMuValue caseFour .F (some 7) 0 = (2575766 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 7` and column `1`. -/
@[simp] theorem caseFour_packedMuValue_F_8_1 :
    packedMuValue caseFour .F (some 7) 1 = (2322076 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 7` and column `2`. -/
@[simp] theorem caseFour_packedMuValue_F_8_2 :
    packedMuValue caseFour .F (some 7) 2 = (1279041 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 7` and column `3`. -/
@[simp] theorem caseFour_packedMuValue_F_8_3 :
    packedMuValue caseFour .F (some 7) 3 = (2142808 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 7` and column `4`. -/
@[simp] theorem caseFour_packedMuValue_F_8_4 :
    packedMuValue caseFour .F (some 7) 4 = (424170 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 7` and column `5`. -/
@[simp] theorem caseFour_packedMuValue_F_8_5 :
    packedMuValue caseFour .F (some 7) 5 = (3569687 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 7` and column `6`. -/
@[simp] theorem caseFour_packedMuValue_F_8_6 :
    packedMuValue caseFour .F (some 7) 6 = (295731 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `F` of `caseFour`
at row `some 7` and column `7`. -/
@[simp] theorem caseFour_packedMuValue_F_8_7 :
    packedMuValue caseFour .F (some 7) 7 = 0 := rfl

/-- The negative-direction lag coefficient in block `J` of `caseFour` at index `0`. -/
@[simp] theorem caseFour_lagMinusValue_J_0 :
    lagMinusValue caseFour .J 0 = (13169 / 10000000000) := rfl

/-- The negative-direction lag coefficient in block `J` of `caseFour` at index `1`. -/
@[simp] theorem caseFour_lagMinusValue_J_1 :
    lagMinusValue caseFour .J 1 = (2540052618 / 10000000000) := rfl

/-- The negative-direction lag coefficient in block `J` of `caseFour` at index `2`. -/
@[simp] theorem caseFour_lagMinusValue_J_2 :
    lagMinusValue caseFour .J 2 = (348 / 10000000000) := rfl

/-- The negative-direction lag coefficient in block `J` of `caseFour` at index `3`. -/
@[simp] theorem caseFour_lagMinusValue_J_3 :
    lagMinusValue caseFour .J 3 = (224 / 10000000000) := rfl

/-- The negative-direction lag coefficient in block `J` of `caseFour` at index `4`. -/
@[simp] theorem caseFour_lagMinusValue_J_4 :
    lagMinusValue caseFour .J 4 = (131 / 10000000000) := rfl

/-- The negative-direction lag coefficient in block `J` of `caseFour` at index `5`. -/
@[simp] theorem caseFour_lagMinusValue_J_5 :
    lagMinusValue caseFour .J 5 = (103 / 10000000000) := rfl

/-- The negative-direction lag coefficient in block `J` of `caseFour` at index `6`. -/
@[simp] theorem caseFour_lagMinusValue_J_6 :
    lagMinusValue caseFour .J 6 = (90 / 10000000000) := rfl

/-- The negative-direction lag coefficient in block `J` of `caseFour` at index `7`. -/
@[simp] theorem caseFour_lagMinusValue_J_7 :
    lagMinusValue caseFour .J 7 = (96 / 10000000000) := rfl

/-- The positive-direction lag coefficient in block `J` of `caseFour` at index `0`. -/
@[simp] theorem caseFour_lagPlusValue_J_0 :
    lagPlusValue caseFour .J 0 = (4754293604 / 10000000000) := rfl

/-- The positive-direction lag coefficient in block `J` of `caseFour` at index `1`. -/
@[simp] theorem caseFour_lagPlusValue_J_1 :
    lagPlusValue caseFour .J 1 = (463 / 10000000000) := rfl

/-- The positive-direction lag coefficient in block `J` of `caseFour` at index `2`. -/
@[simp] theorem caseFour_lagPlusValue_J_2 :
    lagPlusValue caseFour .J 2 = (2036 / 10000000000) := rfl

/-- The positive-direction lag coefficient in block `J` of `caseFour` at index `3`. -/
@[simp] theorem caseFour_lagPlusValue_J_3 :
    lagPlusValue caseFour .J 3 = (466 / 10000000000) := rfl

/-- The positive-direction lag coefficient in block `J` of `caseFour` at index `4`. -/
@[simp] theorem caseFour_lagPlusValue_J_4 :
    lagPlusValue caseFour .J 4 = (11641 / 10000000000) := rfl

/-- The positive-direction lag coefficient in block `J` of `caseFour` at index `5`. -/
@[simp] theorem caseFour_lagPlusValue_J_5 :
    lagPlusValue caseFour .J 5 = (1903 / 10000000000) := rfl

/-- The positive-direction lag coefficient in block `J` of `caseFour` at index `6`. -/
@[simp] theorem caseFour_lagPlusValue_J_6 :
    lagPlusValue caseFour .J 6 = (46668416 / 10000000000) := rfl

/-- The positive-direction lag coefficient in block `J` of `caseFour` at index `7`. -/
@[simp] theorem caseFour_lagPlusValue_J_7 :
    lagPlusValue caseFour .J 7 = (1712 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `none` and column `0`. -/
@[simp] theorem caseFour_packedMuValue_J_0_0 :
    packedMuValue caseFour .J none 0 = (72755567 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `none` and column `1`. -/
@[simp] theorem caseFour_packedMuValue_J_0_1 :
    packedMuValue caseFour .J none 1 = (17197383 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `none` and column `2`. -/
@[simp] theorem caseFour_packedMuValue_J_0_2 :
    packedMuValue caseFour .J none 2 = (9594052 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `none` and column `3`. -/
@[simp] theorem caseFour_packedMuValue_J_0_3 :
    packedMuValue caseFour .J none 3 = (6894662 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `none` and column `4`. -/
@[simp] theorem caseFour_packedMuValue_J_0_4 :
    packedMuValue caseFour .J none 4 = (5285776 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `none` and column `5`. -/
@[simp] theorem caseFour_packedMuValue_J_0_5 :
    packedMuValue caseFour .J none 5 = (4257908 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `none` and column `6`. -/
@[simp] theorem caseFour_packedMuValue_J_0_6 :
    packedMuValue caseFour .J none 6 = (2970625 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `none` and column `7`. -/
@[simp] theorem caseFour_packedMuValue_J_0_7 :
    packedMuValue caseFour .J none 7 = (782528 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 0` and column `0`. -/
@[simp] theorem caseFour_packedMuValue_J_1_0 :
    packedMuValue caseFour .J (some 0) 0 = 0 := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 0` and column `1`. -/
@[simp] theorem caseFour_packedMuValue_J_1_1 :
    packedMuValue caseFour .J (some 0) 1 = (93755336 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 0` and column `2`. -/
@[simp] theorem caseFour_packedMuValue_J_1_2 :
    packedMuValue caseFour .J (some 0) 2 = (43893080 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 0` and column `3`. -/
@[simp] theorem caseFour_packedMuValue_J_1_3 :
    packedMuValue caseFour .J (some 0) 3 = (18645401 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 0` and column `4`. -/
@[simp] theorem caseFour_packedMuValue_J_1_4 :
    packedMuValue caseFour .J (some 0) 4 = (9381941 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 0` and column `5`. -/
@[simp] theorem caseFour_packedMuValue_J_1_5 :
    packedMuValue caseFour .J (some 0) 5 = (6851531 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 0` and column `6`. -/
@[simp] theorem caseFour_packedMuValue_J_1_6 :
    packedMuValue caseFour .J (some 0) 6 = (4270586 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 0` and column `7`. -/
@[simp] theorem caseFour_packedMuValue_J_1_7 :
    packedMuValue caseFour .J (some 0) 7 = (889883 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 1` and column `0`. -/
@[simp] theorem caseFour_packedMuValue_J_2_0 :
    packedMuValue caseFour .J (some 1) 0 = (2409863310 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 1` and column `1`. -/
@[simp] theorem caseFour_packedMuValue_J_2_1 :
    packedMuValue caseFour .J (some 1) 1 = 0 := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 1` and column `2`. -/
@[simp] theorem caseFour_packedMuValue_J_2_2 :
    packedMuValue caseFour .J (some 1) 2 = (123753901 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 1` and column `3`. -/
@[simp] theorem caseFour_packedMuValue_J_2_3 :
    packedMuValue caseFour .J (some 1) 3 = (35015491 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 1` and column `4`. -/
@[simp] theorem caseFour_packedMuValue_J_2_4 :
    packedMuValue caseFour .J (some 1) 4 = (13526587 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 1` and column `5`. -/
@[simp] theorem caseFour_packedMuValue_J_2_5 :
    packedMuValue caseFour .J (some 1) 5 = (7809059 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 1` and column `6`. -/
@[simp] theorem caseFour_packedMuValue_J_2_6 :
    packedMuValue caseFour .J (some 1) 6 = (5802388 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 1` and column `7`. -/
@[simp] theorem caseFour_packedMuValue_J_2_7 :
    packedMuValue caseFour .J (some 1) 7 = (960592 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 2` and column `0`. -/
@[simp] theorem caseFour_packedMuValue_J_3_0 :
    packedMuValue caseFour .J (some 2) 0 = (14117083 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 2` and column `1`. -/
@[simp] theorem caseFour_packedMuValue_J_3_1 :
    packedMuValue caseFour .J (some 2) 1 = (17188544 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 2` and column `2`. -/
@[simp] theorem caseFour_packedMuValue_J_3_2 :
    packedMuValue caseFour .J (some 2) 2 = 0 := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 2` and column `3`. -/
@[simp] theorem caseFour_packedMuValue_J_3_3 :
    packedMuValue caseFour .J (some 2) 3 = (61237089 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 2` and column `4`. -/
@[simp] theorem caseFour_packedMuValue_J_3_4 :
    packedMuValue caseFour .J (some 2) 4 = (32647446 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 2` and column `5`. -/
@[simp] theorem caseFour_packedMuValue_J_3_5 :
    packedMuValue caseFour .J (some 2) 5 = (13344619 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 2` and column `6`. -/
@[simp] theorem caseFour_packedMuValue_J_3_6 :
    packedMuValue caseFour .J (some 2) 6 = (6040881 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 2` and column `7`. -/
@[simp] theorem caseFour_packedMuValue_J_3_7 :
    packedMuValue caseFour .J (some 2) 7 = (1100816 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 3` and column `0`. -/
@[simp] theorem caseFour_packedMuValue_J_4_0 :
    packedMuValue caseFour .J (some 3) 0 = (6259387 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 3` and column `1`. -/
@[simp] theorem caseFour_packedMuValue_J_4_1 :
    packedMuValue caseFour .J (some 3) 1 = (7112635 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 3` and column `2`. -/
@[simp] theorem caseFour_packedMuValue_J_4_2 :
    packedMuValue caseFour .J (some 3) 2 = (12735220 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 3` and column `3`. -/
@[simp] theorem caseFour_packedMuValue_J_4_3 :
    packedMuValue caseFour .J (some 3) 3 = 0 := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 3` and column `4`. -/
@[simp] theorem caseFour_packedMuValue_J_4_4 :
    packedMuValue caseFour .J (some 3) 4 = (27963709 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 3` and column `5`. -/
@[simp] theorem caseFour_packedMuValue_J_4_5 :
    packedMuValue caseFour .J (some 3) 5 = (18410862 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 3` and column `6`. -/
@[simp] theorem caseFour_packedMuValue_J_4_6 :
    packedMuValue caseFour .J (some 3) 6 = (9999797 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 3` and column `7`. -/
@[simp] theorem caseFour_packedMuValue_J_4_7 :
    packedMuValue caseFour .J (some 3) 7 = (1151709 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 4` and column `0`. -/
@[simp] theorem caseFour_packedMuValue_J_5_0 :
    packedMuValue caseFour .J (some 4) 0 = (2314622 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 4` and column `1`. -/
@[simp] theorem caseFour_packedMuValue_J_5_1 :
    packedMuValue caseFour .J (some 4) 1 = (2551774 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 4` and column `2`. -/
@[simp] theorem caseFour_packedMuValue_J_5_2 :
    packedMuValue caseFour .J (some 4) 2 = (4928690 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 4` and column `3`. -/
@[simp] theorem caseFour_packedMuValue_J_5_3 :
    packedMuValue caseFour .J (some 4) 3 = (6663458 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 4` and column `4`. -/
@[simp] theorem caseFour_packedMuValue_J_5_4 :
    packedMuValue caseFour .J (some 4) 4 = 0 := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 4` and column `5`. -/
@[simp] theorem caseFour_packedMuValue_J_5_5 :
    packedMuValue caseFour .J (some 4) 5 = (18562552 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 4` and column `6`. -/
@[simp] theorem caseFour_packedMuValue_J_5_6 :
    packedMuValue caseFour .J (some 4) 6 = (12193966 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 4` and column `7`. -/
@[simp] theorem caseFour_packedMuValue_J_5_7 :
    packedMuValue caseFour .J (some 4) 7 = (1612829 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 5` and column `0`. -/
@[simp] theorem caseFour_packedMuValue_J_6_0 :
    packedMuValue caseFour .J (some 5) 0 = (1268532 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 5` and column `1`. -/
@[simp] theorem caseFour_packedMuValue_J_6_1 :
    packedMuValue caseFour .J (some 5) 1 = (1307076 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 5` and column `2`. -/
@[simp] theorem caseFour_packedMuValue_J_6_2 :
    packedMuValue caseFour .J (some 5) 2 = (1729225 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 5` and column `3`. -/
@[simp] theorem caseFour_packedMuValue_J_6_3 :
    packedMuValue caseFour .J (some 5) 3 = (3262485 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 5` and column `4`. -/
@[simp] theorem caseFour_packedMuValue_J_6_4 :
    packedMuValue caseFour .J (some 5) 4 = (4223954 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 5` and column `5`. -/
@[simp] theorem caseFour_packedMuValue_J_6_5 :
    packedMuValue caseFour .J (some 5) 5 = 0 := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 5` and column `6`. -/
@[simp] theorem caseFour_packedMuValue_J_6_6 :
    packedMuValue caseFour .J (some 5) 6 = (14604877 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 5` and column `7`. -/
@[simp] theorem caseFour_packedMuValue_J_6_7 :
    packedMuValue caseFour .J (some 5) 7 = (1751954 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 6` and column `0`. -/
@[simp] theorem caseFour_packedMuValue_J_7_0 :
    packedMuValue caseFour .J (some 6) 0 = (808445 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 6` and column `1`. -/
@[simp] theorem caseFour_packedMuValue_J_7_1 :
    packedMuValue caseFour .J (some 6) 1 = (835887 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 6` and column `2`. -/
@[simp] theorem caseFour_packedMuValue_J_7_2 :
    packedMuValue caseFour .J (some 6) 2 = (1044690 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 6` and column `3`. -/
@[simp] theorem caseFour_packedMuValue_J_7_3 :
    packedMuValue caseFour .J (some 6) 3 = (1336162 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 6` and column `4`. -/
@[simp] theorem caseFour_packedMuValue_J_7_4 :
    packedMuValue caseFour .J (some 6) 4 = (3113434 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 6` and column `5`. -/
@[simp] theorem caseFour_packedMuValue_J_7_5 :
    packedMuValue caseFour .J (some 6) 5 = (3804238 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 6` and column `6`. -/
@[simp] theorem caseFour_packedMuValue_J_7_6 :
    packedMuValue caseFour .J (some 6) 6 = 0 := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 6` and column `7`. -/
@[simp] theorem caseFour_packedMuValue_J_7_7 :
    packedMuValue caseFour .J (some 6) 7 = (2255898 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 7` and column `0`. -/
@[simp] theorem caseFour_packedMuValue_J_8_0 :
    packedMuValue caseFour .J (some 7) 0 = (445426 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 7` and column `1`. -/
@[simp] theorem caseFour_packedMuValue_J_8_1 :
    packedMuValue caseFour .J (some 7) 1 = (448951 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 7` and column `2`. -/
@[simp] theorem caseFour_packedMuValue_J_8_2 :
    packedMuValue caseFour .J (some 7) 2 = (522271 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 7` and column `3`. -/
@[simp] theorem caseFour_packedMuValue_J_8_3 :
    packedMuValue caseFour .J (some 7) 3 = (661626 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 7` and column `4`. -/
@[simp] theorem caseFour_packedMuValue_J_8_4 :
    packedMuValue caseFour .J (some 7) 4 = (887334 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 7` and column `5`. -/
@[simp] theorem caseFour_packedMuValue_J_8_5 :
    packedMuValue caseFour .J (some 7) 5 = (2651329 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 7` and column `6`. -/
@[simp] theorem caseFour_packedMuValue_J_8_6 :
    packedMuValue caseFour .J (some 7) 6 = (4573049 / 10000000000) := rfl

/-- The packed interpolation coefficient in block `J` of `caseFour`
at row `some 7` and column `7`. -/
@[simp] theorem caseFour_packedMuValue_J_8_7 :
    packedMuValue caseFour .J (some 7) 7 = 0 := rfl

/-- The entry at row `(0, 0)`, column `(0, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_0_0 :
    upperTriangleMatrix caseFour .lower (0, 0) (0, 0) = (65206814050 / 500000000000) := rfl

/-- The entry at row `(0, 0)`, column `(0, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_0_1 :
    upperTriangleMatrix caseFour .lower (0, 0) (0, 1) = (2587478050 / 500000000000) := rfl

/-- The entry at row `(0, 0)`, column `(1, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_0_2 :
    upperTriangleMatrix caseFour .lower (0, 0) (1, 0) = (-30608114600 / 500000000000) := rfl

/-- The entry at row `(0, 0)`, column `(1, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_0_3 :
    upperTriangleMatrix caseFour .lower (0, 0) (1, 1) = (59542480030 / 500000000000) := rfl

/-- The entry at row `(0, 0)`, column `(2, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_0_4 :
    upperTriangleMatrix caseFour .lower (0, 0) (2, 0) = (-55737942850 / 500000000000) := rfl

/-- The entry at row `(0, 0)`, column `(2, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_0_5 :
    upperTriangleMatrix caseFour .lower (0, 0) (2, 1) = (48361660984 / 500000000000) := rfl

/-- The entry at row `(0, 0)`, column `(3, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_0_6 :
    upperTriangleMatrix caseFour .lower (0, 0) (3, 0) = (20311063200 / 500000000000) := rfl

/-- The entry at row `(0, 0)`, column `(3, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_0_7 :
    upperTriangleMatrix caseFour .lower (0, 0) (3, 1) = (965373650 / 500000000000) := rfl

/-- The entry at row `(0, 0)`, column `(4, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_0_8 :
    upperTriangleMatrix caseFour .lower (0, 0) (4, 0) = (624052450 / 500000000000) := rfl

/-- The entry at row `(0, 0)`, column `(4, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_0_9 :
    upperTriangleMatrix caseFour .lower (0, 0) (4, 1) = (-7239502250 / 500000000000) := rfl

/-- The entry at row `(0, 0)`, column `(5, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_0_10 :
    upperTriangleMatrix caseFour .lower (0, 0) (5, 0) = (76883950 / 500000000000) := rfl

/-- The entry at row `(0, 0)`, column `(5, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_0_11 :
    upperTriangleMatrix caseFour .lower (0, 0) (5, 1) = (1527734000 / 500000000000) := rfl

/-- The entry at row `(0, 0)`, column `(6, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_0_12 :
    upperTriangleMatrix caseFour .lower (0, 0) (6, 0) = (804871500 / 500000000000) := rfl

/-- The entry at row `(0, 0)`, column `(6, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_0_13 :
    upperTriangleMatrix caseFour .lower (0, 0) (6, 1) = (-1138533000 / 500000000000) := rfl

/-- The entry at row `(0, 0)`, column `(7, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_0_14 :
    upperTriangleMatrix caseFour .lower (0, 0) (7, 0) = (188541450 / 500000000000) := rfl

/-- The entry at row `(0, 0)`, column `(7, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_0_15 :
    upperTriangleMatrix caseFour .lower (0, 0) (7, 1) = (1358457600 / 500000000000) := rfl

/-- The entry at row `(0, 1)`, column `(0, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_1_0 :
    upperTriangleMatrix caseFour .lower (0, 1) (0, 0) = (2587478050 / 500000000000) := rfl

/-- The entry at row `(0, 1)`, column `(0, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_1_1 :
    upperTriangleMatrix caseFour .lower (0, 1) (0, 1) = (66177729380 / 500000000000) := rfl

/-- The entry at row `(0, 1)`, column `(1, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_1_2 :
    upperTriangleMatrix caseFour .lower (0, 1) (1, 0) = (-32170915485 / 500000000000) := rfl

/-- The entry at row `(0, 1)`, column `(1, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_1_3 :
    upperTriangleMatrix caseFour .lower (0, 1) (1, 1) = (-3642879400 / 500000000000) := rfl

/-- The entry at row `(0, 1)`, column `(2, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_1_4 :
    upperTriangleMatrix caseFour .lower (0, 1) (2, 0) = (7968655050 / 500000000000) := rfl

/-- The entry at row `(0, 1)`, column `(2, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_1_5 :
    upperTriangleMatrix caseFour .lower (0, 1) (2, 1) = (-55578678200 / 500000000000) := rfl

/-- The entry at row `(0, 1)`, column `(3, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_1_6 :
    upperTriangleMatrix caseFour .lower (0, 1) (3, 0) = (21209639585 / 500000000000) := rfl

/-- The entry at row `(0, 1)`, column `(3, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_1_7 :
    upperTriangleMatrix caseFour .lower (0, 1) (3, 1) = (740503800 / 500000000000) := rfl

/-- The entry at row `(0, 1)`, column `(4, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_1_8 :
    upperTriangleMatrix caseFour .lower (0, 1) (4, 0) = (189892150 / 500000000000) := rfl

/-- The entry at row `(0, 1)`, column `(4, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_1_9 :
    upperTriangleMatrix caseFour .lower (0, 1) (4, 1) = (-7479945700 / 500000000000) := rfl

/-- The entry at row `(0, 1)`, column `(5, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_1_10 :
    upperTriangleMatrix caseFour .lower (0, 1) (5, 0) = (112121850 / 500000000000) := rfl

/-- The entry at row `(0, 1)`, column `(5, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_1_11 :
    upperTriangleMatrix caseFour .lower (0, 1) (5, 1) = (1908296350 / 500000000000) := rfl

/-- The entry at row `(0, 1)`, column `(6, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_1_12 :
    upperTriangleMatrix caseFour .lower (0, 1) (6, 0) = (75107600 / 500000000000) := rfl

/-- The entry at row `(0, 1)`, column `(6, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_1_13 :
    upperTriangleMatrix caseFour .lower (0, 1) (6, 1) = (-1264161450 / 500000000000) := rfl

/-- The entry at row `(0, 1)`, column `(7, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_1_14 :
    upperTriangleMatrix caseFour .lower (0, 1) (7, 0) = (305059550 / 500000000000) := rfl

/-- The entry at row `(0, 1)`, column `(7, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_1_15 :
    upperTriangleMatrix caseFour .lower (0, 1) (7, 1) = (211345700 / 500000000000) := rfl

/-- The entry at row `(1, 0)`, column `(0, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_2_0 :
    upperTriangleMatrix caseFour .lower (1, 0) (0, 0) = (-30608114600 / 500000000000) := rfl

/-- The entry at row `(1, 0)`, column `(0, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_2_1 :
    upperTriangleMatrix caseFour .lower (1, 0) (0, 1) = (-32170915485 / 500000000000) := rfl

/-- The entry at row `(1, 0)`, column `(1, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_2_2 :
    upperTriangleMatrix caseFour .lower (1, 0) (1, 0) = (57688332400 / 500000000000) := rfl

/-- The entry at row `(1, 0)`, column `(1, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_2_3 :
    upperTriangleMatrix caseFour .lower (1, 0) (1, 1) = (-84909358135 / 500000000000) := rfl

/-- The entry at row `(1, 0)`, column `(2, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_2_4 :
    upperTriangleMatrix caseFour .lower (1, 0) (2, 0) = (487927250 / 500000000000) := rfl

/-- The entry at row `(1, 0)`, column `(2, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_2_5 :
    upperTriangleMatrix caseFour .lower (1, 0) (2, 1) = (-15183773100 / 500000000000) := rfl

/-- The entry at row `(1, 0)`, column `(3, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_2_6 :
    upperTriangleMatrix caseFour .lower (1, 0) (3, 0) = (-48413630400 / 500000000000) := rfl

/-- The entry at row `(1, 0)`, column `(3, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_2_7 :
    upperTriangleMatrix caseFour .lower (1, 0) (3, 1) = (18906003874 / 500000000000) := rfl

/-- The entry at row `(1, 0)`, column `(4, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_2_8 :
    upperTriangleMatrix caseFour .lower (1, 0) (4, 0) = (19411299800 / 500000000000) := rfl

/-- The entry at row `(1, 0)`, column `(4, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_2_9 :
    upperTriangleMatrix caseFour .lower (1, 0) (4, 1) = (3429743700 / 500000000000) := rfl

/-- The entry at row `(1, 0)`, column `(5, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_2_10 :
    upperTriangleMatrix caseFour .lower (1, 0) (5, 0) = (727600750 / 500000000000) := rfl

/-- The entry at row `(1, 0)`, column `(5, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_2_11 :
    upperTriangleMatrix caseFour .lower (1, 0) (5, 1) = (-8709351350 / 500000000000) := rfl

/-- The entry at row `(1, 0)`, column `(6, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_2_12 :
    upperTriangleMatrix caseFour .lower (1, 0) (6, 0) = (-522377900 / 500000000000) := rfl

/-- The entry at row `(1, 0)`, column `(6, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_2_13 :
    upperTriangleMatrix caseFour .lower (1, 0) (6, 1) = (1580395250 / 500000000000) := rfl

/-- The entry at row `(1, 0)`, column `(7, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_2_14 :
    upperTriangleMatrix caseFour .lower (1, 0) (7, 0) = (1337245350 / 500000000000) := rfl

/-- The entry at row `(1, 0)`, column `(7, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_2_15 :
    upperTriangleMatrix caseFour .lower (1, 0) (7, 1) = (-1096653500 / 500000000000) := rfl

/-- The entry at row `(1, 1)`, column `(0, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_3_0 :
    upperTriangleMatrix caseFour .lower (1, 1) (0, 0) = (59542480030 / 500000000000) := rfl

/-- The entry at row `(1, 1)`, column `(0, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_3_1 :
    upperTriangleMatrix caseFour .lower (1, 1) (0, 1) = (-3642879400 / 500000000000) := rfl

/-- The entry at row `(1, 1)`, column `(1, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_3_2 :
    upperTriangleMatrix caseFour .lower (1, 1) (1, 0) = (-84909358135 / 500000000000) := rfl

/-- The entry at row `(1, 1)`, column `(1, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_3_3 :
    upperTriangleMatrix caseFour .lower (1, 1) (1, 1) = (6765683735 / 500000000000) := rfl

/-- The entry at row `(1, 1)`, column `(2, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_3_4 :
    upperTriangleMatrix caseFour .lower (1, 1) (2, 0) = (26628205000 / 500000000000) := rfl

/-- The entry at row `(1, 1)`, column `(2, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_3_5 :
    upperTriangleMatrix caseFour .lower (1, 1) (2, 1) = (-1420471250 / 500000000000) := rfl

/-- The entry at row `(1, 1)`, column `(3, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_3_6 :
    upperTriangleMatrix caseFour .lower (1, 1) (3, 0) = (-12743516450 / 500000000000) := rfl

/-- The entry at row `(1, 1)`, column `(3, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_3_7 :
    upperTriangleMatrix caseFour .lower (1, 1) (3, 1) = (-2386185900 / 500000000000) := rfl

/-- The entry at row `(1, 1)`, column `(4, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_3_8 :
    upperTriangleMatrix caseFour .lower (1, 1) (4, 0) = (12529532155 / 500000000000) := rfl

/-- The entry at row `(1, 1)`, column `(4, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_3_9 :
    upperTriangleMatrix caseFour .lower (1, 1) (4, 1) = (1553600750 / 500000000000) := rfl

/-- The entry at row `(1, 1)`, column `(5, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_3_10 :
    upperTriangleMatrix caseFour .lower (1, 1) (5, 0) = (53767900 / 500000000000) := rfl

/-- The entry at row `(1, 1)`, column `(5, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_3_11 :
    upperTriangleMatrix caseFour .lower (1, 1) (5, 1) = (-2384374200 / 500000000000) := rfl

/-- The entry at row `(1, 1)`, column `(6, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_3_12 :
    upperTriangleMatrix caseFour .lower (1, 1) (6, 0) = (-1114526000 / 500000000000) := rfl

/-- The entry at row `(1, 1)`, column `(6, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_3_13 :
    upperTriangleMatrix caseFour .lower (1, 1) (6, 1) = (1864217300 / 500000000000) := rfl

/-- The entry at row `(1, 1)`, column `(7, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_3_14 :
    upperTriangleMatrix caseFour .lower (1, 1) (7, 0) = (349651300 / 500000000000) := rfl

/-- The entry at row `(1, 1)`, column `(7, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_3_15 :
    upperTriangleMatrix caseFour .lower (1, 1) (7, 1) = (-446040750 / 500000000000) := rfl

/-- The entry at row `(2, 0)`, column `(0, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_4_0 :
    upperTriangleMatrix caseFour .lower (2, 0) (0, 0) = (-55737942850 / 500000000000) := rfl

/-- The entry at row `(2, 0)`, column `(0, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_4_1 :
    upperTriangleMatrix caseFour .lower (2, 0) (0, 1) = (7968655050 / 500000000000) := rfl

/-- The entry at row `(2, 0)`, column `(1, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_4_2 :
    upperTriangleMatrix caseFour .lower (2, 0) (1, 0) = (487927250 / 500000000000) := rfl

/-- The entry at row `(2, 0)`, column `(1, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_4_3 :
    upperTriangleMatrix caseFour .lower (2, 0) (1, 1) = (26628205000 / 500000000000) := rfl

/-- The entry at row `(2, 0)`, column `(2, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_4_4 :
    upperTriangleMatrix caseFour .lower (2, 0) (2, 0) = (103769583100 / 500000000000) := rfl

/-- The entry at row `(2, 0)`, column `(2, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_4_5 :
    upperTriangleMatrix caseFour .lower (2, 0) (2, 1) = (-32780792409 / 500000000000) := rfl

/-- The entry at row `(2, 0)`, column `(3, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_4_6 :
    upperTriangleMatrix caseFour .lower (2, 0) (3, 0) = (-23525389400 / 500000000000) := rfl

/-- The entry at row `(2, 0)`, column `(3, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_4_7 :
    upperTriangleMatrix caseFour .lower (2, 0) (3, 1) = (-17028426550 / 500000000000) := rfl

/-- The entry at row `(2, 0)`, column `(4, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_4_8 :
    upperTriangleMatrix caseFour .lower (2, 0) (4, 0) = (-41602514050 / 500000000000) := rfl

/-- The entry at row `(2, 0)`, column `(4, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_4_9 :
    upperTriangleMatrix caseFour .lower (2, 0) (4, 1) = (17613889314 / 500000000000) := rfl

/-- The entry at row `(2, 0)`, column `(5, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_4_10 :
    upperTriangleMatrix caseFour .lower (2, 0) (5, 0) = (15947964200 / 500000000000) := rfl

/-- The entry at row `(2, 0)`, column `(5, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_4_11 :
    upperTriangleMatrix caseFour .lower (2, 0) (5, 1) = (2501215950 / 500000000000) := rfl

/-- The entry at row `(2, 0)`, column `(6, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_4_12 :
    upperTriangleMatrix caseFour .lower (2, 0) (6, 0) = (1865366700 / 500000000000) := rfl

/-- The entry at row `(2, 0)`, column `(6, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_4_13 :
    upperTriangleMatrix caseFour .lower (2, 0) (6, 1) = (-6695896050 / 500000000000) := rfl

/-- The entry at row `(2, 0)`, column `(7, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_4_14 :
    upperTriangleMatrix caseFour .lower (2, 0) (7, 0) = (-3477177800 / 500000000000) := rfl

/-- The entry at row `(2, 0)`, column `(7, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_4_15 :
    upperTriangleMatrix caseFour .lower (2, 0) (7, 1) = (839859700 / 500000000000) := rfl

/-- The entry at row `(2, 1)`, column `(0, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_5_0 :
    upperTriangleMatrix caseFour .lower (2, 1) (0, 0) = (48361660984 / 500000000000) := rfl

/-- The entry at row `(2, 1)`, column `(0, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_5_1 :
    upperTriangleMatrix caseFour .lower (2, 1) (0, 1) = (-55578678200 / 500000000000) := rfl

/-- The entry at row `(2, 1)`, column `(1, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_5_2 :
    upperTriangleMatrix caseFour .lower (2, 1) (1, 0) = (-15183773100 / 500000000000) := rfl

/-- The entry at row `(2, 1)`, column `(1, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_5_3 :
    upperTriangleMatrix caseFour .lower (2, 1) (1, 1) = (-1420471250 / 500000000000) := rfl

/-- The entry at row `(2, 1)`, column `(2, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_5_4 :
    upperTriangleMatrix caseFour .lower (2, 1) (2, 0) = (-32780792409 / 500000000000) := rfl

/-- The entry at row `(2, 1)`, column `(2, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_5_5 :
    upperTriangleMatrix caseFour .lower (2, 1) (2, 1) = (59727290016 / 500000000000) := rfl

/-- The entry at row `(2, 1)`, column `(3, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_5_6 :
    upperTriangleMatrix caseFour .lower (2, 1) (3, 0) = (701190850 / 500000000000) := rfl

/-- The entry at row `(2, 1)`, column `(3, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_5_7 :
    upperTriangleMatrix caseFour .lower (2, 1) (3, 1) = (-4087046750 / 500000000000) := rfl

/-- The entry at row `(2, 1)`, column `(4, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_5_8 :
    upperTriangleMatrix caseFour .lower (2, 1) (4, 0) = (-10699130700 / 500000000000) := rfl

/-- The entry at row `(2, 1)`, column `(4, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_5_9 :
    upperTriangleMatrix caseFour .lower (2, 1) (4, 1) = (-2255173600 / 500000000000) := rfl

/-- The entry at row `(2, 1)`, column `(5, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_5_10 :
    upperTriangleMatrix caseFour .lower (2, 1) (5, 0) = (10261253375 / 500000000000) := rfl

/-- The entry at row `(2, 1)`, column `(5, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_5_11 :
    upperTriangleMatrix caseFour .lower (2, 1) (5, 1) = (1231553050 / 500000000000) := rfl

/-- The entry at row `(2, 1)`, column `(6, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_5_12 :
    upperTriangleMatrix caseFour .lower (2, 1) (6, 0) = (749392450 / 500000000000) := rfl

/-- The entry at row `(2, 1)`, column `(6, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_5_13 :
    upperTriangleMatrix caseFour .lower (2, 1) (6, 1) = (-1688171750 / 500000000000) := rfl

/-- The entry at row `(2, 1)`, column `(7, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_5_14 :
    upperTriangleMatrix caseFour .lower (2, 1) (7, 0) = (-1636444450 / 500000000000) := rfl

/-- The entry at row `(2, 1)`, column `(7, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_5_15 :
    upperTriangleMatrix caseFour .lower (2, 1) (7, 1) = (1339860000 / 500000000000) := rfl

/-- The entry at row `(3, 0)`, column `(0, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_6_0 :
    upperTriangleMatrix caseFour .lower (3, 0) (0, 0) = (20311063200 / 500000000000) := rfl

/-- The entry at row `(3, 0)`, column `(0, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_6_1 :
    upperTriangleMatrix caseFour .lower (3, 0) (0, 1) = (21209639585 / 500000000000) := rfl

/-- The entry at row `(3, 0)`, column `(1, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_6_2 :
    upperTriangleMatrix caseFour .lower (3, 0) (1, 0) = (-48413630400 / 500000000000) := rfl

/-- The entry at row `(3, 0)`, column `(1, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_6_3 :
    upperTriangleMatrix caseFour .lower (3, 0) (1, 1) = (-12743516450 / 500000000000) := rfl

/-- The entry at row `(3, 0)`, column `(2, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_6_4 :
    upperTriangleMatrix caseFour .lower (3, 0) (2, 0) = (-23525389400 / 500000000000) := rfl

/-- The entry at row `(3, 0)`, column `(2, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_6_5 :
    upperTriangleMatrix caseFour .lower (3, 0) (2, 1) = (701190850 / 500000000000) := rfl

/-- The entry at row `(3, 0)`, column `(3, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_6_6 :
    upperTriangleMatrix caseFour .lower (3, 0) (3, 0) = (93421805450 / 500000000000) := rfl

/-- The entry at row `(3, 0)`, column `(3, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_6_7 :
    upperTriangleMatrix caseFour .lower (3, 0) (3, 1) = (272163900 / 500000000000) := rfl

/-- The entry at row `(3, 0)`, column `(4, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_6_8 :
    upperTriangleMatrix caseFour .lower (3, 0) (4, 0) = (-21484594150 / 500000000000) := rfl

/-- The entry at row `(3, 0)`, column `(4, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_6_9 :
    upperTriangleMatrix caseFour .lower (3, 0) (4, 1) = (-14492864450 / 500000000000) := rfl

/-- The entry at row `(3, 0)`, column `(5, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_6_10 :
    upperTriangleMatrix caseFour .lower (3, 0) (5, 0) = (-32669578500 / 500000000000) := rfl

/-- The entry at row `(3, 0)`, column `(5, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_6_11 :
    upperTriangleMatrix caseFour .lower (3, 0) (5, 1) = (14552540550 / 500000000000) := rfl

/-- The entry at row `(3, 0)`, column `(6, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_6_12 :
    upperTriangleMatrix caseFour .lower (3, 0) (6, 0) = (10707859000 / 500000000000) := rfl

/-- The entry at row `(3, 0)`, column `(6, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_6_13 :
    upperTriangleMatrix caseFour .lower (3, 0) (6, 1) = (892644200 / 500000000000) := rfl

/-- The entry at row `(3, 0)`, column `(7, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_6_14 :
    upperTriangleMatrix caseFour .lower (3, 0) (7, 0) = (3279035850 / 500000000000) := rfl

/-- The entry at row `(3, 0)`, column `(7, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_6_15 :
    upperTriangleMatrix caseFour .lower (3, 0) (7, 1) = (-4562502650 / 500000000000) := rfl

/-- The entry at row `(3, 1)`, column `(0, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_7_0 :
    upperTriangleMatrix caseFour .lower (3, 1) (0, 0) = (965373650 / 500000000000) := rfl

/-- The entry at row `(3, 1)`, column `(0, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_7_1 :
    upperTriangleMatrix caseFour .lower (3, 1) (0, 1) = (740503800 / 500000000000) := rfl

/-- The entry at row `(3, 1)`, column `(1, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_7_2 :
    upperTriangleMatrix caseFour .lower (3, 1) (1, 0) = (18906003874 / 500000000000) := rfl

/-- The entry at row `(3, 1)`, column `(1, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_7_3 :
    upperTriangleMatrix caseFour .lower (3, 1) (1, 1) = (-2386185900 / 500000000000) := rfl

/-- The entry at row `(3, 1)`, column `(2, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_7_4 :
    upperTriangleMatrix caseFour .lower (3, 1) (2, 0) = (-17028426550 / 500000000000) := rfl

/-- The entry at row `(3, 1)`, column `(2, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_7_5 :
    upperTriangleMatrix caseFour .lower (3, 1) (2, 1) = (-4087046750 / 500000000000) := rfl

/-- The entry at row `(3, 1)`, column `(3, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_7_6 :
    upperTriangleMatrix caseFour .lower (3, 1) (3, 0) = (272163900 / 500000000000) := rfl

/-- The entry at row `(3, 1)`, column `(3, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_7_7 :
    upperTriangleMatrix caseFour .lower (3, 1) (3, 1) = (18781415416 / 500000000000) := rfl

/-- The entry at row `(3, 1)`, column `(4, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_7_8 :
    upperTriangleMatrix caseFour .lower (3, 1) (4, 0) = (-2125348950 / 500000000000) := rfl

/-- The entry at row `(3, 1)`, column `(4, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_7_9 :
    upperTriangleMatrix caseFour .lower (3, 1) (4, 1) = (-3966687150 / 500000000000) := rfl

/-- The entry at row `(3, 1)`, column `(5, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_7_10 :
    upperTriangleMatrix caseFour .lower (3, 1) (5, 0) = (-8478767400 / 500000000000) := rfl

/-- The entry at row `(3, 1)`, column `(5, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_7_11 :
    upperTriangleMatrix caseFour .lower (3, 1) (5, 1) = (-1963747400 / 500000000000) := rfl

/-- The entry at row `(3, 1)`, column `(6, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_7_12 :
    upperTriangleMatrix caseFour .lower (3, 1) (6, 0) = (7061695826 / 500000000000) := rfl

/-- The entry at row `(3, 1)`, column `(6, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_7_13 :
    upperTriangleMatrix caseFour .lower (3, 1) (6, 1) = (769115150 / 500000000000) := rfl

/-- The entry at row `(3, 1)`, column `(7, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_7_14 :
    upperTriangleMatrix caseFour .lower (3, 1) (7, 0) = (1678912200 / 500000000000) := rfl

/-- The entry at row `(3, 1)`, column `(7, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_7_15 :
    upperTriangleMatrix caseFour .lower (3, 1) (7, 1) = (-983873450 / 500000000000) := rfl

/-- The entry at row `(4, 0)`, column `(0, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_8_0 :
    upperTriangleMatrix caseFour .lower (4, 0) (0, 0) = (624052450 / 500000000000) := rfl

/-- The entry at row `(4, 0)`, column `(0, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_8_1 :
    upperTriangleMatrix caseFour .lower (4, 0) (0, 1) = (189892150 / 500000000000) := rfl

/-- The entry at row `(4, 0)`, column `(1, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_8_2 :
    upperTriangleMatrix caseFour .lower (4, 0) (1, 0) = (19411299800 / 500000000000) := rfl

/-- The entry at row `(4, 0)`, column `(1, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_8_3 :
    upperTriangleMatrix caseFour .lower (4, 0) (1, 1) = (12529532155 / 500000000000) := rfl

/-- The entry at row `(4, 0)`, column `(2, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_8_4 :
    upperTriangleMatrix caseFour .lower (4, 0) (2, 0) = (-41602514050 / 500000000000) := rfl

/-- The entry at row `(4, 0)`, column `(2, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_8_5 :
    upperTriangleMatrix caseFour .lower (4, 0) (2, 1) = (-10699130700 / 500000000000) := rfl

/-- The entry at row `(4, 0)`, column `(3, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_8_6 :
    upperTriangleMatrix caseFour .lower (4, 0) (3, 0) = (-21484594150 / 500000000000) := rfl

/-- The entry at row `(4, 0)`, column `(3, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_8_7 :
    upperTriangleMatrix caseFour .lower (4, 0) (3, 1) = (-2125348950 / 500000000000) := rfl

/-- The entry at row `(4, 0)`, column `(4, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_8_8 :
    upperTriangleMatrix caseFour .lower (4, 0) (4, 0) = (75532456550 / 500000000000) := rfl

/-- The entry at row `(4, 0)`, column `(4, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_8_9 :
    upperTriangleMatrix caseFour .lower (4, 0) (4, 1) = (3020305550 / 500000000000) := rfl

/-- The entry at row `(4, 0)`, column `(5, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_8_10 :
    upperTriangleMatrix caseFour .lower (4, 0) (5, 0) = (-16412301000 / 500000000000) := rfl

/-- The entry at row `(4, 0)`, column `(5, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_8_11 :
    upperTriangleMatrix caseFour .lower (4, 0) (5, 1) = (-11149735650 / 500000000000) := rfl

/-- The entry at row `(4, 0)`, column `(6, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_8_12 :
    upperTriangleMatrix caseFour .lower (4, 0) (6, 0) = (-21904482900 / 500000000000) := rfl

/-- The entry at row `(4, 0)`, column `(6, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_8_13 :
    upperTriangleMatrix caseFour .lower (4, 0) (6, 1) = (11985143300 / 500000000000) := rfl

/-- The entry at row `(4, 0)`, column `(7, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_8_14 :
    upperTriangleMatrix caseFour .lower (4, 0) (7, 0) = (3780545050 / 500000000000) := rfl

/-- The entry at row `(4, 0)`, column `(7, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_8_15 :
    upperTriangleMatrix caseFour .lower (4, 0) (7, 1) = (-129349900 / 500000000000) := rfl

/-- The entry at row `(4, 1)`, column `(0, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_9_0 :
    upperTriangleMatrix caseFour .lower (4, 1) (0, 0) = (-7239502250 / 500000000000) := rfl

/-- The entry at row `(4, 1)`, column `(0, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_9_1 :
    upperTriangleMatrix caseFour .lower (4, 1) (0, 1) = (-7479945700 / 500000000000) := rfl

/-- The entry at row `(4, 1)`, column `(1, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_9_2 :
    upperTriangleMatrix caseFour .lower (4, 1) (1, 0) = (3429743700 / 500000000000) := rfl

/-- The entry at row `(4, 1)`, column `(1, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_9_3 :
    upperTriangleMatrix caseFour .lower (4, 1) (1, 1) = (1553600750 / 500000000000) := rfl

/-- The entry at row `(4, 1)`, column `(2, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_9_4 :
    upperTriangleMatrix caseFour .lower (4, 1) (2, 0) = (17613889314 / 500000000000) := rfl

/-- The entry at row `(4, 1)`, column `(2, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_9_5 :
    upperTriangleMatrix caseFour .lower (4, 1) (2, 1) = (-2255173600 / 500000000000) := rfl

/-- The entry at row `(4, 1)`, column `(3, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_9_6 :
    upperTriangleMatrix caseFour .lower (4, 1) (3, 0) = (-14492864450 / 500000000000) := rfl

/-- The entry at row `(4, 1)`, column `(3, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_9_7 :
    upperTriangleMatrix caseFour .lower (4, 1) (3, 1) = (-3966687150 / 500000000000) := rfl

/-- The entry at row `(4, 1)`, column `(4, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_9_8 :
    upperTriangleMatrix caseFour .lower (4, 1) (4, 0) = (3020305550 / 500000000000) := rfl

/-- The entry at row `(4, 1)`, column `(4, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_9_9 :
    upperTriangleMatrix caseFour .lower (4, 1) (4, 1) = (11111442194 / 500000000000) := rfl

/-- The entry at row `(4, 1)`, column `(5, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_9_10 :
    upperTriangleMatrix caseFour .lower (4, 1) (5, 0) = (-1021519450 / 500000000000) := rfl

/-- The entry at row `(4, 1)`, column `(5, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_9_11 :
    upperTriangleMatrix caseFour .lower (4, 1) (5, 1) = (-3224618700 / 500000000000) := rfl

/-- The entry at row `(4, 1)`, column `(6, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_9_12 :
    upperTriangleMatrix caseFour .lower (4, 1) (6, 0) = (-4957998400 / 500000000000) := rfl

/-- The entry at row `(4, 1)`, column `(6, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_9_13 :
    upperTriangleMatrix caseFour .lower (4, 1) (6, 1) = (-1378401500 / 500000000000) := rfl

/-- The entry at row `(4, 1)`, column `(7, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_9_14 :
    upperTriangleMatrix caseFour .lower (4, 1) (7, 0) = (2348956286 / 500000000000) := rfl

/-- The entry at row `(4, 1)`, column `(7, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_9_15 :
    upperTriangleMatrix caseFour .lower (4, 1) (7, 1) = (428162100 / 500000000000) := rfl

/-- The entry at row `(5, 0)`, column `(0, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_10_0 :
    upperTriangleMatrix caseFour .lower (5, 0) (0, 0) = (76883950 / 500000000000) := rfl

/-- The entry at row `(5, 0)`, column `(0, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_10_1 :
    upperTriangleMatrix caseFour .lower (5, 0) (0, 1) = (112121850 / 500000000000) := rfl

/-- The entry at row `(5, 0)`, column `(1, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_10_2 :
    upperTriangleMatrix caseFour .lower (5, 0) (1, 0) = (727600750 / 500000000000) := rfl

/-- The entry at row `(5, 0)`, column `(1, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_10_3 :
    upperTriangleMatrix caseFour .lower (5, 0) (1, 1) = (53767900 / 500000000000) := rfl

/-- The entry at row `(5, 0)`, column `(2, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_10_4 :
    upperTriangleMatrix caseFour .lower (5, 0) (2, 0) = (15947964200 / 500000000000) := rfl

/-- The entry at row `(5, 0)`, column `(2, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_10_5 :
    upperTriangleMatrix caseFour .lower (5, 0) (2, 1) = (10261253375 / 500000000000) := rfl

/-- The entry at row `(5, 0)`, column `(3, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_10_6 :
    upperTriangleMatrix caseFour .lower (5, 0) (3, 0) = (-32669578500 / 500000000000) := rfl

/-- The entry at row `(5, 0)`, column `(3, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_10_7 :
    upperTriangleMatrix caseFour .lower (5, 0) (3, 1) = (-8478767400 / 500000000000) := rfl

/-- The entry at row `(5, 0)`, column `(4, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_10_8 :
    upperTriangleMatrix caseFour .lower (5, 0) (4, 0) = (-16412301000 / 500000000000) := rfl

/-- The entry at row `(5, 0)`, column `(4, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_10_9 :
    upperTriangleMatrix caseFour .lower (5, 0) (4, 1) = (-1021519450 / 500000000000) := rfl

/-- The entry at row `(5, 0)`, column `(5, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_10_10 :
    upperTriangleMatrix caseFour .lower (5, 0) (5, 0) = (54684731750 / 500000000000) := rfl

/-- The entry at row `(5, 0)`, column `(5, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_10_11 :
    upperTriangleMatrix caseFour .lower (5, 0) (5, 1) = (3324655950 / 500000000000) := rfl

/-- The entry at row `(5, 0)`, column `(6, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_10_12 :
    upperTriangleMatrix caseFour .lower (5, 0) (6, 0) = (-15464713850 / 500000000000) := rfl

/-- The entry at row `(5, 0)`, column `(6, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_10_13 :
    upperTriangleMatrix caseFour .lower (5, 0) (6, 1) = (-8216298800 / 500000000000) := rfl

/-- The entry at row `(5, 0)`, column `(7, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_10_14 :
    upperTriangleMatrix caseFour .lower (5, 0) (7, 0) = (-8547546100 / 500000000000) := rfl

/-- The entry at row `(5, 0)`, column `(7, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_10_15 :
    upperTriangleMatrix caseFour .lower (5, 0) (7, 1) = (8649833050 / 500000000000) := rfl

/-- The entry at row `(5, 1)`, column `(0, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_11_0 :
    upperTriangleMatrix caseFour .lower (5, 1) (0, 0) = (1527734000 / 500000000000) := rfl

/-- The entry at row `(5, 1)`, column `(0, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_11_1 :
    upperTriangleMatrix caseFour .lower (5, 1) (0, 1) = (1908296350 / 500000000000) := rfl

/-- The entry at row `(5, 1)`, column `(1, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_11_2 :
    upperTriangleMatrix caseFour .lower (5, 1) (1, 0) = (-8709351350 / 500000000000) := rfl

/-- The entry at row `(5, 1)`, column `(1, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_11_3 :
    upperTriangleMatrix caseFour .lower (5, 1) (1, 1) = (-2384374200 / 500000000000) := rfl

/-- The entry at row `(5, 1)`, column `(2, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_11_4 :
    upperTriangleMatrix caseFour .lower (5, 1) (2, 0) = (2501215950 / 500000000000) := rfl

/-- The entry at row `(5, 1)`, column `(2, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_11_5 :
    upperTriangleMatrix caseFour .lower (5, 1) (2, 1) = (1231553050 / 500000000000) := rfl

/-- The entry at row `(5, 1)`, column `(3, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_11_6 :
    upperTriangleMatrix caseFour .lower (5, 1) (3, 0) = (14552540550 / 500000000000) := rfl

/-- The entry at row `(5, 1)`, column `(3, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_11_7 :
    upperTriangleMatrix caseFour .lower (5, 1) (3, 1) = (-1963747400 / 500000000000) := rfl

/-- The entry at row `(5, 1)`, column `(4, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_11_8 :
    upperTriangleMatrix caseFour .lower (5, 1) (4, 0) = (-11149735650 / 500000000000) := rfl

/-- The entry at row `(5, 1)`, column `(4, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_11_9 :
    upperTriangleMatrix caseFour .lower (5, 1) (4, 1) = (-3224618700 / 500000000000) := rfl

/-- The entry at row `(5, 1)`, column `(5, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_11_10 :
    upperTriangleMatrix caseFour .lower (5, 1) (5, 0) = (3324655950 / 500000000000) := rfl

/-- The entry at row `(5, 1)`, column `(5, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_11_11 :
    upperTriangleMatrix caseFour .lower (5, 1) (5, 1) = (9138083090 / 500000000000) := rfl

/-- The entry at row `(5, 1)`, column `(6, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_11_12 :
    upperTriangleMatrix caseFour .lower (5, 1) (6, 0) = (-1873606050 / 500000000000) := rfl

/-- The entry at row `(5, 1)`, column `(6, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_11_13 :
    upperTriangleMatrix caseFour .lower (5, 1) (6, 1) = (-2978417950 / 500000000000) := rfl

/-- The entry at row `(5, 1)`, column `(7, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_11_14 :
    upperTriangleMatrix caseFour .lower (5, 1) (7, 0) = (-2170408400 / 500000000000) := rfl

/-- The entry at row `(5, 1)`, column `(7, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_11_15 :
    upperTriangleMatrix caseFour .lower (5, 1) (7, 1) = (-836523700 / 500000000000) := rfl

/-- The entry at row `(6, 0)`, column `(0, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_12_0 :
    upperTriangleMatrix caseFour .lower (6, 0) (0, 0) = (804871500 / 500000000000) := rfl

/-- The entry at row `(6, 0)`, column `(0, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_12_1 :
    upperTriangleMatrix caseFour .lower (6, 0) (0, 1) = (75107600 / 500000000000) := rfl

/-- The entry at row `(6, 0)`, column `(1, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_12_2 :
    upperTriangleMatrix caseFour .lower (6, 0) (1, 0) = (-522377900 / 500000000000) := rfl

/-- The entry at row `(6, 0)`, column `(1, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_12_3 :
    upperTriangleMatrix caseFour .lower (6, 0) (1, 1) = (-1114526000 / 500000000000) := rfl

/-- The entry at row `(6, 0)`, column `(2, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_12_4 :
    upperTriangleMatrix caseFour .lower (6, 0) (2, 0) = (1865366700 / 500000000000) := rfl

/-- The entry at row `(6, 0)`, column `(2, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_12_5 :
    upperTriangleMatrix caseFour .lower (6, 0) (2, 1) = (749392450 / 500000000000) := rfl

/-- The entry at row `(6, 0)`, column `(3, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_12_6 :
    upperTriangleMatrix caseFour .lower (6, 0) (3, 0) = (10707859000 / 500000000000) := rfl

/-- The entry at row `(6, 0)`, column `(3, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_12_7 :
    upperTriangleMatrix caseFour .lower (6, 0) (3, 1) = (7061695826 / 500000000000) := rfl

/-- The entry at row `(6, 0)`, column `(4, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_12_8 :
    upperTriangleMatrix caseFour .lower (6, 0) (4, 0) = (-21904482900 / 500000000000) := rfl

/-- The entry at row `(6, 0)`, column `(4, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_12_9 :
    upperTriangleMatrix caseFour .lower (6, 0) (4, 1) = (-4957998400 / 500000000000) := rfl

/-- The entry at row `(6, 0)`, column `(5, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_12_10 :
    upperTriangleMatrix caseFour .lower (6, 0) (5, 0) = (-15464713850 / 500000000000) := rfl

/-- The entry at row `(6, 0)`, column `(5, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_12_11 :
    upperTriangleMatrix caseFour .lower (6, 0) (5, 1) = (-1873606050 / 500000000000) := rfl

/-- The entry at row `(6, 0)`, column `(6, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_12_12 :
    upperTriangleMatrix caseFour .lower (6, 0) (6, 0) = (34926337000 / 500000000000) := rfl

/-- The entry at row `(6, 0)`, column `(6, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_12_13 :
    upperTriangleMatrix caseFour .lower (6, 0) (6, 1) = (2789421200 / 500000000000) := rfl

/-- The entry at row `(6, 0)`, column `(7, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_12_14 :
    upperTriangleMatrix caseFour .lower (6, 0) (7, 0) = (-3724291050 / 500000000000) := rfl

/-- The entry at row `(6, 0)`, column `(7, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_12_15 :
    upperTriangleMatrix caseFour .lower (6, 0) (7, 1) = (-4821283550 / 500000000000) := rfl

/-- The entry at row `(6, 1)`, column `(0, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_13_0 :
    upperTriangleMatrix caseFour .lower (6, 1) (0, 0) = (-1138533000 / 500000000000) := rfl

/-- The entry at row `(6, 1)`, column `(0, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_13_1 :
    upperTriangleMatrix caseFour .lower (6, 1) (0, 1) = (-1264161450 / 500000000000) := rfl

/-- The entry at row `(6, 1)`, column `(1, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_13_2 :
    upperTriangleMatrix caseFour .lower (6, 1) (1, 0) = (1580395250 / 500000000000) := rfl

/-- The entry at row `(6, 1)`, column `(1, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_13_3 :
    upperTriangleMatrix caseFour .lower (6, 1) (1, 1) = (1864217300 / 500000000000) := rfl

/-- The entry at row `(6, 1)`, column `(2, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_13_4 :
    upperTriangleMatrix caseFour .lower (6, 1) (2, 0) = (-6695896050 / 500000000000) := rfl

/-- The entry at row `(6, 1)`, column `(2, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_13_5 :
    upperTriangleMatrix caseFour .lower (6, 1) (2, 1) = (-1688171750 / 500000000000) := rfl

/-- The entry at row `(6, 1)`, column `(3, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_13_6 :
    upperTriangleMatrix caseFour .lower (6, 1) (3, 0) = (892644200 / 500000000000) := rfl

/-- The entry at row `(6, 1)`, column `(3, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_13_7 :
    upperTriangleMatrix caseFour .lower (6, 1) (3, 1) = (769115150 / 500000000000) := rfl

/-- The entry at row `(6, 1)`, column `(4, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_13_8 :
    upperTriangleMatrix caseFour .lower (6, 1) (4, 0) = (11985143300 / 500000000000) := rfl

/-- The entry at row `(6, 1)`, column `(4, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_13_9 :
    upperTriangleMatrix caseFour .lower (6, 1) (4, 1) = (-1378401500 / 500000000000) := rfl

/-- The entry at row `(6, 1)`, column `(5, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_13_10 :
    upperTriangleMatrix caseFour .lower (6, 1) (5, 0) = (-8216298800 / 500000000000) := rfl

/-- The entry at row `(6, 1)`, column `(5, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_13_11 :
    upperTriangleMatrix caseFour .lower (6, 1) (5, 1) = (-2978417950 / 500000000000) := rfl

/-- The entry at row `(6, 1)`, column `(6, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_13_12 :
    upperTriangleMatrix caseFour .lower (6, 1) (6, 0) = (2789421200 / 500000000000) := rfl

/-- The entry at row `(6, 1)`, column `(6, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_13_13 :
    upperTriangleMatrix caseFour .lower (6, 1) (6, 1) = (5749595801 / 500000000000) := rfl

/-- The entry at row `(6, 1)`, column `(7, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_13_14 :
    upperTriangleMatrix caseFour .lower (6, 1) (7, 0) = (-684549050 / 500000000000) := rfl

/-- The entry at row `(6, 1)`, column `(7, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_13_15 :
    upperTriangleMatrix caseFour .lower (6, 1) (7, 1) = (-2153081950 / 500000000000) := rfl

/-- The entry at row `(7, 0)`, column `(0, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_14_0 :
    upperTriangleMatrix caseFour .lower (7, 0) (0, 0) = (188541450 / 500000000000) := rfl

/-- The entry at row `(7, 0)`, column `(0, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_14_1 :
    upperTriangleMatrix caseFour .lower (7, 0) (0, 1) = (305059550 / 500000000000) := rfl

/-- The entry at row `(7, 0)`, column `(1, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_14_2 :
    upperTriangleMatrix caseFour .lower (7, 0) (1, 0) = (1337245350 / 500000000000) := rfl

/-- The entry at row `(7, 0)`, column `(1, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_14_3 :
    upperTriangleMatrix caseFour .lower (7, 0) (1, 1) = (349651300 / 500000000000) := rfl

/-- The entry at row `(7, 0)`, column `(2, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_14_4 :
    upperTriangleMatrix caseFour .lower (7, 0) (2, 0) = (-3477177800 / 500000000000) := rfl

/-- The entry at row `(7, 0)`, column `(2, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_14_5 :
    upperTriangleMatrix caseFour .lower (7, 0) (2, 1) = (-1636444450 / 500000000000) := rfl

/-- The entry at row `(7, 0)`, column `(3, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_14_6 :
    upperTriangleMatrix caseFour .lower (7, 0) (3, 0) = (3279035850 / 500000000000) := rfl

/-- The entry at row `(7, 0)`, column `(3, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_14_7 :
    upperTriangleMatrix caseFour .lower (7, 0) (3, 1) = (1678912200 / 500000000000) := rfl

/-- The entry at row `(7, 0)`, column `(4, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_14_8 :
    upperTriangleMatrix caseFour .lower (7, 0) (4, 0) = (3780545050 / 500000000000) := rfl

/-- The entry at row `(7, 0)`, column `(4, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_14_9 :
    upperTriangleMatrix caseFour .lower (7, 0) (4, 1) = (2348956286 / 500000000000) := rfl

/-- The entry at row `(7, 0)`, column `(5, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_14_10 :
    upperTriangleMatrix caseFour .lower (7, 0) (5, 0) = (-8547546100 / 500000000000) := rfl

/-- The entry at row `(7, 0)`, column `(5, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_14_11 :
    upperTriangleMatrix caseFour .lower (7, 0) (5, 1) = (-2170408400 / 500000000000) := rfl

/-- The entry at row `(7, 0)`, column `(6, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_14_12 :
    upperTriangleMatrix caseFour .lower (7, 0) (6, 0) = (-3724291050 / 500000000000) := rfl

/-- The entry at row `(7, 0)`, column `(6, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_14_13 :
    upperTriangleMatrix caseFour .lower (7, 0) (6, 1) = (-684549050 / 500000000000) := rfl

/-- The entry at row `(7, 0)`, column `(7, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_14_14 :
    upperTriangleMatrix caseFour .lower (7, 0) (7, 0) = (9721595500 / 500000000000) := rfl

/-- The entry at row `(7, 0)`, column `(7, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_14_15 :
    upperTriangleMatrix caseFour .lower (7, 0) (7, 1) = (469227500 / 500000000000) := rfl

/-- The entry at row `(7, 1)`, column `(0, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_15_0 :
    upperTriangleMatrix caseFour .lower (7, 1) (0, 0) = (1358457600 / 500000000000) := rfl

/-- The entry at row `(7, 1)`, column `(0, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_15_1 :
    upperTriangleMatrix caseFour .lower (7, 1) (0, 1) = (211345700 / 500000000000) := rfl

/-- The entry at row `(7, 1)`, column `(1, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_15_2 :
    upperTriangleMatrix caseFour .lower (7, 1) (1, 0) = (-1096653500 / 500000000000) := rfl

/-- The entry at row `(7, 1)`, column `(1, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_15_3 :
    upperTriangleMatrix caseFour .lower (7, 1) (1, 1) = (-446040750 / 500000000000) := rfl

/-- The entry at row `(7, 1)`, column `(2, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_15_4 :
    upperTriangleMatrix caseFour .lower (7, 1) (2, 0) = (839859700 / 500000000000) := rfl

/-- The entry at row `(7, 1)`, column `(2, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_15_5 :
    upperTriangleMatrix caseFour .lower (7, 1) (2, 1) = (1339860000 / 500000000000) := rfl

/-- The entry at row `(7, 1)`, column `(3, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_15_6 :
    upperTriangleMatrix caseFour .lower (7, 1) (3, 0) = (-4562502650 / 500000000000) := rfl

/-- The entry at row `(7, 1)`, column `(3, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_15_7 :
    upperTriangleMatrix caseFour .lower (7, 1) (3, 1) = (-983873450 / 500000000000) := rfl

/-- The entry at row `(7, 1)`, column `(4, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_15_8 :
    upperTriangleMatrix caseFour .lower (7, 1) (4, 0) = (-129349900 / 500000000000) := rfl

/-- The entry at row `(7, 1)`, column `(4, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_15_9 :
    upperTriangleMatrix caseFour .lower (7, 1) (4, 1) = (428162100 / 500000000000) := rfl

/-- The entry at row `(7, 1)`, column `(5, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_15_10 :
    upperTriangleMatrix caseFour .lower (7, 1) (5, 0) = (8649833050 / 500000000000) := rfl

/-- The entry at row `(7, 1)`, column `(5, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_15_11 :
    upperTriangleMatrix caseFour .lower (7, 1) (5, 1) = (-836523700 / 500000000000) := rfl

/-- The entry at row `(7, 1)`, column `(6, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_15_12 :
    upperTriangleMatrix caseFour .lower (7, 1) (6, 0) = (-4821283550 / 500000000000) := rfl

/-- The entry at row `(7, 1)`, column `(6, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_15_13 :
    upperTriangleMatrix caseFour .lower (7, 1) (6, 1) = (-2153081950 / 500000000000) := rfl

/-- The entry at row `(7, 1)`, column `(7, 0)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_15_14 :
    upperTriangleMatrix caseFour .lower (7, 1) (7, 0) = (469227500 / 500000000000) := rfl

/-- The entry at row `(7, 1)`, column `(7, 1)`
of the reconstructed lower-endpoint matrix for `caseFour`. -/
@[simp] theorem caseFour_upperTriangleMatrix_lower_15_15 :
    upperTriangleMatrix caseFour .lower (7, 1) (7, 1) = (4305483132 / 500000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_0_0 :
    upperTriangleMatrix caseFour .upper (0, 0) (0, 0) = (524504791200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_0_1 :
    upperTriangleMatrix caseFour .upper (0, 0) (0, 1) = (20836902400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_0_2 :
    upperTriangleMatrix caseFour .upper (0, 0) (1, 0) = (-251356416400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_0_3 :
    upperTriangleMatrix caseFour .upper (0, 0) (1, 1) = (474395882704 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_0_4 :
    upperTriangleMatrix caseFour .upper (0, 0) (2, 0) = (-441888056800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_0_5 :
    upperTriangleMatrix caseFour .upper (0, 0) (2, 1) = (393434797420 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_0_6 :
    upperTriangleMatrix caseFour .upper (0, 0) (3, 0) = (162321114400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_0_7 :
    upperTriangleMatrix caseFour .upper (0, 0) (3, 1) = (4805047600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_0_8 :
    upperTriangleMatrix caseFour .upper (0, 0) (4, 0) = (5995284800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_0_9 :
    upperTriangleMatrix caseFour .upper (0, 0) (4, 1) = (-57011002400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_0_10 :
    upperTriangleMatrix caseFour .upper (0, 0) (5, 0) = (-2973242000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_0_11 :
    upperTriangleMatrix caseFour .upper (0, 0) (5, 1) = (11136989200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_0_12 :
    upperTriangleMatrix caseFour .upper (0, 0) (6, 0) = (8899271600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_0_13 :
    upperTriangleMatrix caseFour .upper (0, 0) (6, 1) = (-8453346000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 0)` and column `(7, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_0_14 :
    upperTriangleMatrix caseFour .upper (0, 0) (7, 0) = (2729009600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 0)` and column `(7, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_0_15 :
    upperTriangleMatrix caseFour .upper (0, 0) (7, 1) = (10832003200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_1_0 :
    upperTriangleMatrix caseFour .upper (0, 1) (0, 0) = (20836902400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_1_1 :
    upperTriangleMatrix caseFour .upper (0, 1) (0, 1) = (529382742130 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_1_2 :
    upperTriangleMatrix caseFour .upper (0, 1) (1, 0) = (-257998792035 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_1_3 :
    upperTriangleMatrix caseFour .upper (0, 1) (1, 1) = (-27690498400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_1_4 :
    upperTriangleMatrix caseFour .upper (0, 1) (2, 0) = (65377422400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_1_5 :
    upperTriangleMatrix caseFour .upper (0, 1) (2, 1) = (-444630400400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_1_6 :
    upperTriangleMatrix caseFour .upper (0, 1) (3, 0) = (167328862035 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_1_7 :
    upperTriangleMatrix caseFour .upper (0, 1) (3, 1) = (3790002000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_1_8 :
    upperTriangleMatrix caseFour .upper (0, 1) (4, 0) = (5157391200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_1_9 :
    upperTriangleMatrix caseFour .upper (0, 1) (4, 1) = (-58121466400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_1_10 :
    upperTriangleMatrix caseFour .upper (0, 1) (5, 0) = (-2839294400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_1_11 :
    upperTriangleMatrix caseFour .upper (0, 1) (5, 1) = (14225327200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_1_12 :
    upperTriangleMatrix caseFour .upper (0, 1) (6, 0) = (885834400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_1_13 :
    upperTriangleMatrix caseFour .upper (0, 1) (6, 1) = (-9777854400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 1)` and column `(7, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_1_14 :
    upperTriangleMatrix caseFour .upper (0, 1) (7, 0) = (3831637200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(0, 1)` and column `(7, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_1_15 :
    upperTriangleMatrix caseFour .upper (0, 1) (7, 1) = (1193060800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_2_0 :
    upperTriangleMatrix caseFour .upper (1, 0) (0, 0) = (-251356416400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_2_1 :
    upperTriangleMatrix caseFour .upper (1, 0) (0, 1) = (-257998792035 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_2_2 :
    upperTriangleMatrix caseFour .upper (1, 0) (1, 0) = (480969625200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_2_3 :
    upperTriangleMatrix caseFour .upper (1, 0) (1, 1) = (-677042653809 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_2_4 :
    upperTriangleMatrix caseFour .upper (1, 0) (2, 0) = (-16107639200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_2_5 :
    upperTriangleMatrix caseFour .upper (1, 0) (2, 1) = (-132367898800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_2_6 :
    upperTriangleMatrix caseFour .upper (1, 0) (3, 0) = (-379290319600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_2_7 :
    upperTriangleMatrix caseFour .upper (1, 0) (3, 1) = (164485405108 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_2_8 :
    upperTriangleMatrix caseFour .upper (1, 0) (4, 0) = (148795386000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_2_9 :
    upperTriangleMatrix caseFour .upper (1, 0) (4, 1) = (18771604800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_2_10 :
    upperTriangleMatrix caseFour .upper (1, 0) (5, 0) = (16531268800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_2_11 :
    upperTriangleMatrix caseFour .upper (1, 0) (5, 1) = (-67371575600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_2_12 :
    upperTriangleMatrix caseFour .upper (1, 0) (6, 0) = (-9624288000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_2_13 :
    upperTriangleMatrix caseFour .upper (1, 0) (6, 1) = (11192357200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 0)` and column `(7, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_2_14 :
    upperTriangleMatrix caseFour .upper (1, 0) (7, 0) = (11092813600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 0)` and column `(7, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_2_15 :
    upperTriangleMatrix caseFour .upper (1, 0) (7, 1) = (-6408340400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_3_0 :
    upperTriangleMatrix caseFour .upper (1, 1) (0, 0) = (474395882704 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_3_1 :
    upperTriangleMatrix caseFour .upper (1, 1) (0, 1) = (-27690498400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_3_2 :
    upperTriangleMatrix caseFour .upper (1, 1) (1, 0) = (-677042653809 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_3_3 :
    upperTriangleMatrix caseFour .upper (1, 1) (1, 1) = (51937088335 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_3_4 :
    upperTriangleMatrix caseFour .upper (1, 1) (2, 0) = (209791161600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_3_5 :
    upperTriangleMatrix caseFour .upper (1, 1) (2, 1) = (-12055349200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_3_6 :
    upperTriangleMatrix caseFour .upper (1, 1) (3, 0) = (-96709206000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_3_7 :
    upperTriangleMatrix caseFour .upper (1, 1) (3, 1) = (-15559553200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_3_8 :
    upperTriangleMatrix caseFour .upper (1, 1) (4, 0) = (94596303905 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_3_9 :
    upperTriangleMatrix caseFour .upper (1, 1) (4, 1) = (7515981200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_3_10 :
    upperTriangleMatrix caseFour .upper (1, 1) (5, 0) = (9739827200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_3_11 :
    upperTriangleMatrix caseFour .upper (1, 1) (5, 1) = (-15351540800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_3_12 :
    upperTriangleMatrix caseFour .upper (1, 1) (6, 0) = (-14731848000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_3_13 :
    upperTriangleMatrix caseFour .upper (1, 1) (6, 1) = (13656509200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 1)` and column `(7, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_3_14 :
    upperTriangleMatrix caseFour .upper (1, 1) (7, 0) = (249873600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(1, 1)` and column `(7, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_3_15 :
    upperTriangleMatrix caseFour .upper (1, 1) (7, 1) = (-2382975200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_4_0 :
    upperTriangleMatrix caseFour .upper (2, 0) (0, 0) = (-441888056800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_4_1 :
    upperTriangleMatrix caseFour .upper (2, 0) (0, 1) = (65377422400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_4_2 :
    upperTriangleMatrix caseFour .upper (2, 0) (1, 0) = (-16107639200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_4_3 :
    upperTriangleMatrix caseFour .upper (2, 0) (1, 1) = (209791161600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_4_4 :
    upperTriangleMatrix caseFour .upper (2, 0) (2, 0) = (861937225200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_4_5 :
    upperTriangleMatrix caseFour .upper (2, 0) (2, 1) = (-256812856295 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_4_6 :
    upperTriangleMatrix caseFour .upper (2, 0) (3, 0) = (-205194398000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_4_7 :
    upperTriangleMatrix caseFour .upper (2, 0) (3, 1) = (-149173364800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_4_8 :
    upperTriangleMatrix caseFour .upper (2, 0) (4, 0) = (-328140777600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_4_9 :
    upperTriangleMatrix caseFour .upper (2, 0) (4, 1) = (156751216000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_4_10 :
    upperTriangleMatrix caseFour .upper (2, 0) (5, 0) = (115607768000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_4_11 :
    upperTriangleMatrix caseFour .upper (2, 0) (5, 1) = (12794279200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_4_12 :
    upperTriangleMatrix caseFour .upper (2, 0) (6, 0) = (27407146000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_4_13 :
    upperTriangleMatrix caseFour .upper (2, 0) (6, 1) = (-51199974000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 0)` and column `(7, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_4_14 :
    upperTriangleMatrix caseFour .upper (2, 0) (7, 0) = (-33413489600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 0)` and column `(7, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_4_15 :
    upperTriangleMatrix caseFour .upper (2, 0) (7, 1) = (2892603600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_5_0 :
    upperTriangleMatrix caseFour .upper (2, 1) (0, 0) = (393434797420 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_5_1 :
    upperTriangleMatrix caseFour .upper (2, 1) (0, 1) = (-444630400400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_5_2 :
    upperTriangleMatrix caseFour .upper (2, 1) (1, 0) = (-132367898800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_5_3 :
    upperTriangleMatrix caseFour .upper (2, 1) (1, 1) = (-12055349200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_5_4 :
    upperTriangleMatrix caseFour .upper (2, 1) (2, 0) = (-256812856295 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_5_5 :
    upperTriangleMatrix caseFour .upper (2, 1) (2, 1) = (477967384006 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_5_6 :
    upperTriangleMatrix caseFour .upper (2, 1) (3, 0) = (866462400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_5_7 :
    upperTriangleMatrix caseFour .upper (2, 1) (3, 1) = (-34151190800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_5_8 :
    upperTriangleMatrix caseFour .upper (2, 1) (4, 0) = (-78018253200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_5_9 :
    upperTriangleMatrix caseFour .upper (2, 1) (4, 1) = (-13435598400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_5_10 :
    upperTriangleMatrix caseFour .upper (2, 1) (5, 0) = (74918785275 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_5_11 :
    upperTriangleMatrix caseFour .upper (2, 1) (5, 1) = (4526537600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_5_12 :
    upperTriangleMatrix caseFour .upper (2, 1) (6, 0) = (10552521200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_5_13 :
    upperTriangleMatrix caseFour .upper (2, 1) (6, 1) = (-10241922800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 1)` and column `(7, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_5_14 :
    upperTriangleMatrix caseFour .upper (2, 1) (7, 0) = (-13124404800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(2, 1)` and column `(7, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_5_15 :
    upperTriangleMatrix caseFour .upper (2, 1) (7, 1) = (10371490400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_6_0 :
    upperTriangleMatrix caseFour .upper (3, 0) (0, 0) = (162321114400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_6_1 :
    upperTriangleMatrix caseFour .upper (3, 0) (0, 1) = (167328862035 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_6_2 :
    upperTriangleMatrix caseFour .upper (3, 0) (1, 0) = (-379290319600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_6_3 :
    upperTriangleMatrix caseFour .upper (3, 0) (1, 1) = (-96709206000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_6_4 :
    upperTriangleMatrix caseFour .upper (3, 0) (2, 0) = (-205194398000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_6_5 :
    upperTriangleMatrix caseFour .upper (3, 0) (2, 1) = (866462400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_6_6 :
    upperTriangleMatrix caseFour .upper (3, 0) (3, 0) = (764165374000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_6_7 :
    upperTriangleMatrix caseFour .upper (3, 0) (3, 1) = (4939594400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_6_8 :
    upperTriangleMatrix caseFour .upper (3, 0) (4, 0) = (-176844605600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_6_9 :
    upperTriangleMatrix caseFour .upper (3, 0) (4, 1) = (-119164326000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_6_10 :
    upperTriangleMatrix caseFour .upper (3, 0) (5, 0) = (-270511215600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_6_11 :
    upperTriangleMatrix caseFour .upper (3, 0) (5, 1) = (126658672800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_6_12 :
    upperTriangleMatrix caseFour .upper (3, 0) (6, 0) = (84373629200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_6_13 :
    upperTriangleMatrix caseFour .upper (3, 0) (6, 1) = (-1762744800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 0)` and column `(7, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_6_14 :
    upperTriangleMatrix caseFour .upper (3, 0) (7, 0) = (39293765200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 0)` and column `(7, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_6_15 :
    upperTriangleMatrix caseFour .upper (3, 0) (7, 1) = (-38361274800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_7_0 :
    upperTriangleMatrix caseFour .upper (3, 1) (0, 0) = (4805047600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_7_1 :
    upperTriangleMatrix caseFour .upper (3, 1) (0, 1) = (3790002000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_7_2 :
    upperTriangleMatrix caseFour .upper (3, 1) (1, 0) = (164485405108 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_7_3 :
    upperTriangleMatrix caseFour .upper (3, 1) (1, 1) = (-15559553200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_7_4 :
    upperTriangleMatrix caseFour .upper (3, 1) (2, 0) = (-149173364800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_7_5 :
    upperTriangleMatrix caseFour .upper (3, 1) (2, 1) = (-34151190800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_7_6 :
    upperTriangleMatrix caseFour .upper (3, 1) (3, 0) = (4939594400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_7_7 :
    upperTriangleMatrix caseFour .upper (3, 1) (3, 1) = (149831689506 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_7_8 :
    upperTriangleMatrix caseFour .upper (3, 1) (4, 0) = (-18201416400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_7_9 :
    upperTriangleMatrix caseFour .upper (3, 1) (4, 1) = (-32001967600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_7_10 :
    upperTriangleMatrix caseFour .upper (3, 1) (5, 0) = (-64601996400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_7_11 :
    upperTriangleMatrix caseFour .upper (3, 1) (5, 1) = (-11544244000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_7_12 :
    upperTriangleMatrix caseFour .upper (3, 1) (6, 0) = (48839498916 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_7_13 :
    upperTriangleMatrix caseFour .upper (3, 1) (6, 1) = (1697596000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 1)` and column `(7, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_7_14 :
    upperTriangleMatrix caseFour .upper (3, 1) (7, 0) = (19029617176 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(3, 1)` and column `(7, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_7_15 :
    upperTriangleMatrix caseFour .upper (3, 1) (7, 1) = (-6511448400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_8_0 :
    upperTriangleMatrix caseFour .upper (4, 0) (0, 0) = (5995284800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_8_1 :
    upperTriangleMatrix caseFour .upper (4, 0) (0, 1) = (5157391200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_8_2 :
    upperTriangleMatrix caseFour .upper (4, 0) (1, 0) = (148795386000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_8_3 :
    upperTriangleMatrix caseFour .upper (4, 0) (1, 1) = (94596303905 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_8_4 :
    upperTriangleMatrix caseFour .upper (4, 0) (2, 0) = (-328140777600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_8_5 :
    upperTriangleMatrix caseFour .upper (4, 0) (2, 1) = (-78018253200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_8_6 :
    upperTriangleMatrix caseFour .upper (4, 0) (3, 0) = (-176844605600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_8_7 :
    upperTriangleMatrix caseFour .upper (4, 0) (3, 1) = (-18201416400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_8_8 :
    upperTriangleMatrix caseFour .upper (4, 0) (4, 0) = (589801715200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_8_9 :
    upperTriangleMatrix caseFour .upper (4, 0) (4, 1) = (11398768000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_8_10 :
    upperTriangleMatrix caseFour .upper (4, 0) (5, 0) = (-93047455600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_8_11 :
    upperTriangleMatrix caseFour .upper (4, 0) (5, 1) = (-87289982800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_8_12 :
    upperTriangleMatrix caseFour .upper (4, 0) (6, 0) = (-171962509200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_8_13 :
    upperTriangleMatrix caseFour .upper (4, 0) (6, 1) = (104622747200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 0)` and column `(7, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_8_14 :
    upperTriangleMatrix caseFour .upper (4, 0) (7, 0) = (942872800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 0)` and column `(7, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_8_15 :
    upperTriangleMatrix caseFour .upper (4, 0) (7, 1) = (-1820779600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_9_0 :
    upperTriangleMatrix caseFour .upper (4, 1) (0, 0) = (-57011002400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_9_1 :
    upperTriangleMatrix caseFour .upper (4, 1) (0, 1) = (-58121466400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_9_2 :
    upperTriangleMatrix caseFour .upper (4, 1) (1, 0) = (18771604800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_9_3 :
    upperTriangleMatrix caseFour .upper (4, 1) (1, 1) = (7515981200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_9_4 :
    upperTriangleMatrix caseFour .upper (4, 1) (2, 0) = (156751216000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_9_5 :
    upperTriangleMatrix caseFour .upper (4, 1) (2, 1) = (-13435598400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_9_6 :
    upperTriangleMatrix caseFour .upper (4, 1) (3, 0) = (-119164326000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_9_7 :
    upperTriangleMatrix caseFour .upper (4, 1) (3, 1) = (-32001967600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_9_8 :
    upperTriangleMatrix caseFour .upper (4, 1) (4, 0) = (11398768000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_9_9 :
    upperTriangleMatrix caseFour .upper (4, 1) (4, 1) = (84258223904 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_9_10 :
    upperTriangleMatrix caseFour .upper (4, 1) (5, 0) = (171480400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_9_11 :
    upperTriangleMatrix caseFour .upper (4, 1) (5, 1) = (-21976488400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_9_12 :
    upperTriangleMatrix caseFour .upper (4, 1) (6, 0) = (-32914811600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_9_13 :
    upperTriangleMatrix caseFour .upper (4, 1) (6, 1) = (-8803861200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 1)` and column `(7, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_9_14 :
    upperTriangleMatrix caseFour .upper (4, 1) (7, 0) = (5930776000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(4, 1)` and column `(7, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_9_15 :
    upperTriangleMatrix caseFour .upper (4, 1) (7, 1) = (-526428000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_10_0 :
    upperTriangleMatrix caseFour .upper (5, 0) (0, 0) = (-2973242000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_10_1 :
    upperTriangleMatrix caseFour .upper (5, 0) (0, 1) = (-2839294400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_10_2 :
    upperTriangleMatrix caseFour .upper (5, 0) (1, 0) = (16531268800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_10_3 :
    upperTriangleMatrix caseFour .upper (5, 0) (1, 1) = (9739827200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_10_4 :
    upperTriangleMatrix caseFour .upper (5, 0) (2, 0) = (115607768000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_10_5 :
    upperTriangleMatrix caseFour .upper (5, 0) (2, 1) = (74918785275 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_10_6 :
    upperTriangleMatrix caseFour .upper (5, 0) (3, 0) = (-270511215600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_10_7 :
    upperTriangleMatrix caseFour .upper (5, 0) (3, 1) = (-64601996400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_10_8 :
    upperTriangleMatrix caseFour .upper (5, 0) (4, 0) = (-93047455600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_10_9 :
    upperTriangleMatrix caseFour .upper (5, 0) (4, 1) = (171480400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_10_10 :
    upperTriangleMatrix caseFour .upper (5, 0) (5, 0) = (389175446800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_10_11 :
    upperTriangleMatrix caseFour .upper (5, 0) (5, 1) = (5257478000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_10_12 :
    upperTriangleMatrix caseFour .upper (5, 0) (6, 0) = (-107427107600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_10_13 :
    upperTriangleMatrix caseFour .upper (5, 0) (6, 1) = (-58818525600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 0)` and column `(7, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_10_14 :
    upperTriangleMatrix caseFour .upper (5, 0) (7, 0) = (-37650874800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 0)` and column `(7, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_10_15 :
    upperTriangleMatrix caseFour .upper (5, 0) (7, 1) = (77841684800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_11_0 :
    upperTriangleMatrix caseFour .upper (5, 1) (0, 0) = (11136989200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_11_1 :
    upperTriangleMatrix caseFour .upper (5, 1) (0, 1) = (14225327200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_11_2 :
    upperTriangleMatrix caseFour .upper (5, 1) (1, 0) = (-67371575600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_11_3 :
    upperTriangleMatrix caseFour .upper (5, 1) (1, 1) = (-15351540800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_11_4 :
    upperTriangleMatrix caseFour .upper (5, 1) (2, 0) = (12794279200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_11_5 :
    upperTriangleMatrix caseFour .upper (5, 1) (2, 1) = (4526537600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_11_6 :
    upperTriangleMatrix caseFour .upper (5, 1) (3, 0) = (126658672800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_11_7 :
    upperTriangleMatrix caseFour .upper (5, 1) (3, 1) = (-11544244000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_11_8 :
    upperTriangleMatrix caseFour .upper (5, 1) (4, 0) = (-87289982800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_11_9 :
    upperTriangleMatrix caseFour .upper (5, 1) (4, 1) = (-21976488400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_11_10 :
    upperTriangleMatrix caseFour .upper (5, 1) (5, 0) = (5257478000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_11_11 :
    upperTriangleMatrix caseFour .upper (5, 1) (5, 1) = (64268215840 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_11_12 :
    upperTriangleMatrix caseFour .upper (5, 1) (6, 0) = (-434522400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_11_13 :
    upperTriangleMatrix caseFour .upper (5, 1) (6, 1) = (-22210643200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 1)` and column `(7, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_11_14 :
    upperTriangleMatrix caseFour .upper (5, 1) (7, 0) = (-5424477600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(5, 1)` and column `(7, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_11_15 :
    upperTriangleMatrix caseFour .upper (5, 1) (7, 1) = (-5206337600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_12_0 :
    upperTriangleMatrix caseFour .upper (6, 0) (0, 0) = (8899271600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_12_1 :
    upperTriangleMatrix caseFour .upper (6, 0) (0, 1) = (885834400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_12_2 :
    upperTriangleMatrix caseFour .upper (6, 0) (1, 0) = (-9624288000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_12_3 :
    upperTriangleMatrix caseFour .upper (6, 0) (1, 1) = (-14731848000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_12_4 :
    upperTriangleMatrix caseFour .upper (6, 0) (2, 0) = (27407146000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_12_5 :
    upperTriangleMatrix caseFour .upper (6, 0) (2, 1) = (10552521200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_12_6 :
    upperTriangleMatrix caseFour .upper (6, 0) (3, 0) = (84373629200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_12_7 :
    upperTriangleMatrix caseFour .upper (6, 0) (3, 1) = (48839498916 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_12_8 :
    upperTriangleMatrix caseFour .upper (6, 0) (4, 0) = (-171962509200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_12_9 :
    upperTriangleMatrix caseFour .upper (6, 0) (4, 1) = (-32914811600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_12_10 :
    upperTriangleMatrix caseFour .upper (6, 0) (5, 0) = (-107427107600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_12_11 :
    upperTriangleMatrix caseFour .upper (6, 0) (5, 1) = (-434522400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_12_12 :
    upperTriangleMatrix caseFour .upper (6, 0) (6, 0) = (215933419200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_12_13 :
    upperTriangleMatrix caseFour .upper (6, 0) (6, 1) = (11434900400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 0)` and column `(7, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_12_14 :
    upperTriangleMatrix caseFour .upper (6, 0) (7, 0) = (-14745423200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 0)` and column `(7, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_12_15 :
    upperTriangleMatrix caseFour .upper (6, 0) (7, 1) = (-38252215200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_13_0 :
    upperTriangleMatrix caseFour .upper (6, 1) (0, 0) = (-8453346000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_13_1 :
    upperTriangleMatrix caseFour .upper (6, 1) (0, 1) = (-9777854400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_13_2 :
    upperTriangleMatrix caseFour .upper (6, 1) (1, 0) = (11192357200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_13_3 :
    upperTriangleMatrix caseFour .upper (6, 1) (1, 1) = (13656509200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_13_4 :
    upperTriangleMatrix caseFour .upper (6, 1) (2, 0) = (-51199974000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_13_5 :
    upperTriangleMatrix caseFour .upper (6, 1) (2, 1) = (-10241922800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_13_6 :
    upperTriangleMatrix caseFour .upper (6, 1) (3, 0) = (-1762744800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_13_7 :
    upperTriangleMatrix caseFour .upper (6, 1) (3, 1) = (1697596000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_13_8 :
    upperTriangleMatrix caseFour .upper (6, 1) (4, 0) = (104622747200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_13_9 :
    upperTriangleMatrix caseFour .upper (6, 1) (4, 1) = (-8803861200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_13_10 :
    upperTriangleMatrix caseFour .upper (6, 1) (5, 0) = (-58818525600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_13_11 :
    upperTriangleMatrix caseFour .upper (6, 1) (5, 1) = (-22210643200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_13_12 :
    upperTriangleMatrix caseFour .upper (6, 1) (6, 0) = (11434900400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_13_13 :
    upperTriangleMatrix caseFour .upper (6, 1) (6, 1) = (42401832641 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 1)` and column `(7, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_13_14 :
    upperTriangleMatrix caseFour .upper (6, 1) (7, 0) = (-4323677200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(6, 1)` and column `(7, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_13_15 :
    upperTriangleMatrix caseFour .upper (6, 1) (7, 1) = (-15107802000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 0)` and column `(0, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_14_0 :
    upperTriangleMatrix caseFour .upper (7, 0) (0, 0) = (2729009600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 0)` and column `(0, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_14_1 :
    upperTriangleMatrix caseFour .upper (7, 0) (0, 1) = (3831637200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 0)` and column `(1, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_14_2 :
    upperTriangleMatrix caseFour .upper (7, 0) (1, 0) = (11092813600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 0)` and column `(1, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_14_3 :
    upperTriangleMatrix caseFour .upper (7, 0) (1, 1) = (249873600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 0)` and column `(2, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_14_4 :
    upperTriangleMatrix caseFour .upper (7, 0) (2, 0) = (-33413489600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 0)` and column `(2, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_14_5 :
    upperTriangleMatrix caseFour .upper (7, 0) (2, 1) = (-13124404800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 0)` and column `(3, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_14_6 :
    upperTriangleMatrix caseFour .upper (7, 0) (3, 0) = (39293765200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 0)` and column `(3, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_14_7 :
    upperTriangleMatrix caseFour .upper (7, 0) (3, 1) = (19029617176 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 0)` and column `(4, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_14_8 :
    upperTriangleMatrix caseFour .upper (7, 0) (4, 0) = (942872800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 0)` and column `(4, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_14_9 :
    upperTriangleMatrix caseFour .upper (7, 0) (4, 1) = (5930776000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 0)` and column `(5, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_14_10 :
    upperTriangleMatrix caseFour .upper (7, 0) (5, 0) = (-37650874800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 0)` and column `(5, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_14_11 :
    upperTriangleMatrix caseFour .upper (7, 0) (5, 1) = (-5424477600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 0)` and column `(6, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_14_12 :
    upperTriangleMatrix caseFour .upper (7, 0) (6, 0) = (-14745423200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 0)` and column `(6, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_14_13 :
    upperTriangleMatrix caseFour .upper (7, 0) (6, 1) = (-4323677200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 0)` and column `(7, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_14_14 :
    upperTriangleMatrix caseFour .upper (7, 0) (7, 0) = (28433171200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 0)` and column `(7, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_14_15 :
    upperTriangleMatrix caseFour .upper (7, 0) (7, 1) = (-3792571200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 1)` and column `(0, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_15_0 :
    upperTriangleMatrix caseFour .upper (7, 1) (0, 0) = (10832003200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 1)` and column `(0, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_15_1 :
    upperTriangleMatrix caseFour .upper (7, 1) (0, 1) = (1193060800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 1)` and column `(1, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_15_2 :
    upperTriangleMatrix caseFour .upper (7, 1) (1, 0) = (-6408340400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 1)` and column `(1, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_15_3 :
    upperTriangleMatrix caseFour .upper (7, 1) (1, 1) = (-2382975200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 1)` and column `(2, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_15_4 :
    upperTriangleMatrix caseFour .upper (7, 1) (2, 0) = (2892603600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 1)` and column `(2, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_15_5 :
    upperTriangleMatrix caseFour .upper (7, 1) (2, 1) = (10371490400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 1)` and column `(3, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_15_6 :
    upperTriangleMatrix caseFour .upper (7, 1) (3, 0) = (-38361274800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 1)` and column `(3, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_15_7 :
    upperTriangleMatrix caseFour .upper (7, 1) (3, 1) = (-6511448400 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 1)` and column `(4, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_15_8 :
    upperTriangleMatrix caseFour .upper (7, 1) (4, 0) = (-1820779600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 1)` and column `(4, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_15_9 :
    upperTriangleMatrix caseFour .upper (7, 1) (4, 1) = (-526428000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 1)` and column `(5, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_15_10 :
    upperTriangleMatrix caseFour .upper (7, 1) (5, 0) = (77841684800 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 1)` and column `(5, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_15_11 :
    upperTriangleMatrix caseFour .upper (7, 1) (5, 1) = (-5206337600 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 1)` and column `(6, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_15_12 :
    upperTriangleMatrix caseFour .upper (7, 1) (6, 0) = (-38252215200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 1)` and column `(6, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_15_13 :
    upperTriangleMatrix caseFour .upper (7, 1) (6, 1) = (-15107802000 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 1)` and column `(7, 0)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_15_14 :
    upperTriangleMatrix caseFour .upper (7, 1) (7, 0) = (-3792571200 / 4000000000000) := rfl

/-- Exact decoded upper-endpoint principal block entry at row `(7, 1)` and column `(7, 1)`. -/
@[simp] theorem caseFour_upperTriangleMatrix_upper_15_15 :
    upperTriangleMatrix caseFour .upper (7, 1) (7, 1) = (32552437962 / 4000000000000) := rfl

end ADMM.FiniteMemory.Reconstruction
