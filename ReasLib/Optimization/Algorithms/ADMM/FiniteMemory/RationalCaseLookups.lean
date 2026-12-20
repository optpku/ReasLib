/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseData

/-! Exact lookup rules for the memory-two, memory-six, and memory-eight rational ADMM certificates. -/

public section

set_option maxRecDepth 4096

namespace ADMM.FiniteMemory.Reconstruction

/-- The lower parameter endpoint of the memory-two certificate is `3 / 2`. -/
@[simp] theorem caseOne_gammaLower :
    caseOne.gammaLower = (3 / 2) := rfl

/-- The upper parameter endpoint of the memory-two certificate is `17 / 10`. -/
@[simp] theorem caseOne_gammaUpper :
    caseOne.gammaUpper = (17 / 10) := rfl

/-- The rational parameter `ω` of the memory-two certificate is `7009 / 500000`. -/
@[simp] theorem caseOne_omega :
    caseOne.omega = (7009 / 500000) := rfl

/-- The rational parameter `ε` of the memory-two certificate is `1 / 1000`. -/
@[simp] theorem caseOne_epsilon :
    caseOne.epsilon = (1 / 1000) := rfl

/-- The rational parameter `ζ` of the memory-two certificate is `1 / 1000`. -/
@[simp] theorem caseOne_zeta :
    caseOne.zeta = (1 / 1000) := rfl

/-- Selecting the lower endpoint of the memory-two certificate gives `3 / 2`. -/
@[simp] theorem caseOne_endpointGamma_lower :
    endpointGamma caseOne .lower = (3 / 2) := rfl

/-- Selecting the upper endpoint of the memory-two certificate gives `17 / 10`. -/
@[simp] theorem caseOne_endpointGamma_upper :
    endpointGamma caseOne .upper = (17 / 10) := rfl

/-- The memory-two negative-direction lag weight for block `F` at index `0`. -/
@[simp] theorem caseOne_lagMinusValue_F_0 :
    lagMinusValue caseOne .F 0 = (0 / 1000000) := rfl

/-- The memory-two negative-direction lag weight for block `F` at index `1`. -/
@[simp] theorem caseOne_lagMinusValue_F_1 :
    lagMinusValue caseOne .F 1 = (109315 / 1000000) := rfl

/-- The memory-two positive-direction lag weight for block `F` at index `0`. -/
@[simp] theorem caseOne_lagPlusValue_F_0 :
    lagPlusValue caseOne .F 0 = (62972 / 1000000) := rfl

/-- The memory-two positive-direction lag weight for block `F` at index `1`. -/
@[simp] theorem caseOne_lagPlusValue_F_1 :
    lagPlusValue caseOne .F 1 = (81293 / 1000000) := rfl

/-- The memory-two interpolation weight for block `F` from the origin to column `0`. -/
@[simp] theorem caseOne_packedMuValue_F_0_0 :
    packedMuValue caseOne .F none 0 = (394093 / 100000000) := rfl

/-- The memory-two interpolation weight for block `F` from the origin to column `1`. -/
@[simp] theorem caseOne_packedMuValue_F_0_1 :
    packedMuValue caseOne .F none 1 = (301545 / 100000000) := rfl

/-- The omitted diagonal weight for block `F` at generated index `0` is reconstructed as zero. -/
@[simp] theorem caseOne_packedMuValue_F_1_0 :
    packedMuValue caseOne .F (some 0) 0 = 0 := rfl

/-- The memory-two interpolation weight for block `F` from generated row `0` to column `1`. -/
@[simp] theorem caseOne_packedMuValue_F_1_1 :
    packedMuValue caseOne .F (some 0) 1 = (2091255 / 100000000) := rfl

/-- The memory-two interpolation weight for block `F` from generated row `1` to column `0`. -/
@[simp] theorem caseOne_packedMuValue_F_2_0 :
    packedMuValue caseOne .F (some 1) 0 = (5193879 / 100000000) := rfl

/-- The omitted diagonal weight for block `F` at generated index `1` is reconstructed as zero. -/
@[simp] theorem caseOne_packedMuValue_F_2_1 :
    packedMuValue caseOne .F (some 1) 1 = 0 := rfl

/-- The memory-two negative-direction lag weight for block `J` at index `0`. -/
@[simp] theorem caseOne_lagMinusValue_J_0 :
    lagMinusValue caseOne .J 0 = (307870 / 1000000) := rfl

/-- The memory-two negative-direction lag weight for block `J` at index `1`. -/
@[simp] theorem caseOne_lagMinusValue_J_1 :
    lagMinusValue caseOne .J 1 = (36578 / 1000000) := rfl

/-- The memory-two positive-direction lag weight for block `J` at index `0`. -/
@[simp] theorem caseOne_lagPlusValue_J_0 :
    lagPlusValue caseOne .J 0 = (387954 / 1000000) := rfl

/-- The memory-two positive-direction lag weight for block `J` at index `1`. -/
@[simp] theorem caseOne_lagPlusValue_J_1 :
    lagPlusValue caseOne .J 1 = (0 / 1000000) := rfl

/-- The memory-two interpolation weight for block `J` from the origin to column `0`. -/
@[simp] theorem caseOne_packedMuValue_J_0_0 :
    packedMuValue caseOne .J none 0 = (375556 / 100000000) := rfl

/-- The memory-two interpolation weight for block `J` from the origin to column `1`. -/
@[simp] theorem caseOne_packedMuValue_J_0_1 :
    packedMuValue caseOne .J none 1 = (319968 / 100000000) := rfl

/-- The omitted diagonal weight for block `J` at generated index `0` is reconstructed as zero. -/
@[simp] theorem caseOne_packedMuValue_J_1_0 :
    packedMuValue caseOne .J (some 0) 0 = 0 := rfl

/-- The memory-two interpolation weight for block `J` from generated row `0` to column `1`. -/
@[simp] theorem caseOne_packedMuValue_J_1_1 :
    packedMuValue caseOne .J (some 0) 1 = (2742418 / 100000000) := rfl

/-- The memory-two interpolation weight for block `J` from generated row `1` to column `0`. -/
@[simp] theorem caseOne_packedMuValue_J_2_0 :
    packedMuValue caseOne .J (some 1) 0 = (6719495 / 100000000) := rfl

/-- The omitted diagonal weight for block `J` at generated index `1` is reconstructed as zero. -/
@[simp] theorem caseOne_packedMuValue_J_2_1 :
    packedMuValue caseOne .J (some 1) 1 = 0 := rfl

/-- The upper-endpoint principal block of `caseOne` at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_upper_0_0 :
    upperTriangleMatrix caseOne .upper (0, 0) (0, 0) = (91931540 / 1000000000) := rfl

/-- The upper-endpoint principal block of `caseOne` at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_upper_0_1 :
    upperTriangleMatrix caseOne .upper (0, 0) (0, 1) = (-83428486 / 1000000000) := rfl

/-- The upper-endpoint principal block of `caseOne` at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_upper_0_2 :
    upperTriangleMatrix caseOne .upper (0, 0) (1, 0) = (-70860620 / 1000000000) := rfl

/-- The upper-endpoint principal block of `caseOne` at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_upper_0_3 :
    upperTriangleMatrix caseOne .upper (0, 0) (1, 1) = (45566800 / 1000000000) := rfl

/-- The upper-endpoint principal block of `caseOne` at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_upper_1_0 :
    upperTriangleMatrix caseOne .upper (0, 1) (0, 0) = (-83428486 / 1000000000) := rfl

/-- The upper-endpoint principal block of `caseOne` at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_upper_1_1 :
    upperTriangleMatrix caseOne .upper (0, 1) (0, 1) = (91961874 / 1000000000) := rfl

/-- The upper-endpoint principal block of `caseOne` at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_upper_1_2 :
    upperTriangleMatrix caseOne .upper (0, 1) (1, 0) = (75378799 / 1000000000) := rfl

/-- The upper-endpoint principal block of `caseOne` at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_upper_1_3 :
    upperTriangleMatrix caseOne .upper (0, 1) (1, 1) = (-21647613 / 1000000000) := rfl

/-- The upper-endpoint principal block of `caseOne` at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_upper_2_0 :
    upperTriangleMatrix caseOne .upper (1, 0) (0, 0) = (-70860620 / 1000000000) := rfl

/-- The upper-endpoint principal block of `caseOne` at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_upper_2_1 :
    upperTriangleMatrix caseOne .upper (1, 0) (0, 1) = (75378799 / 1000000000) := rfl

/-- The upper-endpoint principal block of `caseOne` at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_upper_2_2 :
    upperTriangleMatrix caseOne .upper (1, 0) (1, 0) = (124326590 / 1000000000) := rfl

/-- The upper-endpoint principal block of `caseOne` at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_upper_2_3 :
    upperTriangleMatrix caseOne .upper (1, 0) (1, 1) = (-35137130 / 1000000000) := rfl

/-- The upper-endpoint principal block of `caseOne` at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_upper_3_0 :
    upperTriangleMatrix caseOne .upper (1, 1) (0, 0) = (45566800 / 1000000000) := rfl

/-- The upper-endpoint principal block of `caseOne` at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_upper_3_1 :
    upperTriangleMatrix caseOne .upper (1, 1) (0, 1) = (-21647613 / 1000000000) := rfl

/-- The upper-endpoint principal block of `caseOne` at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_upper_3_2 :
    upperTriangleMatrix caseOne .upper (1, 1) (1, 0) = (-35137130 / 1000000000) := rfl

/-- The upper-endpoint principal block of `caseOne` at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_upper_3_3 :
    upperTriangleMatrix caseOne .upper (1, 1) (1, 1) = (99700954 / 1000000000) := rfl

/-- The lower-endpoint principal block of `caseOne` at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_lower_0_0 :
    upperTriangleMatrix caseOne .lower (0, 0) (0, 0) = (8350767 / 100000000) := rfl

/-- The lower-endpoint principal block of `caseOne` at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_lower_0_1 :
    upperTriangleMatrix caseOne .lower (0, 0) (0, 1) = (-8831839 / 100000000) := rfl

/-- The lower-endpoint principal block of `caseOne` at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_lower_0_2 :
    upperTriangleMatrix caseOne .lower (0, 0) (1, 0) = (-5429368 / 100000000) := rfl

/-- The lower-endpoint principal block of `caseOne` at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_lower_0_3 :
    upperTriangleMatrix caseOne .lower (0, 0) (1, 1) = (7013879 / 100000000) := rfl

/-- The lower-endpoint principal block of `caseOne` at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_lower_1_0 :
    upperTriangleMatrix caseOne .lower (0, 1) (0, 0) = (-8831839 / 100000000) := rfl

/-- The lower-endpoint principal block of `caseOne` at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_lower_1_1 :
    upperTriangleMatrix caseOne .lower (0, 1) (0, 1) = (8422643 / 100000000) := rfl

/-- The lower-endpoint principal block of `caseOne` at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_lower_1_2 :
    upperTriangleMatrix caseOne .lower (0, 1) (1, 0) = (8469609 / 100000000) := rfl

/-- The lower-endpoint principal block of `caseOne` at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_lower_1_3 :
    upperTriangleMatrix caseOne .lower (0, 1) (1, 1) = (-2429443 / 100000000) := rfl

/-- The lower-endpoint principal block of `caseOne` at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_lower_2_0 :
    upperTriangleMatrix caseOne .lower (1, 0) (0, 0) = (-5429368 / 100000000) := rfl

/-- The lower-endpoint principal block of `caseOne` at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_lower_2_1 :
    upperTriangleMatrix caseOne .lower (1, 0) (0, 1) = (8469609 / 100000000) := rfl

/-- The lower-endpoint principal block of `caseOne` at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_lower_2_2 :
    upperTriangleMatrix caseOne .lower (1, 0) (1, 0) = (9089044 / 100000000) := rfl

/-- The lower-endpoint principal block of `caseOne` at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_lower_2_3 :
    upperTriangleMatrix caseOne .lower (1, 0) (1, 1) = (-6820664 / 100000000) := rfl

/-- The lower-endpoint principal block of `caseOne` at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_lower_3_0 :
    upperTriangleMatrix caseOne .lower (1, 1) (0, 0) = (7013879 / 100000000) := rfl

/-- The lower-endpoint principal block of `caseOne` at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_lower_3_1 :
    upperTriangleMatrix caseOne .lower (1, 1) (0, 1) = (-2429443 / 100000000) := rfl

/-- The lower-endpoint principal block of `caseOne` at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_lower_3_2 :
    upperTriangleMatrix caseOne .lower (1, 1) (1, 0) = (-6820664 / 100000000) := rfl

/-- The lower-endpoint principal block of `caseOne` at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem caseOne_upperTriangleMatrix_lower_3_3 :
    upperTriangleMatrix caseOne .lower (1, 1) (1, 1) = (10436193 / 100000000) := rfl

/-- The lower parameter endpoint of the memory-six certificate is `17 / 10`. -/
@[simp] theorem caseTwo_gammaLower :
    caseTwo.gammaLower = (17 / 10) := rfl

/-- The upper parameter endpoint of the memory-six certificate is `187 / 100`. -/
@[simp] theorem caseTwo_gammaUpper :
    caseTwo.gammaUpper = (187 / 100) := rfl

/-- The rational parameter `ω` of the memory-six certificate is `41353 / 5000000`. -/
@[simp] theorem caseTwo_omega :
    caseTwo.omega = (41353 / 5000000) := rfl

/-- The rational parameter `ε` of the memory-six certificate is `1 / 10000`. -/
@[simp] theorem caseTwo_epsilon :
    caseTwo.epsilon = (1 / 10000) := rfl

/-- The rational parameter `ζ` of the memory-six certificate is `1 / 10000`. -/
@[simp] theorem caseTwo_zeta :
    caseTwo.zeta = (1 / 10000) := rfl

/-- The memory-six certificate selects `17/10` at the lower endpoint. -/
@[simp] theorem caseTwo_endpointGamma_lower :
    endpointGamma caseTwo .lower = (17 / 10) := rfl

/-- Selecting the upper endpoint of the memory-six certificate gives `187 / 100`. -/
@[simp] theorem caseTwo_endpointGamma_upper :
    endpointGamma caseTwo .upper = (187 / 100) := rfl

/-- The memory-six negative-direction lag weight for block `F` at index `0` is `0 / 100000000`. -/
@[simp] theorem caseTwo_lagMinusValue_F_0 :
    lagMinusValue caseTwo .F 0 = (0 / 100000000) := rfl

/-- The memory-six negative-direction lag weight for block `F` at index `1` is `11119415 /
100000000`. -/
@[simp] theorem caseTwo_lagMinusValue_F_1 :
    lagMinusValue caseTwo .F 1 = (11119415 / 100000000) := rfl

/-- The memory-six negative-direction lag weight for block `F` at index `2` is `0 / 100000000`. -/
@[simp] theorem caseTwo_lagMinusValue_F_2 :
    lagMinusValue caseTwo .F 2 = (0 / 100000000) := rfl

/-- The memory-six negative-direction lag weight for block `F` at index `3` is `1179711 /
100000000`. -/
@[simp] theorem caseTwo_lagMinusValue_F_3 :
    lagMinusValue caseTwo .F 3 = (1179711 / 100000000) := rfl

/-- The memory-six negative-direction lag weight for block `F` at index `4` is `0 / 100000000`. -/
@[simp] theorem caseTwo_lagMinusValue_F_4 :
    lagMinusValue caseTwo .F 4 = (0 / 100000000) := rfl

/-- The memory-six negative-direction lag weight for block `F` at index `5` is `567145 / 100000000`.
-/
@[simp] theorem caseTwo_lagMinusValue_F_5 :
    lagMinusValue caseTwo .F 5 = (567145 / 100000000) := rfl

/-- The memory-six positive-direction lag weight for block `F` at index `0` is `0 / 100000000`. -/
@[simp] theorem caseTwo_lagPlusValue_F_0 :
    lagPlusValue caseTwo .F 0 = (0 / 100000000) := rfl

/-- The memory-six positive-direction lag weight for block `F` at index `1` is `10385658 /
100000000`. -/
@[simp] theorem caseTwo_lagPlusValue_F_1 :
    lagPlusValue caseTwo .F 1 = (10385658 / 100000000) := rfl

/-- The memory-six positive-direction lag weight for block `F` at index `2` is `1351203 /
100000000`. -/
@[simp] theorem caseTwo_lagPlusValue_F_2 :
    lagPlusValue caseTwo .F 2 = (1351203 / 100000000) := rfl

/-- The memory-six positive-direction lag weight for block `F` at index `3` is `6 / 100000000`. -/
@[simp] theorem caseTwo_lagPlusValue_F_3 :
    lagPlusValue caseTwo .F 3 = (6 / 100000000) := rfl

/-- The memory-six positive-direction lag weight for block `F` at index `4` is `587810 / 100000000`.
-/
@[simp] theorem caseTwo_lagPlusValue_F_4 :
    lagPlusValue caseTwo .F 4 = (587810 / 100000000) := rfl

/-- The memory-six positive-direction lag weight for block `F` at index `5` is `454524 / 100000000`.
-/
@[simp] theorem caseTwo_lagPlusValue_F_5 :
    lagPlusValue caseTwo .F 5 = (454524 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from the origin to column `0` is `1166696 /
100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_0_0 :
    packedMuValue caseTwo .F none 0 = (1166696 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from the origin to column `1` is `1469578 /
100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_0_1 :
    packedMuValue caseTwo .F none 1 = (1469578 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from the origin to column `2` is `515588 /
100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_0_2 :
    packedMuValue caseTwo .F none 2 = (515588 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from the origin to column `3` is `263253 /
100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_0_3 :
    packedMuValue caseTwo .F none 3 = (263253 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from the origin to column `4` is `173915 /
100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_0_4 :
    packedMuValue caseTwo .F none 4 = (173915 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from the origin to column `5` is `67871 /
100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_0_5 :
    packedMuValue caseTwo .F none 5 = (67871 / 100000000) := rfl

/-- The omitted memory-six diagonal interpolation weight for block `F` at index `0` is zero. -/
@[simp] theorem caseTwo_packedMuValue_F_1_0 :
    packedMuValue caseTwo .F (some 0) 0 = 0 := rfl

/-- The memory-six interpolation weight for block `F` from generated row `0` to column `1` is
`2480238 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_1_1 :
    packedMuValue caseTwo .F (some 0) 1 = (2480238 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `0` to column `2` is
`462638 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_1_2 :
    packedMuValue caseTwo .F (some 0) 2 = (462638 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `0` to column `3` is
`114990 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_1_3 :
    packedMuValue caseTwo .F (some 0) 3 = (114990 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `0` to column `4` is
`158126 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_1_4 :
    packedMuValue caseTwo .F (some 0) 4 = (158126 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `0` to column `5` is `36459
/ 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_1_5 :
    packedMuValue caseTwo .F (some 0) 5 = (36459 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `1` to column `0` is
`2051439 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_2_0 :
    packedMuValue caseTwo .F (some 1) 0 = (2051439 / 100000000) := rfl

/-- The omitted memory-six diagonal interpolation weight for block `F` at index `1` is zero. -/
@[simp] theorem caseTwo_packedMuValue_F_2_1 :
    packedMuValue caseTwo .F (some 1) 1 = 0 := rfl

/-- The memory-six interpolation weight for block `F` from generated row `1` to column `2` is
`1394126 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_2_2 :
    packedMuValue caseTwo .F (some 1) 2 = (1394126 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `1` to column `3` is
`609677 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_2_3 :
    packedMuValue caseTwo .F (some 1) 3 = (609677 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `1` to column `4` is
`356593 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_2_4 :
    packedMuValue caseTwo .F (some 1) 4 = (356593 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `1` to column `5` is
`121628 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_2_5 :
    packedMuValue caseTwo .F (some 1) 5 = (121628 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `2` to column `0` is
`939438 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_3_0 :
    packedMuValue caseTwo .F (some 2) 0 = (939438 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `2` to column `1` is
`238363 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_3_1 :
    packedMuValue caseTwo .F (some 2) 1 = (238363 / 100000000) := rfl

/-- The omitted memory-six diagonal interpolation weight for block `F` at index `2` is zero. -/
@[simp] theorem caseTwo_packedMuValue_F_3_2 :
    packedMuValue caseTwo .F (some 2) 2 = 0 := rfl

/-- The memory-six interpolation weight for block `F` from generated row `2` to column `3` is
`201305 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_3_3 :
    packedMuValue caseTwo .F (some 2) 3 = (201305 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `2` to column `4` is
`335842 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_3_4 :
    packedMuValue caseTwo .F (some 2) 4 = (335842 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `2` to column `5` is `73210
/ 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_3_5 :
    packedMuValue caseTwo .F (some 2) 5 = (73210 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `3` to column `0` is
`214949 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_4_0 :
    packedMuValue caseTwo .F (some 3) 0 = (214949 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `3` to column `1` is
`1357108 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_4_1 :
    packedMuValue caseTwo .F (some 3) 1 = (1357108 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `3` to column `2` is `48985
/ 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_4_2 :
    packedMuValue caseTwo .F (some 3) 2 = (48985 / 100000000) := rfl

/-- The omitted memory-six diagonal interpolation weight for block `F` at index `3` is zero. -/
@[simp] theorem caseTwo_packedMuValue_F_4_3 :
    packedMuValue caseTwo .F (some 3) 3 = 0 := rfl

/-- The memory-six interpolation weight for block `F` from generated row `3` to column `4` is `69447
/ 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_4_4 :
    packedMuValue caseTwo .F (some 3) 4 = (69447 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `3` to column `5` is
`133500 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_4_5 :
    packedMuValue caseTwo .F (some 3) 5 = (133500 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `4` to column `0` is
`146383 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_5_0 :
    packedMuValue caseTwo .F (some 4) 0 = (146383 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `4` to column `1` is `72615
/ 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_5_1 :
    packedMuValue caseTwo .F (some 4) 1 = (72615 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `4` to column `2` is
`248094 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_5_2 :
    packedMuValue caseTwo .F (some 4) 2 = (248094 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `4` to column `3` is `18991
/ 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_5_3 :
    packedMuValue caseTwo .F (some 4) 3 = (18991 / 100000000) := rfl

/-- The omitted memory-six diagonal interpolation weight for block `F` at index `4` is zero. -/
@[simp] theorem caseTwo_packedMuValue_F_5_4 :
    packedMuValue caseTwo .F (some 4) 4 = 0 := rfl

/-- The memory-six interpolation weight for block `F` from generated row `4` to column `5` is `16445
/ 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_5_5 :
    packedMuValue caseTwo .F (some 4) 5 = (16445 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `5` to column `0` is
`106919 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_6_0 :
    packedMuValue caseTwo .F (some 5) 0 = (106919 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `5` to column `1` is
`165149 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_6_1 :
    packedMuValue caseTwo .F (some 5) 1 = (165149 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `5` to column `2` is `23055
/ 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_6_2 :
    packedMuValue caseTwo .F (some 5) 2 = (23055 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `5` to column `3` is
`148111 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_6_3 :
    packedMuValue caseTwo .F (some 5) 3 = (148111 / 100000000) := rfl

/-- The memory-six interpolation weight for block `F` from generated row `5` to column `4` is `10943
/ 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_F_6_4 :
    packedMuValue caseTwo .F (some 5) 4 = (10943 / 100000000) := rfl

/-- The omitted memory-six diagonal interpolation weight for block `F` at index `5` is zero. -/
@[simp] theorem caseTwo_packedMuValue_F_6_5 :
    packedMuValue caseTwo .F (some 5) 5 = 0 := rfl

/-- The memory-six negative-direction lag weight for block `J` at index `0` is `2603736 /
100000000`. -/
@[simp] theorem caseTwo_lagMinusValue_J_0 :
    lagMinusValue caseTwo .J 0 = (2603736 / 100000000) := rfl

/-- The memory-six negative-direction lag weight for block `J` at index `1` is `23912606 /
100000000`. -/
@[simp] theorem caseTwo_lagMinusValue_J_1 :
    lagMinusValue caseTwo .J 1 = (23912606 / 100000000) := rfl

/-- The memory-six negative-direction lag weight for block `J` at index `2` is `1 / 100000000`. -/
@[simp] theorem caseTwo_lagMinusValue_J_2 :
    lagMinusValue caseTwo .J 2 = (1 / 100000000) := rfl

/-- The memory-six negative-direction lag weight for block `J` at index `3` is `0 / 100000000`. -/
@[simp] theorem caseTwo_lagMinusValue_J_3 :
    lagMinusValue caseTwo .J 3 = (0 / 100000000) := rfl

/-- The memory-six negative-direction lag weight for block `J` at index `4` is `0 / 100000000`. -/
@[simp] theorem caseTwo_lagMinusValue_J_4 :
    lagMinusValue caseTwo .J 4 = (0 / 100000000) := rfl

/-- The memory-six negative-direction lag weight for block `J` at index `5` is `0 / 100000000`. -/
@[simp] theorem caseTwo_lagMinusValue_J_5 :
    lagMinusValue caseTwo .J 5 = (0 / 100000000) := rfl

/-- The memory-six positive-direction lag weight for block `J` at index `0` is `46268369 /
100000000`. -/
@[simp] theorem caseTwo_lagPlusValue_J_0 :
    lagPlusValue caseTwo .J 0 = (46268369 / 100000000) := rfl

/-- The memory-six positive-direction lag weight for block `J` at index `1` is `1 / 100000000`. -/
@[simp] theorem caseTwo_lagPlusValue_J_1 :
    lagPlusValue caseTwo .J 1 = (1 / 100000000) := rfl

/-- The memory-six positive-direction lag weight for block `J` at index `2` is `2 / 100000000`. -/
@[simp] theorem caseTwo_lagPlusValue_J_2 :
    lagPlusValue caseTwo .J 2 = (2 / 100000000) := rfl

/-- The memory-six positive-direction lag weight for block `J` at index `3` is `1 / 100000000`. -/
@[simp] theorem caseTwo_lagPlusValue_J_3 :
    lagPlusValue caseTwo .J 3 = (1 / 100000000) := rfl

/-- The memory-six positive-direction lag weight for block `J` at index `4` is `165343 / 100000000`.
-/
@[simp] theorem caseTwo_lagPlusValue_J_4 :
    lagPlusValue caseTwo .J 4 = (165343 / 100000000) := rfl

/-- The memory-six positive-direction lag weight for block `J` at index `5` is `577409 / 100000000`.
-/
@[simp] theorem caseTwo_lagPlusValue_J_5 :
    lagPlusValue caseTwo .J 5 = (577409 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from the origin to column `0` is `2619308 /
100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_0_0 :
    packedMuValue caseTwo .J none 0 = (2619308 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from the origin to column `1` is `595937 /
100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_0_1 :
    packedMuValue caseTwo .J none 1 = (595937 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from the origin to column `2` is `245913 /
100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_0_2 :
    packedMuValue caseTwo .J none 2 = (245913 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from the origin to column `3` is `134964 /
100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_0_3 :
    packedMuValue caseTwo .J none 3 = (134964 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from the origin to column `4` is `102400 /
100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_0_4 :
    packedMuValue caseTwo .J none 4 = (102400 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from the origin to column `5` is `78919 /
100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_0_5 :
    packedMuValue caseTwo .J none 5 = (78919 / 100000000) := rfl

/-- The omitted memory-six diagonal interpolation weight for block `J` at index `0` is zero. -/
@[simp] theorem caseTwo_packedMuValue_J_1_0 :
    packedMuValue caseTwo .J (some 0) 0 = 0 := rfl

/-- The memory-six interpolation weight for block `J` from generated row `0` to column `1` is
`1372118 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_1_1 :
    packedMuValue caseTwo .J (some 0) 1 = (1372118 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `0` to column `2` is
`668847 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_1_2 :
    packedMuValue caseTwo .J (some 0) 2 = (668847 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `0` to column `3` is
`247838 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_1_3 :
    packedMuValue caseTwo .J (some 0) 3 = (247838 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `0` to column `4` is
`147529 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_1_4 :
    packedMuValue caseTwo .J (some 0) 4 = (147529 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `0` to column `5` is
`112453 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_1_5 :
    packedMuValue caseTwo .J (some 0) 5 = (112453 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `1` to column `0` is
`22186028 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_2_0 :
    packedMuValue caseTwo .J (some 1) 0 = (22186028 / 100000000) := rfl

/-- The omitted memory-six diagonal interpolation weight for block `J` at index `1` is zero. -/
@[simp] theorem caseTwo_packedMuValue_J_2_1 :
    packedMuValue caseTwo .J (some 1) 1 = 0 := rfl

/-- The memory-six interpolation weight for block `J` from generated row `1` to column `2` is
`1435357 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_2_2 :
    packedMuValue caseTwo .J (some 1) 2 = (1435357 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `1` to column `3` is
`464203 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_2_3 :
    packedMuValue caseTwo .J (some 1) 3 = (464203 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `1` to column `4` is
`230672 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_2_4 :
    packedMuValue caseTwo .J (some 1) 4 = (230672 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `1` to column `5` is
`126632 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_2_5 :
    packedMuValue caseTwo .J (some 1) 5 = (126632 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `2` to column `0` is
`255224 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_3_0 :
    packedMuValue caseTwo .J (some 2) 0 = (255224 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `2` to column `1` is
`299843 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_3_1 :
    packedMuValue caseTwo .J (some 2) 1 = (299843 / 100000000) := rfl

/-- The omitted memory-six diagonal interpolation weight for block `J` at index `2` is zero. -/
@[simp] theorem caseTwo_packedMuValue_J_3_2 :
    packedMuValue caseTwo .J (some 2) 2 = 0 := rfl

/-- The memory-six interpolation weight for block `J` from generated row `2` to column `3` is
`647878 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_3_3 :
    packedMuValue caseTwo .J (some 2) 3 = (647878 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `2` to column `4` is
`359011 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_3_4 :
    packedMuValue caseTwo .J (some 2) 4 = (359011 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `2` to column `5` is
`165175 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_3_5 :
    packedMuValue caseTwo .J (some 2) 5 = (165175 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `3` to column `0` is `91667
/ 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_4_0 :
    packedMuValue caseTwo .J (some 3) 0 = (91667 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `3` to column `1` is
`101875 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_4_1 :
    packedMuValue caseTwo .J (some 3) 1 = (101875 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `3` to column `2` is
`153361 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_4_2 :
    packedMuValue caseTwo .J (some 3) 2 = (153361 / 100000000) := rfl

/-- The omitted memory-six diagonal interpolation weight for block `J` at index `3` is zero. -/
@[simp] theorem caseTwo_packedMuValue_J_4_3 :
    packedMuValue caseTwo .J (some 3) 3 = 0 := rfl

/-- The memory-six interpolation weight for block `J` from generated row `3` to column `4` is
`336375 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_4_4 :
    packedMuValue caseTwo .J (some 3) 4 = (336375 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `3` to column `5` is
`222755 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_4_5 :
    packedMuValue caseTwo .J (some 3) 5 = (222755 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `4` to column `0` is `46034
/ 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_5_0 :
    packedMuValue caseTwo .J (some 4) 0 = (46034 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `4` to column `1` is `51560
/ 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_5_1 :
    packedMuValue caseTwo .J (some 4) 1 = (51560 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `4` to column `2` is
`102178 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_5_2 :
    packedMuValue caseTwo .J (some 4) 2 = (102178 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `4` to column `3` is
`136665 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_5_3 :
    packedMuValue caseTwo .J (some 4) 3 = (136665 / 100000000) := rfl

/-- The omitted memory-six diagonal interpolation weight for block `J` at index `4` is zero. -/
@[simp] theorem caseTwo_packedMuValue_J_5_4 :
    packedMuValue caseTwo .J (some 4) 4 = 0 := rfl

/-- The memory-six interpolation weight for block `J` from generated row `4` to column `5` is
`134963 / 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_5_5 :
    packedMuValue caseTwo .J (some 4) 5 = (134963 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `5` to column `0` is `22901
/ 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_6_0 :
    packedMuValue caseTwo .J (some 5) 0 = (22901 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `5` to column `1` is `23830
/ 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_6_1 :
    packedMuValue caseTwo .J (some 5) 1 = (23830 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `5` to column `2` is `32714
/ 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_6_2 :
    packedMuValue caseTwo .J (some 5) 2 = (32714 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `5` to column `3` is `86818
/ 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_6_3 :
    packedMuValue caseTwo .J (some 5) 3 = (86818 / 100000000) := rfl

/-- The memory-six interpolation weight for block `J` from generated row `5` to column `4` is `77509
/ 100000000`. -/
@[simp] theorem caseTwo_packedMuValue_J_6_4 :
    packedMuValue caseTwo .J (some 5) 4 = (77509 / 100000000) := rfl

/-- The omitted memory-six diagonal interpolation weight for block `J` at index `5` is zero. -/
@[simp] theorem caseTwo_packedMuValue_J_6_5 :
    packedMuValue caseTwo .J (some 5) 5 = 0 := rfl

/-- The entry at row `(0, 0)` and column `(0, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_0_0 :
    upperTriangleMatrix caseTwo .lower (0, 0) (0, 0) = (254526940 / 2000000000) := rfl

/-- The entry at row `(0, 0)` and column `(0, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_0_1 :
    upperTriangleMatrix caseTwo .lower (0, 0) (0, 1) = (-1773300 / 2000000000) := rfl

/-- The entry at row `(0, 0)` and column `(1, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_0_2 :
    upperTriangleMatrix caseTwo .lower (0, 0) (1, 0) = (-115651940 / 2000000000) := rfl

/-- The entry at row `(0, 0)` and column `(1, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_0_3 :
    upperTriangleMatrix caseTwo .lower (0, 0) (1, 1) = (233347933 / 2000000000) := rfl

/-- The entry at row `(0, 0)` and column `(2, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_0_4 :
    upperTriangleMatrix caseTwo .lower (0, 0) (2, 0) = (-206761880 / 2000000000) := rfl

/-- The entry at row `(0, 0)` and column `(2, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_0_5 :
    upperTriangleMatrix caseTwo .lower (0, 0) (2, 1) = (106990111 / 2000000000) := rfl

/-- The entry at row `(0, 0)` and column `(3, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_0_6 :
    upperTriangleMatrix caseTwo .lower (0, 0) (3, 0) = (80119360 / 2000000000) := rfl

/-- The entry at row `(0, 0)` and column `(3, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_0_7 :
    upperTriangleMatrix caseTwo .lower (0, 0) (3, 1) = (22397480 / 2000000000) := rfl

/-- The entry at row `(0, 0)` and column `(4, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_0_8 :
    upperTriangleMatrix caseTwo .lower (0, 0) (4, 0) = (1429780 / 2000000000) := rfl

/-- The entry at row `(0, 0)` and column `(4, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_0_9 :
    upperTriangleMatrix caseTwo .lower (0, 0) (4, 1) = (-19274240 / 2000000000) := rfl

/-- The entry at row `(0, 0)` and column `(5, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_0_10 :
    upperTriangleMatrix caseTwo .lower (0, 0) (5, 0) = (-3390940 / 2000000000) := rfl

/-- The entry at row `(0, 0)` and column `(5, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_0_11 :
    upperTriangleMatrix caseTwo .lower (0, 0) (5, 1) = (8666820 / 2000000000) := rfl

/-- The entry at row `(0, 1)` and column `(0, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_1_0 :
    upperTriangleMatrix caseTwo .lower (0, 1) (0, 0) = (-1773300 / 2000000000) := rfl

/-- The entry at row `(0, 1)` and column `(0, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_1_1 :
    upperTriangleMatrix caseTwo .lower (0, 1) (0, 1) = (267615550 / 2000000000) := rfl

/-- The entry at row `(0, 1)` and column `(1, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_1_2 :
    upperTriangleMatrix caseTwo .lower (0, 1) (1, 0) = (-105587253 / 2000000000) := rfl

/-- The entry at row `(0, 1)` and column `(1, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_1_3 :
    upperTriangleMatrix caseTwo .lower (0, 1) (1, 1) = (-34160840 / 2000000000) := rfl

/-- The entry at row `(0, 1)` and column `(2, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_1_4 :
    upperTriangleMatrix caseTwo .lower (0, 1) (2, 0) = (24380920 / 2000000000) := rfl

/-- The entry at row `(0, 1)` and column `(2, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_1_5 :
    upperTriangleMatrix caseTwo .lower (0, 1) (2, 1) = (-211999700 / 2000000000) := rfl

/-- The entry at row `(0, 1)` and column `(3, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_1_6 :
    upperTriangleMatrix caseTwo .lower (0, 1) (3, 0) = (82849553 / 2000000000) := rfl

/-- The entry at row `(0, 1)` and column `(3, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_1_7 :
    upperTriangleMatrix caseTwo .lower (0, 1) (3, 1) = (21758560 / 2000000000) := rfl

/-- The entry at row `(0, 1)` and column `(4, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_1_8 :
    upperTriangleMatrix caseTwo .lower (0, 1) (4, 0) = (686560 / 2000000000) := rfl

/-- The entry at row `(0, 1)` and column `(4, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_1_9 :
    upperTriangleMatrix caseTwo .lower (0, 1) (4, 1) = (-22396340 / 2000000000) := rfl

/-- The entry at row `(0, 1)` and column `(5, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_1_10 :
    upperTriangleMatrix caseTwo .lower (0, 1) (5, 0) = (-441240 / 2000000000) := rfl

/-- The entry at row `(0, 1)` and column `(5, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_1_11 :
    upperTriangleMatrix caseTwo .lower (0, 1) (5, 1) = (5546720 / 2000000000) := rfl

/-- The entry at row `(1, 0)` and column `(0, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_2_0 :
    upperTriangleMatrix caseTwo .lower (1, 0) (0, 0) = (-115651940 / 2000000000) := rfl

/-- The entry at row `(1, 0)` and column `(0, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_2_1 :
    upperTriangleMatrix caseTwo .lower (1, 0) (0, 1) = (-105587253 / 2000000000) := rfl

/-- The entry at row `(1, 0)` and column `(1, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_2_2 :
    upperTriangleMatrix caseTwo .lower (1, 0) (1, 0) = (210460900 / 2000000000) := rfl

/-- The entry at row `(1, 0)` and column `(1, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_2_3 :
    upperTriangleMatrix caseTwo .lower (1, 0) (1, 1) = (-317196584 / 2000000000) := rfl

/-- The entry at row `(1, 0)` and column `(2, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_2_4 :
    upperTriangleMatrix caseTwo .lower (1, 0) (2, 0) = (6992160 / 2000000000) := rfl

/-- The entry at row `(1, 0)` and column `(2, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_2_5 :
    upperTriangleMatrix caseTwo .lower (1, 0) (2, 1) = (23016720 / 2000000000) := rfl

/-- The entry at row `(1, 0)` and column `(3, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_2_6 :
    upperTriangleMatrix caseTwo .lower (1, 0) (3, 0) = (-180910100 / 2000000000) := rfl

/-- The entry at row `(1, 0)` and column `(3, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_2_7 :
    upperTriangleMatrix caseTwo .lower (1, 0) (3, 1) = (-1359880 / 2000000000) := rfl

/-- The entry at row `(1, 0)` and column `(4, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_2_8 :
    upperTriangleMatrix caseTwo .lower (1, 0) (4, 0) = (77233260 / 2000000000) := rfl

/-- The entry at row `(1, 0)` and column `(4, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_2_9 :
    upperTriangleMatrix caseTwo .lower (1, 0) (4, 1) = (28317080 / 2000000000) := rfl

/-- The entry at row `(1, 0)` and column `(5, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_2_10 :
    upperTriangleMatrix caseTwo .lower (1, 0) (5, 0) = (1860140 / 2000000000) := rfl

/-- The entry at row `(1, 0)` and column `(5, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_2_11 :
    upperTriangleMatrix caseTwo .lower (1, 0) (5, 1) = (-23460860 / 2000000000) := rfl

/-- The entry at row `(1, 1)` and column `(0, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_3_0 :
    upperTriangleMatrix caseTwo .lower (1, 1) (0, 0) = (233347933 / 2000000000) := rfl

/-- The entry at row `(1, 1)` and column `(0, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_3_1 :
    upperTriangleMatrix caseTwo .lower (1, 1) (0, 1) = (-34160840 / 2000000000) := rfl

/-- The entry at row `(1, 1)` and column `(1, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_3_2 :
    upperTriangleMatrix caseTwo .lower (1, 1) (1, 0) = (-317196584 / 2000000000) := rfl

/-- The entry at row `(1, 1)` and column `(1, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_3_3 :
    upperTriangleMatrix caseTwo .lower (1, 1) (1, 1) = (62340840 / 2000000000) := rfl

/-- The entry at row `(1, 1)` and column `(2, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_3_4 :
    upperTriangleMatrix caseTwo .lower (1, 1) (2, 0) = (92380500 / 2000000000) := rfl

/-- The entry at row `(1, 1)` and column `(2, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_3_5 :
    upperTriangleMatrix caseTwo .lower (1, 1) (2, 1) = (-4948140 / 2000000000) := rfl

/-- The entry at row `(1, 1)` and column `(3, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_3_6 :
    upperTriangleMatrix caseTwo .lower (1, 1) (3, 0) = (-56995260 / 2000000000) := rfl

/-- The entry at row `(1, 1)` and column `(3, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_3_7 :
    upperTriangleMatrix caseTwo .lower (1, 1) (3, 1) = (-41273200 / 2000000000) := rfl

/-- The entry at row `(1, 1)` and column `(4, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_3_8 :
    upperTriangleMatrix caseTwo .lower (1, 1) (4, 0) = (53053511 / 2000000000) := rfl

/-- The entry at row `(1, 1)` and column `(4, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_3_9 :
    upperTriangleMatrix caseTwo .lower (1, 1) (4, 1) = (20695420 / 2000000000) := rfl

/-- The entry at row `(1, 1)` and column `(5, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_3_10 :
    upperTriangleMatrix caseTwo .lower (1, 1) (5, 0) = (2848580 / 2000000000) := rfl

/-- The entry at row `(1, 1)` and column `(5, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_3_11 :
    upperTriangleMatrix caseTwo .lower (1, 1) (5, 1) = (-6319160 / 2000000000) := rfl

/-- The entry at row `(2, 0)` and column `(0, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_4_0 :
    upperTriangleMatrix caseTwo .lower (2, 0) (0, 0) = (-206761880 / 2000000000) := rfl

/-- The entry at row `(2, 0)` and column `(0, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_4_1 :
    upperTriangleMatrix caseTwo .lower (2, 0) (0, 1) = (24380920 / 2000000000) := rfl

/-- The entry at row `(2, 0)` and column `(1, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_4_2 :
    upperTriangleMatrix caseTwo .lower (2, 0) (1, 0) = (6992160 / 2000000000) := rfl

/-- The entry at row `(2, 0)` and column `(1, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_4_3 :
    upperTriangleMatrix caseTwo .lower (2, 0) (1, 1) = (92380500 / 2000000000) := rfl

/-- The entry at row `(2, 0)` and column `(2, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_4_4 :
    upperTriangleMatrix caseTwo .lower (2, 0) (2, 0) = (367497500 / 2000000000) := rfl

/-- The entry at row `(2, 0)` and column `(2, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_4_5 :
    upperTriangleMatrix caseTwo .lower (2, 0) (2, 1) = (-116658401 / 2000000000) := rfl

/-- The entry at row `(2, 0)` and column `(3, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_4_6 :
    upperTriangleMatrix caseTwo .lower (2, 0) (3, 0) = (-78694560 / 2000000000) := rfl

/-- The entry at row `(2, 0)` and column `(3, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_4_7 :
    upperTriangleMatrix caseTwo .lower (2, 0) (3, 1) = (-4591880 / 2000000000) := rfl

/-- The entry at row `(2, 0)` and column `(4, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_4_8 :
    upperTriangleMatrix caseTwo .lower (2, 0) (4, 0) = (-150829580 / 2000000000) := rfl

/-- The entry at row `(2, 0)` and column `(4, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_4_9 :
    upperTriangleMatrix caseTwo .lower (2, 0) (4, 1) = (-1358280 / 2000000000) := rfl

/-- The entry at row `(2, 0)` and column `(5, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_4_10 :
    upperTriangleMatrix caseTwo .lower (2, 0) (5, 0) = (58242960 / 2000000000) := rfl

/-- The entry at row `(2, 0)` and column `(5, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_4_11 :
    upperTriangleMatrix caseTwo .lower (2, 0) (5, 1) = (18281840 / 2000000000) := rfl

/-- The entry at row `(2, 1)` and column `(0, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_5_0 :
    upperTriangleMatrix caseTwo .lower (2, 1) (0, 0) = (106990111 / 2000000000) := rfl

/-- The entry at row `(2, 1)` and column `(0, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_5_1 :
    upperTriangleMatrix caseTwo .lower (2, 1) (0, 1) = (-211999700 / 2000000000) := rfl

/-- The entry at row `(2, 1)` and column `(1, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_5_2 :
    upperTriangleMatrix caseTwo .lower (2, 1) (1, 0) = (23016720 / 2000000000) := rfl

/-- The entry at row `(2, 1)` and column `(1, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_5_3 :
    upperTriangleMatrix caseTwo .lower (2, 1) (1, 1) = (-4948140 / 2000000000) := rfl

/-- The entry at row `(2, 1)` and column `(2, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_5_4 :
    upperTriangleMatrix caseTwo .lower (2, 1) (2, 0) = (-116658401 / 2000000000) := rfl

/-- The entry at row `(2, 1)` and column `(2, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_5_5 :
    upperTriangleMatrix caseTwo .lower (2, 1) (2, 1) = (253737411 / 2000000000) := rfl

/-- The entry at row `(2, 1)` and column `(3, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_5_6 :
    upperTriangleMatrix caseTwo .lower (2, 1) (3, 0) = (-2453280 / 2000000000) := rfl

/-- The entry at row `(2, 1)` and column `(3, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_5_7 :
    upperTriangleMatrix caseTwo .lower (2, 1) (3, 1) = (-30931720 / 2000000000) := rfl

/-- The entry at row `(2, 1)` and column `(4, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_5_8 :
    upperTriangleMatrix caseTwo .lower (2, 1) (4, 0) = (-43982680 / 2000000000) := rfl

/-- The entry at row `(2, 1)` and column `(4, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_5_9 :
    upperTriangleMatrix caseTwo .lower (2, 1) (4, 1) = (-32853620 / 2000000000) := rfl

/-- The entry at row `(2, 1)` and column `(5, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_5_10 :
    upperTriangleMatrix caseTwo .lower (2, 1) (5, 0) = (35386110 / 2000000000) := rfl

/-- The entry at row `(2, 1)` and column `(5, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_5_11 :
    upperTriangleMatrix caseTwo .lower (2, 1) (5, 1) = (15542660 / 2000000000) := rfl

/-- The entry at row `(3, 0)` and column `(0, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_6_0 :
    upperTriangleMatrix caseTwo .lower (3, 0) (0, 0) = (80119360 / 2000000000) := rfl

/-- The entry at row `(3, 0)` and column `(0, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_6_1 :
    upperTriangleMatrix caseTwo .lower (3, 0) (0, 1) = (82849553 / 2000000000) := rfl

/-- The entry at row `(3, 0)` and column `(1, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_6_2 :
    upperTriangleMatrix caseTwo .lower (3, 0) (1, 0) = (-180910100 / 2000000000) := rfl

/-- The entry at row `(3, 0)` and column `(1, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_6_3 :
    upperTriangleMatrix caseTwo .lower (3, 0) (1, 1) = (-56995260 / 2000000000) := rfl

/-- The entry at row `(3, 0)` and column `(2, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_6_4 :
    upperTriangleMatrix caseTwo .lower (3, 0) (2, 0) = (-78694560 / 2000000000) := rfl

/-- The entry at row `(3, 0)` and column `(2, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_6_5 :
    upperTriangleMatrix caseTwo .lower (3, 0) (2, 1) = (-2453280 / 2000000000) := rfl

/-- The entry at row `(3, 0)` and column `(3, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_6_6 :
    upperTriangleMatrix caseTwo .lower (3, 0) (3, 0) = (319380380 / 2000000000) := rfl

/-- The entry at row `(3, 0)` and column `(3, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_6_7 :
    upperTriangleMatrix caseTwo .lower (3, 0) (3, 1) = (1200900 / 2000000000) := rfl

/-- The entry at row `(3, 0)` and column `(4, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_6_8 :
    upperTriangleMatrix caseTwo .lower (3, 0) (4, 0) = (-73531000 / 2000000000) := rfl

/-- The entry at row `(3, 0)` and column `(4, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_6_9 :
    upperTriangleMatrix caseTwo .lower (3, 0) (4, 1) = (-872000 / 2000000000) := rfl

/-- The entry at row `(3, 0)` and column `(5, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_6_10 :
    upperTriangleMatrix caseTwo .lower (3, 0) (5, 0) = (-107123120 / 2000000000) := rfl

/-- The entry at row `(3, 0)` and column `(5, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_6_11 :
    upperTriangleMatrix caseTwo .lower (3, 0) (5, 1) = (-3171700 / 2000000000) := rfl

/-- The entry at row `(3, 1)` and column `(0, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_7_0 :
    upperTriangleMatrix caseTwo .lower (3, 1) (0, 0) = (22397480 / 2000000000) := rfl

/-- The entry at row `(3, 1)` and column `(0, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_7_1 :
    upperTriangleMatrix caseTwo .lower (3, 1) (0, 1) = (21758560 / 2000000000) := rfl

/-- The entry at row `(3, 1)` and column `(1, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_7_2 :
    upperTriangleMatrix caseTwo .lower (3, 1) (1, 0) = (-1359880 / 2000000000) := rfl

/-- The entry at row `(3, 1)` and column `(1, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_7_3 :
    upperTriangleMatrix caseTwo .lower (3, 1) (1, 1) = (-41273200 / 2000000000) := rfl

/-- The entry at row `(3, 1)` and column `(2, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_7_4 :
    upperTriangleMatrix caseTwo .lower (3, 1) (2, 0) = (-4591880 / 2000000000) := rfl

/-- The entry at row `(3, 1)` and column `(2, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_7_5 :
    upperTriangleMatrix caseTwo .lower (3, 1) (2, 1) = (-30931720 / 2000000000) := rfl

/-- The entry at row `(3, 1)` and column `(3, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_7_6 :
    upperTriangleMatrix caseTwo .lower (3, 1) (3, 0) = (1200900 / 2000000000) := rfl

/-- The entry at row `(3, 1)` and column `(3, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_7_7 :
    upperTriangleMatrix caseTwo .lower (3, 1) (3, 1) = (116489531 / 2000000000) := rfl

/-- The entry at row `(3, 1)` and column `(4, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_7_8 :
    upperTriangleMatrix caseTwo .lower (3, 1) (4, 0) = (-8015640 / 2000000000) := rfl

/-- The entry at row `(3, 1)` and column `(4, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_7_9 :
    upperTriangleMatrix caseTwo .lower (3, 1) (4, 1) = (-28196560 / 2000000000) := rfl

/-- The entry at row `(3, 1)` and column `(5, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_7_10 :
    upperTriangleMatrix caseTwo .lower (3, 1) (5, 0) = (-31569320 / 2000000000) := rfl

/-- The entry at row `(3, 1)` and column `(5, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_7_11 :
    upperTriangleMatrix caseTwo .lower (3, 1) (5, 1) = (-24046680 / 2000000000) := rfl

/-- The entry at row `(4, 0)` and column `(0, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_8_0 :
    upperTriangleMatrix caseTwo .lower (4, 0) (0, 0) = (1429780 / 2000000000) := rfl

/-- The entry at row `(4, 0)` and column `(0, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_8_1 :
    upperTriangleMatrix caseTwo .lower (4, 0) (0, 1) = (686560 / 2000000000) := rfl

/-- The entry at row `(4, 0)` and column `(1, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_8_2 :
    upperTriangleMatrix caseTwo .lower (4, 0) (1, 0) = (77233260 / 2000000000) := rfl

/-- The entry at row `(4, 0)` and column `(1, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_8_3 :
    upperTriangleMatrix caseTwo .lower (4, 0) (1, 1) = (53053511 / 2000000000) := rfl

/-- The entry at row `(4, 0)` and column `(2, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_8_4 :
    upperTriangleMatrix caseTwo .lower (4, 0) (2, 0) = (-150829580 / 2000000000) := rfl

/-- The entry at row `(4, 0)` and column `(2, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_8_5 :
    upperTriangleMatrix caseTwo .lower (4, 0) (2, 1) = (-43982680 / 2000000000) := rfl

/-- The entry at row `(4, 0)` and column `(3, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_8_6 :
    upperTriangleMatrix caseTwo .lower (4, 0) (3, 0) = (-73531000 / 2000000000) := rfl

/-- The entry at row `(4, 0)` and column `(3, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_8_7 :
    upperTriangleMatrix caseTwo .lower (4, 0) (3, 1) = (-8015640 / 2000000000) := rfl

/-- The entry at row `(4, 0)` and column `(4, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_8_8 :
    upperTriangleMatrix caseTwo .lower (4, 0) (4, 0) = (232208080 / 2000000000) := rfl

/-- The entry at row `(4, 0)` and column `(4, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_8_9 :
    upperTriangleMatrix caseTwo .lower (4, 0) (4, 1) = (-5733040 / 2000000000) := rfl

/-- The entry at row `(4, 0)` and column `(5, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_8_10 :
    upperTriangleMatrix caseTwo .lower (4, 0) (5, 0) = (-41518000 / 2000000000) := rfl

/-- The entry at row `(4, 0)` and column `(5, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_8_11 :
    upperTriangleMatrix caseTwo .lower (4, 0) (5, 1) = (5807920 / 2000000000) := rfl

/-- The entry at row `(4, 1)` and column `(0, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_9_0 :
    upperTriangleMatrix caseTwo .lower (4, 1) (0, 0) = (-19274240 / 2000000000) := rfl

/-- The entry at row `(4, 1)` and column `(0, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_9_1 :
    upperTriangleMatrix caseTwo .lower (4, 1) (0, 1) = (-22396340 / 2000000000) := rfl

/-- The entry at row `(4, 1)` and column `(1, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_9_2 :
    upperTriangleMatrix caseTwo .lower (4, 1) (1, 0) = (28317080 / 2000000000) := rfl

/-- The entry at row `(4, 1)` and column `(1, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_9_3 :
    upperTriangleMatrix caseTwo .lower (4, 1) (1, 1) = (20695420 / 2000000000) := rfl

/-- The entry at row `(4, 1)` and column `(2, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_9_4 :
    upperTriangleMatrix caseTwo .lower (4, 1) (2, 0) = (-1358280 / 2000000000) := rfl

/-- The entry at row `(4, 1)` and column `(2, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_9_5 :
    upperTriangleMatrix caseTwo .lower (4, 1) (2, 1) = (-32853620 / 2000000000) := rfl

/-- The entry at row `(4, 1)` and column `(3, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_9_6 :
    upperTriangleMatrix caseTwo .lower (4, 1) (3, 0) = (-872000 / 2000000000) := rfl

/-- The entry at row `(4, 1)` and column `(3, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_9_7 :
    upperTriangleMatrix caseTwo .lower (4, 1) (3, 1) = (-28196560 / 2000000000) := rfl

/-- The entry at row `(4, 1)` and column `(4, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_9_8 :
    upperTriangleMatrix caseTwo .lower (4, 1) (4, 0) = (-5733040 / 2000000000) := rfl

/-- The entry at row `(4, 1)` and column `(4, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_9_9 :
    upperTriangleMatrix caseTwo .lower (4, 1) (4, 1) = (70325555 / 2000000000) := rfl

/-- The entry at row `(4, 1)` and column `(5, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_9_10 :
    upperTriangleMatrix caseTwo .lower (4, 1) (5, 0) = (4798740 / 2000000000) := rfl

/-- The entry at row `(4, 1)` and column `(5, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_9_11 :
    upperTriangleMatrix caseTwo .lower (4, 1) (5, 1) = (-19629160 / 2000000000) := rfl

/-- The entry at row `(5, 0)` and column `(0, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_10_0 :
    upperTriangleMatrix caseTwo .lower (5, 0) (0, 0) = (-3390940 / 2000000000) := rfl

/-- The entry at row `(5, 0)` and column `(0, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_10_1 :
    upperTriangleMatrix caseTwo .lower (5, 0) (0, 1) = (-441240 / 2000000000) := rfl

/-- The entry at row `(5, 0)` and column `(1, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_10_2 :
    upperTriangleMatrix caseTwo .lower (5, 0) (1, 0) = (1860140 / 2000000000) := rfl

/-- The entry at row `(5, 0)` and column `(1, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_10_3 :
    upperTriangleMatrix caseTwo .lower (5, 0) (1, 1) = (2848580 / 2000000000) := rfl

/-- The entry at row `(5, 0)` and column `(2, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_10_4 :
    upperTriangleMatrix caseTwo .lower (5, 0) (2, 0) = (58242960 / 2000000000) := rfl

/-- The entry at row `(5, 0)` and column `(2, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_10_5 :
    upperTriangleMatrix caseTwo .lower (5, 0) (2, 1) = (35386110 / 2000000000) := rfl

/-- The entry at row `(5, 0)` and column `(3, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_10_6 :
    upperTriangleMatrix caseTwo .lower (5, 0) (3, 0) = (-107123120 / 2000000000) := rfl

/-- The entry at row `(5, 0)` and column `(3, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_10_7 :
    upperTriangleMatrix caseTwo .lower (5, 0) (3, 1) = (-31569320 / 2000000000) := rfl

/-- The entry at row `(5, 0)` and column `(4, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_10_8 :
    upperTriangleMatrix caseTwo .lower (5, 0) (4, 0) = (-41518000 / 2000000000) := rfl

/-- The entry at row `(5, 0)` and column `(4, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_10_9 :
    upperTriangleMatrix caseTwo .lower (5, 0) (4, 1) = (4798740 / 2000000000) := rfl

/-- The entry at row `(5, 0)` and column `(5, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_10_10 :
    upperTriangleMatrix caseTwo .lower (5, 0) (5, 0) = (153689580 / 2000000000) := rfl

/-- The entry at row `(5, 0)` and column `(5, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_10_11 :
    upperTriangleMatrix caseTwo .lower (5, 0) (5, 1) = (-2006000 / 2000000000) := rfl

/-- The entry at row `(5, 1)` and column `(0, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_11_0 :
    upperTriangleMatrix caseTwo .lower (5, 1) (0, 0) = (8666820 / 2000000000) := rfl

/-- The entry at row `(5, 1)` and column `(0, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_11_1 :
    upperTriangleMatrix caseTwo .lower (5, 1) (0, 1) = (5546720 / 2000000000) := rfl

/-- The entry at row `(5, 1)` and column `(1, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_11_2 :
    upperTriangleMatrix caseTwo .lower (5, 1) (1, 0) = (-23460860 / 2000000000) := rfl

/-- The entry at row `(5, 1)` and column `(1, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_11_3 :
    upperTriangleMatrix caseTwo .lower (5, 1) (1, 1) = (-6319160 / 2000000000) := rfl

/-- The entry at row `(5, 1)` and column `(2, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_11_4 :
    upperTriangleMatrix caseTwo .lower (5, 1) (2, 0) = (18281840 / 2000000000) := rfl

/-- The entry at row `(5, 1)` and column `(2, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_11_5 :
    upperTriangleMatrix caseTwo .lower (5, 1) (2, 1) = (15542660 / 2000000000) := rfl

/-- The entry at row `(5, 1)` and column `(3, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_11_6 :
    upperTriangleMatrix caseTwo .lower (5, 1) (3, 0) = (-3171700 / 2000000000) := rfl

/-- The entry at row `(5, 1)` and column `(3, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_11_7 :
    upperTriangleMatrix caseTwo .lower (5, 1) (3, 1) = (-24046680 / 2000000000) := rfl

/-- The entry at row `(5, 1)` and column `(4, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_11_8 :
    upperTriangleMatrix caseTwo .lower (5, 1) (4, 0) = (5807920 / 2000000000) := rfl

/-- The entry at row `(5, 1)` and column `(4, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_11_9 :
    upperTriangleMatrix caseTwo .lower (5, 1) (4, 1) = (-19629160 / 2000000000) := rfl

/-- The entry at row `(5, 1)` and column `(5, 0)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_11_10 :
    upperTriangleMatrix caseTwo .lower (5, 1) (5, 0) = (-2006000 / 2000000000) := rfl

/-- The entry at row `(5, 1)` and column `(5, 1)` of the
memory-six lower-endpoint principal block. -/
@[simp] theorem caseTwo_upperTriangleMatrix_lower_11_11 :
    upperTriangleMatrix caseTwo .lower (5, 1) (5, 1) = (59936690 / 2000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `2544838200 /
20000000000` at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_0_0 :
    upperTriangleMatrix caseTwo .upper (0, 0) (0, 0) = (2544838200 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-31792400 /
20000000000` at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_0_1 :
    upperTriangleMatrix caseTwo .upper (0, 0) (0, 1) = (-31792400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-1211982200 /
20000000000` at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_0_2 :
    upperTriangleMatrix caseTwo .upper (0, 0) (1, 0) = (-1211982200 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `2160136253 /
20000000000` at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_0_3 :
    upperTriangleMatrix caseTwo .upper (0, 0) (1, 1) = (2160136253 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-2026001400 /
20000000000` at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_0_4 :
    upperTriangleMatrix caseTwo .upper (0, 0) (2, 0) = (-2026001400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `1819261671 /
20000000000` at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_0_5 :
    upperTriangleMatrix caseTwo .upper (0, 0) (2, 1) = (1819261671 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `776680600 /
20000000000` at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_0_6 :
    upperTriangleMatrix caseTwo .upper (0, 0) (3, 0) = (776680600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `2153600 /
20000000000` at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_0_7 :
    upperTriangleMatrix caseTwo .upper (0, 0) (3, 1) = (2153600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `194908200 /
20000000000` at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_0_8 :
    upperTriangleMatrix caseTwo .upper (0, 0) (4, 0) = (194908200 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-177386000 /
20000000000` at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_0_9 :
    upperTriangleMatrix caseTwo .upper (0, 0) (4, 1) = (-177386000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-186383600 /
20000000000` at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_0_10 :
    upperTriangleMatrix caseTwo .upper (0, 0) (5, 0) = (-186383600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `74000400 /
20000000000` at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_0_11 :
    upperTriangleMatrix caseTwo .upper (0, 0) (5, 1) = (74000400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-31792400 /
20000000000` at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_1_0 :
    upperTriangleMatrix caseTwo .upper (0, 1) (0, 0) = (-31792400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `2713400510 /
20000000000` at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_1_1 :
    upperTriangleMatrix caseTwo .upper (0, 1) (0, 1) = (2713400510 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-1071484784 /
20000000000` at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_1_2 :
    upperTriangleMatrix caseTwo .upper (0, 1) (1, 0) = (-1071484784 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-147902600 /
20000000000` at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_1_3 :
    upperTriangleMatrix caseTwo .upper (0, 1) (1, 1) = (-147902600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `290227800 /
20000000000` at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_1_4 :
    upperTriangleMatrix caseTwo .upper (0, 1) (2, 0) = (290227800 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-2130206800 /
20000000000` at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_1_5 :
    upperTriangleMatrix caseTwo .upper (0, 1) (2, 1) = (-2130206800 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `784854584 /
20000000000` at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_1_6 :
    upperTriangleMatrix caseTwo .upper (0, 1) (3, 0) = (784854584 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `37485400 /
20000000000` at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_1_7 :
    upperTriangleMatrix caseTwo .upper (0, 1) (3, 1) = (37485400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `74390200 /
20000000000` at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_1_8 :
    upperTriangleMatrix caseTwo .upper (0, 1) (4, 0) = (74390200 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-231564000 /
20000000000` at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_1_9 :
    upperTriangleMatrix caseTwo .upper (0, 1) (4, 1) = (-231564000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-26576800 /
20000000000` at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_1_10 :
    upperTriangleMatrix caseTwo .upper (0, 1) (5, 0) = (-26576800 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `51347400 /
20000000000` at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_1_11 :
    upperTriangleMatrix caseTwo .upper (0, 1) (5, 1) = (51347400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-1211982200 /
20000000000` at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_2_0 :
    upperTriangleMatrix caseTwo .upper (1, 0) (0, 0) = (-1211982200 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-1071484784 /
20000000000` at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_2_1 :
    upperTriangleMatrix caseTwo .upper (1, 0) (0, 1) = (-1071484784 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `2300676400 /
20000000000` at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_2_2 :
    upperTriangleMatrix caseTwo .upper (1, 0) (1, 0) = (2300676400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-3148276263 /
20000000000` at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_2_3 :
    upperTriangleMatrix caseTwo .upper (1, 0) (1, 1) = (-3148276263 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-83720200 /
20000000000` at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_2_4 :
    upperTriangleMatrix caseTwo .upper (1, 0) (2, 0) = (-83720200 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-677112200 /
20000000000` at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_2_5 :
    upperTriangleMatrix caseTwo .upper (1, 0) (2, 1) = (-677112200 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-1824795600 /
20000000000` at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_2_6 :
    upperTriangleMatrix caseTwo .upper (1, 0) (3, 0) = (-1824795600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `715563600 /
20000000000` at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_2_7 :
    upperTriangleMatrix caseTwo .upper (1, 0) (3, 1) = (715563600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `608384600 /
20000000000` at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_2_8 :
    upperTriangleMatrix caseTwo .upper (1, 0) (4, 0) = (608384600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `52044200 /
20000000000` at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_2_9 :
    upperTriangleMatrix caseTwo .upper (1, 0) (4, 1) = (52044200 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `372293000 /
20000000000` at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_2_10 :
    upperTriangleMatrix caseTwo .upper (1, 0) (5, 0) = (372293000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-221987800 /
20000000000` at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_2_11 :
    upperTriangleMatrix caseTwo .upper (1, 0) (5, 1) = (-221987800 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `2160136253 /
20000000000` at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_3_0 :
    upperTriangleMatrix caseTwo .upper (1, 1) (0, 0) = (2160136253 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-147902600 /
20000000000` at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_3_1 :
    upperTriangleMatrix caseTwo .upper (1, 1) (0, 1) = (-147902600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-3148276263 /
20000000000` at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_3_2 :
    upperTriangleMatrix caseTwo .upper (1, 1) (1, 0) = (-3148276263 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `267812200 /
20000000000` at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_3_3 :
    upperTriangleMatrix caseTwo .upper (1, 1) (1, 1) = (267812200 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `1036524400 /
20000000000` at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_3_4 :
    upperTriangleMatrix caseTwo .upper (1, 1) (2, 0) = (1036524400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-70315600 /
20000000000` at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_3_5 :
    upperTriangleMatrix caseTwo .upper (1, 1) (2, 1) = (-70315600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-460541600 /
20000000000` at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_3_6 :
    upperTriangleMatrix caseTwo .upper (1, 1) (3, 0) = (-460541600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-65725600 /
20000000000` at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_3_7 :
    upperTriangleMatrix caseTwo .upper (1, 1) (3, 1) = (-65725600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `375392000 /
20000000000` at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_3_8 :
    upperTriangleMatrix caseTwo .upper (1, 1) (4, 0) = (375392000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `33054400 /
20000000000` at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_3_9 :
    upperTriangleMatrix caseTwo .upper (1, 1) (4, 1) = (33054400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `134433410 /
20000000000` at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_3_10 :
    upperTriangleMatrix caseTwo .upper (1, 1) (5, 0) = (134433410 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-53563000 /
20000000000` at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_3_11 :
    upperTriangleMatrix caseTwo .upper (1, 1) (5, 1) = (-53563000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-2026001400 /
20000000000` at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_4_0 :
    upperTriangleMatrix caseTwo .upper (2, 0) (0, 0) = (-2026001400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `290227800 /
20000000000` at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_4_1 :
    upperTriangleMatrix caseTwo .upper (2, 0) (0, 1) = (290227800 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-83720200 /
20000000000` at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_4_2 :
    upperTriangleMatrix caseTwo .upper (2, 0) (1, 0) = (-83720200 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `1036524400 /
20000000000` at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_4_3 :
    upperTriangleMatrix caseTwo .upper (2, 0) (1, 1) = (1036524400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `3862492000 /
20000000000` at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_4_4 :
    upperTriangleMatrix caseTwo .upper (2, 0) (2, 0) = (3862492000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-1189840871 /
20000000000` at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_4_5 :
    upperTriangleMatrix caseTwo .upper (2, 0) (2, 1) = (-1189840871 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-667753400 /
20000000000` at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_4_6 :
    upperTriangleMatrix caseTwo .upper (2, 0) (3, 0) = (-667753400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-612361600 /
20000000000` at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_4_7 :
    upperTriangleMatrix caseTwo .upper (2, 0) (3, 1) = (-612361600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-1540082600 /
20000000000` at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_4_8 :
    upperTriangleMatrix caseTwo .upper (2, 0) (4, 0) = (-1540082600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `652009600 /
20000000000` at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_4_9 :
    upperTriangleMatrix caseTwo .upper (2, 0) (4, 1) = (652009600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `53086000 /
20000000000` at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_4_10 :
    upperTriangleMatrix caseTwo .upper (2, 0) (5, 0) = (53086000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-42752600 /
20000000000` at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_4_11 :
    upperTriangleMatrix caseTwo .upper (2, 0) (5, 1) = (-42752600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `1819261671 /
20000000000` at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_5_0 :
    upperTriangleMatrix caseTwo .upper (2, 1) (0, 0) = (1819261671 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-2130206800 /
20000000000` at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_5_1 :
    upperTriangleMatrix caseTwo .upper (2, 1) (0, 1) = (-2130206800 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-677112200 /
20000000000` at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_5_2 :
    upperTriangleMatrix caseTwo .upper (2, 1) (1, 0) = (-677112200 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-70315600 /
20000000000` at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_5_3 :
    upperTriangleMatrix caseTwo .upper (2, 1) (1, 1) = (-70315600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-1189840871 /
20000000000` at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_5_4 :
    upperTriangleMatrix caseTwo .upper (2, 1) (2, 0) = (-1189840871 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `2235571641 /
20000000000` at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_5_5 :
    upperTriangleMatrix caseTwo .upper (2, 1) (2, 1) = (2235571641 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `222416000 /
20000000000` at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_5_6 :
    upperTriangleMatrix caseTwo .upper (2, 1) (3, 0) = (222416000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-133660400 /
20000000000` at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_5_7 :
    upperTriangleMatrix caseTwo .upper (2, 1) (3, 1) = (-133660400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-368482800 /
20000000000` at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_5_8 :
    upperTriangleMatrix caseTwo .upper (2, 1) (4, 0) = (-368482800 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-41759000 /
20000000000` at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_5_9 :
    upperTriangleMatrix caseTwo .upper (2, 1) (4, 1) = (-41759000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `44041000 /
20000000000` at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_5_10 :
    upperTriangleMatrix caseTwo .upper (2, 1) (5, 0) = (44041000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `15470000 /
20000000000` at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_5_11 :
    upperTriangleMatrix caseTwo .upper (2, 1) (5, 1) = (15470000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `776680600 /
20000000000` at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_6_0 :
    upperTriangleMatrix caseTwo .upper (3, 0) (0, 0) = (776680600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `784854584 /
20000000000` at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_6_1 :
    upperTriangleMatrix caseTwo .upper (3, 0) (0, 1) = (784854584 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-1824795600 /
20000000000` at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_6_2 :
    upperTriangleMatrix caseTwo .upper (3, 0) (1, 0) = (-1824795600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-460541600 /
20000000000` at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_6_3 :
    upperTriangleMatrix caseTwo .upper (3, 0) (1, 1) = (-460541600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-667753400 /
20000000000` at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_6_4 :
    upperTriangleMatrix caseTwo .upper (3, 0) (2, 0) = (-667753400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `222416000 /
20000000000` at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_6_5 :
    upperTriangleMatrix caseTwo .upper (3, 0) (2, 1) = (222416000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `2767305600 /
20000000000` at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_6_6 :
    upperTriangleMatrix caseTwo .upper (3, 0) (3, 0) = (2767305600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-212665600 /
20000000000` at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_6_7 :
    upperTriangleMatrix caseTwo .upper (3, 0) (3, 1) = (-212665600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-577267000 /
20000000000` at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_6_8 :
    upperTriangleMatrix caseTwo .upper (3, 0) (4, 0) = (-577267000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-526893200 /
20000000000` at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_6_9 :
    upperTriangleMatrix caseTwo .upper (3, 0) (4, 1) = (-526893200 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-349559400 /
20000000000` at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_6_10 :
    upperTriangleMatrix caseTwo .upper (3, 0) (5, 0) = (-349559400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `583450519 /
20000000000` at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_6_11 :
    upperTriangleMatrix caseTwo .upper (3, 0) (5, 1) = (583450519 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `2153600 /
20000000000` at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_7_0 :
    upperTriangleMatrix caseTwo .upper (3, 1) (0, 0) = (2153600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `37485400 /
20000000000` at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_7_1 :
    upperTriangleMatrix caseTwo .upper (3, 1) (0, 1) = (37485400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `715563600 /
20000000000` at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_7_2 :
    upperTriangleMatrix caseTwo .upper (3, 1) (1, 0) = (715563600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-65725600 /
20000000000` at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_7_3 :
    upperTriangleMatrix caseTwo .upper (3, 1) (1, 1) = (-65725600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-612361600 /
20000000000` at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_7_4 :
    upperTriangleMatrix caseTwo .upper (3, 1) (2, 0) = (-612361600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-133660400 /
20000000000` at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_7_5 :
    upperTriangleMatrix caseTwo .upper (3, 1) (2, 1) = (-133660400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-212665600 /
20000000000` at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_7_6 :
    upperTriangleMatrix caseTwo .upper (3, 1) (3, 0) = (-212665600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `556338561 /
20000000000` at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_7_7 :
    upperTriangleMatrix caseTwo .upper (3, 1) (3, 1) = (556338561 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `141198000 /
20000000000` at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_7_8 :
    upperTriangleMatrix caseTwo .upper (3, 1) (4, 0) = (141198000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-133909200 /
20000000000` at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_7_9 :
    upperTriangleMatrix caseTwo .upper (3, 1) (4, 1) = (-133909200 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-34000600 /
20000000000` at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_7_10 :
    upperTriangleMatrix caseTwo .upper (3, 1) (5, 0) = (-34000600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-18701600 /
20000000000` at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_7_11 :
    upperTriangleMatrix caseTwo .upper (3, 1) (5, 1) = (-18701600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `194908200 /
20000000000` at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_8_0 :
    upperTriangleMatrix caseTwo .upper (4, 0) (0, 0) = (194908200 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `74390200 /
20000000000` at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_8_1 :
    upperTriangleMatrix caseTwo .upper (4, 0) (0, 1) = (74390200 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `608384600 /
20000000000` at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_8_2 :
    upperTriangleMatrix caseTwo .upper (4, 0) (1, 0) = (608384600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `375392000 /
20000000000` at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_8_3 :
    upperTriangleMatrix caseTwo .upper (4, 0) (1, 1) = (375392000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-1540082600 /
20000000000` at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_8_4 :
    upperTriangleMatrix caseTwo .upper (4, 0) (2, 0) = (-1540082600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-368482800 /
20000000000` at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_8_5 :
    upperTriangleMatrix caseTwo .upper (4, 0) (2, 1) = (-368482800 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-577267000 /
20000000000` at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_8_6 :
    upperTriangleMatrix caseTwo .upper (4, 0) (3, 0) = (-577267000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `141198000 /
20000000000` at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_8_7 :
    upperTriangleMatrix caseTwo .upper (4, 0) (3, 1) = (141198000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `1919344400 /
20000000000` at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_8_8 :
    upperTriangleMatrix caseTwo .upper (4, 0) (4, 0) = (1919344400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-81723000 /
20000000000` at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_8_9 :
    upperTriangleMatrix caseTwo .upper (4, 0) (4, 1) = (-81723000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-229493400 /
20000000000` at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_8_10 :
    upperTriangleMatrix caseTwo .upper (4, 0) (5, 0) = (-229493400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-384899519 /
20000000000` at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_8_11 :
    upperTriangleMatrix caseTwo .upper (4, 0) (5, 1) = (-384899519 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-177386000 /
20000000000` at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_9_0 :
    upperTriangleMatrix caseTwo .upper (4, 1) (0, 0) = (-177386000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-231564000 /
20000000000` at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_9_1 :
    upperTriangleMatrix caseTwo .upper (4, 1) (0, 1) = (-231564000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `52044200 /
20000000000` at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_9_2 :
    upperTriangleMatrix caseTwo .upper (4, 1) (1, 0) = (52044200 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `33054400 /
20000000000` at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_9_3 :
    upperTriangleMatrix caseTwo .upper (4, 1) (1, 1) = (33054400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `652009600 /
20000000000` at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_9_4 :
    upperTriangleMatrix caseTwo .upper (4, 1) (2, 0) = (652009600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-41759000 /
20000000000` at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_9_5 :
    upperTriangleMatrix caseTwo .upper (4, 1) (2, 1) = (-41759000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-526893200 /
20000000000` at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_9_6 :
    upperTriangleMatrix caseTwo .upper (4, 1) (3, 0) = (-526893200 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-133909200 /
20000000000` at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_9_7 :
    upperTriangleMatrix caseTwo .upper (4, 1) (3, 1) = (-133909200 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-81723000 /
20000000000` at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_9_8 :
    upperTriangleMatrix caseTwo .upper (4, 1) (4, 0) = (-81723000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `276219965 /
20000000000` at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_9_9 :
    upperTriangleMatrix caseTwo .upper (4, 1) (4, 1) = (276219965 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `84315600 /
20000000000` at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_9_10 :
    upperTriangleMatrix caseTwo .upper (4, 1) (5, 0) = (84315600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-128369400 /
20000000000` at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_9_11 :
    upperTriangleMatrix caseTwo .upper (4, 1) (5, 1) = (-128369400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-186383600 /
20000000000` at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_10_0 :
    upperTriangleMatrix caseTwo .upper (5, 0) (0, 0) = (-186383600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-26576800 /
20000000000` at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_10_1 :
    upperTriangleMatrix caseTwo .upper (5, 0) (0, 1) = (-26576800 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `372293000 /
20000000000` at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_10_2 :
    upperTriangleMatrix caseTwo .upper (5, 0) (1, 0) = (372293000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `134433410 /
20000000000` at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_10_3 :
    upperTriangleMatrix caseTwo .upper (5, 0) (1, 1) = (134433410 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `53086000 /
20000000000` at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_10_4 :
    upperTriangleMatrix caseTwo .upper (5, 0) (2, 0) = (53086000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `44041000 /
20000000000` at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_10_5 :
    upperTriangleMatrix caseTwo .upper (5, 0) (2, 1) = (44041000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-349559400 /
20000000000` at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_10_6 :
    upperTriangleMatrix caseTwo .upper (5, 0) (3, 0) = (-349559400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-34000600 /
20000000000` at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_10_7 :
    upperTriangleMatrix caseTwo .upper (5, 0) (3, 1) = (-34000600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-229493400 /
20000000000` at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_10_8 :
    upperTriangleMatrix caseTwo .upper (5, 0) (4, 0) = (-229493400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `84315600 /
20000000000` at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_10_9 :
    upperTriangleMatrix caseTwo .upper (5, 0) (4, 1) = (84315600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `255811600 /
20000000000` at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_10_10 :
    upperTriangleMatrix caseTwo .upper (5, 0) (5, 0) = (255811600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-35386000 /
20000000000` at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_10_11 :
    upperTriangleMatrix caseTwo .upper (5, 0) (5, 1) = (-35386000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `74000400 /
20000000000` at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_11_0 :
    upperTriangleMatrix caseTwo .upper (5, 1) (0, 0) = (74000400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `51347400 /
20000000000` at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_11_1 :
    upperTriangleMatrix caseTwo .upper (5, 1) (0, 1) = (51347400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-221987800 /
20000000000` at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_11_2 :
    upperTriangleMatrix caseTwo .upper (5, 1) (1, 0) = (-221987800 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-53563000 /
20000000000` at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_11_3 :
    upperTriangleMatrix caseTwo .upper (5, 1) (1, 1) = (-53563000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-42752600 /
20000000000` at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_11_4 :
    upperTriangleMatrix caseTwo .upper (5, 1) (2, 0) = (-42752600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `15470000 /
20000000000` at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_11_5 :
    upperTriangleMatrix caseTwo .upper (5, 1) (2, 1) = (15470000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `583450519 /
20000000000` at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_11_6 :
    upperTriangleMatrix caseTwo .upper (5, 1) (3, 0) = (583450519 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-18701600 /
20000000000` at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_11_7 :
    upperTriangleMatrix caseTwo .upper (5, 1) (3, 1) = (-18701600 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-384899519 /
20000000000` at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_11_8 :
    upperTriangleMatrix caseTwo .upper (5, 1) (4, 0) = (-384899519 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-128369400 /
20000000000` at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_11_9 :
    upperTriangleMatrix caseTwo .upper (5, 1) (4, 1) = (-128369400 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `-35386000 /
20000000000` at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_11_10 :
    upperTriangleMatrix caseTwo .upper (5, 1) (5, 0) = (-35386000 / 20000000000) := rfl

/-- The upper-endpoint principal block of the memory-six certificate has entry `343203470 /
20000000000` at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem caseTwo_upperTriangleMatrix_upper_11_11 :
    upperTriangleMatrix caseTwo .upper (5, 1) (5, 1) = (343203470 / 20000000000) := rfl

/-- The lower parameter endpoint of `caseThree` is `187 / 100`. -/
@[simp] theorem caseThree_gammaLower :
    caseThree.gammaLower = (187 / 100) := rfl

/-- The upper parameter endpoint of `caseThree` is `47 / 25`. -/
@[simp] theorem caseThree_gammaUpper :
    caseThree.gammaUpper = (47 / 25) := rfl

/-- The rational parameter `ω` of `caseThree` is `2907189 / 1000000000`. -/
@[simp] theorem caseThree_omega :
    caseThree.omega = (2907189 / 1000000000) := rfl

/-- The rational parameter `ε` of `caseThree` is `1 / 5000`. -/
@[simp] theorem caseThree_epsilon :
    caseThree.epsilon = (1 / 5000) := rfl

/-- The rational parameter `ζ` of `caseThree` is `1 / 5000`. -/
@[simp] theorem caseThree_zeta :
    caseThree.zeta = (1 / 5000) := rfl

/-- The endpoint parameter selected by `.lower` for `caseThree` is `187 / 100`. -/
@[simp] theorem caseThree_endpointGamma_lower :
    endpointGamma caseThree .lower = (187 / 100) := rfl

/-- The upper parameter endpoint selected from the memory-eight certificate is `47 / 25`. -/
@[simp] theorem caseThree_endpointGamma_upper :
    endpointGamma caseThree .upper = (47 / 25) := rfl

/-- The negative-direction lag weight of `caseThree` for block `F` at index `0` is `96 /
30000000000`. -/
@[simp] theorem caseThree_lagMinusValue_F_0 :
    lagMinusValue caseThree .F 0 = (96 / 30000000000) := rfl

/-- The negative-direction lag weight of `caseThree` for block `F` at index `1` is `3245626857 /
30000000000`. -/
@[simp] theorem caseThree_lagMinusValue_F_1 :
    lagMinusValue caseThree .F 1 = (3245626857 / 30000000000) := rfl

/-- The negative-direction lag weight of `caseThree` for block `F` at index `2` is `93 /
30000000000`. -/
@[simp] theorem caseThree_lagMinusValue_F_2 :
    lagMinusValue caseThree .F 2 = (93 / 30000000000) := rfl

/-- The negative-direction lag weight of `caseThree` for block `F` at index `3` is `530203728 /
30000000000`. -/
@[simp] theorem caseThree_lagMinusValue_F_3 :
    lagMinusValue caseThree .F 3 = (530203728 / 30000000000) := rfl

/-- The negative-direction lag weight of `caseThree` for block `F` at index `4` is `165 /
30000000000`. -/
@[simp] theorem caseThree_lagMinusValue_F_4 :
    lagMinusValue caseThree .F 4 = (165 / 30000000000) := rfl

/-- The negative-direction lag weight of `caseThree` for block `F` at index `5` is `49669905 /
30000000000`. -/
@[simp] theorem caseThree_lagMinusValue_F_5 :
    lagMinusValue caseThree .F 5 = (49669905 / 30000000000) := rfl

/-- The negative-direction lag weight of `caseThree` for block `F` at index `6` is `306 /
30000000000`. -/
@[simp] theorem caseThree_lagMinusValue_F_6 :
    lagMinusValue caseThree .F 6 = (306 / 30000000000) := rfl

/-- The negative-direction lag weight of `caseThree` for block `F` at index `7` is `42995103 /
30000000000`. -/
@[simp] theorem caseThree_lagMinusValue_F_7 :
    lagMinusValue caseThree .F 7 = (42995103 / 30000000000) := rfl

/-- The positive-direction lag weight of `caseThree` for block `F` at index `0` is `225 /
30000000000`. -/
@[simp] theorem caseThree_lagPlusValue_F_0 :
    lagPlusValue caseThree .F 0 = (225 / 30000000000) := rfl

/-- The positive-direction lag weight of `caseThree` for block `F` at index `1` is `3101627889 /
30000000000`. -/
@[simp] theorem caseThree_lagPlusValue_F_1 :
    lagPlusValue caseThree .F 1 = (3101627889 / 30000000000) := rfl

/-- The positive-direction lag weight of `caseThree` for block `F` at index `2` is `462267435 /
30000000000`. -/
@[simp] theorem caseThree_lagPlusValue_F_2 :
    lagPlusValue caseThree .F 2 = (462267435 / 30000000000) := rfl

/-- The positive-direction lag weight of `caseThree` for block `F` at index `3` is `149196462 /
30000000000`. -/
@[simp] theorem caseThree_lagPlusValue_F_3 :
    lagPlusValue caseThree .F 3 = (149196462 / 30000000000) := rfl

/-- The positive-direction lag weight of `caseThree` for block `F` at index `4` is `89994132 /
30000000000`. -/
@[simp] theorem caseThree_lagPlusValue_F_4 :
    lagPlusValue caseThree .F 4 = (89994132 / 30000000000) := rfl

/-- The positive-direction lag weight of `caseThree` for block `F` at index `5` is `11529 /
30000000000`. -/
@[simp] theorem caseThree_lagPlusValue_F_5 :
    lagPlusValue caseThree .F 5 = (11529 / 30000000000) := rfl

/-- The positive-direction lag weight of `caseThree` for block `F` at index `6` is `27642477 /
30000000000`. -/
@[simp] theorem caseThree_lagPlusValue_F_6 :
    lagPlusValue caseThree .F 6 = (27642477 / 30000000000) := rfl

/-- The positive-direction lag weight of `caseThree` for block `F` at index `7` is `54885078 /
30000000000`. -/
@[simp] theorem caseThree_lagPlusValue_F_7 :
    lagPlusValue caseThree .F 7 = (54885078 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from the origin to column `0` is
`230305839 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_0_0 :
    packedMuValue caseThree .F none 0 = (230305839 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from the origin to column `1` is
`306966930 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_0_1 :
    packedMuValue caseThree .F none 1 = (306966930 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from the origin to column `2` is
`121284624 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_0_2 :
    packedMuValue caseThree .F none 2 = (121284624 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from the origin to column `3` is
`62426331 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_0_3 :
    packedMuValue caseThree .F none 3 = (62426331 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from the origin to column `4` is
`30303063 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_0_4 :
    packedMuValue caseThree .F none 4 = (30303063 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from the origin to column `5` is
`11748927 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_0_5 :
    packedMuValue caseThree .F none 5 = (11748927 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from the origin to column `6` is `9065097
/ 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_0_6 :
    packedMuValue caseThree .F none 6 = (9065097 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from the origin to column `7` is `9060918
/ 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_0_7 :
    packedMuValue caseThree .F none 7 = (9060918 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `0` to column `0` is
`0`. -/
@[simp] theorem caseThree_packedMuValue_F_1_0 :
    packedMuValue caseThree .F (some 0) 0 = 0 := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `0` to column `1` is
`695081670 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_1_1 :
    packedMuValue caseThree .F (some 0) 1 = (695081670 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `0` to column `2` is
`116261280 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_1_2 :
    packedMuValue caseThree .F (some 0) 2 = (116261280 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `0` to column `3` is
`27613503 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_1_3 :
    packedMuValue caseThree .F (some 0) 3 = (27613503 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `0` to column `4` is
`22239273 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_1_4 :
    packedMuValue caseThree .F (some 0) 4 = (22239273 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `0` to column `5` is
`6479907 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_1_5 :
    packedMuValue caseThree .F (some 0) 5 = (6479907 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `0` to column `6` is
`6887172 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_1_6 :
    packedMuValue caseThree .F (some 0) 6 = (6887172 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `0` to column `7` is
`3881157 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_1_7 :
    packedMuValue caseThree .F (some 0) 7 = (3881157 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `1` to column `0` is
`491429085 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_2_0 :
    packedMuValue caseThree .F (some 1) 0 = (491429085 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `1` to column `1` is
`0`. -/
@[simp] theorem caseThree_packedMuValue_F_2_1 :
    packedMuValue caseThree .F (some 1) 1 = 0 := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `1` to column `2` is
`530796618 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_2_2 :
    packedMuValue caseThree .F (some 1) 2 = (530796618 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `1` to column `3` is
`163592337 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_2_3 :
    packedMuValue caseThree .F (some 1) 3 = (163592337 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `1` to column `4` is
`50561448 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_2_4 :
    packedMuValue caseThree .F (some 1) 4 = (50561448 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `1` to column `5` is
`19506627 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_2_5 :
    packedMuValue caseThree .F (some 1) 5 = (19506627 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `1` to column `6` is
`9450891 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_2_6 :
    packedMuValue caseThree .F (some 1) 6 = (9450891 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `1` to column `7` is
`14488767 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_2_7 :
    packedMuValue caseThree .F (some 1) 7 = (14488767 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `2` to column `0` is
`358759662 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_3_0 :
    packedMuValue caseThree .F (some 2) 0 = (358759662 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `2` to column `1` is
`65531268 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_3_1 :
    packedMuValue caseThree .F (some 2) 1 = (65531268 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `2` to column `2` is
`0`. -/
@[simp] theorem caseThree_packedMuValue_F_3_2 :
    packedMuValue caseThree .F (some 2) 2 = 0 := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `2` to column `3` is
`62752836 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_3_3 :
    packedMuValue caseThree .F (some 2) 3 = (62752836 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `2` to column `4` is
`82165251 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_3_4 :
    packedMuValue caseThree .F (some 2) 4 = (82165251 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `2` to column `5` is
`12345129 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_3_5 :
    packedMuValue caseThree .F (some 2) 5 = (12345129 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `2` to column `6` is
`8384724 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_3_6 :
    packedMuValue caseThree .F (some 2) 6 = (8384724 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `2` to column `7` is
`5056458 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_3_7 :
    packedMuValue caseThree .F (some 2) 7 = (5056458 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `3` to column `0` is
`71546571 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_4_0 :
    packedMuValue caseThree .F (some 3) 0 = (71546571 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `3` to column `1` is
`444435096 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_4_1 :
    packedMuValue caseThree .F (some 3) 1 = (444435096 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `3` to column `2` is
`10412952 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_4_2 :
    packedMuValue caseThree .F (some 3) 2 = (10412952 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `3` to column `3` is
`0`. -/
@[simp] theorem caseThree_packedMuValue_F_4_3 :
    packedMuValue caseThree .F (some 3) 3 = 0 := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `3` to column `4` is
`10659036 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_4_4 :
    packedMuValue caseThree .F (some 3) 4 = (10659036 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `3` to column `5` is
`39394851 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_4_5 :
    packedMuValue caseThree .F (some 3) 5 = (39394851 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `3` to column `6` is
`22115715 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_4_6 :
    packedMuValue caseThree .F (some 3) 6 = (22115715 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `3` to column `7` is
`7462611 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_4_7 :
    packedMuValue caseThree .F (some 3) 7 = (7462611 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `4` to column `0` is
`23380131 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_5_0 :
    packedMuValue caseThree .F (some 4) 0 = (23380131 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `4` to column `1` is
`15095010 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_5_1 :
    packedMuValue caseThree .F (some 4) 1 = (15095010 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `4` to column `2` is
`30885900 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_5_2 :
    packedMuValue caseThree .F (some 4) 2 = (30885900 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `4` to column `3` is
`4689765 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_5_3 :
    packedMuValue caseThree .F (some 4) 3 = (4689765 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `4` to column `4` is
`0`. -/
@[simp] theorem caseThree_packedMuValue_F_5_4 :
    packedMuValue caseThree .F (some 4) 4 = 0 := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `4` to column `5` is
`4548951 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_5_5 :
    packedMuValue caseThree .F (some 4) 5 = (4548951 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `4` to column `6` is
`32011050 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_5_6 :
    packedMuValue caseThree .F (some 4) 6 = (32011050 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `4` to column `7` is
`5620644 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_5_7 :
    packedMuValue caseThree .F (some 4) 7 = (5620644 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `5` to column `0` is
`21530091 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_6_0 :
    packedMuValue caseThree .F (some 5) 0 = (21530091 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `5` to column `1` is
`29445003 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_6_1 :
    packedMuValue caseThree .F (some 5) 1 = (29445003 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `5` to column `2` is
`4272000 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_6_2 :
    packedMuValue caseThree .F (some 5) 2 = (4272000 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `5` to column `3` is
`32416227 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_6_3 :
    packedMuValue caseThree .F (some 5) 3 = (32416227 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `5` to column `4` is
`2073834 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_6_4 :
    packedMuValue caseThree .F (some 5) 4 = (2073834 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `5` to column `5` is
`0`. -/
@[simp] theorem caseThree_packedMuValue_F_6_5 :
    packedMuValue caseThree .F (some 5) 5 = 0 := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `5` to column `6` is
`2438376 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_6_6 :
    packedMuValue caseThree .F (some 5) 6 = (2438376 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `5` to column `7` is
`8871891 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_6_7 :
    packedMuValue caseThree .F (some 5) 7 = (8871891 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `6` to column `0` is
`6966636 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_7_0 :
    packedMuValue caseThree .F (some 6) 0 = (6966636 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `6` to column `1` is
`8167869 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_7_1 :
    packedMuValue caseThree .F (some 6) 1 = (8167869 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `6` to column `2` is
`7470744 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_7_2 :
    packedMuValue caseThree .F (some 6) 2 = (7470744 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `6` to column `3` is
`2226153 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_7_3 :
    packedMuValue caseThree .F (some 6) 3 = (2226153 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `6` to column `4` is
`15464208 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_7_4 :
    packedMuValue caseThree .F (some 6) 4 = (15464208 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `6` to column `5` is
`1137645 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_7_5 :
    packedMuValue caseThree .F (some 6) 5 = (1137645 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `6` to column `6` is
`0`. -/
@[simp] theorem caseThree_packedMuValue_F_7_6 :
    packedMuValue caseThree .F (some 6) 6 = 0 := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `6` to column `7` is
`1070697 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_7_7 :
    packedMuValue caseThree .F (some 6) 7 = (1070697 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `7` to column `0` is
`6671124 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_8_0 :
    packedMuValue caseThree .F (some 7) 0 = (6671124 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `7` to column `1` is
`5827404 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_8_1 :
    packedMuValue caseThree .F (some 7) 1 = (5827404 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `7` to column `2` is
`3508026 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_8_2 :
    packedMuValue caseThree .F (some 7) 2 = (3508026 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `7` to column `3` is
`6167592 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_8_3 :
    packedMuValue caseThree .F (some 7) 3 = (6167592 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `7` to column `4` is
`1178478 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_8_4 :
    packedMuValue caseThree .F (some 7) 4 = (1178478 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `7` to column `5` is
`12887502 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_8_5 :
    packedMuValue caseThree .F (some 7) 5 = (12887502 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `7` to column `6` is
`784089 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_F_8_6 :
    packedMuValue caseThree .F (some 7) 6 = (784089 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `F` from generated row `7` to column `7` is
`0`. -/
@[simp] theorem caseThree_packedMuValue_F_8_7 :
    packedMuValue caseThree .F (some 7) 7 = 0 := rfl

/-- The negative-direction lag weight of `caseThree` for block `J` at index `0` is `64389 /
30000000000`. -/
@[simp] theorem caseThree_lagMinusValue_J_0 :
    lagMinusValue caseThree .J 0 = (64389 / 30000000000) := rfl

/-- The negative-direction lag weight of `caseThree` for block `J` at index `1` is `7672453198 /
30000000000`. -/
@[simp] theorem caseThree_lagMinusValue_J_1 :
    lagMinusValue caseThree .J 1 = (7672453198 / 30000000000) := rfl

/-- The negative-direction lag weight of `caseThree` for block `J` at index `2` is `825 /
30000000000`. -/
@[simp] theorem caseThree_lagMinusValue_J_2 :
    lagMinusValue caseThree .J 2 = (825 / 30000000000) := rfl

/-- The negative-direction lag weight of `caseThree` for block `J` at index `3` is `531 /
30000000000`. -/
@[simp] theorem caseThree_lagMinusValue_J_3 :
    lagMinusValue caseThree .J 3 = (531 / 30000000000) := rfl

/-- The negative-direction lag weight of `caseThree` for block `J` at index `4` is `309 /
30000000000`. -/
@[simp] theorem caseThree_lagMinusValue_J_4 :
    lagMinusValue caseThree .J 4 = (309 / 30000000000) := rfl

/-- The negative-direction lag weight of `caseThree` for block `J` at index `5` is `243 /
30000000000`. -/
@[simp] theorem caseThree_lagMinusValue_J_5 :
    lagMinusValue caseThree .J 5 = (243 / 30000000000) := rfl

/-- The negative-direction lag weight of `caseThree` for block `J` at index `6` is `219 /
30000000000`. -/
@[simp] theorem caseThree_lagMinusValue_J_6 :
    lagMinusValue caseThree .J 6 = (219 / 30000000000) := rfl

/-- The negative-direction lag weight of `caseThree` for block `J` at index `7` is `501 /
30000000000`. -/
@[simp] theorem caseThree_lagMinusValue_J_7 :
    lagMinusValue caseThree .J 7 = (501 / 30000000000) := rfl

/-- The positive-direction lag weight of `caseThree` for block `J` at index `0` is `14340426911 /
30000000000`. -/
@[simp] theorem caseThree_lagPlusValue_J_0 :
    lagPlusValue caseThree .J 0 = (14340426911 / 30000000000) := rfl

/-- The positive-direction lag weight of `caseThree` for block `J` at index `1` is `1026 /
30000000000`. -/
@[simp] theorem caseThree_lagPlusValue_J_1 :
    lagPlusValue caseThree .J 1 = (1026 / 30000000000) := rfl

/-- The positive-direction lag weight of `caseThree` for block `J` at index `2` is `3753 /
30000000000`. -/
@[simp] theorem caseThree_lagPlusValue_J_2 :
    lagPlusValue caseThree .J 2 = (3753 / 30000000000) := rfl

/-- The positive-direction lag weight of `caseThree` for block `J` at index `3` is `984 /
30000000000`. -/
@[simp] theorem caseThree_lagPlusValue_J_3 :
    lagPlusValue caseThree .J 3 = (984 / 30000000000) := rfl

/-- The positive-direction lag weight of `caseThree` for block `J` at index `4` is `10041 /
30000000000`. -/
@[simp] theorem caseThree_lagPlusValue_J_4 :
    lagPlusValue caseThree .J 4 = (10041 / 30000000000) := rfl

/-- The positive-direction lag weight of `caseThree` for block `J` at index `5` is `3375 /
30000000000`. -/
@[simp] theorem caseThree_lagPlusValue_J_5 :
    lagPlusValue caseThree .J 5 = (3375 / 30000000000) := rfl

/-- The positive-direction lag weight of `caseThree` for block `J` at index `6` is `145693314 /
30000000000`. -/
@[simp] theorem caseThree_lagPlusValue_J_6 :
    lagPlusValue caseThree .J 6 = (145693314 / 30000000000) := rfl

/-- The positive-direction lag weight of `caseThree` for block `J` at index `7` is `3231 /
30000000000`. -/
@[simp] theorem caseThree_lagPlusValue_J_7 :
    lagPlusValue caseThree .J 7 = (3231 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from the origin to column `0` is
`543264441 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_0_0 :
    packedMuValue caseThree .J none 0 = (543264441 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from the origin to column `1` is
`118564074 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_0_1 :
    packedMuValue caseThree .J none 1 = (118564074 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from the origin to column `2` is
`51054735 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_0_2 :
    packedMuValue caseThree .J none 2 = (51054735 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from the origin to column `3` is
`31456008 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_0_3 :
    packedMuValue caseThree .J none 3 = (31456008 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from the origin to column `4` is
`21472431 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_0_4 :
    packedMuValue caseThree .J none 4 = (21472431 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from the origin to column `5` is
`16054335 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_0_5 :
    packedMuValue caseThree .J none 5 = (16054335 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from the origin to column `6` is
`11308782 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_0_6 :
    packedMuValue caseThree .J none 6 = (11308782 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from the origin to column `7` is `2636139
/ 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_0_7 :
    packedMuValue caseThree .J none 7 = (2636139 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `0` to column `0` is
`0`. -/
@[simp] theorem caseThree_packedMuValue_J_1_0 :
    packedMuValue caseThree .J (some 0) 0 = 0 := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `0` to column `1` is
`282612162 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_1_1 :
    packedMuValue caseThree .J (some 0) 1 = (282612162 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `0` to column `2` is
`130154991 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_1_2 :
    packedMuValue caseThree .J (some 0) 2 = (130154991 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `0` to column `3` is
`61735254 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_1_3 :
    packedMuValue caseThree .J (some 0) 3 = (61735254 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `0` to column `4` is
`33097461 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_1_4 :
    packedMuValue caseThree .J (some 0) 4 = (33097461 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `0` to column `5` is
`25724397 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_1_5 :
    packedMuValue caseThree .J (some 0) 5 = (25724397 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `0` to column `6` is
`16553337 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_1_6 :
    packedMuValue caseThree .J (some 0) 6 = (16553337 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `0` to column `7` is
`3122136 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_1_7 :
    packedMuValue caseThree .J (some 0) 7 = (3122136 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `1` to column `0` is
`7215811393 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_2_0 :
    packedMuValue caseThree .J (some 1) 0 = (7215811393 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `1` to column `1` is
`0`. -/
@[simp] theorem caseThree_packedMuValue_J_2_1 :
    packedMuValue caseThree .J (some 1) 1 = 0 := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `1` to column `2` is
`345493818 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_2_2 :
    packedMuValue caseThree .J (some 1) 2 = (345493818 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `1` to column `3` is
`106425447 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_2_3 :
    packedMuValue caseThree .J (some 1) 3 = (106425447 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `1` to column `4` is
`47691729 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_2_4 :
    packedMuValue caseThree .J (some 1) 4 = (47691729 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `1` to column `5` is
`28372536 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_2_5 :
    packedMuValue caseThree .J (some 1) 5 = (28372536 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `1` to column `6` is
`23345706 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_2_6 :
    packedMuValue caseThree .J (some 1) 6 = (23345706 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `1` to column `7` is
`3383931 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_2_7 :
    packedMuValue caseThree .J (some 1) 7 = (3383931 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `2` to column `0` is
`43434084 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_3_0 :
    packedMuValue caseThree .J (some 2) 0 = (43434084 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `2` to column `1` is
`54618543 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_3_1 :
    packedMuValue caseThree .J (some 2) 1 = (54618543 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `2` to column `2` is
`0`. -/
@[simp] theorem caseThree_packedMuValue_J_3_2 :
    packedMuValue caseThree .J (some 2) 2 = 0 := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `2` to column `3` is
`158055912 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_3_3 :
    packedMuValue caseThree .J (some 2) 3 = (158055912 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `2` to column `4` is
`94030335 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_3_4 :
    packedMuValue caseThree .J (some 2) 4 = (94030335 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `2` to column `5` is
`45141342 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_3_5 :
    packedMuValue caseThree .J (some 2) 5 = (45141342 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `2` to column `6` is
`20914788 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_3_6 :
    packedMuValue caseThree .J (some 2) 6 = (20914788 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `2` to column `7` is
`3825306 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_3_7 :
    packedMuValue caseThree .J (some 2) 7 = (3825306 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `3` to column `0` is
`19965546 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_4_0 :
    packedMuValue caseThree .J (some 3) 0 = (19965546 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `3` to column `1` is
`23051637 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_4_1 :
    packedMuValue caseThree .J (some 3) 1 = (23051637 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `3` to column `2` is
`43101795 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_4_2 :
    packedMuValue caseThree .J (some 3) 2 = (43101795 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `3` to column `3` is
`0`. -/
@[simp] theorem caseThree_packedMuValue_J_4_3 :
    packedMuValue caseThree .J (some 3) 3 = 0 := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `3` to column `4` is
`68476938 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_4_4 :
    packedMuValue caseThree .J (some 3) 4 = (68476938 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `3` to column `5` is
`45646575 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_4_5 :
    packedMuValue caseThree .J (some 3) 5 = (45646575 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `3` to column `6` is
`30166563 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_4_6 :
    packedMuValue caseThree .J (some 3) 6 = (30166563 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `3` to column `7` is
`3865485 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_4_7 :
    packedMuValue caseThree .J (some 3) 7 = (3865485 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `4` to column `0` is
`7181043 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_5_0 :
    packedMuValue caseThree .J (some 4) 0 = (7181043 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `4` to column `1` is
`8075490 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_5_1 :
    packedMuValue caseThree .J (some 4) 1 = (8075490 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `4` to column `2` is
`15209445 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_5_2 :
    packedMuValue caseThree .J (some 4) 2 = (15209445 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `4` to column `3` is
`20939430 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_5_3 :
    packedMuValue caseThree .J (some 4) 3 = (20939430 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `4` to column `4` is
`0`. -/
@[simp] theorem caseThree_packedMuValue_J_5_4 :
    packedMuValue caseThree .J (some 4) 4 = 0 := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `4` to column `5` is
`47876541 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_5_5 :
    packedMuValue caseThree .J (some 4) 5 = (47876541 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `4` to column `6` is
`33874026 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_5_6 :
    packedMuValue caseThree .J (some 4) 6 = (33874026 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `4` to column `7` is
`5207127 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_5_7 :
    packedMuValue caseThree .J (some 4) 7 = (5207127 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `5` to column `0` is
`4041483 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_6_0 :
    packedMuValue caseThree .J (some 5) 0 = (4041483 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `5` to column `1` is
`4202823 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_6_1 :
    packedMuValue caseThree .J (some 5) 1 = (4202823 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `5` to column `2` is
`5608878 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_6_2 :
    packedMuValue caseThree .J (some 5) 2 = (5608878 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `5` to column `3` is
`10118616 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_6_3 :
    packedMuValue caseThree .J (some 5) 3 = (10118616 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `5` to column `4` is
`12775608 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_6_4 :
    packedMuValue caseThree .J (some 5) 4 = (12775608 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `5` to column `5` is
`0`. -/
@[simp] theorem caseThree_packedMuValue_J_6_5 :
    packedMuValue caseThree .J (some 5) 5 = 0 := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `5` to column `6` is
`38208855 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_6_6 :
    packedMuValue caseThree .J (some 5) 6 = (38208855 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `5` to column `7` is
`5851314 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_6_7 :
    packedMuValue caseThree .J (some 5) 7 = (5851314 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `6` to column `0` is
`2504190 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_7_0 :
    packedMuValue caseThree .J (some 6) 0 = (2504190 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `6` to column `1` is
`2613930 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_7_1 :
    packedMuValue caseThree .J (some 6) 1 = (2613930 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `6` to column `2` is
`3286329 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_7_2 :
    packedMuValue caseThree .J (some 6) 2 = (3286329 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `6` to column `3` is
`4208574 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_7_3 :
    packedMuValue caseThree .J (some 6) 3 = (4208574 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `6` to column `4` is
`9856644 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_7_4 :
    packedMuValue caseThree .J (some 6) 4 = (9856644 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `6` to column `5` is
`11382849 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_7_5 :
    packedMuValue caseThree .J (some 6) 5 = (11382849 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `6` to column `6` is
`0`. -/
@[simp] theorem caseThree_packedMuValue_J_7_6 :
    packedMuValue caseThree .J (some 6) 6 = 0 := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `6` to column `7` is
`6123543 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_7_7 :
    packedMuValue caseThree .J (some 6) 7 = (6123543 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `7` to column `0` is
`1393464 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_8_0 :
    packedMuValue caseThree .J (some 7) 0 = (1393464 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `7` to column `1` is
`1410573 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_8_1 :
    packedMuValue caseThree .J (some 7) 1 = (1410573 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `7` to column `2` is
`1647783 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_8_2 :
    packedMuValue caseThree .J (some 7) 2 = (1647783 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `7` to column `3` is
`2090292 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_8_3 :
    packedMuValue caseThree .J (some 7) 3 = (2090292 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `7` to column `4` is
`2818596 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_8_4 :
    packedMuValue caseThree .J (some 7) 4 = (2818596 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `7` to column `5` is
`9834501 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_8_5 :
    packedMuValue caseThree .J (some 7) 5 = (9834501 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `7` to column `6` is
`13548357 / 30000000000`. -/
@[simp] theorem caseThree_packedMuValue_J_8_6 :
    packedMuValue caseThree .J (some 7) 6 = (13548357 / 30000000000) := rfl

/-- The interpolation weight of `caseThree` for block `J` from generated row `7` to column `7` is
`0`. -/
@[simp] theorem caseThree_packedMuValue_J_8_7 :
    packedMuValue caseThree .J (some 7) 7 = 0 := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 0)` and column `(0, 0)` is
`772295477400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_0_0 :
    upperTriangleMatrix caseThree .lower (0, 0) (0, 0) = (772295477400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 0)` and column `(0, 1)` is
`12694638600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_0_1 :
    upperTriangleMatrix caseThree .lower (0, 0) (0, 1) = (12694638600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 0)` and column `(1, 0)` is
`-363005567400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_0_2 :
    upperTriangleMatrix caseThree .lower (0, 0) (1, 0) = (-363005567400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 0)` and column `(1, 1)` is
`714575807215 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_0_3 :
    upperTriangleMatrix caseThree .lower (0, 0) (1, 1) = (714575807215 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 0)` and column `(2, 0)` is
`-633586894200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_0_4 :
    upperTriangleMatrix caseThree .lower (0, 0) (2, 0) = (-633586894200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 0)` and column `(2, 1)` is
`604755181587 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_0_5 :
    upperTriangleMatrix caseThree .lower (0, 0) (2, 1) = (604755181587 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 0)` and column `(3, 0)` is
`236174983200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_0_6 :
    upperTriangleMatrix caseThree .lower (0, 0) (3, 0) = (236174983200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 0)` and column `(3, 1)` is
`11843548800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_0_7 :
    upperTriangleMatrix caseThree .lower (0, 0) (3, 1) = (11843548800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 0)` and column `(4, 0)` is
`-13752265200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_0_8 :
    upperTriangleMatrix caseThree .lower (0, 0) (4, 0) = (-13752265200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 0)` and column `(4, 1)` is
`-100888978200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_0_9 :
    upperTriangleMatrix caseThree .lower (0, 0) (4, 1) = (-100888978200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 0)` and column `(5, 0)` is
`4602519000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_0_10 :
    upperTriangleMatrix caseThree .lower (0, 0) (5, 0) = (4602519000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 0)` and column `(5, 1)` is
`23006980800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_0_11 :
    upperTriangleMatrix caseThree .lower (0, 0) (5, 1) = (23006980800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 0)` and column `(6, 0)` is
`11621706000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_0_12 :
    upperTriangleMatrix caseThree .lower (0, 0) (6, 0) = (11621706000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 0)` and column `(6, 1)` is
`-13248870000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_0_13 :
    upperTriangleMatrix caseThree .lower (0, 0) (6, 1) = (-13248870000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 0)` and column `(7, 0)` is
`3243203400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_0_14 :
    upperTriangleMatrix caseThree .lower (0, 0) (7, 0) = (3243203400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 0)` and column `(7, 1)` is
`15571258800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_0_15 :
    upperTriangleMatrix caseThree .lower (0, 0) (7, 1) = (15571258800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 1)` and column `(0, 0)` is
`12694638600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_1_0 :
    upperTriangleMatrix caseThree .lower (0, 1) (0, 0) = (12694638600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 1)` and column `(0, 1)` is
`785575989552 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_1_1 :
    upperTriangleMatrix caseThree .lower (0, 1) (0, 1) = (785575989552 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 1)` and column `(1, 0)` is
`-382549245501 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_1_2 :
    upperTriangleMatrix caseThree .lower (0, 1) (1, 0) = (-382549245501 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 1)` and column `(1, 1)` is
`-46267972200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_1_3 :
    upperTriangleMatrix caseThree .lower (0, 1) (1, 1) = (-46267972200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 1)` and column `(2, 0)` is
`130963502400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_1_4 :
    upperTriangleMatrix caseThree .lower (0, 1) (2, 0) = (130963502400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 1)` and column `(2, 1)` is
`-633179071800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_1_5 :
    upperTriangleMatrix caseThree .lower (0, 1) (2, 1) = (-633179071800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 1)` and column `(3, 0)` is
`244520039301 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_1_6 :
    upperTriangleMatrix caseThree .lower (0, 1) (3, 0) = (244520039301 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 1)` and column `(3, 1)` is
`9247297200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_1_7 :
    upperTriangleMatrix caseThree .lower (0, 1) (3, 1) = (9247297200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 1)` and column `(4, 0)` is
`-15502293600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_1_8 :
    upperTriangleMatrix caseThree .lower (0, 1) (4, 0) = (-15502293600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 1)` and column `(4, 1)` is
`-105177669600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_1_9 :
    upperTriangleMatrix caseThree .lower (0, 1) (4, 1) = (-105177669600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 1)` and column `(5, 0)` is
`6058514400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_1_10 :
    upperTriangleMatrix caseThree .lower (0, 1) (5, 0) = (6058514400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 1)` and column `(5, 1)` is
`26395256400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_1_11 :
    upperTriangleMatrix caseThree .lower (0, 1) (5, 1) = (26395256400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 1)` and column `(6, 0)` is
`3407652000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_1_12 :
    upperTriangleMatrix caseThree .lower (0, 1) (6, 0) = (3407652000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 1)` and column `(6, 1)` is
`-14039725200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_1_13 :
    upperTriangleMatrix caseThree .lower (0, 1) (6, 1) = (-14039725200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 1)` and column `(7, 0)` is
`2823515400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_1_14 :
    upperTriangleMatrix caseThree .lower (0, 1) (7, 0) = (2823515400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(0, 1)` and column `(7, 1)` is
`1157683800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_1_15 :
    upperTriangleMatrix caseThree .lower (0, 1) (7, 1) = (1157683800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 0)` and column `(0, 0)` is
`-363005567400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_2_0 :
    upperTriangleMatrix caseThree .lower (1, 0) (0, 0) = (-363005567400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 0)` and column `(0, 1)` is
`-382549245501 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_2_1 :
    upperTriangleMatrix caseThree .lower (1, 0) (0, 1) = (-382549245501 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 0)` and column `(1, 0)` is
`676595824200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_2_2 :
    upperTriangleMatrix caseThree .lower (1, 0) (1, 0) = (676595824200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 0)` and column `(1, 1)` is
`-1046572457215 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_2_3 :
    upperTriangleMatrix caseThree .lower (1, 0) (1, 1) = (-1046572457215 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 0)` and column `(2, 0)` is
`-2931998400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_2_4 :
    upperTriangleMatrix caseThree .lower (1, 0) (2, 0) = (-2931998400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 0)` and column `(2, 1)` is
`-192854888400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_2_5 :
    upperTriangleMatrix caseThree .lower (1, 0) (2, 1) = (-192854888400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 0)` and column `(3, 0)` is
`-550191128400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_2_6 :
    upperTriangleMatrix caseThree .lower (1, 0) (3, 0) = (-550191128400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 0)` and column `(3, 1)` is
`264205395627 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_2_7 :
    upperTriangleMatrix caseThree .lower (1, 0) (3, 1) = (264205395627 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 0)` and column `(4, 0)` is
`239739066600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_2_8 :
    upperTriangleMatrix caseThree .lower (1, 0) (4, 0) = (239739066600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 0)` and column `(4, 1)` is
`52912050000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_2_9 :
    upperTriangleMatrix caseThree .lower (1, 0) (4, 1) = (52912050000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 0)` and column `(5, 0)` is
`-10576156200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_2_10 :
    upperTriangleMatrix caseThree .lower (1, 0) (5, 0) = (-10576156200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 0)` and column `(5, 1)` is
`-126587997000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_2_11 :
    upperTriangleMatrix caseThree .lower (1, 0) (5, 1) = (-126587997000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 0)` and column `(6, 0)` is
`-2724828000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_2_12 :
    upperTriangleMatrix caseThree .lower (1, 0) (6, 0) = (-2724828000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 0)` and column `(6, 1)` is
`22927739400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_2_13 :
    upperTriangleMatrix caseThree .lower (1, 0) (6, 1) = (22927739400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 0)` and column `(7, 0)` is
`12605697600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_2_14 :
    upperTriangleMatrix caseThree .lower (1, 0) (7, 0) = (12605697600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 0)` and column `(7, 1)` is
`-12810752400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_2_15 :
    upperTriangleMatrix caseThree .lower (1, 0) (7, 1) = (-12810752400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 1)` and column `(0, 0)` is
`714575807215 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_3_0 :
    upperTriangleMatrix caseThree .lower (1, 1) (0, 0) = (714575807215 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 1)` and column `(0, 1)` is
`-46267972200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_3_1 :
    upperTriangleMatrix caseThree .lower (1, 1) (0, 1) = (-46267972200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 1)` and column `(1, 0)` is
`-1046572457215 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_3_2 :
    upperTriangleMatrix caseThree .lower (1, 1) (1, 0) = (-1046572457215 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 1)` and column `(1, 1)` is
`86664550323 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_3_3 :
    upperTriangleMatrix caseThree .lower (1, 1) (1, 1) = (86664550323 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 1)` and column `(2, 0)` is
`327782340000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_3_4 :
    upperTriangleMatrix caseThree .lower (1, 1) (2, 0) = (327782340000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 1)` and column `(2, 1)` is
`-13917958800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_3_5 :
    upperTriangleMatrix caseThree .lower (1, 1) (2, 1) = (-13917958800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 1)` and column `(3, 0)` is
`-112429629000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_3_6 :
    upperTriangleMatrix caseThree .lower (1, 1) (3, 0) = (-112429629000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 1)` and column `(3, 1)` is
`-35088864000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_3_7 :
    upperTriangleMatrix caseThree .lower (1, 1) (3, 1) = (-35088864000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 1)` and column `(4, 0)` is
`142048728000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_3_8 :
    upperTriangleMatrix caseThree .lower (1, 1) (4, 0) = (142048728000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 1)` and column `(4, 1)` is
`16145995800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_3_9 :
    upperTriangleMatrix caseThree .lower (1, 1) (4, 1) = (16145995800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 1)` and column `(5, 0)` is
`-19332423600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_3_10 :
    upperTriangleMatrix caseThree .lower (1, 1) (5, 0) = (-19332423600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 1)` and column `(5, 1)` is
`-29215544400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_3_11 :
    upperTriangleMatrix caseThree .lower (1, 1) (5, 1) = (-29215544400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 1)` and column `(6, 0)` is
`-8218059000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_3_12 :
    upperTriangleMatrix caseThree .lower (1, 1) (6, 0) = (-8218059000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 1)` and column `(6, 1)` is
`27262288200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_3_13 :
    upperTriangleMatrix caseThree .lower (1, 1) (6, 1) = (27262288200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 1)` and column `(7, 0)` is
`6128242800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_3_14 :
    upperTriangleMatrix caseThree .lower (1, 1) (7, 0) = (6128242800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(1, 1)` and column `(7, 1)` is
`-6159186600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_3_15 :
    upperTriangleMatrix caseThree .lower (1, 1) (7, 1) = (-6159186600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 0)` and column `(0, 0)` is
`-633586894200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_4_0 :
    upperTriangleMatrix caseThree .lower (2, 0) (0, 0) = (-633586894200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 0)` and column `(0, 1)` is
`130963502400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_4_1 :
    upperTriangleMatrix caseThree .lower (2, 0) (0, 1) = (130963502400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 0)` and column `(1, 0)` is
`-2931998400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_4_2 :
    upperTriangleMatrix caseThree .lower (2, 0) (1, 0) = (-2931998400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 0)` and column `(1, 1)` is
`327782340000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_4_3 :
    upperTriangleMatrix caseThree .lower (2, 0) (1, 1) = (327782340000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 0)` and column `(2, 0)` is
`1193412346200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_4_4 :
    upperTriangleMatrix caseThree .lower (2, 0) (2, 0) = (1193412346200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 0)` and column `(2, 1)` is
`-445113171756 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_4_5 :
    upperTriangleMatrix caseThree .lower (2, 0) (2, 1) = (-445113171756 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 0)` and column `(3, 0)` is
`-283355539200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_4_6 :
    upperTriangleMatrix caseThree .lower (2, 0) (3, 0) = (-283355539200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 0)` and column `(3, 1)` is
`-215571129600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_4_7 :
    upperTriangleMatrix caseThree .lower (2, 0) (3, 1) = (-215571129600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 0)` and column `(4, 0)` is
`-467698994400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_4_8 :
    upperTriangleMatrix caseThree .lower (2, 0) (4, 0) = (-467698994400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 0)` and column `(4, 1)` is
`243563776815 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_4_9 :
    upperTriangleMatrix caseThree .lower (2, 0) (4, 1) = (243563776815 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 0)` and column `(5, 0)` is
`203045545800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_4_10 :
    upperTriangleMatrix caseThree .lower (2, 0) (5, 0) = (203045545800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 0)` and column `(5, 1)` is
`39456931800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_4_11 :
    upperTriangleMatrix caseThree .lower (2, 0) (5, 1) = (39456931800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 0)` and column `(6, 0)` is
`2484614400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_4_12 :
    upperTriangleMatrix caseThree .lower (2, 0) (6, 0) = (2484614400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 0)` and column `(6, 1)` is
`-100491954000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_4_13 :
    upperTriangleMatrix caseThree .lower (2, 0) (6, 1) = (-100491954000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 0)` and column `(7, 0)` is
`-34618832400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_4_14 :
    upperTriangleMatrix caseThree .lower (2, 0) (7, 0) = (-34618832400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 0)` and column `(7, 1)` is
`15577231800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_4_15 :
    upperTriangleMatrix caseThree .lower (2, 0) (7, 1) = (15577231800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 1)` and column `(0, 0)` is
`604755181587 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_5_0 :
    upperTriangleMatrix caseThree .lower (2, 1) (0, 0) = (604755181587 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 1)` and column `(0, 1)` is
`-633179071800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_5_1 :
    upperTriangleMatrix caseThree .lower (2, 1) (0, 1) = (-633179071800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 1)` and column `(1, 0)` is
`-192854888400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_5_2 :
    upperTriangleMatrix caseThree .lower (2, 1) (1, 0) = (-192854888400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 1)` and column `(1, 1)` is
`-13917958800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_5_3 :
    upperTriangleMatrix caseThree .lower (2, 1) (1, 1) = (-13917958800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 1)` and column `(2, 0)` is
`-445113171756 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_5_4 :
    upperTriangleMatrix caseThree .lower (2, 1) (2, 0) = (-445113171756 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 1)` and column `(2, 1)` is
`692940273984 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_5_5 :
    upperTriangleMatrix caseThree .lower (2, 1) (2, 1) = (692940273984 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 1)` and column `(3, 0)` is
`30169648200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_5_6 :
    upperTriangleMatrix caseThree .lower (2, 1) (3, 0) = (30169648200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 1)` and column `(3, 1)` is
`-47567164200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_5_7 :
    upperTriangleMatrix caseThree .lower (2, 1) (3, 1) = (-47567164200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 1)` and column `(4, 0)` is
`-94988528400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_5_8 :
    upperTriangleMatrix caseThree .lower (2, 1) (4, 0) = (-94988528400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 1)` and column `(4, 1)` is
`-33519187800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_5_9 :
    upperTriangleMatrix caseThree .lower (2, 1) (4, 1) = (-33519187800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 1)` and column `(5, 0)` is
`115435098969 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_5_10 :
    upperTriangleMatrix caseThree .lower (2, 1) (5, 0) = (115435098969 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 1)` and column `(5, 1)` is
`12987981000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_5_11 :
    upperTriangleMatrix caseThree .lower (2, 1) (5, 1) = (12987981000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 1)` and column `(6, 0)` is
`-7377188400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_5_12 :
    upperTriangleMatrix caseThree .lower (2, 1) (6, 0) = (-7377188400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 1)` and column `(6, 1)` is
`-21235099800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_5_13 :
    upperTriangleMatrix caseThree .lower (2, 1) (6, 1) = (-21235099800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 1)` and column `(7, 0)` is
`-11897491800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_5_14 :
    upperTriangleMatrix caseThree .lower (2, 1) (7, 0) = (-11897491800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(2, 1)` and column `(7, 1)` is
`20450531400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_5_15 :
    upperTriangleMatrix caseThree .lower (2, 1) (7, 1) = (20450531400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 0)` and column `(0, 0)` is
`236174983200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_6_0 :
    upperTriangleMatrix caseThree .lower (3, 0) (0, 0) = (236174983200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 0)` and column `(0, 1)` is
`244520039301 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_6_1 :
    upperTriangleMatrix caseThree .lower (3, 0) (0, 1) = (244520039301 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 0)` and column `(1, 0)` is
`-550191128400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_6_2 :
    upperTriangleMatrix caseThree .lower (3, 0) (1, 0) = (-550191128400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 0)` and column `(1, 1)` is
`-112429629000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_6_3 :
    upperTriangleMatrix caseThree .lower (3, 0) (1, 1) = (-112429629000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 0)` and column `(2, 0)` is
`-283355539200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_6_4 :
    upperTriangleMatrix caseThree .lower (3, 0) (2, 0) = (-283355539200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 0)` and column `(2, 1)` is
`30169648200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_6_5 :
    upperTriangleMatrix caseThree .lower (3, 0) (2, 1) = (30169648200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 0)` and column `(3, 0)` is
`1081047348000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_6_6 :
    upperTriangleMatrix caseThree .lower (3, 0) (3, 0) = (1081047348000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 0)` and column `(3, 1)` is
`-55854317400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_6_7 :
    upperTriangleMatrix caseThree .lower (3, 0) (3, 1) = (-55854317400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 0)` and column `(4, 0)` is
`-263830927800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_6_8 :
    upperTriangleMatrix caseThree .lower (3, 0) (4, 0) = (-263830927800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 0)` and column `(4, 1)` is
`-188258061000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_6_9 :
    upperTriangleMatrix caseThree .lower (3, 0) (4, 1) = (-188258061000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 0)` and column `(5, 0)` is
`-365485949400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_6_10 :
    upperTriangleMatrix caseThree .lower (3, 0) (5, 0) = (-365485949400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 0)` and column `(5, 1)` is
`202766111976 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_6_11 :
    upperTriangleMatrix caseThree .lower (3, 0) (5, 1) = (202766111976 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 0)` and column `(6, 0)` is
`140523968400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_6_12 :
    upperTriangleMatrix caseThree .lower (3, 0) (6, 0) = (140523968400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 0)` and column `(6, 1)` is
`20191525800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_6_13 :
    upperTriangleMatrix caseThree .lower (3, 0) (6, 1) = (20191525800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 0)` and column `(7, 0)` is
`18422599800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_6_14 :
    upperTriangleMatrix caseThree .lower (3, 0) (7, 0) = (18422599800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 0)` and column `(7, 1)` is
`-70948158600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_6_15 :
    upperTriangleMatrix caseThree .lower (3, 0) (7, 1) = (-70948158600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 1)` and column `(0, 0)` is
`11843548800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_7_0 :
    upperTriangleMatrix caseThree .lower (3, 1) (0, 0) = (11843548800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 1)` and column `(0, 1)` is
`9247297200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_7_1 :
    upperTriangleMatrix caseThree .lower (3, 1) (0, 1) = (9247297200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 1)` and column `(1, 0)` is
`264205395627 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_7_2 :
    upperTriangleMatrix caseThree .lower (3, 1) (1, 0) = (264205395627 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 1)` and column `(1, 1)` is
`-35088864000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_7_3 :
    upperTriangleMatrix caseThree .lower (3, 1) (1, 1) = (-35088864000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 1)` and column `(2, 0)` is
`-215571129600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_7_4 :
    upperTriangleMatrix caseThree .lower (3, 1) (2, 0) = (-215571129600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 1)` and column `(2, 1)` is
`-47567164200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_7_5 :
    upperTriangleMatrix caseThree .lower (3, 1) (2, 1) = (-47567164200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 1)` and column `(3, 0)` is
`-55854317400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_7_6 :
    upperTriangleMatrix caseThree .lower (3, 1) (3, 0) = (-55854317400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 1)` and column `(3, 1)` is
`229807388154 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_7_7 :
    upperTriangleMatrix caseThree .lower (3, 1) (3, 1) = (229807388154 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 1)` and column `(4, 0)` is
`-3152664000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_7_8 :
    upperTriangleMatrix caseThree .lower (3, 1) (4, 0) = (-3152664000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 1)` and column `(4, 1)` is
`-47290980000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_7_9 :
    upperTriangleMatrix caseThree .lower (3, 1) (4, 1) = (-47290980000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 1)` and column `(5, 0)` is
`-78374014200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_7_10 :
    upperTriangleMatrix caseThree .lower (3, 1) (5, 0) = (-78374014200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 1)` and column `(5, 1)` is
`-29294031000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_7_11 :
    upperTriangleMatrix caseThree .lower (3, 1) (5, 1) = (-29294031000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 1)` and column `(6, 0)` is
`79080094173 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_7_12 :
    upperTriangleMatrix caseThree .lower (3, 1) (6, 0) = (79080094173 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 1)` and column `(6, 1)` is
`9889998000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_7_13 :
    upperTriangleMatrix caseThree .lower (3, 1) (6, 1) = (9889998000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 1)` and column `(7, 0)` is
`8271760800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_7_14 :
    upperTriangleMatrix caseThree .lower (3, 1) (7, 0) = (8271760800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(3, 1)` and column `(7, 1)` is
`-13200676200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_7_15 :
    upperTriangleMatrix caseThree .lower (3, 1) (7, 1) = (-13200676200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 0)` and column `(0, 0)` is
`-13752265200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_8_0 :
    upperTriangleMatrix caseThree .lower (4, 0) (0, 0) = (-13752265200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 0)` and column `(0, 1)` is
`-15502293600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_8_1 :
    upperTriangleMatrix caseThree .lower (4, 0) (0, 1) = (-15502293600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 0)` and column `(1, 0)` is
`239739066600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_8_2 :
    upperTriangleMatrix caseThree .lower (4, 0) (1, 0) = (239739066600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 0)` and column `(1, 1)` is
`142048728000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_8_3 :
    upperTriangleMatrix caseThree .lower (4, 0) (1, 1) = (142048728000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 0)` and column `(2, 0)` is
`-467698994400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_8_4 :
    upperTriangleMatrix caseThree .lower (4, 0) (2, 0) = (-467698994400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 0)` and column `(2, 1)` is
`-94988528400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_8_5 :
    upperTriangleMatrix caseThree .lower (4, 0) (2, 1) = (-94988528400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 0)` and column `(3, 0)` is
`-263830927800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_8_6 :
    upperTriangleMatrix caseThree .lower (4, 0) (3, 0) = (-263830927800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 0)` and column `(3, 1)` is
`-3152664000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_8_7 :
    upperTriangleMatrix caseThree .lower (4, 0) (3, 1) = (-3152664000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 0)` and column `(4, 0)` is
`885642386400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_8_8 :
    upperTriangleMatrix caseThree .lower (4, 0) (4, 0) = (885642386400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 0)` and column `(4, 1)` is
`-924378600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_8_9 :
    upperTriangleMatrix caseThree .lower (4, 0) (4, 1) = (-924378600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 0)` and column `(5, 0)` is
`-208893979800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_8_10 :
    upperTriangleMatrix caseThree .lower (4, 0) (5, 0) = (-208893979800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 0)` and column `(5, 1)` is
`-149120438976 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_8_11 :
    upperTriangleMatrix caseThree .lower (4, 0) (5, 1) = (-149120438976 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 0)` and column `(6, 0)` is
`-242201998200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_8_12 :
    upperTriangleMatrix caseThree .lower (4, 0) (6, 0) = (-242201998200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 0)` and column `(6, 1)` is
`161690158200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_8_13 :
    upperTriangleMatrix caseThree .lower (4, 0) (6, 1) = (161690158200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 0)` and column `(7, 0)` is
`57363383400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_8_14 :
    upperTriangleMatrix caseThree .lower (4, 0) (7, 0) = (57363383400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 0)` and column `(7, 1)` is
`6643966800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_8_15 :
    upperTriangleMatrix caseThree .lower (4, 0) (7, 1) = (6643966800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 1)` and column `(0, 0)` is
`-100888978200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_9_0 :
    upperTriangleMatrix caseThree .lower (4, 1) (0, 0) = (-100888978200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 1)` and column `(0, 1)` is
`-105177669600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_9_1 :
    upperTriangleMatrix caseThree .lower (4, 1) (0, 1) = (-105177669600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 1)` and column `(1, 0)` is
`52912050000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_9_2 :
    upperTriangleMatrix caseThree .lower (4, 1) (1, 0) = (52912050000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 1)` and column `(1, 1)` is
`16145995800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_9_3 :
    upperTriangleMatrix caseThree .lower (4, 1) (1, 1) = (16145995800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 1)` and column `(2, 0)` is
`243563776815 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_9_4 :
    upperTriangleMatrix caseThree .lower (4, 1) (2, 0) = (243563776815 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 1)` and column `(2, 1)` is
`-33519187800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_9_5 :
    upperTriangleMatrix caseThree .lower (4, 1) (2, 1) = (-33519187800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 1)` and column `(3, 0)` is
`-188258061000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_9_6 :
    upperTriangleMatrix caseThree .lower (4, 1) (3, 0) = (-188258061000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 1)` and column `(3, 1)` is
`-47290980000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_9_7 :
    upperTriangleMatrix caseThree .lower (4, 1) (3, 1) = (-47290980000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 1)` and column `(4, 0)` is
`-924378600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_9_8 :
    upperTriangleMatrix caseThree .lower (4, 1) (4, 0) = (-924378600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 1)` and column `(4, 1)` is
`155957759658 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_9_9 :
    upperTriangleMatrix caseThree .lower (4, 1) (4, 1) = (155957759658 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 1)` and column `(5, 0)` is
`2592091200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_9_10 :
    upperTriangleMatrix caseThree .lower (4, 1) (5, 0) = (2592091200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 1)` and column `(5, 1)` is
`-41268416400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_9_11 :
    upperTriangleMatrix caseThree .lower (4, 1) (5, 1) = (-41268416400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 1)` and column `(6, 0)` is
`-44438099400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_9_12 :
    upperTriangleMatrix caseThree .lower (4, 1) (6, 0) = (-44438099400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 1)` and column `(6, 1)` is
`-23593984800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_9_13 :
    upperTriangleMatrix caseThree .lower (4, 1) (6, 1) = (-23593984800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 1)` and column `(7, 0)` is
`27018132585 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_9_14 :
    upperTriangleMatrix caseThree .lower (4, 1) (7, 0) = (27018132585 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(4, 1)` and column `(7, 1)` is
`7796208600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_9_15 :
    upperTriangleMatrix caseThree .lower (4, 1) (7, 1) = (7796208600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 0)` and column `(0, 0)` is
`4602519000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_10_0 :
    upperTriangleMatrix caseThree .lower (5, 0) (0, 0) = (4602519000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 0)` and column `(0, 1)` is
`6058514400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_10_1 :
    upperTriangleMatrix caseThree .lower (5, 0) (0, 1) = (6058514400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 0)` and column `(1, 0)` is
`-10576156200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_10_2 :
    upperTriangleMatrix caseThree .lower (5, 0) (1, 0) = (-10576156200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 0)` and column `(1, 1)` is
`-19332423600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_10_3 :
    upperTriangleMatrix caseThree .lower (5, 0) (1, 1) = (-19332423600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 0)` and column `(2, 0)` is
`203045545800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_10_4 :
    upperTriangleMatrix caseThree .lower (5, 0) (2, 0) = (203045545800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 0)` and column `(2, 1)` is
`115435098969 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_10_5 :
    upperTriangleMatrix caseThree .lower (5, 0) (2, 1) = (115435098969 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 0)` and column `(3, 0)` is
`-365485949400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_10_6 :
    upperTriangleMatrix caseThree .lower (5, 0) (3, 0) = (-365485949400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 0)` and column `(3, 1)` is
`-78374014200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_10_7 :
    upperTriangleMatrix caseThree .lower (5, 0) (3, 1) = (-78374014200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 0)` and column `(4, 0)` is
`-208893979800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_10_8 :
    upperTriangleMatrix caseThree .lower (5, 0) (4, 0) = (-208893979800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 0)` and column `(4, 1)` is
`2592091200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_10_9 :
    upperTriangleMatrix caseThree .lower (5, 0) (4, 1) = (2592091200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 0)` and column `(5, 0)` is
`641726451600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_10_10 :
    upperTriangleMatrix caseThree .lower (5, 0) (5, 0) = (641726451600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 0)` and column `(5, 1)` is
`23189260200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_10_11 :
    upperTriangleMatrix caseThree .lower (5, 0) (5, 1) = (23189260200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 0)` and column `(6, 0)` is
`-200487352200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_10_12 :
    upperTriangleMatrix caseThree .lower (5, 0) (6, 0) = (-200487352200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 0)` and column `(6, 1)` is
`-106504162200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_10_13 :
    upperTriangleMatrix caseThree .lower (5, 0) (6, 1) = (-106504162200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 0)` and column `(7, 0)` is
`-87141025200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_10_14 :
    upperTriangleMatrix caseThree .lower (5, 0) (7, 0) = (-87141025200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 0)` and column `(7, 1)` is
`112813249200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_10_15 :
    upperTriangleMatrix caseThree .lower (5, 0) (7, 1) = (112813249200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 1)` and column `(0, 0)` is
`23006980800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_11_0 :
    upperTriangleMatrix caseThree .lower (5, 1) (0, 0) = (23006980800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 1)` and column `(0, 1)` is
`26395256400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_11_1 :
    upperTriangleMatrix caseThree .lower (5, 1) (0, 1) = (26395256400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 1)` and column `(1, 0)` is
`-126587997000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_11_2 :
    upperTriangleMatrix caseThree .lower (5, 1) (1, 0) = (-126587997000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 1)` and column `(1, 1)` is
`-29215544400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_11_3 :
    upperTriangleMatrix caseThree .lower (5, 1) (1, 1) = (-29215544400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 1)` and column `(2, 0)` is
`39456931800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_11_4 :
    upperTriangleMatrix caseThree .lower (5, 1) (2, 0) = (39456931800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 1)` and column `(2, 1)` is
`12987981000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_11_5 :
    upperTriangleMatrix caseThree .lower (5, 1) (2, 1) = (12987981000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 1)` and column `(3, 0)` is
`202766111976 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_11_6 :
    upperTriangleMatrix caseThree .lower (5, 1) (3, 0) = (202766111976 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 1)` and column `(3, 1)` is
`-29294031000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_11_7 :
    upperTriangleMatrix caseThree .lower (5, 1) (3, 1) = (-29294031000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 1)` and column `(4, 0)` is
`-149120438976 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_11_8 :
    upperTriangleMatrix caseThree .lower (5, 1) (4, 0) = (-149120438976 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 1)` and column `(4, 1)` is
`-41268416400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_11_9 :
    upperTriangleMatrix caseThree .lower (5, 1) (4, 1) = (-41268416400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 1)` and column `(5, 0)` is
`23189260200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_11_10 :
    upperTriangleMatrix caseThree .lower (5, 1) (5, 0) = (23189260200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 1)` and column `(5, 1)` is
`124539961029 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_11_11 :
    upperTriangleMatrix caseThree .lower (5, 1) (5, 1) = (124539961029 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 1)` and column `(6, 0)` is
`-10794052200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_11_12 :
    upperTriangleMatrix caseThree .lower (5, 1) (6, 0) = (-10794052200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 1)` and column `(6, 1)` is
`-36771580200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_11_13 :
    upperTriangleMatrix caseThree .lower (5, 1) (6, 1) = (-36771580200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 1)` and column `(7, 0)` is
`-24257770200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_11_14 :
    upperTriangleMatrix caseThree .lower (5, 1) (7, 0) = (-24257770200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(5, 1)` and column `(7, 1)` is
`-16232482200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_11_15 :
    upperTriangleMatrix caseThree .lower (5, 1) (7, 1) = (-16232482200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 0)` and column `(0, 0)` is
`11621706000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_12_0 :
    upperTriangleMatrix caseThree .lower (6, 0) (0, 0) = (11621706000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 0)` and column `(0, 1)` is
`3407652000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_12_1 :
    upperTriangleMatrix caseThree .lower (6, 0) (0, 1) = (3407652000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 0)` and column `(1, 0)` is
`-2724828000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_12_2 :
    upperTriangleMatrix caseThree .lower (6, 0) (1, 0) = (-2724828000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 0)` and column `(1, 1)` is
`-8218059000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_12_3 :
    upperTriangleMatrix caseThree .lower (6, 0) (1, 1) = (-8218059000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 0)` and column `(2, 0)` is
`2484614400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_12_4 :
    upperTriangleMatrix caseThree .lower (6, 0) (2, 0) = (2484614400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 0)` and column `(2, 1)` is
`-7377188400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_12_5 :
    upperTriangleMatrix caseThree .lower (6, 0) (2, 1) = (-7377188400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 0)` and column `(3, 0)` is
`140523968400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_12_6 :
    upperTriangleMatrix caseThree .lower (6, 0) (3, 0) = (140523968400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 0)` and column `(3, 1)` is
`79080094173 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_12_7 :
    upperTriangleMatrix caseThree .lower (6, 0) (3, 1) = (79080094173 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 0)` and column `(4, 0)` is
`-242201998200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_12_8 :
    upperTriangleMatrix caseThree .lower (6, 0) (4, 0) = (-242201998200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 0)` and column `(4, 1)` is
`-44438099400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_12_9 :
    upperTriangleMatrix caseThree .lower (6, 0) (4, 1) = (-44438099400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 0)` and column `(5, 0)` is
`-200487352200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_12_10 :
    upperTriangleMatrix caseThree .lower (6, 0) (5, 0) = (-200487352200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 0)` and column `(5, 1)` is
`-10794052200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_12_11 :
    upperTriangleMatrix caseThree .lower (6, 0) (5, 1) = (-10794052200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 0)` and column `(6, 0)` is
`418837240800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_12_12 :
    upperTriangleMatrix caseThree .lower (6, 0) (6, 0) = (418837240800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 0)` and column `(6, 1)` is
`25896662400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_12_13 :
    upperTriangleMatrix caseThree .lower (6, 0) (6, 1) = (25896662400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 0)` and column `(7, 0)` is
`-63765351000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_12_14 :
    upperTriangleMatrix caseThree .lower (6, 0) (7, 0) = (-63765351000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 0)` and column `(7, 1)` is
`-68068691400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_12_15 :
    upperTriangleMatrix caseThree .lower (6, 0) (7, 1) = (-68068691400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 1)` and column `(0, 0)` is
`-13248870000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_13_0 :
    upperTriangleMatrix caseThree .lower (6, 1) (0, 0) = (-13248870000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 1)` and column `(0, 1)` is
`-14039725200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_13_1 :
    upperTriangleMatrix caseThree .lower (6, 1) (0, 1) = (-14039725200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 1)` and column `(1, 0)` is
`22927739400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_13_2 :
    upperTriangleMatrix caseThree .lower (6, 1) (1, 0) = (22927739400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 1)` and column `(1, 1)` is
`27262288200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_13_3 :
    upperTriangleMatrix caseThree .lower (6, 1) (1, 1) = (27262288200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 1)` and column `(2, 0)` is
`-100491954000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_13_4 :
    upperTriangleMatrix caseThree .lower (6, 1) (2, 0) = (-100491954000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 1)` and column `(2, 1)` is
`-21235099800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_13_5 :
    upperTriangleMatrix caseThree .lower (6, 1) (2, 1) = (-21235099800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 1)` and column `(3, 0)` is
`20191525800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_13_6 :
    upperTriangleMatrix caseThree .lower (6, 1) (3, 0) = (20191525800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 1)` and column `(3, 1)` is
`9889998000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_13_7 :
    upperTriangleMatrix caseThree .lower (6, 1) (3, 1) = (9889998000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 1)` and column `(4, 0)` is
`161690158200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_13_8 :
    upperTriangleMatrix caseThree .lower (6, 1) (4, 0) = (161690158200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 1)` and column `(4, 1)` is
`-23593984800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_13_9 :
    upperTriangleMatrix caseThree .lower (6, 1) (4, 1) = (-23593984800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 1)` and column `(5, 0)` is
`-106504162200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_13_10 :
    upperTriangleMatrix caseThree .lower (6, 1) (5, 0) = (-106504162200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 1)` and column `(5, 1)` is
`-36771580200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_13_11 :
    upperTriangleMatrix caseThree .lower (6, 1) (5, 1) = (-36771580200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 1)` and column `(6, 0)` is
`25896662400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_13_12 :
    upperTriangleMatrix caseThree .lower (6, 1) (6, 0) = (25896662400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 1)` and column `(6, 1)` is
`79737122088 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_13_13 :
    upperTriangleMatrix caseThree .lower (6, 1) (6, 1) = (79737122088 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 1)` and column `(7, 0)` is
`-8931791400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_13_14 :
    upperTriangleMatrix caseThree .lower (6, 1) (7, 0) = (-8931791400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(6, 1)` and column `(7, 1)` is
`-28030803600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_13_15 :
    upperTriangleMatrix caseThree .lower (6, 1) (7, 1) = (-28030803600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 0)` and column `(0, 0)` is
`3243203400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_14_0 :
    upperTriangleMatrix caseThree .lower (7, 0) (0, 0) = (3243203400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 0)` and column `(0, 1)` is
`2823515400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_14_1 :
    upperTriangleMatrix caseThree .lower (7, 0) (0, 1) = (2823515400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 0)` and column `(1, 0)` is
`12605697600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_14_2 :
    upperTriangleMatrix caseThree .lower (7, 0) (1, 0) = (12605697600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 0)` and column `(1, 1)` is
`6128242800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_14_3 :
    upperTriangleMatrix caseThree .lower (7, 0) (1, 1) = (6128242800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 0)` and column `(2, 0)` is
`-34618832400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_14_4 :
    upperTriangleMatrix caseThree .lower (7, 0) (2, 0) = (-34618832400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 0)` and column `(2, 1)` is
`-11897491800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_14_5 :
    upperTriangleMatrix caseThree .lower (7, 0) (2, 1) = (-11897491800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 0)` and column `(3, 0)` is
`18422599800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_14_6 :
    upperTriangleMatrix caseThree .lower (7, 0) (3, 0) = (18422599800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 0)` and column `(3, 1)` is
`8271760800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_14_7 :
    upperTriangleMatrix caseThree .lower (7, 0) (3, 1) = (8271760800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 0)` and column `(4, 0)` is
`57363383400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_14_8 :
    upperTriangleMatrix caseThree .lower (7, 0) (4, 0) = (57363383400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 0)` and column `(4, 1)` is
`27018132585 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_14_9 :
    upperTriangleMatrix caseThree .lower (7, 0) (4, 1) = (27018132585 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 0)` and column `(5, 0)` is
`-87141025200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_14_10 :
    upperTriangleMatrix caseThree .lower (7, 0) (5, 0) = (-87141025200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 0)` and column `(5, 1)` is
`-24257770200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_14_11 :
    upperTriangleMatrix caseThree .lower (7, 0) (5, 1) = (-24257770200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 0)` and column `(6, 0)` is
`-63765351000 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_14_12 :
    upperTriangleMatrix caseThree .lower (7, 0) (6, 0) = (-63765351000 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 0)` and column `(6, 1)` is
`-8931791400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_14_13 :
    upperTriangleMatrix caseThree .lower (7, 0) (6, 1) = (-8931791400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 0)` and column `(7, 0)` is
`139606532400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_14_14 :
    upperTriangleMatrix caseThree .lower (7, 0) (7, 0) = (139606532400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 0)` and column `(7, 1)` is
`10457240400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_14_15 :
    upperTriangleMatrix caseThree .lower (7, 0) (7, 1) = (10457240400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 1)` and column `(0, 0)` is
`15571258800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_15_0 :
    upperTriangleMatrix caseThree .lower (7, 1) (0, 0) = (15571258800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 1)` and column `(0, 1)` is
`1157683800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_15_1 :
    upperTriangleMatrix caseThree .lower (7, 1) (0, 1) = (1157683800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 1)` and column `(1, 0)` is
`-12810752400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_15_2 :
    upperTriangleMatrix caseThree .lower (7, 1) (1, 0) = (-12810752400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 1)` and column `(1, 1)` is
`-6159186600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_15_3 :
    upperTriangleMatrix caseThree .lower (7, 1) (1, 1) = (-6159186600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 1)` and column `(2, 0)` is
`15577231800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_15_4 :
    upperTriangleMatrix caseThree .lower (7, 1) (2, 0) = (15577231800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 1)` and column `(2, 1)` is
`20450531400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_15_5 :
    upperTriangleMatrix caseThree .lower (7, 1) (2, 1) = (20450531400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 1)` and column `(3, 0)` is
`-70948158600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_15_6 :
    upperTriangleMatrix caseThree .lower (7, 1) (3, 0) = (-70948158600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 1)` and column `(3, 1)` is
`-13200676200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_15_7 :
    upperTriangleMatrix caseThree .lower (7, 1) (3, 1) = (-13200676200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 1)` and column `(4, 0)` is
`6643966800 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_15_8 :
    upperTriangleMatrix caseThree .lower (7, 1) (4, 0) = (6643966800 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 1)` and column `(4, 1)` is
`7796208600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_15_9 :
    upperTriangleMatrix caseThree .lower (7, 1) (4, 1) = (7796208600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 1)` and column `(5, 0)` is
`112813249200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_15_10 :
    upperTriangleMatrix caseThree .lower (7, 1) (5, 0) = (112813249200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 1)` and column `(5, 1)` is
`-16232482200 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_15_11 :
    upperTriangleMatrix caseThree .lower (7, 1) (5, 1) = (-16232482200 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 1)` and column `(6, 0)` is
`-68068691400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_15_12 :
    upperTriangleMatrix caseThree .lower (7, 1) (6, 0) = (-68068691400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 1)` and column `(6, 1)` is
`-28030803600 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_15_13 :
    upperTriangleMatrix caseThree .lower (7, 1) (6, 1) = (-28030803600 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 1)` and column `(7, 0)` is
`10457240400 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_15_14 :
    upperTriangleMatrix caseThree .lower (7, 1) (7, 0) = (10457240400 / 6000000000000) := rfl

/-- The lower-endpoint principal block of `caseThree` at row `(7, 1)` and column `(7, 1)` is
`59967181377 / 6000000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_lower_15_15 :
    upperTriangleMatrix caseThree .lower (7, 1) (7, 1) = (59967181377 / 6000000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 0)` and column `(0, 0)` is
`195032291250 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_0_0 :
    upperTriangleMatrix caseThree .upper (0, 0) (0, 0) = (195032291250 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 0)` and column `(0, 1)` is
`3040240800 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_0_1 :
    upperTriangleMatrix caseThree .upper (0, 0) (0, 1) = (3040240800 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 0)` and column `(1, 0)` is
`-93976427100 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_0_2 :
    upperTriangleMatrix caseThree .upper (0, 0) (1, 0) = (-93976427100 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 0)` and column `(1, 1)` is
`177460931291 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_0_3 :
    upperTriangleMatrix caseThree .upper (0, 0) (1, 1) = (177460931291 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 0)` and column `(2, 0)` is
`-157107010200 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_0_4 :
    upperTriangleMatrix caseThree .upper (0, 0) (2, 0) = (-157107010200 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 0)` and column `(2, 1)` is
`156018054471 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_0_5 :
    upperTriangleMatrix caseThree .upper (0, 0) (2, 1) = (156018054471 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 0)` and column `(3, 0)` is
`58134814650 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_0_6 :
    upperTriangleMatrix caseThree .upper (0, 0) (3, 0) = (58134814650 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 0)` and column `(3, 1)` is
`1109074500 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_0_7 :
    upperTriangleMatrix caseThree .upper (0, 0) (3, 1) = (1109074500 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 0)` and column `(4, 0)` is
`-2311407600 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_0_8 :
    upperTriangleMatrix caseThree .upper (0, 0) (4, 0) = (-2311407600 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 0)` and column `(4, 1)` is
`-24984188250 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_0_9 :
    upperTriangleMatrix caseThree .upper (0, 0) (4, 1) = (-24984188250 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 0)` and column `(5, 0)` is
`941234400 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_0_10 :
    upperTriangleMatrix caseThree .upper (0, 0) (5, 0) = (941234400 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 0)` and column `(5, 1)` is
`5226392700 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_0_11 :
    upperTriangleMatrix caseThree .upper (0, 0) (5, 1) = (5226392700 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 0)` and column `(6, 0)` is
`2526766050 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_0_12 :
    upperTriangleMatrix caseThree .upper (0, 0) (6, 0) = (2526766050 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 0)` and column `(6, 1)` is
`-3259164900 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_0_13 :
    upperTriangleMatrix caseThree .upper (0, 0) (6, 1) = (-3259164900 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 0)` and column `(7, 0)` is
`1474975200 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_0_14 :
    upperTriangleMatrix caseThree .upper (0, 0) (7, 0) = (1474975200 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 0)` and column `(7, 1)` is
`4377027600 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_0_15 :
    upperTriangleMatrix caseThree .upper (0, 0) (7, 1) = (4377027600 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 1)` and column `(0, 0)` is
`3040240800 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_1_0 :
    upperTriangleMatrix caseThree .upper (0, 1) (0, 0) = (3040240800 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 1)` and column `(0, 1)` is
`196524304512 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_1_1 :
    upperTriangleMatrix caseThree .upper (0, 1) (0, 1) = (196524304512 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 1)` and column `(1, 0)` is
`-95972251833 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_1_2 :
    upperTriangleMatrix caseThree .upper (0, 1) (1, 0) = (-95972251833 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 1)` and column `(1, 1)` is
`-10636530750 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_1_3 :
    upperTriangleMatrix caseThree .upper (0, 1) (1, 1) = (-10636530750 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 1)` and column `(2, 0)` is
`33721362300 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_1_4 :
    upperTriangleMatrix caseThree .upper (0, 1) (2, 0) = (33721362300 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 1)` and column `(2, 1)` is
`-158311675350 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_1_5 :
    upperTriangleMatrix caseThree .upper (0, 1) (2, 1) = (-158311675350 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 1)` and column `(3, 0)` is
`59921569233 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_1_6 :
    upperTriangleMatrix caseThree .upper (0, 1) (3, 0) = (59921569233 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 1)` and column `(3, 1)` is
`1084542600 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_1_7 :
    upperTriangleMatrix caseThree .upper (0, 1) (3, 1) = (1084542600 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 1)` and column `(4, 0)` is
`-2319690150 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_1_8 :
    upperTriangleMatrix caseThree .upper (0, 1) (4, 0) = (-2319690150 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 1)` and column `(4, 1)` is
`-25667550300 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_1_9 :
    upperTriangleMatrix caseThree .upper (0, 1) (4, 1) = (-25667550300 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 1)` and column `(5, 0)` is
`277821900 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_1_10 :
    upperTriangleMatrix caseThree .upper (0, 1) (5, 0) = (277821900 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 1)` and column `(5, 1)` is
`5966956800 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_1_11 :
    upperTriangleMatrix caseThree .upper (0, 1) (5, 1) = (5966956800 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 1)` and column `(6, 0)` is
`998953200 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_1_12 :
    upperTriangleMatrix caseThree .upper (0, 1) (6, 0) = (998953200 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 1)` and column `(6, 1)` is
`-3295827000 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_1_13 :
    upperTriangleMatrix caseThree .upper (0, 1) (6, 1) = (-3295827000 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 1)` and column `(7, 0)` is
`1506985200 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_1_14 :
    upperTriangleMatrix caseThree .upper (0, 1) (7, 0) = (1506985200 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(0, 1)` and column `(7, 1)` is
`345869850 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_1_15 :
    upperTriangleMatrix caseThree .upper (0, 1) (7, 1) = (345869850 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 0)` and column `(0, 0)` is
`-93976427100 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_2_0 :
    upperTriangleMatrix caseThree .upper (1, 0) (0, 0) = (-93976427100 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 0)` and column `(0, 1)` is
`-95972251833 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_2_1 :
    upperTriangleMatrix caseThree .upper (1, 0) (0, 1) = (-95972251833 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 0)` and column `(1, 0)` is
`179045450250 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_2_2 :
    upperTriangleMatrix caseThree .upper (1, 0) (1, 0) = (179045450250 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 0)` and column `(1, 1)` is
`-260812432391 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_2_3 :
    upperTriangleMatrix caseThree .upper (1, 0) (1, 1) = (-260812432391 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 0)` and column `(2, 0)` is
`-10101601050 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_2_4 :
    upperTriangleMatrix caseThree .upper (1, 0) (2, 0) = (-10101601050 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 0)` and column `(2, 1)` is
`-55363079400 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_2_5 :
    upperTriangleMatrix caseThree .upper (1, 0) (2, 1) = (-55363079400 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 0)` and column `(3, 0)` is
`-132867226050 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_2_6 :
    upperTriangleMatrix caseThree .upper (1, 0) (3, 0) = (-132867226050 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 0)` and column `(3, 1)` is
`74041553115 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_2_7 :
    upperTriangleMatrix caseThree .upper (1, 0) (3, 1) = (74041553115 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 0)` and column `(4, 0)` is
`56339298300 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_2_8 :
    upperTriangleMatrix caseThree .upper (1, 0) (4, 0) = (56339298300 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 0)` and column `(4, 1)` is
`9512797050 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_2_9 :
    upperTriangleMatrix caseThree .upper (1, 0) (4, 1) = (9512797050 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 0)` and column `(5, 0)` is
`-1260746850 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_2_10 :
    upperTriangleMatrix caseThree .upper (1, 0) (5, 0) = (-1260746850 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 0)` and column `(5, 1)` is
`-30490422000 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_2_11 :
    upperTriangleMatrix caseThree .upper (1, 0) (5, 1) = (-30490422000 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 0)` and column `(6, 0)` is
`-829650750 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_2_12 :
    upperTriangleMatrix caseThree .upper (1, 0) (6, 0) = (-829650750 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 0)` and column `(6, 1)` is
`5182886400 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_2_13 :
    upperTriangleMatrix caseThree .upper (1, 0) (6, 1) = (5182886400 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 0)` and column `(7, 0)` is
`2995780350 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_2_14 :
    upperTriangleMatrix caseThree .upper (1, 0) (7, 0) = (2995780350 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 0)` and column `(7, 1)` is
`-3731532900 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_2_15 :
    upperTriangleMatrix caseThree .upper (1, 0) (7, 1) = (-3731532900 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 1)` and column `(0, 0)` is
`177460931291 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_3_0 :
    upperTriangleMatrix caseThree .upper (1, 1) (0, 0) = (177460931291 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 1)` and column `(0, 1)` is
`-10636530750 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_3_1 :
    upperTriangleMatrix caseThree .upper (1, 1) (0, 1) = (-10636530750 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 1)` and column `(1, 0)` is
`-260812432391 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_3_2 :
    upperTriangleMatrix caseThree .upper (1, 1) (1, 0) = (-260812432391 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 1)` and column `(1, 1)` is
`20005963413 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_3_3 :
    upperTriangleMatrix caseThree .upper (1, 1) (1, 1) = (20005963413 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 1)` and column `(2, 0)` is
`81281590200 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_3_4 :
    upperTriangleMatrix caseThree .upper (1, 1) (2, 0) = (81281590200 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 1)` and column `(2, 1)` is
`-3900846600 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_3_5 :
    upperTriangleMatrix caseThree .upper (1, 1) (2, 1) = (-3900846600 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 1)` and column `(3, 0)` is
`-24791017800 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_3_6 :
    upperTriangleMatrix caseThree .upper (1, 1) (3, 0) = (-24791017800 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 1)` and column `(3, 1)` is
`-6430787700 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_3_7 :
    upperTriangleMatrix caseThree .upper (1, 1) (3, 1) = (-6430787700 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 1)` and column `(4, 0)` is
`31670559600 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_3_8 :
    upperTriangleMatrix caseThree .upper (1, 1) (4, 0) = (31670559600 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 1)` and column `(4, 1)` is
`1688791500 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_3_9 :
    upperTriangleMatrix caseThree .upper (1, 1) (4, 1) = (1688791500 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 1)` and column `(5, 0)` is
`-1961704500 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_3_10 :
    upperTriangleMatrix caseThree .upper (1, 1) (5, 0) = (-1961704500 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 1)` and column `(5, 1)` is
`-5422926900 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_3_11 :
    upperTriangleMatrix caseThree .upper (1, 1) (5, 1) = (-5422926900 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 1)` and column `(6, 0)` is
`-3420343350 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_3_12 :
    upperTriangleMatrix caseThree .upper (1, 1) (6, 0) = (-3420343350 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 1)` and column `(6, 1)` is
`6169540950 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_3_13 :
    upperTriangleMatrix caseThree .upper (1, 1) (6, 1) = (6169540950 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 1)` and column `(7, 0)` is
`545930250 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_3_14 :
    upperTriangleMatrix caseThree .upper (1, 1) (7, 0) = (545930250 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(1, 1)` and column `(7, 1)` is
`-1495288500 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_3_15 :
    upperTriangleMatrix caseThree .upper (1, 1) (7, 1) = (-1495288500 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 0)` and column `(0, 0)` is
`-157107010200 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_4_0 :
    upperTriangleMatrix caseThree .upper (2, 0) (0, 0) = (-157107010200 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 0)` and column `(0, 1)` is
`33721362300 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_4_1 :
    upperTriangleMatrix caseThree .upper (2, 0) (0, 1) = (33721362300 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 0)` and column `(1, 0)` is
`-10101601050 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_4_2 :
    upperTriangleMatrix caseThree .upper (2, 0) (1, 0) = (-10101601050 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 0)` and column `(1, 1)` is
`81281590200 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_4_3 :
    upperTriangleMatrix caseThree .upper (2, 0) (1, 1) = (81281590200 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 0)` and column `(2, 0)` is
`313760979600 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_4_4 :
    upperTriangleMatrix caseThree .upper (2, 0) (2, 0) = (313760979600 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 0)` and column `(2, 1)` is
`-109247311371 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_4_5 :
    upperTriangleMatrix caseThree .upper (2, 0) (2, 1) = (-109247311371 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 0)` and column `(3, 0)` is
`-80336715450 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_4_6 :
    upperTriangleMatrix caseThree .upper (2, 0) (3, 0) = (-80336715450 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 0)` and column `(3, 1)` is
`-61967640000 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_4_7 :
    upperTriangleMatrix caseThree .upper (2, 0) (3, 1) = (-61967640000 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 0)` and column `(4, 0)` is
`-112973188500 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_4_8 :
    upperTriangleMatrix caseThree .upper (2, 0) (4, 0) = (-112973188500 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 0)` and column `(4, 1)` is
`69846508500 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_4_9 :
    upperTriangleMatrix caseThree .upper (2, 0) (4, 1) = (69846508500 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 0)` and column `(5, 0)` is
`47734785150 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_4_10 :
    upperTriangleMatrix caseThree .upper (2, 0) (5, 0) = (47734785150 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 0)` and column `(5, 1)` is
`6380743650 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_4_11 :
    upperTriangleMatrix caseThree .upper (2, 0) (5, 1) = (6380743650 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 0)` and column `(6, 0)` is
`4199451000 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_4_12 :
    upperTriangleMatrix caseThree .upper (2, 0) (6, 0) = (4199451000 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 0)` and column `(6, 1)` is
`-24373934550 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_4_13 :
    upperTriangleMatrix caseThree .upper (2, 0) (6, 1) = (-24373934550 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 0)` and column `(7, 0)` is
`-12393692550 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_4_14 :
    upperTriangleMatrix caseThree .upper (2, 0) (7, 0) = (-12393692550 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 0)` and column `(7, 1)` is
`2790529800 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_4_15 :
    upperTriangleMatrix caseThree .upper (2, 0) (7, 1) = (2790529800 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 1)` and column `(0, 0)` is
`156018054471 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_5_0 :
    upperTriangleMatrix caseThree .upper (2, 1) (0, 0) = (156018054471 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 1)` and column `(0, 1)` is
`-158311675350 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_5_1 :
    upperTriangleMatrix caseThree .upper (2, 1) (0, 1) = (-158311675350 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 1)` and column `(1, 0)` is
`-55363079400 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_5_2 :
    upperTriangleMatrix caseThree .upper (2, 1) (1, 0) = (-55363079400 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 1)` and column `(1, 1)` is
`-3900846600 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_5_3 :
    upperTriangleMatrix caseThree .upper (2, 1) (1, 1) = (-3900846600 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 1)` and column `(2, 0)` is
`-109247311371 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_5_4 :
    upperTriangleMatrix caseThree .upper (2, 1) (2, 0) = (-109247311371 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 1)` and column `(2, 1)` is
`172936649154 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_5_5 :
    upperTriangleMatrix caseThree .upper (2, 1) (2, 1) = (172936649154 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 1)` and column `(3, 0)` is
`6575555400 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_5_6 :
    upperTriangleMatrix caseThree .upper (2, 1) (3, 0) = (6575555400 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 1)` and column `(3, 1)` is
`-12456455700 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_5_7 :
    upperTriangleMatrix caseThree .upper (2, 1) (3, 1) = (-12456455700 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 1)` and column `(4, 0)` is
`-20241259800 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_5_8 :
    upperTriangleMatrix caseThree .upper (2, 1) (4, 0) = (-20241259800 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 1)` and column `(4, 1)` is
`-5917044000 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_5_9 :
    upperTriangleMatrix caseThree .upper (2, 1) (4, 1) = (-5917044000 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 1)` and column `(5, 0)` is
`25677525000 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_5_10 :
    upperTriangleMatrix caseThree .upper (2, 1) (5, 0) = (25677525000 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 1)` and column `(5, 1)` is
`1133220600 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_5_11 :
    upperTriangleMatrix caseThree .upper (2, 1) (5, 1) = (1133220600 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 1)` and column `(6, 0)` is
`-928667100 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_5_12 :
    upperTriangleMatrix caseThree .upper (2, 1) (6, 0) = (-928667100 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 1)` and column `(6, 1)` is
`-4022836950 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_5_13 :
    upperTriangleMatrix caseThree .upper (2, 1) (6, 1) = (-4022836950 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 1)` and column `(7, 0)` is
`-3166504050 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_5_14 :
    upperTriangleMatrix caseThree .upper (2, 1) (7, 0) = (-3166504050 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(2, 1)` and column `(7, 1)` is
`4939271100 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_5_15 :
    upperTriangleMatrix caseThree .upper (2, 1) (7, 1) = (4939271100 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 0)` and column `(0, 0)` is
`58134814650 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_6_0 :
    upperTriangleMatrix caseThree .upper (3, 0) (0, 0) = (58134814650 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 0)` and column `(0, 1)` is
`59921569233 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_6_1 :
    upperTriangleMatrix caseThree .upper (3, 0) (0, 1) = (59921569233 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 0)` and column `(1, 0)` is
`-132867226050 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_6_2 :
    upperTriangleMatrix caseThree .upper (3, 0) (1, 0) = (-132867226050 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 0)` and column `(1, 1)` is
`-24791017800 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_6_3 :
    upperTriangleMatrix caseThree .upper (3, 0) (1, 1) = (-24791017800 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 0)` and column `(2, 0)` is
`-80336715450 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_6_4 :
    upperTriangleMatrix caseThree .upper (3, 0) (2, 0) = (-80336715450 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 0)` and column `(2, 1)` is
`6575555400 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_6_5 :
    upperTriangleMatrix caseThree .upper (3, 0) (2, 1) = (6575555400 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 0)` and column `(3, 0)` is
`274736381100 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_6_6 :
    upperTriangleMatrix caseThree .upper (3, 0) (3, 0) = (274736381100 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 0)` and column `(3, 1)` is
`-13379004750 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_6_7 :
    upperTriangleMatrix caseThree .upper (3, 0) (3, 1) = (-13379004750 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 0)` and column `(4, 0)` is
`-65271426750 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_6_8 :
    upperTriangleMatrix caseThree .upper (3, 0) (4, 0) = (-65271426750 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 0)` and column `(4, 1)` is
`-51517675650 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_6_9 :
    upperTriangleMatrix caseThree .upper (3, 0) (4, 1) = (-51517675650 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 0)` and column `(5, 0)` is
`-90796928400 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_6_10 :
    upperTriangleMatrix caseThree .upper (3, 0) (5, 0) = (-90796928400 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 0)` and column `(5, 1)` is
`55006517004 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_6_11 :
    upperTriangleMatrix caseThree .upper (3, 0) (5, 1) = (55006517004 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 0)` and column `(6, 0)` is
`34424047650 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_6_12 :
    upperTriangleMatrix caseThree .upper (3, 0) (6, 0) = (34424047650 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 0)` and column `(6, 1)` is
`2243843850 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_6_13 :
    upperTriangleMatrix caseThree .upper (3, 0) (6, 1) = (2243843850 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 0)` and column `(7, 0)` is
`10689057600 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_6_14 :
    upperTriangleMatrix caseThree .upper (3, 0) (7, 0) = (10689057600 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 0)` and column `(7, 1)` is
`-16824568800 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_6_15 :
    upperTriangleMatrix caseThree .upper (3, 0) (7, 1) = (-16824568800 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 1)` and column `(0, 0)` is
`1109074500 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_7_0 :
    upperTriangleMatrix caseThree .upper (3, 1) (0, 0) = (1109074500 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 1)` and column `(0, 1)` is
`1084542600 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_7_1 :
    upperTriangleMatrix caseThree .upper (3, 1) (0, 1) = (1084542600 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 1)` and column `(1, 0)` is
`74041553115 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_7_2 :
    upperTriangleMatrix caseThree .upper (3, 1) (1, 0) = (74041553115 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 1)` and column `(1, 1)` is
`-6430787700 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_7_3 :
    upperTriangleMatrix caseThree .upper (3, 1) (1, 1) = (-6430787700 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 1)` and column `(2, 0)` is
`-61967640000 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_7_4 :
    upperTriangleMatrix caseThree .upper (3, 1) (2, 0) = (-61967640000 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 1)` and column `(2, 1)` is
`-12456455700 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_7_5 :
    upperTriangleMatrix caseThree .upper (3, 1) (2, 1) = (-12456455700 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 1)` and column `(3, 0)` is
`-13379004750 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_7_6 :
    upperTriangleMatrix caseThree .upper (3, 1) (3, 0) = (-13379004750 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 1)` and column `(3, 1)` is
`56452444974 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_7_7 :
    upperTriangleMatrix caseThree .upper (3, 1) (3, 1) = (56452444974 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 1)` and column `(4, 0)` is
`755879400 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_7_8 :
    upperTriangleMatrix caseThree .upper (3, 1) (4, 0) = (755879400 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 1)` and column `(4, 1)` is
`-11848643700 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_7_9 :
    upperTriangleMatrix caseThree .upper (3, 1) (4, 1) = (-11848643700 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 1)` and column `(5, 0)` is
`-18703629300 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_7_10 :
    upperTriangleMatrix caseThree .upper (3, 1) (5, 0) = (-18703629300 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 1)` and column `(5, 1)` is
`-5701919250 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_7_11 :
    upperTriangleMatrix caseThree .upper (3, 1) (5, 1) = (-5701919250 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 1)` and column `(6, 0)` is
`16303220400 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_7_12 :
    upperTriangleMatrix caseThree .upper (3, 1) (6, 0) = (16303220400 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 1)` and column `(6, 1)` is
`865365300 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_7_13 :
    upperTriangleMatrix caseThree .upper (3, 1) (6, 1) = (865365300 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 1)` and column `(7, 0)` is
`5096972085 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_7_14 :
    upperTriangleMatrix caseThree .upper (3, 1) (7, 0) = (5096972085 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(3, 1)` and column `(7, 1)` is
`-2546317200 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_7_15 :
    upperTriangleMatrix caseThree .upper (3, 1) (7, 1) = (-2546317200 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 0)` and column `(0, 0)` is
`-2311407600 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_8_0 :
    upperTriangleMatrix caseThree .upper (4, 0) (0, 0) = (-2311407600 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 0)` and column `(0, 1)` is
`-2319690150 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_8_1 :
    upperTriangleMatrix caseThree .upper (4, 0) (0, 1) = (-2319690150 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 0)` and column `(1, 0)` is
`56339298300 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_8_2 :
    upperTriangleMatrix caseThree .upper (4, 0) (1, 0) = (56339298300 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 0)` and column `(1, 1)` is
`31670559600 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_8_3 :
    upperTriangleMatrix caseThree .upper (4, 0) (1, 1) = (31670559600 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 0)` and column `(2, 0)` is
`-112973188500 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_8_4 :
    upperTriangleMatrix caseThree .upper (4, 0) (2, 0) = (-112973188500 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 0)` and column `(2, 1)` is
`-20241259800 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_8_5 :
    upperTriangleMatrix caseThree .upper (4, 0) (2, 1) = (-20241259800 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 0)` and column `(3, 0)` is
`-65271426750 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_8_6 :
    upperTriangleMatrix caseThree .upper (4, 0) (3, 0) = (-65271426750 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 0)` and column `(3, 1)` is
`755879400 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_8_7 :
    upperTriangleMatrix caseThree .upper (4, 0) (3, 1) = (755879400 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 0)` and column `(4, 0)` is
`208661386800 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_8_8 :
    upperTriangleMatrix caseThree .upper (4, 0) (4, 0) = (208661386800 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 0)` and column `(4, 1)` is
`-5378743800 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_8_9 :
    upperTriangleMatrix caseThree .upper (4, 0) (4, 1) = (-5378743800 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 0)` and column `(5, 0)` is
`-38124335700 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_8_10 :
    upperTriangleMatrix caseThree .upper (4, 0) (5, 0) = (-38124335700 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 0)` and column `(5, 1)` is
`-37042149204 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_8_11 :
    upperTriangleMatrix caseThree .upper (4, 0) (5, 1) = (-37042149204 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 0)` and column `(6, 0)` is
`-55125987300 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_8_12 :
    upperTriangleMatrix caseThree .upper (4, 0) (6, 0) = (-55125987300 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 0)` and column `(6, 1)` is
`44158742148 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_8_13 :
    upperTriangleMatrix caseThree .upper (4, 0) (6, 1) = (44158742148 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 0)` and column `(7, 0)` is
`1136796900 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_8_14 :
    upperTriangleMatrix caseThree .upper (4, 0) (7, 0) = (1136796900 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 0)` and column `(7, 1)` is
`27595350 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_8_15 :
    upperTriangleMatrix caseThree .upper (4, 0) (7, 1) = (27595350 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 1)` and column `(0, 0)` is
`-24984188250 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_9_0 :
    upperTriangleMatrix caseThree .upper (4, 1) (0, 0) = (-24984188250 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 1)` and column `(0, 1)` is
`-25667550300 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_9_1 :
    upperTriangleMatrix caseThree .upper (4, 1) (0, 1) = (-25667550300 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 1)` and column `(1, 0)` is
`9512797050 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_9_2 :
    upperTriangleMatrix caseThree .upper (4, 1) (1, 0) = (9512797050 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 1)` and column `(1, 1)` is
`1688791500 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_9_3 :
    upperTriangleMatrix caseThree .upper (4, 1) (1, 1) = (1688791500 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 1)` and column `(2, 0)` is
`69846508500 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_9_4 :
    upperTriangleMatrix caseThree .upper (4, 1) (2, 0) = (69846508500 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 1)` and column `(2, 1)` is
`-5917044000 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_9_5 :
    upperTriangleMatrix caseThree .upper (4, 1) (2, 1) = (-5917044000 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 1)` and column `(3, 0)` is
`-51517675650 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_9_6 :
    upperTriangleMatrix caseThree .upper (4, 1) (3, 0) = (-51517675650 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 1)` and column `(3, 1)` is
`-11848643700 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_9_7 :
    upperTriangleMatrix caseThree .upper (4, 1) (3, 1) = (-11848643700 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 1)` and column `(4, 0)` is
`-5378743800 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_9_8 :
    upperTriangleMatrix caseThree .upper (4, 1) (4, 0) = (-5378743800 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 1)` and column `(4, 1)` is
`36765709698 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_9_9 :
    upperTriangleMatrix caseThree .upper (4, 1) (4, 1) = (36765709698 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 1)` and column `(5, 0)` is
`5581646550 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_9_10 :
    upperTriangleMatrix caseThree .upper (4, 1) (5, 0) = (5581646550 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 1)` and column `(5, 1)` is
`-8738504400 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_9_11 :
    upperTriangleMatrix caseThree .upper (4, 1) (5, 1) = (-8738504400 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 1)` and column `(6, 0)` is
`-8658798150 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_9_12 :
    upperTriangleMatrix caseThree .upper (4, 1) (6, 0) = (-8658798150 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 1)` and column `(6, 1)` is
`-4973523450 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_9_13 :
    upperTriangleMatrix caseThree .upper (4, 1) (6, 1) = (-4973523450 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 1)` and column `(7, 0)` is
`348485250 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_9_14 :
    upperTriangleMatrix caseThree .upper (4, 1) (7, 0) = (348485250 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(4, 1)` and column `(7, 1)` is
`199232100 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_9_15 :
    upperTriangleMatrix caseThree .upper (4, 1) (7, 1) = (199232100 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 0)` and column `(0, 0)` is
`941234400 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_10_0 :
    upperTriangleMatrix caseThree .upper (5, 0) (0, 0) = (941234400 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 0)` and column `(0, 1)` is
`277821900 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_10_1 :
    upperTriangleMatrix caseThree .upper (5, 0) (0, 1) = (277821900 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 0)` and column `(1, 0)` is
`-1260746850 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_10_2 :
    upperTriangleMatrix caseThree .upper (5, 0) (1, 0) = (-1260746850 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 0)` and column `(1, 1)` is
`-1961704500 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_10_3 :
    upperTriangleMatrix caseThree .upper (5, 0) (1, 1) = (-1961704500 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 0)` and column `(2, 0)` is
`47734785150 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_10_4 :
    upperTriangleMatrix caseThree .upper (5, 0) (2, 0) = (47734785150 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 0)` and column `(2, 1)` is
`25677525000 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_10_5 :
    upperTriangleMatrix caseThree .upper (5, 0) (2, 1) = (25677525000 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 0)` and column `(3, 0)` is
`-90796928400 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_10_6 :
    upperTriangleMatrix caseThree .upper (5, 0) (3, 0) = (-90796928400 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 0)` and column `(3, 1)` is
`-18703629300 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_10_7 :
    upperTriangleMatrix caseThree .upper (5, 0) (3, 1) = (-18703629300 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 0)` and column `(4, 0)` is
`-38124335700 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_10_8 :
    upperTriangleMatrix caseThree .upper (5, 0) (4, 0) = (-38124335700 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 0)` and column `(4, 1)` is
`5581646550 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_10_9 :
    upperTriangleMatrix caseThree .upper (5, 0) (4, 1) = (5581646550 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 0)` and column `(5, 0)` is
`136812338700 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_10_10 :
    upperTriangleMatrix caseThree .upper (5, 0) (5, 0) = (136812338700 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 0)` and column `(5, 1)` is
`-1047710250 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_10_11 :
    upperTriangleMatrix caseThree .upper (5, 0) (5, 1) = (-1047710250 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 0)` and column `(6, 0)` is
`-47548807500 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_10_12 :
    upperTriangleMatrix caseThree .upper (5, 0) (6, 0) = (-47548807500 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 0)` and column `(6, 1)` is
`-26158569348 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_10_13 :
    upperTriangleMatrix caseThree .upper (5, 0) (6, 1) = (-26158569348 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 0)` and column `(7, 0)` is
`-4977030000 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_10_14 :
    upperTriangleMatrix caseThree .upper (5, 0) (7, 0) = (-4977030000 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 0)` and column `(7, 1)` is
`32622004287 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_10_15 :
    upperTriangleMatrix caseThree .upper (5, 0) (7, 1) = (32622004287 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 1)` and column `(0, 0)` is
`5226392700 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_11_0 :
    upperTriangleMatrix caseThree .upper (5, 1) (0, 0) = (5226392700 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 1)` and column `(0, 1)` is
`5966956800 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_11_1 :
    upperTriangleMatrix caseThree .upper (5, 1) (0, 1) = (5966956800 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 1)` and column `(1, 0)` is
`-30490422000 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_11_2 :
    upperTriangleMatrix caseThree .upper (5, 1) (1, 0) = (-30490422000 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 1)` and column `(1, 1)` is
`-5422926900 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_11_3 :
    upperTriangleMatrix caseThree .upper (5, 1) (1, 1) = (-5422926900 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 1)` and column `(2, 0)` is
`6380743650 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_11_4 :
    upperTriangleMatrix caseThree .upper (5, 1) (2, 0) = (6380743650 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 1)` and column `(2, 1)` is
`1133220600 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_11_5 :
    upperTriangleMatrix caseThree .upper (5, 1) (2, 1) = (1133220600 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 1)` and column `(3, 0)` is
`55006517004 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_11_6 :
    upperTriangleMatrix caseThree .upper (5, 1) (3, 0) = (55006517004 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 1)` and column `(3, 1)` is
`-5701919250 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_11_7 :
    upperTriangleMatrix caseThree .upper (5, 1) (3, 1) = (-5701919250 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 1)` and column `(4, 0)` is
`-37042149204 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_11_8 :
    upperTriangleMatrix caseThree .upper (5, 1) (4, 0) = (-37042149204 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 1)` and column `(4, 1)` is
`-8738504400 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_11_9 :
    upperTriangleMatrix caseThree .upper (5, 1) (4, 1) = (-8738504400 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 1)` and column `(5, 0)` is
`-1047710250 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_11_10 :
    upperTriangleMatrix caseThree .upper (5, 1) (5, 0) = (-1047710250 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 1)` and column `(5, 1)` is
`27028899999 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_11_11 :
    upperTriangleMatrix caseThree .upper (5, 1) (5, 1) = (27028899999 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 1)` and column `(6, 0)` is
`2647702950 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_11_12 :
    upperTriangleMatrix caseThree .upper (5, 1) (6, 0) = (2647702950 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 1)` and column `(6, 1)` is
`-8425934550 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_11_13 :
    upperTriangleMatrix caseThree .upper (5, 1) (6, 1) = (-8425934550 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 1)` and column `(7, 0)` is
`-1739389050 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_11_14 :
    upperTriangleMatrix caseThree .upper (5, 1) (7, 0) = (-1739389050 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(5, 1)` and column `(7, 1)` is
`-3067008000 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_11_15 :
    upperTriangleMatrix caseThree .upper (5, 1) (7, 1) = (-3067008000 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 0)` and column `(0, 0)` is
`2526766050 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_12_0 :
    upperTriangleMatrix caseThree .upper (6, 0) (0, 0) = (2526766050 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 0)` and column `(0, 1)` is
`998953200 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_12_1 :
    upperTriangleMatrix caseThree .upper (6, 0) (0, 1) = (998953200 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 0)` and column `(1, 0)` is
`-829650750 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_12_2 :
    upperTriangleMatrix caseThree .upper (6, 0) (1, 0) = (-829650750 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 0)` and column `(1, 1)` is
`-3420343350 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_12_3 :
    upperTriangleMatrix caseThree .upper (6, 0) (1, 1) = (-3420343350 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 0)` and column `(2, 0)` is
`4199451000 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_12_4 :
    upperTriangleMatrix caseThree .upper (6, 0) (2, 0) = (4199451000 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 0)` and column `(2, 1)` is
`-928667100 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_12_5 :
    upperTriangleMatrix caseThree .upper (6, 0) (2, 1) = (-928667100 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 0)` and column `(3, 0)` is
`34424047650 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_12_6 :
    upperTriangleMatrix caseThree .upper (6, 0) (3, 0) = (34424047650 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 0)` and column `(3, 1)` is
`16303220400 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_12_7 :
    upperTriangleMatrix caseThree .upper (6, 0) (3, 1) = (16303220400 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 0)` and column `(4, 0)` is
`-55125987300 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_12_8 :
    upperTriangleMatrix caseThree .upper (6, 0) (4, 0) = (-55125987300 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 0)` and column `(4, 1)` is
`-8658798150 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_12_9 :
    upperTriangleMatrix caseThree .upper (6, 0) (4, 1) = (-8658798150 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 0)` and column `(5, 0)` is
`-47548807500 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_12_10 :
    upperTriangleMatrix caseThree .upper (6, 0) (5, 0) = (-47548807500 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 0)` and column `(5, 1)` is
`2647702950 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_12_11 :
    upperTriangleMatrix caseThree .upper (6, 0) (5, 1) = (2647702950 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 0)` and column `(6, 0)` is
`79281987900 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_12_12 :
    upperTriangleMatrix caseThree .upper (6, 0) (6, 0) = (79281987900 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 0)` and column `(6, 1)` is
`4408604850 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_12_13 :
    upperTriangleMatrix caseThree .upper (6, 0) (6, 1) = (4408604850 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 0)` and column `(7, 0)` is
`-8134679700 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_12_14 :
    upperTriangleMatrix caseThree .upper (6, 0) (7, 0) = (-8134679700 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 0)` and column `(7, 1)` is
`-18520417287 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_12_15 :
    upperTriangleMatrix caseThree .upper (6, 0) (7, 1) = (-18520417287 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 1)` and column `(0, 0)` is
`-3259164900 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_13_0 :
    upperTriangleMatrix caseThree .upper (6, 1) (0, 0) = (-3259164900 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 1)` and column `(0, 1)` is
`-3295827000 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_13_1 :
    upperTriangleMatrix caseThree .upper (6, 1) (0, 1) = (-3295827000 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 1)` and column `(1, 0)` is
`5182886400 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_13_2 :
    upperTriangleMatrix caseThree .upper (6, 1) (1, 0) = (5182886400 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 1)` and column `(1, 1)` is
`6169540950 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_13_3 :
    upperTriangleMatrix caseThree .upper (6, 1) (1, 1) = (6169540950 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 1)` and column `(2, 0)` is
`-24373934550 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_13_4 :
    upperTriangleMatrix caseThree .upper (6, 1) (2, 0) = (-24373934550 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 1)` and column `(2, 1)` is
`-4022836950 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_13_5 :
    upperTriangleMatrix caseThree .upper (6, 1) (2, 1) = (-4022836950 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 1)` and column `(3, 0)` is
`2243843850 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_13_6 :
    upperTriangleMatrix caseThree .upper (6, 1) (3, 0) = (2243843850 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 1)` and column `(3, 1)` is
`865365300 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_13_7 :
    upperTriangleMatrix caseThree .upper (6, 1) (3, 1) = (865365300 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 1)` and column `(4, 0)` is
`44158742148 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_13_8 :
    upperTriangleMatrix caseThree .upper (6, 1) (4, 0) = (44158742148 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 1)` and column `(4, 1)` is
`-4973523450 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_13_9 :
    upperTriangleMatrix caseThree .upper (6, 1) (4, 1) = (-4973523450 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 1)` and column `(5, 0)` is
`-26158569348 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_13_10 :
    upperTriangleMatrix caseThree .upper (6, 1) (5, 0) = (-26158569348 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 1)` and column `(5, 1)` is
`-8425934550 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_13_11 :
    upperTriangleMatrix caseThree .upper (6, 1) (5, 1) = (-8425934550 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 1)` and column `(6, 0)` is
`4408604850 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_13_12 :
    upperTriangleMatrix caseThree .upper (6, 1) (6, 0) = (4408604850 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 1)` and column `(6, 1)` is
`18178748478 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_13_13 :
    upperTriangleMatrix caseThree .upper (6, 1) (6, 1) = (18178748478 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 1)` and column `(7, 0)` is
`-1607852700 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_13_14 :
    upperTriangleMatrix caseThree .upper (6, 1) (7, 0) = (-1607852700 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(6, 1)` and column `(7, 1)` is
`-6456411450 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_13_15 :
    upperTriangleMatrix caseThree .upper (6, 1) (7, 1) = (-6456411450 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 0)` and column `(0, 0)` is
`1474975200 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_14_0 :
    upperTriangleMatrix caseThree .upper (7, 0) (0, 0) = (1474975200 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 0)` and column `(0, 1)` is
`1506985200 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_14_1 :
    upperTriangleMatrix caseThree .upper (7, 0) (0, 1) = (1506985200 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 0)` and column `(1, 0)` is
`2995780350 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_14_2 :
    upperTriangleMatrix caseThree .upper (7, 0) (1, 0) = (2995780350 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 0)` and column `(1, 1)` is
`545930250 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_14_3 :
    upperTriangleMatrix caseThree .upper (7, 0) (1, 1) = (545930250 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 0)` and column `(2, 0)` is
`-12393692550 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_14_4 :
    upperTriangleMatrix caseThree .upper (7, 0) (2, 0) = (-12393692550 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 0)` and column `(2, 1)` is
`-3166504050 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_14_5 :
    upperTriangleMatrix caseThree .upper (7, 0) (2, 1) = (-3166504050 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 0)` and column `(3, 0)` is
`10689057600 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_14_6 :
    upperTriangleMatrix caseThree .upper (7, 0) (3, 0) = (10689057600 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 0)` and column `(3, 1)` is
`5096972085 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_14_7 :
    upperTriangleMatrix caseThree .upper (7, 0) (3, 1) = (5096972085 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 0)` and column `(4, 0)` is
`1136796900 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_14_8 :
    upperTriangleMatrix caseThree .upper (7, 0) (4, 0) = (1136796900 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 0)` and column `(4, 1)` is
`348485250 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_14_9 :
    upperTriangleMatrix caseThree .upper (7, 0) (4, 1) = (348485250 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 0)` and column `(5, 0)` is
`-4977030000 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_14_10 :
    upperTriangleMatrix caseThree .upper (7, 0) (5, 0) = (-4977030000 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 0)` and column `(5, 1)` is
`-1739389050 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_14_11 :
    upperTriangleMatrix caseThree .upper (7, 0) (5, 1) = (-1739389050 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 0)` and column `(6, 0)` is
`-8134679700 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_14_12 :
    upperTriangleMatrix caseThree .upper (7, 0) (6, 0) = (-8134679700 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 0)` and column `(6, 1)` is
`-1607852700 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_14_13 :
    upperTriangleMatrix caseThree .upper (7, 0) (6, 1) = (-1607852700 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 0)` and column `(7, 0)` is
`9300907350 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_14_14 :
    upperTriangleMatrix caseThree .upper (7, 0) (7, 0) = (9300907350 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 0)` and column `(7, 1)` is
`699860550 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_14_15 :
    upperTriangleMatrix caseThree .upper (7, 0) (7, 1) = (699860550 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 1)` and column `(0, 0)` is
`4377027600 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_15_0 :
    upperTriangleMatrix caseThree .upper (7, 1) (0, 0) = (4377027600 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 1)` and column `(0, 1)` is
`345869850 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_15_1 :
    upperTriangleMatrix caseThree .upper (7, 1) (0, 1) = (345869850 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 1)` and column `(1, 0)` is
`-3731532900 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_15_2 :
    upperTriangleMatrix caseThree .upper (7, 1) (1, 0) = (-3731532900 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 1)` and column `(1, 1)` is
`-1495288500 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_15_3 :
    upperTriangleMatrix caseThree .upper (7, 1) (1, 1) = (-1495288500 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 1)` and column `(2, 0)` is
`2790529800 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_15_4 :
    upperTriangleMatrix caseThree .upper (7, 1) (2, 0) = (2790529800 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 1)` and column `(2, 1)` is
`4939271100 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_15_5 :
    upperTriangleMatrix caseThree .upper (7, 1) (2, 1) = (4939271100 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 1)` and column `(3, 0)` is
`-16824568800 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_15_6 :
    upperTriangleMatrix caseThree .upper (7, 1) (3, 0) = (-16824568800 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 1)` and column `(3, 1)` is
`-2546317200 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_15_7 :
    upperTriangleMatrix caseThree .upper (7, 1) (3, 1) = (-2546317200 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 1)` and column `(4, 0)` is
`27595350 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_15_8 :
    upperTriangleMatrix caseThree .upper (7, 1) (4, 0) = (27595350 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 1)` and column `(4, 1)` is
`199232100 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_15_9 :
    upperTriangleMatrix caseThree .upper (7, 1) (4, 1) = (199232100 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 1)` and column `(5, 0)` is
`32622004287 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_15_10 :
    upperTriangleMatrix caseThree .upper (7, 1) (5, 0) = (32622004287 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 1)` and column `(5, 1)` is
`-3067008000 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_15_11 :
    upperTriangleMatrix caseThree .upper (7, 1) (5, 1) = (-3067008000 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 1)` and column `(6, 0)` is
`-18520417287 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_15_12 :
    upperTriangleMatrix caseThree .upper (7, 1) (6, 0) = (-18520417287 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 1)` and column `(6, 1)` is
`-6456411450 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_15_13 :
    upperTriangleMatrix caseThree .upper (7, 1) (6, 1) = (-6456411450 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 1)` and column `(7, 0)` is
`699860550 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_15_14 :
    upperTriangleMatrix caseThree .upper (7, 1) (7, 0) = (699860550 / 1500000000000) := rfl

/-- The upper-endpoint principal block of `caseThree` at row `(7, 1)` and column `(7, 1)` is
`14440024737 / 1500000000000`. -/
@[simp] theorem caseThree_upperTriangleMatrix_upper_15_15 :
    upperTriangleMatrix caseThree .upper (7, 1) (7, 1) = (14440024737 / 1500000000000) := rfl

end ADMM.FiniteMemory.Reconstruction
