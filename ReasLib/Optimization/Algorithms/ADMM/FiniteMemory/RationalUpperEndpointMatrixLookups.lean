/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalUpperEndpointMatrixData
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMatrixAssembly

/-! Exact rational entries of the candidate matrices and interpolation weights for
the memory-eight ADMM certificate at the upper endpoint `47/25`. -/

public section

set_option linter.style.longLine false
set_option maxRecDepth 4096

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.MatrixBridge

/-- Exact entry of the candidate supply matrix
at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_0_0 : literalQ (0, 0) (0, 0) = (-1318570641 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_0_1 : literalQ (0, 0) (0, 1) = (-151687961 / 60000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_0_2 : literalQ (0, 0) (1, 0) = (329642687 / 5000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_0_3 : literalQ (0, 0) (1, 1) = (-175929339511 / 1500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_0_4 : literalQ (0, 0) (2, 0) = (2115751507 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_0_5 : literalQ (0, 0) (2, 1) = (-39202011623 / 375000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_0_6 : literalQ (0, 0) (3, 0) = (-879786787 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_0_7 : literalQ (0, 0) (3, 1) = (-28089293 / 31250000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_0_8 : literalQ (0, 0) (4, 0) = (14475517 / 4000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_0_9 : literalQ (0, 0) (4, 1) = (9051592943 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_0_10 : literalQ (0, 0) (5, 0) = (-3946811 / 4000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_0_11 : literalQ (0, 0) (5, 1) = (-643598857 / 125000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_0_12 : literalQ (0, 0) (6, 0) = (-6718783 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_0_13 : literalQ (0, 0) (6, 1) = (134233223 / 62500000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_0_14 : literalQ (0, 0) (7, 0) = (4605209 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_0_15 : literalQ (0, 0) (7, 1) = (-174701313 / 62500000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_0_16 : literalQ (0, 0) (8, 0) = (2926571 / 2500000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_0_17 : literalQ (0, 0) (8, 1) = (-25033719 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_0_18 : literalQ (0, 0) (9, 0) = (-9147513 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_0_19 : literalQ (0, 0) (9, 1) = (44174353 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_1_0 : literalQ (0, 1) (0, 0) = (-151687961 / 60000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_1_1 : literalQ (0, 1) (0, 1) = (-1316570641 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_1_2 : literalQ (0, 1) (1, 0) = (263709857 / 4000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_1_3 : literalQ (0, 1) (1, 1) = (1927857299 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_1_4 : literalQ (0, 1) (2, 0) = (-1325198677 / 60000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_1_5 : literalQ (0, 1) (2, 1) = (33058619 / 312500000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_1_6 : literalQ (0, 1) (3, 0) = (-439893531 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_1_7 : literalQ (0, 1) (3, 1) = (-449389889 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_1_8 : literalQ (0, 1) (4, 0) = (1130897 / 312500000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_1_9 : literalQ (0, 1) (4, 1) = (1810325733 / 100000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_1_10 : literalQ (0, 1) (5, 0) = (-9867079 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_1_11 : literalQ (0, 1) (5, 1) = (-2574304537 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_1_12 : literalQ (0, 1) (6, 0) = (-13437647 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_1_13 : literalQ (0, 1) (6, 1) = (1073967543 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_1_14 : literalQ (0, 1) (7, 0) = (1842069 / 4000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_1_15 : literalQ (0, 1) (7, 1) = (-45868701 / 125000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_1_16 : literalQ (0, 1) (8, 0) = (23412401 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_1_17 : literalQ (0, 1) (8, 1) = (1018377123 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_1_18 : literalQ (0, 1) (9, 0) = (-9147513 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(0, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_1_19 : literalQ (0, 1) (9, 1) = (44198047 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_2_0 : literalQ (1, 0) (0, 0) = (329642687 / 5000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_2_1 : literalQ (1, 0) (0, 1) = (263709857 / 4000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_2_2 : literalQ (1, 0) (1, 0) = (-107 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_2_3 : literalQ (1, 0) (1, 1) = (259616440979 / 1500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_2_4 : literalQ (1, 0) (2, 0) = (-135234443 / 2500000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_2_5 : literalQ (1, 0) (2, 1) = (58587180923 / 375000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_2_6 : literalQ (1, 0) (3, 0) = (-31 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_2_7 : literalQ (1, 0) (3, 1) = (270468897 / 5000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_2_8 : literalQ (1, 0) (4, 0) = (-11045911 / 1250000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_2_9 : literalQ (1, 0) (4, 1) = (-35346909 / 4000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_2_10 : literalQ (1, 0) (5, 0) = (-11 / 4000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_2_11 : literalQ (1, 0) (5, 1) = (176734521 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_2_12 : literalQ (1, 0) (6, 0) = (-3311327 / 4000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_2_13 : literalQ (1, 0) (6, 1) = (-827829 / 1000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_2_14 : literalQ (1, 0) (7, 0) = (-51 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_2_15 : literalQ (1, 0) (7, 1) = (16556533 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_2_16 : literalQ (1, 0) (8, 0) = (-14331701 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_2_17 : literalQ (1, 0) (8, 1) = (-14331599 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_2_18 : literalQ (1, 0) (9, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_2_19 : literalQ (1, 0) (9, 1) = (14331701 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_3_0 : literalQ (1, 1) (0, 0) = (-175929339511 / 1500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_3_1 : literalQ (1, 1) (0, 1) = (1927857299 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_3_2 : literalQ (1, 1) (1, 0) = (259616440979 / 1500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_3_3 : literalQ (1, 1) (1, 1) = (1816159441 / 15625000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_3_4 : literalQ (1, 1) (2, 0) = (-174930865477 / 1500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_3_5 : literalQ (1, 1) (2, 1) = (-1022818793 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_3_6 : literalQ (1, 1) (3, 0) = (10997332541 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_3_7 : literalQ (1, 1) (3, 1) = (-50398762747 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_3_8 : literalQ (1, 1) (4, 0) = (6497081553 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_3_9 : literalQ (1, 1) (4, 1) = (-14902101 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_3_10 : literalQ (1, 1) (5, 0) = (246675847 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_3_11 : literalQ (1, 1) (5, 1) = (-114644359 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_3_12 : literalQ (1, 1) (6, 0) = (1114099213 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_3_13 : literalQ (1, 1) (6, 1) = (-295808283 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_3_14 : literalQ (1, 1) (7, 0) = (-115128631 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_3_15 : literalQ (1, 1) (7, 1) = (-594682247 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_3_16 : literalQ (1, 1) (8, 0) = (88272073 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_3_17 : literalQ (1, 1) (8, 1) = (-34479197 / 50000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_3_18 : literalQ (1, 1) (9, 0) = (9147513 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(1, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_3_19 : literalQ (1, 1) (9, 1) = (-358893997 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_4_0 : literalQ (2, 0) (0, 0) = (2115751507 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_4_1 : literalQ (2, 0) (0, 1) = (-1325198677 / 60000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_4_2 : literalQ (2, 0) (1, 0) = (-135234443 / 2500000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_4_3 : literalQ (2, 0) (1, 1) = (-174930865477 / 1500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_4_4 : literalQ (2, 0) (2, 0) = (-1033875963 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_4_5 : literalQ (2, 0) (2, 1) = (-2067751659 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_4_6 : literalQ (2, 0) (3, 0) = (1033875963 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_4_7 : literalQ (2, 0) (3, 1) = (3101635413 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_4_8 : literalQ (2, 0) (4, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_4_9 : literalQ (2, 0) (4, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_4_10 : literalQ (2, 0) (5, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_4_11 : literalQ (2, 0) (5, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_4_12 : literalQ (2, 0) (6, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_4_13 : literalQ (2, 0) (6, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_4_14 : literalQ (2, 0) (7, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_4_15 : literalQ (2, 0) (7, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_4_16 : literalQ (2, 0) (8, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_4_17 : literalQ (2, 0) (8, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_4_18 : literalQ (2, 0) (9, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_4_19 : literalQ (2, 0) (9, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_5_0 : literalQ (2, 1) (0, 0) = (-39202011623 / 375000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_5_1 : literalQ (2, 1) (0, 1) = (33058619 / 312500000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_5_2 : literalQ (2, 1) (1, 0) = (58587180923 / 375000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_5_3 : literalQ (2, 1) (1, 1) = (-1022818793 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_5_4 : literalQ (2, 1) (2, 0) = (-2067751659 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_5_5 : literalQ (2, 1) (2, 1) = (-1033875897 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_5_6 : literalQ (2, 1) (3, 0) = (1033875963 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_5_7 : literalQ (2, 1) (3, 1) = (3101627889 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_5_8 : literalQ (2, 1) (4, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_5_9 : literalQ (2, 1) (4, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_5_10 : literalQ (2, 1) (5, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_5_11 : literalQ (2, 1) (5, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_5_12 : literalQ (2, 1) (6, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_5_13 : literalQ (2, 1) (6, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_5_14 : literalQ (2, 1) (7, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_5_15 : literalQ (2, 1) (7, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_5_16 : literalQ (2, 1) (8, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_5_17 : literalQ (2, 1) (8, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_5_18 : literalQ (2, 1) (9, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(2, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_5_19 : literalQ (2, 1) (9, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_6_0 : literalQ (3, 0) (0, 0) = (-879786787 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_6_1 : literalQ (3, 0) (0, 1) = (-439893531 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_6_2 : literalQ (3, 0) (1, 0) = (-31 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_6_3 : literalQ (3, 0) (1, 1) = (10997332541 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_6_4 : literalQ (3, 0) (2, 0) = (1033875963 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_6_5 : literalQ (3, 0) (2, 1) = (1033875963 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_6_6 : literalQ (3, 0) (3, 0) = (-30817829 / 2000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_6_7 : literalQ (3, 0) (3, 1) = (-671026501 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_6_8 : literalQ (3, 0) (4, 0) = (30817829 / 4000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_6_9 : literalQ (3, 0) (4, 1) = (462294957 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_6_10 : literalQ (3, 0) (5, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_6_11 : literalQ (3, 0) (5, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_6_12 : literalQ (3, 0) (6, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_6_13 : literalQ (3, 0) (6, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_6_14 : literalQ (3, 0) (7, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_6_15 : literalQ (3, 0) (7, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_6_16 : literalQ (3, 0) (8, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_6_17 : literalQ (3, 0) (8, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_6_18 : literalQ (3, 0) (9, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_6_19 : literalQ (3, 0) (9, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_7_0 : literalQ (3, 1) (0, 0) = (-28089293 / 31250000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_7_1 : literalQ (3, 1) (0, 1) = (-449389889 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_7_2 : literalQ (3, 1) (1, 0) = (270468897 / 5000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_7_3 : literalQ (3, 1) (1, 1) = (-50398762747 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_7_4 : literalQ (3, 1) (2, 0) = (3101635413 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_7_5 : literalQ (3, 1) (2, 1) = (3101627889 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_7_6 : literalQ (3, 1) (3, 0) = (-671026501 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_7_7 : literalQ (3, 1) (3, 1) = (18893042561 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_7_8 : literalQ (3, 1) (4, 0) = (30817829 / 4000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_7_9 : literalQ (3, 1) (4, 1) = (92453487 / 100000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_7_10 : literalQ (3, 1) (5, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_7_11 : literalQ (3, 1) (5, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_7_12 : literalQ (3, 1) (6, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_7_13 : literalQ (3, 1) (6, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_7_14 : literalQ (3, 1) (7, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_7_15 : literalQ (3, 1) (7, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_7_16 : literalQ (3, 1) (8, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_7_17 : literalQ (3, 1) (8, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_7_18 : literalQ (3, 1) (9, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(3, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_7_19 : literalQ (3, 1) (9, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_8_0 : literalQ (4, 0) (0, 0) = (14475517 / 4000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_8_1 : literalQ (4, 0) (0, 1) = (1130897 / 312500000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_8_2 : literalQ (4, 0) (1, 0) = (-11045911 / 1250000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_8_3 : literalQ (4, 0) (1, 1) = (6497081553 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_8_4 : literalQ (4, 0) (2, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_8_5 : literalQ (4, 0) (2, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_8_6 : literalQ (4, 0) (3, 0) = (30817829 / 4000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_8_7 : literalQ (4, 0) (3, 1) = (30817829 / 4000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_8_8 : literalQ (4, 0) (4, 0) = (-24866077 / 5000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_8_9 : literalQ (4, 0) (4, 1) = (-81137 / 6400000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_8_10 : literalQ (4, 0) (5, 0) = (24866077 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_8_11 : literalQ (4, 0) (5, 1) = (74601839 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_8_12 : literalQ (4, 0) (6, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_8_13 : literalQ (4, 0) (6, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_8_14 : literalQ (4, 0) (7, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_8_15 : literalQ (4, 0) (7, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_8_16 : literalQ (4, 0) (8, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_8_17 : literalQ (4, 0) (8, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_8_18 : literalQ (4, 0) (9, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_8_19 : literalQ (4, 0) (9, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_9_0 : literalQ (4, 1) (0, 0) = (9051592943 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_9_1 : literalQ (4, 1) (0, 1) = (1810325733 / 100000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_9_2 : literalQ (4, 1) (1, 0) = (-35346909 / 4000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_9_3 : literalQ (4, 1) (1, 1) = (-14902101 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_9_4 : literalQ (4, 1) (2, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_9_5 : literalQ (4, 1) (2, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_9_6 : literalQ (4, 1) (3, 0) = (462294957 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_9_7 : literalQ (4, 1) (3, 1) = (92453487 / 100000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_9_8 : literalQ (4, 1) (4, 0) = (-81137 / 6400000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_9_9 : literalQ (4, 1) (4, 1) = (107332867 / 12500000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_9_10 : literalQ (4, 1) (5, 0) = (24866077 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_9_11 : literalQ (4, 1) (5, 1) = (74598231 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_9_12 : literalQ (4, 1) (6, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_9_13 : literalQ (4, 1) (6, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_9_14 : literalQ (4, 1) (7, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_9_15 : literalQ (4, 1) (7, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_9_16 : literalQ (4, 1) (8, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_9_17 : literalQ (4, 1) (8, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_9_18 : literalQ (4, 1) (9, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(4, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_9_19 : literalQ (4, 1) (9, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_10_0 : literalQ (5, 0) (0, 0) = (-3946811 / 4000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_10_1 : literalQ (5, 0) (0, 1) = (-9867079 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_10_2 : literalQ (5, 0) (1, 0) = (-11 / 4000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_10_3 : literalQ (5, 0) (1, 1) = (246675847 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_10_4 : literalQ (5, 0) (2, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_10_5 : literalQ (5, 0) (2, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_10_6 : literalQ (5, 0) (3, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_10_7 : literalQ (5, 0) (3, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_10_8 : literalQ (5, 0) (4, 0) = (24866077 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_10_9 : literalQ (5, 0) (4, 1) = (24866077 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_10_10 : literalQ (5, 0) (5, 0) = (-7499511 / 2500000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_10_11 : literalQ (5, 0) (5, 1) = (-21944979 / 4000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_10_12 : literalQ (5, 0) (6, 0) = (7499511 / 5000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_10_13 : literalQ (5, 0) (6, 1) = (45033883 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_10_14 : literalQ (5, 0) (7, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_10_15 : literalQ (5, 0) (7, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_10_16 : literalQ (5, 0) (8, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_10_17 : literalQ (5, 0) (8, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_10_18 : literalQ (5, 0) (9, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_10_19 : literalQ (5, 0) (9, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_11_0 : literalQ (5, 1) (0, 0) = (-643598857 / 125000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_11_1 : literalQ (5, 1) (0, 1) = (-2574304537 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_11_2 : literalQ (5, 1) (1, 0) = (176734521 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_11_3 : literalQ (5, 1) (1, 1) = (-114644359 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_11_4 : literalQ (5, 1) (2, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_11_5 : literalQ (5, 1) (2, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_11_6 : literalQ (5, 1) (3, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_11_7 : literalQ (5, 1) (3, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_11_8 : literalQ (5, 1) (4, 0) = (74601839 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_11_9 : literalQ (5, 1) (4, 1) = (74598231 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_11_10 : literalQ (5, 1) (5, 0) = (-21944979 / 4000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_11_11 : literalQ (5, 1) (5, 1) = (2688721 / 1953125000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_11_12 : literalQ (5, 1) (6, 0) = (7499511 / 5000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_11_13 : literalQ (5, 1) (6, 1) = (22498533 / 125000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_11_14 : literalQ (5, 1) (7, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_11_15 : literalQ (5, 1) (7, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_11_16 : literalQ (5, 1) (8, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_11_17 : literalQ (5, 1) (8, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_11_18 : literalQ (5, 1) (9, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(5, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_11_19 : literalQ (5, 1) (9, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_12_0 : literalQ (6, 0) (0, 0) = (-6718783 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_12_1 : literalQ (6, 0) (0, 1) = (-13437647 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_12_2 : literalQ (6, 0) (1, 0) = (-3311327 / 4000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_12_3 : literalQ (6, 0) (1, 1) = (1114099213 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_12_4 : literalQ (6, 0) (2, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_12_5 : literalQ (6, 0) (2, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_12_6 : literalQ (6, 0) (3, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_12_7 : literalQ (6, 0) (3, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_12_8 : literalQ (6, 0) (4, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_12_9 : literalQ (6, 0) (4, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_12_10 : literalQ (6, 0) (5, 0) = (7499511 / 5000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_12_11 : literalQ (6, 0) (5, 1) = (7499511 / 5000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_12_12 : literalQ (6, 0) (6, 0) = (-3843 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_12_13 : literalQ (6, 0) (6, 1) = (-6000921 / 4000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_12_14 : literalQ (6, 0) (7, 0) = (3843 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_12_15 : literalQ (6, 0) (7, 1) = (36279 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_12_16 : literalQ (6, 0) (8, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_12_17 : literalQ (6, 0) (8, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_12_18 : literalQ (6, 0) (9, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_12_19 : literalQ (6, 0) (9, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_13_0 : literalQ (6, 1) (0, 0) = (134233223 / 62500000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_13_1 : literalQ (6, 1) (0, 1) = (1073967543 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_13_2 : literalQ (6, 1) (1, 0) = (-827829 / 1000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_13_3 : literalQ (6, 1) (1, 1) = (-295808283 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_13_4 : literalQ (6, 1) (2, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_13_5 : literalQ (6, 1) (2, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_13_6 : literalQ (6, 1) (3, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_13_7 : literalQ (6, 1) (3, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_13_8 : literalQ (6, 1) (4, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_13_9 : literalQ (6, 1) (4, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_13_10 : literalQ (6, 1) (5, 0) = (45033883 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_13_11 : literalQ (6, 1) (5, 1) = (22498533 / 125000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_13_12 : literalQ (6, 1) (6, 0) = (-6000921 / 4000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_13_13 : literalQ (6, 1) (6, 1) = (659860893 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_13_14 : literalQ (6, 1) (7, 0) = (3843 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_13_15 : literalQ (6, 1) (7, 1) = (11529 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_13_16 : literalQ (6, 1) (8, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_13_17 : literalQ (6, 1) (8, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_13_18 : literalQ (6, 1) (9, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(6, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_13_19 : literalQ (6, 1) (9, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_14_0 : literalQ (7, 0) (0, 0) = (4605209 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_14_1 : literalQ (7, 0) (0, 1) = (1842069 / 4000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_14_2 : literalQ (7, 0) (1, 0) = (-51 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_14_3 : literalQ (7, 0) (1, 1) = (-115128631 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_14_4 : literalQ (7, 0) (2, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_14_5 : literalQ (7, 0) (2, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_14_6 : literalQ (7, 0) (3, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_14_7 : literalQ (7, 0) (3, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_14_8 : literalQ (7, 0) (4, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_14_9 : literalQ (7, 0) (4, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_14_10 : literalQ (7, 0) (5, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_14_11 : literalQ (7, 0) (5, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_14_12 : literalQ (7, 0) (6, 0) = (3843 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_14_13 : literalQ (7, 0) (6, 1) = (3843 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_14_14 : literalQ (7, 0) (7, 0) = (-9214159 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_14_15 : literalQ (7, 0) (7, 1) = (30132277 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_14_16 : literalQ (7, 0) (8, 0) = (9214159 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_14_17 : literalQ (7, 0) (8, 1) = (1096060113 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_14_18 : literalQ (7, 0) (9, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_14_19 : literalQ (7, 0) (9, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_15_0 : literalQ (7, 1) (0, 0) = (-174701313 / 62500000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_15_1 : literalQ (7, 1) (0, 1) = (-45868701 / 125000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_15_2 : literalQ (7, 1) (1, 0) = (16556533 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_15_3 : literalQ (7, 1) (1, 1) = (-594682247 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_15_4 : literalQ (7, 1) (2, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_15_5 : literalQ (7, 1) (2, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_15_6 : literalQ (7, 1) (3, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_15_7 : literalQ (7, 1) (3, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_15_8 : literalQ (7, 1) (4, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_15_9 : literalQ (7, 1) (4, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_15_10 : literalQ (7, 1) (5, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_15_11 : literalQ (7, 1) (5, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_15_12 : literalQ (7, 1) (6, 0) = (36279 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_15_13 : literalQ (7, 1) (6, 1) = (11529 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_15_14 : literalQ (7, 1) (7, 0) = (30132277 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_15_15 : literalQ (7, 1) (7, 1) = (-230269429 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_15_16 : literalQ (7, 1) (8, 0) = (9214159 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_15_17 : literalQ (7, 1) (8, 1) = (27642477 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_15_18 : literalQ (7, 1) (9, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(7, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_15_19 : literalQ (7, 1) (9, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_16_0 : literalQ (8, 0) (0, 0) = (2926571 / 2500000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_16_1 : literalQ (8, 0) (0, 1) = (23412401 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_16_2 : literalQ (8, 0) (1, 0) = (-14331701 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_16_3 : literalQ (8, 0) (1, 1) = (88272073 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_16_4 : literalQ (8, 0) (2, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_16_5 : literalQ (8, 0) (2, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_16_6 : literalQ (8, 0) (3, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_16_7 : literalQ (8, 0) (3, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_16_8 : literalQ (8, 0) (4, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_16_9 : literalQ (8, 0) (4, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_16_10 : literalQ (8, 0) (5, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_16_11 : literalQ (8, 0) (5, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_16_12 : literalQ (8, 0) (6, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_16_13 : literalQ (8, 0) (6, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_16_14 : literalQ (8, 0) (7, 0) = (9214159 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_16_15 : literalQ (8, 0) (7, 1) = (9214159 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_16_16 : literalQ (8, 0) (8, 0) = (-9147513 / 5000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_16_17 : literalQ (8, 0) (8, 1) = (-22901567 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_16_18 : literalQ (8, 0) (9, 0) = (9147513 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_16_19 : literalQ (8, 0) (9, 1) = (13727193 / 125000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_17_0 : literalQ (8, 1) (0, 0) = (-25033719 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_17_1 : literalQ (8, 1) (0, 1) = (1018377123 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_17_2 : literalQ (8, 1) (1, 0) = (-14331599 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_17_3 : literalQ (8, 1) (1, 1) = (-34479197 / 50000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_17_4 : literalQ (8, 1) (2, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_17_5 : literalQ (8, 1) (2, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_17_6 : literalQ (8, 1) (3, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_17_7 : literalQ (8, 1) (3, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_17_8 : literalQ (8, 1) (4, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_17_9 : literalQ (8, 1) (4, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_17_10 : literalQ (8, 1) (5, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_17_11 : literalQ (8, 1) (5, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_17_12 : literalQ (8, 1) (6, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_17_13 : literalQ (8, 1) (6, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_17_14 : literalQ (8, 1) (7, 0) = (1096060113 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_17_15 : literalQ (8, 1) (7, 1) = (27642477 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_17_16 : literalQ (8, 1) (8, 0) = (-22901567 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_17_17 : literalQ (8, 1) (8, 1) = (-31833019 / 31250000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_17_18 : literalQ (8, 1) (9, 0) = (9147513 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(8, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_17_19 : literalQ (8, 1) (9, 1) = (27442539 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_18_0 : literalQ (9, 0) (0, 0) = (-9147513 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_18_1 : literalQ (9, 0) (0, 1) = (-9147513 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_18_2 : literalQ (9, 0) (1, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_18_3 : literalQ (9, 0) (1, 1) = (9147513 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_18_4 : literalQ (9, 0) (2, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_18_5 : literalQ (9, 0) (2, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_18_6 : literalQ (9, 0) (3, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_18_7 : literalQ (9, 0) (3, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_18_8 : literalQ (9, 0) (4, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_18_9 : literalQ (9, 0) (4, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_18_10 : literalQ (9, 0) (5, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_18_11 : literalQ (9, 0) (5, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_18_12 : literalQ (9, 0) (6, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_18_13 : literalQ (9, 0) (6, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_18_14 : literalQ (9, 0) (7, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_18_15 : literalQ (9, 0) (7, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_18_16 : literalQ (9, 0) (8, 0) = (9147513 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_18_17 : literalQ (9, 0) (8, 1) = (9147513 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_18_18 : literalQ (9, 0) (9, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_18_19 : literalQ (9, 0) (9, 1) = (-9147513 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_19_0 : literalQ (9, 1) (0, 0) = (44174353 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_19_1 : literalQ (9, 1) (0, 1) = (44198047 / 500000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_19_2 : literalQ (9, 1) (1, 0) = (14331701 / 20000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_19_3 : literalQ (9, 1) (1, 1) = (-358893997 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_19_4 : literalQ (9, 1) (2, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_19_5 : literalQ (9, 1) (2, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_19_6 : literalQ (9, 1) (3, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_19_7 : literalQ (9, 1) (3, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_19_8 : literalQ (9, 1) (4, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_19_9 : literalQ (9, 1) (4, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_19_10 : literalQ (9, 1) (5, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_19_11 : literalQ (9, 1) (5, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_19_12 : literalQ (9, 1) (6, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_19_13 : literalQ (9, 1) (6, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_19_14 : literalQ (9, 1) (7, 0) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_19_15 : literalQ (9, 1) (7, 1) = 0 := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_19_16 : literalQ (9, 1) (8, 0) = (13727193 / 125000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_19_17 : literalQ (9, 1) (8, 1) = (27442539 / 250000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_19_18 : literalQ (9, 1) (9, 0) = (-9147513 / 10000000000) := rfl

/-- Exact entry of the candidate supply matrix
at row `(9, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_19_19 : literalQ (9, 1) (9, 1) = (100622643 / 62500000000) := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(0, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_0_0 : literalAction (0, 0) 0 = (-2907189 / 2000000000) := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(0, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_0_1 : literalAction (0, 0) 1 = (-159717595981 / 750000000000) := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(0, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_1_0 : literalAction (0, 1) 0 = 0 := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(0, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_1_1 : literalAction (0, 1) 1 = (-137253113 / 62500000000) := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(1, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_2_0 : literalAction (1, 0) 0 = (2907189 / 2000000000) := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(1, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_2_1 : literalAction (1, 0) 1 = (673997032471 / 1500000000000) := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(1, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_3_0 : literalAction (1, 1) 0 = 0 := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(1, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_3_1 : literalAction (1, 1) 1 = (1098022883 / 500000000000) := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(2, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_4_0 : literalAction (2, 0) 0 = 0 := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(2, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_4_1 : literalAction (2, 0) 1 = (-88459325147 / 375000000000) := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(2, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_5_0 : literalAction (2, 1) 0 = 0 := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(2, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_5_1 : literalAction (2, 1) 1 = (2255985853 / 500000000000) := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(3, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_6_0 : literalAction (3, 0) 0 = 0 := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(3, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_6_1 : literalAction (3, 0) 1 = (-3621071243 / 250000000000) := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(3, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_7_0 : literalAction (3, 1) 0 = 0 := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(3, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_7_1 : literalAction (3, 1) 1 = (-949817219 / 50000000000) := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(4, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_8_0 : literalAction (4, 0) 0 = 0 := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(4, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_8_1 : literalAction (4, 0) 1 = (5969120931 / 500000000000) := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(4, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_9_0 : literalAction (4, 1) 0 = 0 := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(4, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_9_1 : literalAction (4, 1) 1 = (825706387 / 31250000000) := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(5, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_10_0 : literalAction (5, 0) 0 = 0 := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(5, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_10_1 : literalAction (5, 0) 1 = (-281950603 / 100000000000) := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(5, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_11_0 : literalAction (5, 1) 0 = 0 := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(5, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_11_1 : literalAction (5, 1) 1 = (-7379019317 / 500000000000) := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(6, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_12_0 : literalAction (6, 0) 0 = 0 := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(6, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_12_1 : literalAction (6, 0) 1 = (194507573 / 125000000000) := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(6, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_13_0 : literalAction (6, 1) 0 = 0 := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(6, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_13_1 : literalAction (6, 1) 1 = (2187886707 / 500000000000) := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(7, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_14_0 : literalAction (7, 0) 0 = 0 := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(7, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_14_1 : literalAction (7, 0) 1 = (462366119 / 125000000000) := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(7, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_15_0 : literalAction (7, 1) 0 = 0 := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(7, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_15_1 : literalAction (7, 1) 1 = (-1211041903 / 500000000000) := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(8, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_16_0 : literalAction (8, 0) 0 = 0 := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(8, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_16_1 : literalAction (8, 0) 1 = (-37246701 / 100000000000) := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(8, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_17_0 : literalAction (8, 1) 0 = 0 := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(8, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_17_1 : literalAction (8, 1) 1 = (61696101 / 125000000000) := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(9, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_18_0 : literalAction (9, 0) 0 = 0 := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(9, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_18_1 : literalAction (9, 0) 1 = 0 := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(9, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_19_0 : literalAction (9, 1) 0 = 0 := rfl

/-- Exact entry of the supply matrix action on the two scalar modes
at row `(9, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_19_1 : literalAction (9, 1) 1 = (7451051 / 20000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(0, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_0_0 : literalPrefix (0, 0) 0 = (2907189 / 2000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(0, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_0_1 : literalPrefix (0, 0) 1 = (159717595981 / 750000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(0, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_1_0 : literalPrefix (0, 1) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(0, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_1_1 : literalPrefix (0, 1) 1 = (137253113 / 62500000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(1, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_2_0 : literalPrefix (1, 0) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(1, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_2_1 : literalPrefix (1, 0) 1 = (-354561840509 / 1500000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(1, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_3_0 : literalPrefix (1, 1) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(1, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_3_1 : literalPrefix (1, 1) 1 = (2021 / 500000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(2, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_4_0 : literalPrefix (2, 0) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(2, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_4_1 : literalPrefix (2, 0) 1 = (-241513307 / 500000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(2, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_5_0 : literalPrefix (2, 1) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(2, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_5_1 : literalPrefix (2, 1) 1 = (-281997979 / 62500000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(3, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_6_0 : literalPrefix (3, 0) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(3, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_6_1 : literalPrefix (3, 0) 1 = (7000629179 / 500000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(3, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_7_0 : literalPrefix (3, 1) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(3, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_7_1 : literalPrefix (3, 1) 1 = (3621094179 / 250000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(4, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_8_0 : literalPrefix (4, 0) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(4, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_8_1 : literalPrefix (4, 0) 1 = (128938531 / 62500000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(4, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_9_0 : literalPrefix (4, 1) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(4, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_9_1 : literalPrefix (4, 1) 1 = (-2984556917 / 250000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(5, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_10_0 : literalPrefix (5, 0) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(5, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_10_1 : literalPrefix (5, 0) 1 = (2441261263 / 500000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(5, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_11_0 : literalPrefix (5, 1) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(5, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_11_1 : literalPrefix (5, 1) 1 = (1409905483 / 500000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(6, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_12_0 : literalPrefix (6, 0) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(6, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_12_1 : literalPrefix (6, 0) 1 = (1663230971 / 500000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(6, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_13_0 : literalPrefix (6, 1) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(6, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_13_1 : literalPrefix (6, 1) 1 = (-97247653 / 62500000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(7, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_14_0 : literalPrefix (7, 0) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(7, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_14_1 : literalPrefix (7, 0) 1 = (-37246701 / 100000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(7, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_15_0 : literalPrefix (7, 1) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(7, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_15_1 : literalPrefix (7, 1) 1 = (433060679 / 500000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(8, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_16_0 : literalPrefix (8, 0) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(8, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_16_1 : literalPrefix (8, 0) 1 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(8, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_17_0 : literalPrefix (8, 1) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix
at row `(8, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_17_1 : literalPrefix (8, 1) 1 = (7451051 / 20000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_0_0 : literalA (0, 0) (0, 0) = (52008611 / 400000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_0_1 : literalA (0, 0) (0, 1) = (1266767 / 625000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_0_2 : literalA (0, 0) (1, 0) = (-313254757 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_0_3 : literalA (0, 0) (1, 1) = (177460931291 / 1500000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_0_4 : literalA (0, 0) (2, 0) = (-261845017 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_0_5 : literalA (0, 0) (2, 1) = (52006018157 / 500000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_0_6 : literalA (0, 0) (3, 0) = (387565431 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_0_7 : literalA (0, 0) (3, 1) = (739383 / 1000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_0_8 : literalA (0, 0) (4, 0) = (-1926173 / 1250000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_0_9 : literalA (0, 0) (4, 1) = (-33312251 / 2000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_0_10 : literalA (0, 0) (5, 0) = (392181 / 625000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_0_11 : literalA (0, 0) (5, 1) = (17421309 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_0_12 : literalA (0, 0) (6, 0) = (16845107 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_0_13 : literalA (0, 0) (6, 1) = (-10863883 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_0_14 : literalA (0, 0) (7, 0) = (614573 / 625000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_0_15 : literalA (0, 0) (7, 1) = (3647523 / 1250000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_1_0 : literalA (0, 1) (0, 0) = (1266767 / 625000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_1_1 : literalA (0, 1) (0, 1) = (511782043 / 3906250000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_1_2 : literalA (0, 1) (1, 0) = (-31990750611 / 500000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_1_3 : literalA (0, 1) (1, 1) = (-14182041 / 2000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_1_4 : literalA (0, 1) (2, 0) = (112404541 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_1_5 : literalA (0, 1) (2, 1) = (-1055411169 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_1_6 : literalA (0, 1) (3, 0) = (19973856411 / 500000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_1_7 : literalA (0, 1) (3, 1) = (1807571 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_1_8 : literalA (0, 1) (4, 0) = (-15464601 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_1_9 : literalA (0, 1) (4, 1) = (-85558501 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_1_10 : literalA (0, 1) (5, 0) = (926073 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_1_11 : literalA (0, 1) (5, 1) = (310779 / 78125000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_1_12 : literalA (0, 1) (6, 0) = (832461 / 1250000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_1_13 : literalA (0, 1) (6, 1) = (-1098609 / 500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_1_14 : literalA (0, 1) (7, 0) = (1255821 / 1250000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(0, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_1_15 : literalA (0, 1) (7, 1) = (2305799 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_2_0 : literalA (1, 0) (0, 0) = (-313254757 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_2_1 : literalA (1, 0) (0, 1) = (-31990750611 / 500000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_2_2 : literalA (1, 0) (1, 0) = (238727267 / 2000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_2_3 : literalA (1, 0) (1, 1) = (-260812432391 / 1500000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_2_4 : literalA (1, 0) (2, 0) = (-67344007 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_2_5 : literalA (1, 0) (2, 1) = (-92271799 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_2_6 : literalA (1, 0) (3, 0) = (-885781507 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_2_7 : literalA (1, 0) (3, 1) = (4936103541 / 100000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_2_8 : literalA (1, 0) (4, 0) = (187797661 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_2_9 : literalA (1, 0) (4, 1) = (63418647 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_2_10 : literalA (1, 0) (5, 0) = (-8404979 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_2_11 : literalA (1, 0) (5, 1) = (-5081737 / 250000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_2_12 : literalA (1, 0) (6, 0) = (-1106201 / 2000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_2_13 : literalA (1, 0) (6, 1) = (134971 / 39062500) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_2_14 : literalA (1, 0) (7, 0) = (19971869 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_2_15 : literalA (1, 0) (7, 1) = (-12438443 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_3_0 : literalA (1, 1) (0, 0) = (177460931291 / 1500000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_3_1 : literalA (1, 1) (0, 1) = (-14182041 / 2000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_3_2 : literalA (1, 1) (1, 0) = (-260812432391 / 1500000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_3_3 : literalA (1, 1) (1, 1) = (6668654471 / 500000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_3_4 : literalA (1, 1) (2, 0) = (135469317 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_3_5 : literalA (1, 1) (2, 1) = (-6501411 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_3_6 : literalA (1, 1) (3, 0) = (-41318363 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_3_7 : literalA (1, 1) (3, 1) = (-21435959 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_3_8 : literalA (1, 1) (4, 0) = (26392133 / 1250000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_3_9 : literalA (1, 1) (4, 1) = (1125861 / 1000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_3_10 : literalA (1, 1) (5, 0) = (-1307803 / 1000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_3_11 : literalA (1, 1) (5, 1) = (-18076423 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_3_12 : literalA (1, 1) (6, 0) = (-22802289 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_3_13 : literalA (1, 1) (6, 1) = (41130273 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_3_14 : literalA (1, 1) (7, 0) = (727907 / 2000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(1, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_3_15 : literalA (1, 1) (7, 1) = (-996859 / 1000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_4_0 : literalA (2, 0) (0, 0) = (-261845017 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_4_1 : literalA (2, 0) (0, 1) = (112404541 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_4_2 : literalA (2, 0) (1, 0) = (-67344007 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_4_3 : literalA (2, 0) (1, 1) = (135469317 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_4_4 : literalA (2, 0) (2, 0) = (261467483 / 1250000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_4_5 : literalA (2, 0) (2, 1) = (-36415770457 / 500000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_4_6 : literalA (2, 0) (3, 0) = (-535578103 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_4_7 : literalA (2, 0) (3, 1) = (-516397 / 12500000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_4_8 : literalA (2, 0) (4, 0) = (-75315459 / 1000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_4_9 : literalA (2, 0) (4, 1) = (46564339 / 1000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_4_10 : literalA (2, 0) (5, 0) = (318231901 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_4_11 : literalA (2, 0) (5, 1) = (42538291 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_4_12 : literalA (2, 0) (6, 0) = (1399817 / 500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_4_13 : literalA (2, 0) (6, 1) = (-162492897 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_4_14 : literalA (2, 0) (7, 0) = (-82624617 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_4_15 : literalA (2, 0) (7, 1) = (4650883 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_5_0 : literalA (2, 1) (0, 0) = (52006018157 / 500000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_5_1 : literalA (2, 1) (0, 1) = (-1055411169 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_5_2 : literalA (2, 1) (1, 0) = (-92271799 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_5_3 : literalA (2, 1) (1, 1) = (-6501411 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_5_4 : literalA (2, 1) (2, 0) = (-36415770457 / 500000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_5_5 : literalA (2, 1) (2, 1) = (28822774859 / 250000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_5_6 : literalA (2, 1) (3, 0) = (10959259 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_5_7 : literalA (2, 1) (3, 1) = (-41521519 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_5_8 : literalA (2, 1) (4, 0) = (-33735433 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_5_9 : literalA (2, 1) (4, 1) = (-493087 / 125000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_5_10 : literalA (2, 1) (5, 0) = (342367 / 20000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_5_11 : literalA (2, 1) (5, 1) = (1888701 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_5_12 : literalA (2, 1) (6, 0) = (-3095557 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_5_13 : literalA (2, 1) (6, 1) = (-26818913 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_5_14 : literalA (2, 1) (7, 0) = (-21110027 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(2, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_5_15 : literalA (2, 1) (7, 1) = (16464237 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_6_0 : literalA (3, 0) (0, 0) = (387565431 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_6_1 : literalA (3, 0) (0, 1) = (19973856411 / 500000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_6_2 : literalA (3, 0) (1, 0) = (-885781507 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_6_3 : literalA (3, 0) (1, 1) = (-41318363 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_6_4 : literalA (3, 0) (2, 0) = (-535578103 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_6_5 : literalA (3, 0) (2, 1) = (10959259 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_6_6 : literalA (3, 0) (3, 0) = (915787937 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_6_7 : literalA (3, 0) (3, 1) = (-17838673 / 2000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_6_8 : literalA (3, 0) (4, 0) = (-87028569 / 2000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_6_9 : literalA (3, 0) (4, 1) = (-343451171 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_6_10 : literalA (3, 0) (5, 0) = (-75664107 / 1250000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_6_11 : literalA (3, 0) (5, 1) = (4583876417 / 125000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_6_12 : literalA (3, 0) (6, 0) = (229493651 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_6_13 : literalA (3, 0) (6, 1) = (14958959 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_6_14 : literalA (3, 0) (7, 0) = (2226887 / 312500000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_6_15 : literalA (3, 0) (7, 1) = (-7010237 / 625000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_7_0 : literalA (3, 1) (0, 0) = (739383 / 1000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_7_1 : literalA (3, 1) (0, 1) = (1807571 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_7_2 : literalA (3, 1) (1, 0) = (4936103541 / 100000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_7_3 : literalA (3, 1) (1, 1) = (-21435959 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_7_4 : literalA (3, 1) (2, 0) = (-516397 / 12500000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_7_5 : literalA (3, 1) (2, 1) = (-41521519 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_7_6 : literalA (3, 1) (3, 0) = (-17838673 / 2000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_7_7 : literalA (3, 1) (3, 1) = (9408740829 / 250000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_7_8 : literalA (3, 1) (4, 0) = (1259799 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_7_9 : literalA (3, 1) (4, 1) = (-39495479 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_7_10 : literalA (3, 1) (5, 0) = (-62345431 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_7_11 : literalA (3, 1) (5, 1) = (-7602559 / 2000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_7_12 : literalA (3, 1) (6, 0) = (13586017 / 1250000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_7_13 : literalA (3, 1) (6, 1) = (2884551 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_7_14 : literalA (3, 1) (7, 0) = (339798139 / 100000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(3, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_7_15 : literalA (3, 1) (7, 1) = (-2121931 / 1250000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_8_0 : literalA (4, 0) (0, 0) = (-1926173 / 1250000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_8_1 : literalA (4, 0) (0, 1) = (-15464601 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_8_2 : literalA (4, 0) (1, 0) = (187797661 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_8_3 : literalA (4, 0) (1, 1) = (26392133 / 1250000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_8_4 : literalA (4, 0) (2, 0) = (-75315459 / 1000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_8_5 : literalA (4, 0) (2, 1) = (-33735433 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_8_6 : literalA (4, 0) (3, 0) = (-87028569 / 2000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_8_7 : literalA (4, 0) (3, 1) = (1259799 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_8_8 : literalA (4, 0) (4, 0) = (173884489 / 1250000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_8_9 : literalA (4, 0) (4, 1) = (-8964573 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_8_10 : literalA (4, 0) (5, 0) = (-127081119 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_8_11 : literalA (4, 0) (5, 1) = (-3086845767 / 125000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_8_12 : literalA (4, 0) (6, 0) = (-183753291 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_8_13 : literalA (4, 0) (6, 1) = (3679895179 / 125000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_8_14 : literalA (4, 0) (7, 0) = (3789323 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_8_15 : literalA (4, 0) (7, 1) = (183969 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_9_0 : literalA (4, 1) (0, 0) = (-33312251 / 2000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_9_1 : literalA (4, 1) (0, 1) = (-85558501 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_9_2 : literalA (4, 1) (1, 0) = (63418647 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_9_3 : literalA (4, 1) (1, 1) = (1125861 / 1000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_9_4 : literalA (4, 1) (2, 0) = (46564339 / 1000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_9_5 : literalA (4, 1) (2, 1) = (-493087 / 125000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_9_6 : literalA (4, 1) (3, 0) = (-343451171 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_9_7 : literalA (4, 1) (3, 1) = (-39495479 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_9_8 : literalA (4, 1) (4, 0) = (-8964573 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_9_9 : literalA (4, 1) (4, 1) = (6127618283 / 250000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_9_10 : literalA (4, 1) (5, 0) = (37210977 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_9_11 : literalA (4, 1) (5, 1) = (-7282087 / 1250000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_9_12 : literalA (4, 1) (6, 0) = (-57725321 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_9_13 : literalA (4, 1) (6, 1) = (-33156823 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_9_14 : literalA (4, 1) (7, 0) = (464647 / 2000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(4, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_9_15 : literalA (4, 1) (7, 1) = (664107 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_10_0 : literalA (5, 0) (0, 0) = (392181 / 625000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_10_1 : literalA (5, 0) (0, 1) = (926073 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_10_2 : literalA (5, 0) (1, 0) = (-8404979 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_10_3 : literalA (5, 0) (1, 1) = (-1307803 / 1000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_10_4 : literalA (5, 0) (2, 0) = (318231901 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_10_5 : literalA (5, 0) (2, 1) = (342367 / 20000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_10_6 : literalA (5, 0) (3, 0) = (-75664107 / 1250000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_10_7 : literalA (5, 0) (3, 1) = (-62345431 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_10_8 : literalA (5, 0) (4, 0) = (-127081119 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_10_9 : literalA (5, 0) (4, 1) = (37210977 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_10_10 : literalA (5, 0) (5, 0) = (456041129 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_10_11 : literalA (5, 0) (5, 1) = (-1396947 / 2000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_10_12 : literalA (5, 0) (6, 0) = (-6339841 / 200000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_10_13 : literalA (5, 0) (6, 1) = (-2179880779 / 125000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_10_14 : literalA (5, 0) (7, 0) = (-165901 / 50000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_10_15 : literalA (5, 0) (7, 1) = (10874001429 / 500000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_11_0 : literalA (5, 1) (0, 0) = (17421309 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_11_1 : literalA (5, 1) (0, 1) = (310779 / 78125000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_11_2 : literalA (5, 1) (1, 0) = (-5081737 / 250000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_11_3 : literalA (5, 1) (1, 1) = (-18076423 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_11_4 : literalA (5, 1) (2, 0) = (42538291 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_11_5 : literalA (5, 1) (2, 1) = (1888701 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_11_6 : literalA (5, 1) (3, 0) = (4583876417 / 125000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_11_7 : literalA (5, 1) (3, 1) = (-7602559 / 2000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_11_8 : literalA (5, 1) (4, 0) = (-3086845767 / 125000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_11_9 : literalA (5, 1) (4, 1) = (-7282087 / 1250000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_11_10 : literalA (5, 1) (5, 0) = (-1396947 / 2000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_11_11 : literalA (5, 1) (5, 1) = (9009633333 / 500000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_11_12 : literalA (5, 1) (6, 0) = (17651353 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_11_13 : literalA (5, 1) (6, 1) = (-56172897 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_11_14 : literalA (5, 1) (7, 0) = (-11595927 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(5, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_11_15 : literalA (5, 1) (7, 1) = (-7987 / 3906250) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_12_0 : literalA (6, 0) (0, 0) = (16845107 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_12_1 : literalA (6, 0) (0, 1) = (832461 / 1250000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_12_2 : literalA (6, 0) (1, 0) = (-1106201 / 2000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_12_3 : literalA (6, 0) (1, 1) = (-22802289 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_12_4 : literalA (6, 0) (2, 0) = (1399817 / 500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_12_5 : literalA (6, 0) (2, 1) = (-3095557 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_12_6 : literalA (6, 0) (3, 0) = (229493651 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_12_7 : literalA (6, 0) (3, 1) = (13586017 / 1250000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_12_8 : literalA (6, 0) (4, 0) = (-183753291 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_12_9 : literalA (6, 0) (4, 1) = (-57725321 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_12_10 : literalA (6, 0) (5, 0) = (-6339841 / 200000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_12_11 : literalA (6, 0) (5, 1) = (17651353 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_12_12 : literalA (6, 0) (6, 0) = (264273293 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_12_13 : literalA (6, 0) (6, 1) = (29390699 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_12_14 : literalA (6, 0) (7, 0) = (-27115599 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_12_15 : literalA (6, 0) (7, 1) = (-6173472429 / 500000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_13_0 : literalA (6, 1) (0, 0) = (-10863883 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_13_1 : literalA (6, 1) (0, 1) = (-1098609 / 500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_13_2 : literalA (6, 1) (1, 0) = (134971 / 39062500) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_13_3 : literalA (6, 1) (1, 1) = (41130273 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_13_4 : literalA (6, 1) (2, 0) = (-162492897 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_13_5 : literalA (6, 1) (2, 1) = (-26818913 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_13_6 : literalA (6, 1) (3, 0) = (14958959 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_13_7 : literalA (6, 1) (3, 1) = (2884551 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_13_8 : literalA (6, 1) (4, 0) = (3679895179 / 125000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_13_9 : literalA (6, 1) (4, 1) = (-33156823 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_13_10 : literalA (6, 1) (5, 0) = (-2179880779 / 125000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_13_11 : literalA (6, 1) (5, 1) = (-56172897 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_13_12 : literalA (6, 1) (6, 0) = (29390699 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_13_13 : literalA (6, 1) (6, 1) = (3029791413 / 250000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_13_14 : literalA (6, 1) (7, 0) = (-5359509 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(6, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_13_15 : literalA (6, 1) (7, 1) = (-43042743 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_14_0 : literalA (7, 0) (0, 0) = (614573 / 625000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_14_1 : literalA (7, 0) (0, 1) = (1255821 / 1250000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_14_2 : literalA (7, 0) (1, 0) = (19971869 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_14_3 : literalA (7, 0) (1, 1) = (727907 / 2000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_14_4 : literalA (7, 0) (2, 0) = (-82624617 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_14_5 : literalA (7, 0) (2, 1) = (-21110027 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_14_6 : literalA (7, 0) (3, 0) = (2226887 / 312500000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_14_7 : literalA (7, 0) (3, 1) = (339798139 / 100000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_14_8 : literalA (7, 0) (4, 0) = (3789323 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_14_9 : literalA (7, 0) (4, 1) = (464647 / 2000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_14_10 : literalA (7, 0) (5, 0) = (-165901 / 50000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_14_11 : literalA (7, 0) (5, 1) = (-11595927 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_14_12 : literalA (7, 0) (6, 0) = (-27115599 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_14_13 : literalA (7, 0) (6, 1) = (-5359509 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_14_14 : literalA (7, 0) (7, 0) = (62006049 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_14_15 : literalA (7, 0) (7, 1) = (4665737 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_15_0 : literalA (7, 1) (0, 0) = (3647523 / 1250000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_15_1 : literalA (7, 1) (0, 1) = (2305799 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_15_2 : literalA (7, 1) (1, 0) = (-12438443 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_15_3 : literalA (7, 1) (1, 1) = (-996859 / 1000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_15_4 : literalA (7, 1) (2, 0) = (4650883 / 2500000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_15_5 : literalA (7, 1) (2, 1) = (16464237 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_15_6 : literalA (7, 1) (3, 0) = (-7010237 / 625000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_15_7 : literalA (7, 1) (3, 1) = (-2121931 / 1250000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_15_8 : literalA (7, 1) (4, 0) = (183969 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_15_9 : literalA (7, 1) (4, 1) = (664107 / 5000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_15_10 : literalA (7, 1) (5, 0) = (10874001429 / 500000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_15_11 : literalA (7, 1) (5, 1) = (-7987 / 3906250) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_15_12 : literalA (7, 1) (6, 0) = (-6173472429 / 500000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_15_13 : literalA (7, 1) (6, 1) = (-43042743 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_15_14 : literalA (7, 1) (7, 0) = (4665737 / 10000000000) := rfl

/-- Exact entry of the leading block of the candidate storage matrix
at row `(7, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_15_15 : literalA (7, 1) (7, 1) = (4813341579 / 500000000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(0, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_0_0 : literalT (0, 0) 0 = (-8449483 / 5000000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(0, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_0_1 : literalT (0, 0) 1 = (119153 / 400000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(0, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_1_0 : literalT (0, 1) 0 = (-7833271 / 10000000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(0, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_1_1 : literalT (0, 1) 1 = (-18106771 / 10000000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(1, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_2_0 : literalT (1, 0) 0 = (2183743 / 5000000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(1, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_2_1 : literalT (1, 0) 1 = (20470943 / 10000000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(1, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_3_0 : literalT (1, 1) 0 = (88289 / 5000000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(1, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_3_1 : literalT (1, 1) 1 = (147271 / 10000000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(2, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_4_0 : literalT (2, 0) 0 = (75177 / 15625000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(2, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_4_1 : literalT (2, 0) 1 = (5624077 / 10000000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(2, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_5_0 : literalT (2, 1) 0 = (4504579 / 10000000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(2, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_5_1 : literalT (2, 1) 1 = (-311529 / 400000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(3, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_6_0 : literalT (3, 0) 0 = (-58080029 / 10000000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(3, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_6_1 : literalT (3, 0) 1 = (25111127 / 10000000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(3, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_7_0 : literalT (3, 1) 0 = (-21709503 / 10000000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(3, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_7_1 : literalT (3, 1) 1 = (3077781 / 2000000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(4, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_8_0 : literalT (4, 0) 0 = (51125759 / 10000000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(4, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_8_1 : literalT (4, 0) 1 = (-3556837 / 625000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(4, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_9_0 : literalT (4, 1) 0 = (3499979 / 1000000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(4, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_9_1 : literalT (4, 1) 1 = (3894607 / 10000000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(5, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_10_0 : literalT (5, 0) 0 = (-4634183 / 2500000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(5, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_10_1 : literalT (5, 0) 1 = (-59757337 / 10000000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(5, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_11_0 : literalT (5, 1) 0 = (1763857 / 2500000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(5, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_11_1 : literalT (5, 1) 1 = (9712881 / 10000000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(6, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_12_0 : literalT (6, 0) 0 = (-58620849 / 10000000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(6, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_12_1 : literalT (6, 0) 1 = (20265729 / 2500000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(6, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_13_0 : literalT (6, 1) 0 = (-792741 / 2000000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(6, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_13_1 : literalT (6, 1) 1 = (-24871 / 100000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(7, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_14_0 : literalT (7, 0) 0 = (-614101 / 10000000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(7, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_14_1 : literalT (7, 0) 1 = (-14954587 / 10000000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(7, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_15_0 : literalT (7, 1) 0 = (-2400831 / 2500000000) := rfl

/-- Exact entry of the off-diagonal block of the candidate storage matrix
at row `(7, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_15_1 : literalT (7, 1) 1 = (-8433651 / 2500000000) := rfl

/-- Exact entry of the terminal block of the candidate storage matrix
at row `0` and column `0`. -/
@[simp] theorem lookup_literalW_0_0 : literalW 0 0 = (6143019 / 1250000000) := rfl

/-- Exact entry of the terminal block of the candidate storage matrix
at row `0` and column `1`. -/
@[simp] theorem lookup_literalW_0_1 : literalW 0 1 = (-906643 / 2500000000) := rfl

/-- Exact entry of the terminal block of the candidate storage matrix
at row `1` and column `0`. -/
@[simp] theorem lookup_literalW_1_0 : literalW 1 0 = (-906643 / 2500000000) := rfl

/-- Exact entry of the terminal block of the candidate storage matrix
at row `1` and column `1`. -/
@[simp] theorem lookup_literalW_1_1 : literalW 1 1 = (73397123 / 20000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_0_0 : literalP (0, 0) (0, 0) = (52008611 / 400000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_0_1 : literalP (0, 0) (0, 1) = (1266767 / 625000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_0_2 : literalP (0, 0) (1, 0) = (-313254757 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_0_3 : literalP (0, 0) (1, 1) = (177460931291 / 1500000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_0_4 : literalP (0, 0) (2, 0) = (-261845017 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_0_5 : literalP (0, 0) (2, 1) = (52006018157 / 500000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_0_6 : literalP (0, 0) (3, 0) = (387565431 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_0_7 : literalP (0, 0) (3, 1) = (739383 / 1000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_0_8 : literalP (0, 0) (4, 0) = (-1926173 / 1250000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_0_9 : literalP (0, 0) (4, 1) = (-33312251 / 2000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_0_10 : literalP (0, 0) (5, 0) = (392181 / 625000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_0_11 : literalP (0, 0) (5, 1) = (17421309 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_0_12 : literalP (0, 0) (6, 0) = (16845107 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_0_13 : literalP (0, 0) (6, 1) = (-10863883 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_0_14 : literalP (0, 0) (7, 0) = (614573 / 625000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_0_15 : literalP (0, 0) (7, 1) = (3647523 / 1250000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_0_16 : literalP (0, 0) (8, 0) = (-8449483 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_0_17 : literalP (0, 0) (8, 1) = (119153 / 400000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_1_0 : literalP (0, 1) (0, 0) = (1266767 / 625000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_1_1 : literalP (0, 1) (0, 1) = (511782043 / 3906250000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_1_2 : literalP (0, 1) (1, 0) = (-31990750611 / 500000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_1_3 : literalP (0, 1) (1, 1) = (-14182041 / 2000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_1_4 : literalP (0, 1) (2, 0) = (112404541 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_1_5 : literalP (0, 1) (2, 1) = (-1055411169 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_1_6 : literalP (0, 1) (3, 0) = (19973856411 / 500000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_1_7 : literalP (0, 1) (3, 1) = (1807571 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_1_8 : literalP (0, 1) (4, 0) = (-15464601 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_1_9 : literalP (0, 1) (4, 1) = (-85558501 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_1_10 : literalP (0, 1) (5, 0) = (926073 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_1_11 : literalP (0, 1) (5, 1) = (310779 / 78125000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_1_12 : literalP (0, 1) (6, 0) = (832461 / 1250000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_1_13 : literalP (0, 1) (6, 1) = (-1098609 / 500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_1_14 : literalP (0, 1) (7, 0) = (1255821 / 1250000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_1_15 : literalP (0, 1) (7, 1) = (2305799 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_1_16 : literalP (0, 1) (8, 0) = (-7833271 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(0, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_1_17 : literalP (0, 1) (8, 1) = (-18106771 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_2_0 : literalP (1, 0) (0, 0) = (-313254757 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_2_1 : literalP (1, 0) (0, 1) = (-31990750611 / 500000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_2_2 : literalP (1, 0) (1, 0) = (238727267 / 2000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_2_3 : literalP (1, 0) (1, 1) = (-260812432391 / 1500000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_2_4 : literalP (1, 0) (2, 0) = (-67344007 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_2_5 : literalP (1, 0) (2, 1) = (-92271799 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_2_6 : literalP (1, 0) (3, 0) = (-885781507 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_2_7 : literalP (1, 0) (3, 1) = (4936103541 / 100000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_2_8 : literalP (1, 0) (4, 0) = (187797661 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_2_9 : literalP (1, 0) (4, 1) = (63418647 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_2_10 : literalP (1, 0) (5, 0) = (-8404979 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_2_11 : literalP (1, 0) (5, 1) = (-5081737 / 250000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_2_12 : literalP (1, 0) (6, 0) = (-1106201 / 2000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_2_13 : literalP (1, 0) (6, 1) = (134971 / 39062500) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_2_14 : literalP (1, 0) (7, 0) = (19971869 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_2_15 : literalP (1, 0) (7, 1) = (-12438443 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_2_16 : literalP (1, 0) (8, 0) = (2183743 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_2_17 : literalP (1, 0) (8, 1) = (20470943 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_3_0 : literalP (1, 1) (0, 0) = (177460931291 / 1500000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_3_1 : literalP (1, 1) (0, 1) = (-14182041 / 2000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_3_2 : literalP (1, 1) (1, 0) = (-260812432391 / 1500000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_3_3 : literalP (1, 1) (1, 1) = (6668654471 / 500000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_3_4 : literalP (1, 1) (2, 0) = (135469317 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_3_5 : literalP (1, 1) (2, 1) = (-6501411 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_3_6 : literalP (1, 1) (3, 0) = (-41318363 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_3_7 : literalP (1, 1) (3, 1) = (-21435959 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_3_8 : literalP (1, 1) (4, 0) = (26392133 / 1250000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_3_9 : literalP (1, 1) (4, 1) = (1125861 / 1000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_3_10 : literalP (1, 1) (5, 0) = (-1307803 / 1000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_3_11 : literalP (1, 1) (5, 1) = (-18076423 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_3_12 : literalP (1, 1) (6, 0) = (-22802289 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_3_13 : literalP (1, 1) (6, 1) = (41130273 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_3_14 : literalP (1, 1) (7, 0) = (727907 / 2000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_3_15 : literalP (1, 1) (7, 1) = (-996859 / 1000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_3_16 : literalP (1, 1) (8, 0) = (88289 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(1, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_3_17 : literalP (1, 1) (8, 1) = (147271 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_4_0 : literalP (2, 0) (0, 0) = (-261845017 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_4_1 : literalP (2, 0) (0, 1) = (112404541 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_4_2 : literalP (2, 0) (1, 0) = (-67344007 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_4_3 : literalP (2, 0) (1, 1) = (135469317 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_4_4 : literalP (2, 0) (2, 0) = (261467483 / 1250000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_4_5 : literalP (2, 0) (2, 1) = (-36415770457 / 500000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_4_6 : literalP (2, 0) (3, 0) = (-535578103 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_4_7 : literalP (2, 0) (3, 1) = (-516397 / 12500000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_4_8 : literalP (2, 0) (4, 0) = (-75315459 / 1000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_4_9 : literalP (2, 0) (4, 1) = (46564339 / 1000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_4_10 : literalP (2, 0) (5, 0) = (318231901 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_4_11 : literalP (2, 0) (5, 1) = (42538291 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_4_12 : literalP (2, 0) (6, 0) = (1399817 / 500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_4_13 : literalP (2, 0) (6, 1) = (-162492897 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_4_14 : literalP (2, 0) (7, 0) = (-82624617 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_4_15 : literalP (2, 0) (7, 1) = (4650883 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_4_16 : literalP (2, 0) (8, 0) = (75177 / 15625000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_4_17 : literalP (2, 0) (8, 1) = (5624077 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_5_0 : literalP (2, 1) (0, 0) = (52006018157 / 500000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_5_1 : literalP (2, 1) (0, 1) = (-1055411169 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_5_2 : literalP (2, 1) (1, 0) = (-92271799 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_5_3 : literalP (2, 1) (1, 1) = (-6501411 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_5_4 : literalP (2, 1) (2, 0) = (-36415770457 / 500000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_5_5 : literalP (2, 1) (2, 1) = (28822774859 / 250000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_5_6 : literalP (2, 1) (3, 0) = (10959259 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_5_7 : literalP (2, 1) (3, 1) = (-41521519 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_5_8 : literalP (2, 1) (4, 0) = (-33735433 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_5_9 : literalP (2, 1) (4, 1) = (-493087 / 125000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_5_10 : literalP (2, 1) (5, 0) = (342367 / 20000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_5_11 : literalP (2, 1) (5, 1) = (1888701 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_5_12 : literalP (2, 1) (6, 0) = (-3095557 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_5_13 : literalP (2, 1) (6, 1) = (-26818913 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_5_14 : literalP (2, 1) (7, 0) = (-21110027 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_5_15 : literalP (2, 1) (7, 1) = (16464237 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_5_16 : literalP (2, 1) (8, 0) = (4504579 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(2, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_5_17 : literalP (2, 1) (8, 1) = (-311529 / 400000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_6_0 : literalP (3, 0) (0, 0) = (387565431 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_6_1 : literalP (3, 0) (0, 1) = (19973856411 / 500000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_6_2 : literalP (3, 0) (1, 0) = (-885781507 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_6_3 : literalP (3, 0) (1, 1) = (-41318363 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_6_4 : literalP (3, 0) (2, 0) = (-535578103 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_6_5 : literalP (3, 0) (2, 1) = (10959259 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_6_6 : literalP (3, 0) (3, 0) = (915787937 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_6_7 : literalP (3, 0) (3, 1) = (-17838673 / 2000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_6_8 : literalP (3, 0) (4, 0) = (-87028569 / 2000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_6_9 : literalP (3, 0) (4, 1) = (-343451171 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_6_10 : literalP (3, 0) (5, 0) = (-75664107 / 1250000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_6_11 : literalP (3, 0) (5, 1) = (4583876417 / 125000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_6_12 : literalP (3, 0) (6, 0) = (229493651 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_6_13 : literalP (3, 0) (6, 1) = (14958959 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_6_14 : literalP (3, 0) (7, 0) = (2226887 / 312500000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_6_15 : literalP (3, 0) (7, 1) = (-7010237 / 625000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_6_16 : literalP (3, 0) (8, 0) = (-58080029 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_6_17 : literalP (3, 0) (8, 1) = (25111127 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_7_0 : literalP (3, 1) (0, 0) = (739383 / 1000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_7_1 : literalP (3, 1) (0, 1) = (1807571 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_7_2 : literalP (3, 1) (1, 0) = (4936103541 / 100000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_7_3 : literalP (3, 1) (1, 1) = (-21435959 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_7_4 : literalP (3, 1) (2, 0) = (-516397 / 12500000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_7_5 : literalP (3, 1) (2, 1) = (-41521519 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_7_6 : literalP (3, 1) (3, 0) = (-17838673 / 2000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_7_7 : literalP (3, 1) (3, 1) = (9408740829 / 250000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_7_8 : literalP (3, 1) (4, 0) = (1259799 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_7_9 : literalP (3, 1) (4, 1) = (-39495479 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_7_10 : literalP (3, 1) (5, 0) = (-62345431 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_7_11 : literalP (3, 1) (5, 1) = (-7602559 / 2000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_7_12 : literalP (3, 1) (6, 0) = (13586017 / 1250000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_7_13 : literalP (3, 1) (6, 1) = (2884551 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_7_14 : literalP (3, 1) (7, 0) = (339798139 / 100000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_7_15 : literalP (3, 1) (7, 1) = (-2121931 / 1250000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_7_16 : literalP (3, 1) (8, 0) = (-21709503 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(3, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_7_17 : literalP (3, 1) (8, 1) = (3077781 / 2000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_8_0 : literalP (4, 0) (0, 0) = (-1926173 / 1250000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_8_1 : literalP (4, 0) (0, 1) = (-15464601 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_8_2 : literalP (4, 0) (1, 0) = (187797661 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_8_3 : literalP (4, 0) (1, 1) = (26392133 / 1250000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_8_4 : literalP (4, 0) (2, 0) = (-75315459 / 1000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_8_5 : literalP (4, 0) (2, 1) = (-33735433 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_8_6 : literalP (4, 0) (3, 0) = (-87028569 / 2000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_8_7 : literalP (4, 0) (3, 1) = (1259799 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_8_8 : literalP (4, 0) (4, 0) = (173884489 / 1250000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_8_9 : literalP (4, 0) (4, 1) = (-8964573 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_8_10 : literalP (4, 0) (5, 0) = (-127081119 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_8_11 : literalP (4, 0) (5, 1) = (-3086845767 / 125000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_8_12 : literalP (4, 0) (6, 0) = (-183753291 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_8_13 : literalP (4, 0) (6, 1) = (3679895179 / 125000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_8_14 : literalP (4, 0) (7, 0) = (3789323 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_8_15 : literalP (4, 0) (7, 1) = (183969 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_8_16 : literalP (4, 0) (8, 0) = (51125759 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_8_17 : literalP (4, 0) (8, 1) = (-3556837 / 625000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_9_0 : literalP (4, 1) (0, 0) = (-33312251 / 2000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_9_1 : literalP (4, 1) (0, 1) = (-85558501 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_9_2 : literalP (4, 1) (1, 0) = (63418647 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_9_3 : literalP (4, 1) (1, 1) = (1125861 / 1000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_9_4 : literalP (4, 1) (2, 0) = (46564339 / 1000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_9_5 : literalP (4, 1) (2, 1) = (-493087 / 125000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_9_6 : literalP (4, 1) (3, 0) = (-343451171 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_9_7 : literalP (4, 1) (3, 1) = (-39495479 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_9_8 : literalP (4, 1) (4, 0) = (-8964573 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_9_9 : literalP (4, 1) (4, 1) = (6127618283 / 250000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_9_10 : literalP (4, 1) (5, 0) = (37210977 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_9_11 : literalP (4, 1) (5, 1) = (-7282087 / 1250000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_9_12 : literalP (4, 1) (6, 0) = (-57725321 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_9_13 : literalP (4, 1) (6, 1) = (-33156823 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_9_14 : literalP (4, 1) (7, 0) = (464647 / 2000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_9_15 : literalP (4, 1) (7, 1) = (664107 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_9_16 : literalP (4, 1) (8, 0) = (3499979 / 1000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(4, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_9_17 : literalP (4, 1) (8, 1) = (3894607 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_10_0 : literalP (5, 0) (0, 0) = (392181 / 625000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_10_1 : literalP (5, 0) (0, 1) = (926073 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_10_2 : literalP (5, 0) (1, 0) = (-8404979 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_10_3 : literalP (5, 0) (1, 1) = (-1307803 / 1000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_10_4 : literalP (5, 0) (2, 0) = (318231901 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_10_5 : literalP (5, 0) (2, 1) = (342367 / 20000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_10_6 : literalP (5, 0) (3, 0) = (-75664107 / 1250000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_10_7 : literalP (5, 0) (3, 1) = (-62345431 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_10_8 : literalP (5, 0) (4, 0) = (-127081119 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_10_9 : literalP (5, 0) (4, 1) = (37210977 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_10_10 : literalP (5, 0) (5, 0) = (456041129 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_10_11 : literalP (5, 0) (5, 1) = (-1396947 / 2000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_10_12 : literalP (5, 0) (6, 0) = (-6339841 / 200000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_10_13 : literalP (5, 0) (6, 1) = (-2179880779 / 125000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_10_14 : literalP (5, 0) (7, 0) = (-165901 / 50000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_10_15 : literalP (5, 0) (7, 1) = (10874001429 / 500000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_10_16 : literalP (5, 0) (8, 0) = (-4634183 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_10_17 : literalP (5, 0) (8, 1) = (-59757337 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_11_0 : literalP (5, 1) (0, 0) = (17421309 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_11_1 : literalP (5, 1) (0, 1) = (310779 / 78125000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_11_2 : literalP (5, 1) (1, 0) = (-5081737 / 250000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_11_3 : literalP (5, 1) (1, 1) = (-18076423 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_11_4 : literalP (5, 1) (2, 0) = (42538291 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_11_5 : literalP (5, 1) (2, 1) = (1888701 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_11_6 : literalP (5, 1) (3, 0) = (4583876417 / 125000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_11_7 : literalP (5, 1) (3, 1) = (-7602559 / 2000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_11_8 : literalP (5, 1) (4, 0) = (-3086845767 / 125000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_11_9 : literalP (5, 1) (4, 1) = (-7282087 / 1250000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_11_10 : literalP (5, 1) (5, 0) = (-1396947 / 2000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_11_11 : literalP (5, 1) (5, 1) = (9009633333 / 500000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_11_12 : literalP (5, 1) (6, 0) = (17651353 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_11_13 : literalP (5, 1) (6, 1) = (-56172897 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_11_14 : literalP (5, 1) (7, 0) = (-11595927 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_11_15 : literalP (5, 1) (7, 1) = (-7987 / 3906250) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_11_16 : literalP (5, 1) (8, 0) = (1763857 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(5, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_11_17 : literalP (5, 1) (8, 1) = (9712881 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_12_0 : literalP (6, 0) (0, 0) = (16845107 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_12_1 : literalP (6, 0) (0, 1) = (832461 / 1250000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_12_2 : literalP (6, 0) (1, 0) = (-1106201 / 2000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_12_3 : literalP (6, 0) (1, 1) = (-22802289 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_12_4 : literalP (6, 0) (2, 0) = (1399817 / 500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_12_5 : literalP (6, 0) (2, 1) = (-3095557 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_12_6 : literalP (6, 0) (3, 0) = (229493651 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_12_7 : literalP (6, 0) (3, 1) = (13586017 / 1250000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_12_8 : literalP (6, 0) (4, 0) = (-183753291 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_12_9 : literalP (6, 0) (4, 1) = (-57725321 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_12_10 : literalP (6, 0) (5, 0) = (-6339841 / 200000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_12_11 : literalP (6, 0) (5, 1) = (17651353 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_12_12 : literalP (6, 0) (6, 0) = (264273293 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_12_13 : literalP (6, 0) (6, 1) = (29390699 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_12_14 : literalP (6, 0) (7, 0) = (-27115599 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_12_15 : literalP (6, 0) (7, 1) = (-6173472429 / 500000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_12_16 : literalP (6, 0) (8, 0) = (-58620849 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_12_17 : literalP (6, 0) (8, 1) = (20265729 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_13_0 : literalP (6, 1) (0, 0) = (-10863883 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_13_1 : literalP (6, 1) (0, 1) = (-1098609 / 500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_13_2 : literalP (6, 1) (1, 0) = (134971 / 39062500) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_13_3 : literalP (6, 1) (1, 1) = (41130273 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_13_4 : literalP (6, 1) (2, 0) = (-162492897 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_13_5 : literalP (6, 1) (2, 1) = (-26818913 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_13_6 : literalP (6, 1) (3, 0) = (14958959 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_13_7 : literalP (6, 1) (3, 1) = (2884551 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_13_8 : literalP (6, 1) (4, 0) = (3679895179 / 125000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_13_9 : literalP (6, 1) (4, 1) = (-33156823 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_13_10 : literalP (6, 1) (5, 0) = (-2179880779 / 125000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_13_11 : literalP (6, 1) (5, 1) = (-56172897 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_13_12 : literalP (6, 1) (6, 0) = (29390699 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_13_13 : literalP (6, 1) (6, 1) = (3029791413 / 250000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_13_14 : literalP (6, 1) (7, 0) = (-5359509 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_13_15 : literalP (6, 1) (7, 1) = (-43042743 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_13_16 : literalP (6, 1) (8, 0) = (-792741 / 2000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(6, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_13_17 : literalP (6, 1) (8, 1) = (-24871 / 100000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_14_0 : literalP (7, 0) (0, 0) = (614573 / 625000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_14_1 : literalP (7, 0) (0, 1) = (1255821 / 1250000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_14_2 : literalP (7, 0) (1, 0) = (19971869 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_14_3 : literalP (7, 0) (1, 1) = (727907 / 2000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_14_4 : literalP (7, 0) (2, 0) = (-82624617 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_14_5 : literalP (7, 0) (2, 1) = (-21110027 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_14_6 : literalP (7, 0) (3, 0) = (2226887 / 312500000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_14_7 : literalP (7, 0) (3, 1) = (339798139 / 100000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_14_8 : literalP (7, 0) (4, 0) = (3789323 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_14_9 : literalP (7, 0) (4, 1) = (464647 / 2000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_14_10 : literalP (7, 0) (5, 0) = (-165901 / 50000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_14_11 : literalP (7, 0) (5, 1) = (-11595927 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_14_12 : literalP (7, 0) (6, 0) = (-27115599 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_14_13 : literalP (7, 0) (6, 1) = (-5359509 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_14_14 : literalP (7, 0) (7, 0) = (62006049 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_14_15 : literalP (7, 0) (7, 1) = (4665737 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_14_16 : literalP (7, 0) (8, 0) = (-614101 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_14_17 : literalP (7, 0) (8, 1) = (-14954587 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_15_0 : literalP (7, 1) (0, 0) = (3647523 / 1250000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_15_1 : literalP (7, 1) (0, 1) = (2305799 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_15_2 : literalP (7, 1) (1, 0) = (-12438443 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_15_3 : literalP (7, 1) (1, 1) = (-996859 / 1000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_15_4 : literalP (7, 1) (2, 0) = (4650883 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_15_5 : literalP (7, 1) (2, 1) = (16464237 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_15_6 : literalP (7, 1) (3, 0) = (-7010237 / 625000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_15_7 : literalP (7, 1) (3, 1) = (-2121931 / 1250000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_15_8 : literalP (7, 1) (4, 0) = (183969 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_15_9 : literalP (7, 1) (4, 1) = (664107 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_15_10 : literalP (7, 1) (5, 0) = (10874001429 / 500000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_15_11 : literalP (7, 1) (5, 1) = (-7987 / 3906250) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_15_12 : literalP (7, 1) (6, 0) = (-6173472429 / 500000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_15_13 : literalP (7, 1) (6, 1) = (-43042743 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_15_14 : literalP (7, 1) (7, 0) = (4665737 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_15_15 : literalP (7, 1) (7, 1) = (4813341579 / 500000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_15_16 : literalP (7, 1) (8, 0) = (-2400831 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(7, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_15_17 : literalP (7, 1) (8, 1) = (-8433651 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_16_0 : literalP (8, 0) (0, 0) = (-8449483 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_16_1 : literalP (8, 0) (0, 1) = (-7833271 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_16_2 : literalP (8, 0) (1, 0) = (2183743 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_16_3 : literalP (8, 0) (1, 1) = (88289 / 5000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_16_4 : literalP (8, 0) (2, 0) = (75177 / 15625000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_16_5 : literalP (8, 0) (2, 1) = (4504579 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_16_6 : literalP (8, 0) (3, 0) = (-58080029 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_16_7 : literalP (8, 0) (3, 1) = (-21709503 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_16_8 : literalP (8, 0) (4, 0) = (51125759 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_16_9 : literalP (8, 0) (4, 1) = (3499979 / 1000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_16_10 : literalP (8, 0) (5, 0) = (-4634183 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_16_11 : literalP (8, 0) (5, 1) = (1763857 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_16_12 : literalP (8, 0) (6, 0) = (-58620849 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_16_13 : literalP (8, 0) (6, 1) = (-792741 / 2000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_16_14 : literalP (8, 0) (7, 0) = (-614101 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_16_15 : literalP (8, 0) (7, 1) = (-2400831 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_16_16 : literalP (8, 0) (8, 0) = (6143019 / 1250000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_16_17 : literalP (8, 0) (8, 1) = (-906643 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_17_0 : literalP (8, 1) (0, 0) = (119153 / 400000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_17_1 : literalP (8, 1) (0, 1) = (-18106771 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_17_2 : literalP (8, 1) (1, 0) = (20470943 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_17_3 : literalP (8, 1) (1, 1) = (147271 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_17_4 : literalP (8, 1) (2, 0) = (5624077 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_17_5 : literalP (8, 1) (2, 1) = (-311529 / 400000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_17_6 : literalP (8, 1) (3, 0) = (25111127 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_17_7 : literalP (8, 1) (3, 1) = (3077781 / 2000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_17_8 : literalP (8, 1) (4, 0) = (-3556837 / 625000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_17_9 : literalP (8, 1) (4, 1) = (3894607 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_17_10 : literalP (8, 1) (5, 0) = (-59757337 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_17_11 : literalP (8, 1) (5, 1) = (9712881 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_17_12 : literalP (8, 1) (6, 0) = (20265729 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_17_13 : literalP (8, 1) (6, 1) = (-24871 / 100000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_17_14 : literalP (8, 1) (7, 0) = (-14954587 / 10000000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_17_15 : literalP (8, 1) (7, 1) = (-8433651 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_17_16 : literalP (8, 1) (8, 0) = (-906643 / 2500000000) := rfl

/-- Exact entry of the full candidate storage matrix
at row `(8, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_17_17 : literalP (8, 1) (8, 1) = (73397123 / 20000000000) := rfl

/-- Exact interpolation weight for block `F`
from `none` to `none`. -/
@[simp] theorem lookup_literalMuF_0_0 : literalMu .F none none = 0 := rfl

/-- Exact interpolation weight for block `F`
from `none` to `some 0`. -/
@[simp] theorem lookup_literalMuF_0_1 : literalMu .F none (some 0) = (76768613 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `none` to `some 1`. -/
@[simp] theorem lookup_literalMuF_0_2 : literalMu .F none (some 1) = (10232231 / 1000000000) := rfl

/-- Exact interpolation weight for block `F`
from `none` to `some 2`. -/
@[simp] theorem lookup_literalMuF_0_3 : literalMu .F none (some 2) = (2526763 / 625000000) := rfl

/-- Exact interpolation weight for block `F`
from `none` to `some 3`. -/
@[simp] theorem lookup_literalMuF_0_4 : literalMu .F none (some 3) = (20808777 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `none` to `some 4`. -/
@[simp] theorem lookup_literalMuF_0_5 : literalMu .F none (some 4) = (10101021 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `none` to `some 5`. -/
@[simp] theorem lookup_literalMuF_0_6 : literalMu .F none (some 5) = (3916309 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `none` to `some 6`. -/
@[simp] theorem lookup_literalMuF_0_7 : literalMu .F none (some 6) = (3021699 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `none` to `some 7`. -/
@[simp] theorem lookup_literalMuF_0_8 : literalMu .F none (some 7) = (1510153 / 5000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 0` to `none`. -/
@[simp] theorem lookup_literalMuF_1_0 : literalMu .F (some 0) none = (105005401 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 0` to `some 0`. -/
@[simp] theorem lookup_literalMuF_1_1 : literalMu .F (some 0) (some 0) = 0 := rfl

/-- Exact interpolation weight for block `F`
from `some 0` to `some 1`. -/
@[simp] theorem lookup_literalMuF_1_2 : literalMu .F (some 0) (some 1) = (23169389 / 1000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 0` to `some 2`. -/
@[simp] theorem lookup_literalMuF_1_3 : literalMu .F (some 0) (some 2) = (242211 / 62500000) := rfl

/-- Exact interpolation weight for block `F`
from `some 0` to `some 3`. -/
@[simp] theorem lookup_literalMuF_1_4 : literalMu .F (some 0) (some 3) = (9204501 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 0` to `some 4`. -/
@[simp] theorem lookup_literalMuF_1_5 : literalMu .F (some 0) (some 4) = (7413091 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 0` to `some 5`. -/
@[simp] theorem lookup_literalMuF_1_6 : literalMu .F (some 0) (some 5) = (2159969 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 0` to `some 6`. -/
@[simp] theorem lookup_literalMuF_1_7 : literalMu .F (some 0) (some 6) = (573931 / 2500000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 0` to `some 7`. -/
@[simp] theorem lookup_literalMuF_1_8 : literalMu .F (some 0) (some 7) = (1293719 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 1` to `none`. -/
@[simp] theorem lookup_literalMuF_2_0 : literalMu .F (some 1) none = (5699909 / 625000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 1` to `some 0`. -/
@[simp] theorem lookup_literalMuF_2_1 : literalMu .F (some 1) (some 0) = (32761939 / 2000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 1` to `some 1`. -/
@[simp] theorem lookup_literalMuF_2_2 : literalMu .F (some 1) (some 1) = 0 := rfl

/-- Exact interpolation weight for block `F`
from `some 1` to `some 2`. -/
@[simp] theorem lookup_literalMuF_2_3 : literalMu .F (some 1) (some 2) = (88466103 / 5000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 1` to `some 3`. -/
@[simp] theorem lookup_literalMuF_2_4 : literalMu .F (some 1) (some 3) = (54530779 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 1` to `some 4`. -/
@[simp] theorem lookup_literalMuF_2_5 : literalMu .F (some 1) (some 4) = (2106727 / 1250000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 1` to `some 5`. -/
@[simp] theorem lookup_literalMuF_2_6 : literalMu .F (some 1) (some 5) = (6502209 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 1` to `some 6`. -/
@[simp] theorem lookup_literalMuF_2_7 : literalMu .F (some 1) (some 6) = (3150297 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 1` to `some 7`. -/
@[simp] theorem lookup_literalMuF_2_8 : literalMu .F (some 1) (some 7) = (4829589 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 2` to `none`. -/
@[simp] theorem lookup_literalMuF_3_0 : literalMu .F (some 2) none = (22923001 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 2` to `some 0`. -/
@[simp] theorem lookup_literalMuF_3_1 : literalMu .F (some 2) (some 0) = (59793277 / 5000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 2` to `some 1`. -/
@[simp] theorem lookup_literalMuF_3_2 : literalMu .F (some 2) (some 1) = (5460939 / 2500000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 2` to `some 2`. -/
@[simp] theorem lookup_literalMuF_3_3 : literalMu .F (some 2) (some 2) = 0 := rfl

/-- Exact interpolation weight for block `F`
from `some 2` to `some 3`. -/
@[simp] theorem lookup_literalMuF_3_4 : literalMu .F (some 2) (some 3) = (5229403 / 2500000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 2` to `some 4`. -/
@[simp] theorem lookup_literalMuF_3_5 : literalMu .F (some 2) (some 4) = (27388417 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 2` to `some 5`. -/
@[simp] theorem lookup_literalMuF_3_6 : literalMu .F (some 2) (some 5) = (4115043 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 2` to `some 6`. -/
@[simp] theorem lookup_literalMuF_3_7 : literalMu .F (some 2) (some 6) = (698727 / 2500000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 2` to `some 7`. -/
@[simp] theorem lookup_literalMuF_3_8 : literalMu .F (some 2) (some 7) = (842743 / 5000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 3` to `none`. -/
@[simp] theorem lookup_literalMuF_4_0 : literalMu .F (some 3) none = (18999147 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 3` to `some 0`. -/
@[simp] theorem lookup_literalMuF_4_1 : literalMu .F (some 3) (some 0) = (23848857 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 3` to `some 1`. -/
@[simp] theorem lookup_literalMuF_4_2 : literalMu .F (some 3) (some 1) = (18518129 / 1250000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 3` to `some 2`. -/
@[simp] theorem lookup_literalMuF_4_3 : literalMu .F (some 3) (some 2) = (433873 / 1250000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 3` to `some 3`. -/
@[simp] theorem lookup_literalMuF_4_4 : literalMu .F (some 3) (some 3) = 0 := rfl

/-- Exact interpolation weight for block `F`
from `some 3` to `some 4`. -/
@[simp] theorem lookup_literalMuF_4_5 : literalMu .F (some 3) (some 4) = (888253 / 2500000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 3` to `some 5`. -/
@[simp] theorem lookup_literalMuF_4_6 : literalMu .F (some 3) (some 5) = (13131617 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 3` to `some 6`. -/
@[simp] theorem lookup_literalMuF_4_7 : literalMu .F (some 3) (some 6) = (1474381 / 2000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 3` to `some 7`. -/
@[simp] theorem lookup_literalMuF_4_8 : literalMu .F (some 3) (some 7) = (2487537 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 4` to `none`. -/
@[simp] theorem lookup_literalMuF_5_0 : literalMu .F (some 4) none = (6181801 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 4` to `some 0`. -/
@[simp] theorem lookup_literalMuF_5_1 : literalMu .F (some 4) (some 0) = (7793377 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 4` to `some 1`. -/
@[simp] theorem lookup_literalMuF_5_2 : literalMu .F (some 4) (some 1) = (503167 / 1000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 4` to `some 2`. -/
@[simp] theorem lookup_literalMuF_5_3 : literalMu .F (some 4) (some 2) = (102953 / 100000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 4` to `some 3`. -/
@[simp] theorem lookup_literalMuF_5_4 : literalMu .F (some 4) (some 3) = (312651 / 2000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 4` to `some 4`. -/
@[simp] theorem lookup_literalMuF_5_5 : literalMu .F (some 4) (some 4) = 0 := rfl

/-- Exact interpolation weight for block `F`
from `some 4` to `some 5`. -/
@[simp] theorem lookup_literalMuF_5_6 : literalMu .F (some 4) (some 5) = (1516317 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 4` to `some 6`. -/
@[simp] theorem lookup_literalMuF_5_7 : literalMu .F (some 4) (some 6) = (213407 / 200000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 4` to `some 7`. -/
@[simp] theorem lookup_literalMuF_5_8 : literalMu .F (some 4) (some 7) = (468387 / 2500000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 5` to `none`. -/
@[simp] theorem lookup_literalMuF_6_0 : literalMu .F (some 5) none = (5709449 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 5` to `some 0`. -/
@[simp] theorem lookup_literalMuF_6_1 : literalMu .F (some 5) (some 0) = (7176697 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 5` to `some 1`. -/
@[simp] theorem lookup_literalMuF_6_2 : literalMu .F (some 5) (some 1) = (9815001 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 5` to `some 2`. -/
@[simp] theorem lookup_literalMuF_6_3 : literalMu .F (some 5) (some 2) = (89 / 625000) := rfl

/-- Exact interpolation weight for block `F`
from `some 5` to `some 3`. -/
@[simp] theorem lookup_literalMuF_6_4 : literalMu .F (some 5) (some 3) = (10805409 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 5` to `some 4`. -/
@[simp] theorem lookup_literalMuF_6_5 : literalMu .F (some 5) (some 4) = (345639 / 5000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 5` to `some 5`. -/
@[simp] theorem lookup_literalMuF_6_6 : literalMu .F (some 5) (some 5) = 0 := rfl

/-- Exact interpolation weight for block `F`
from `some 5` to `some 6`. -/
@[simp] theorem lookup_literalMuF_6_7 : literalMu .F (some 5) (some 6) = (101599 / 1250000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 5` to `some 7`. -/
@[simp] theorem lookup_literalMuF_6_8 : literalMu .F (some 5) (some 7) = (2957297 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 6` to `none`. -/
@[simp] theorem lookup_literalMuF_7_0 : literalMu .F (some 6) none = (379209 / 1250000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 6` to `some 0`. -/
@[simp] theorem lookup_literalMuF_7_1 : literalMu .F (some 6) (some 0) = (580553 / 2500000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 6` to `some 1`. -/
@[simp] theorem lookup_literalMuF_7_2 : literalMu .F (some 6) (some 1) = (2722623 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 6` to `some 2`. -/
@[simp] theorem lookup_literalMuF_7_3 : literalMu .F (some 6) (some 2) = (311281 / 1250000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 6` to `some 3`. -/
@[simp] theorem lookup_literalMuF_7_4 : literalMu .F (some 6) (some 3) = (742051 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 6` to `some 4`. -/
@[simp] theorem lookup_literalMuF_7_5 : literalMu .F (some 6) (some 4) = (322171 / 625000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 6` to `some 5`. -/
@[simp] theorem lookup_literalMuF_7_6 : literalMu .F (some 6) (some 5) = (75843 / 2000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 6` to `some 6`. -/
@[simp] theorem lookup_literalMuF_7_7 : literalMu .F (some 6) (some 6) = 0 := rfl

/-- Exact interpolation weight for block `F`
from `some 6` to `some 7`. -/
@[simp] theorem lookup_literalMuF_7_8 : literalMu .F (some 6) (some 7) = (356899 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 7` to `none`. -/
@[simp] theorem lookup_literalMuF_8_0 : literalMu .F (some 7) none = (2199651 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 7` to `some 0`. -/
@[simp] theorem lookup_literalMuF_8_1 : literalMu .F (some 7) (some 0) = (555927 / 2500000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 7` to `some 1`. -/
@[simp] theorem lookup_literalMuF_8_2 : literalMu .F (some 7) (some 1) = (485617 / 2500000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 7` to `some 2`. -/
@[simp] theorem lookup_literalMuF_8_3 : literalMu .F (some 7) (some 2) = (584671 / 5000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 7` to `some 3`. -/
@[simp] theorem lookup_literalMuF_8_4 : literalMu .F (some 7) (some 3) = (256983 / 1250000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 7` to `some 4`. -/
@[simp] theorem lookup_literalMuF_8_5 : literalMu .F (some 7) (some 4) = (196413 / 5000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 7` to `some 5`. -/
@[simp] theorem lookup_literalMuF_8_6 : literalMu .F (some 7) (some 5) = (2147917 / 5000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 7` to `some 6`. -/
@[simp] theorem lookup_literalMuF_8_7 : literalMu .F (some 7) (some 6) = (261363 / 10000000000) := rfl

/-- Exact interpolation weight for block `F`
from `some 7` to `some 7`. -/
@[simp] theorem lookup_literalMuF_8_8 : literalMu .F (some 7) (some 7) = 0 := rfl

/-- Exact interpolation weight for block `J`
from `none` to `none`. -/
@[simp] theorem lookup_literalMuJ_0_0 : literalMu .J none none = 0 := rfl

/-- Exact interpolation weight for block `J`
from `none` to `some 0`. -/
@[simp] theorem lookup_literalMuJ_0_1 : literalMu .J none (some 0) = (181088147 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `none` to `some 1`. -/
@[simp] theorem lookup_literalMuJ_0_2 : literalMu .J none (some 1) = (19760679 / 5000000000) := rfl

/-- Exact interpolation weight for block `J`
from `none` to `some 2`. -/
@[simp] theorem lookup_literalMuJ_0_3 : literalMu .J none (some 2) = (3403649 / 2000000000) := rfl

/-- Exact interpolation weight for block `J`
from `none` to `some 3`. -/
@[simp] theorem lookup_literalMuJ_0_4 : literalMu .J none (some 3) = (1310667 / 1250000000) := rfl

/-- Exact interpolation weight for block `J`
from `none` to `some 4`. -/
@[simp] theorem lookup_literalMuJ_0_5 : literalMu .J none (some 4) = (7157477 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `none` to `some 5`. -/
@[simp] theorem lookup_literalMuJ_0_6 : literalMu .J none (some 5) = (1070289 / 2000000000) := rfl

/-- Exact interpolation weight for block `J`
from `none` to `some 6`. -/
@[simp] theorem lookup_literalMuJ_0_7 : literalMu .J none (some 6) = (1884797 / 5000000000) := rfl

/-- Exact interpolation weight for block `J`
from `none` to `some 7`. -/
@[simp] theorem lookup_literalMuJ_0_8 : literalMu .J none (some 7) = (878713 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 0` to `none`. -/
@[simp] theorem lookup_literalMuJ_1_0 : literalMu .J (some 0) none = (78495581 / 5000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 0` to `some 0`. -/
@[simp] theorem lookup_literalMuJ_1_1 : literalMu .J (some 0) (some 0) = 0 := rfl

/-- Exact interpolation weight for block `J`
from `some 0` to `some 1`. -/
@[simp] theorem lookup_literalMuJ_1_2 : literalMu .J (some 0) (some 1) = (47102027 / 5000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 0` to `some 2`. -/
@[simp] theorem lookup_literalMuJ_1_3 : literalMu .J (some 0) (some 2) = (43384997 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 0` to `some 3`. -/
@[simp] theorem lookup_literalMuJ_1_4 : literalMu .J (some 0) (some 3) = (10289209 / 5000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 0` to `some 4`. -/
@[simp] theorem lookup_literalMuJ_1_5 : literalMu .J (some 0) (some 4) = (11032487 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 0` to `some 5`. -/
@[simp] theorem lookup_literalMuJ_1_6 : literalMu .J (some 0) (some 5) = (8574799 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 0` to `some 6`. -/
@[simp] theorem lookup_literalMuJ_1_7 : literalMu .J (some 0) (some 6) = (5517779 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 0` to `some 7`. -/
@[simp] theorem lookup_literalMuJ_1_8 : literalMu .J (some 0) (some 7) = (130089 / 1250000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 1` to `none`. -/
@[simp] theorem lookup_literalMuJ_2_0 : literalMu .J (some 1) none = (41894129 / 5000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 1` to `some 0`. -/
@[simp] theorem lookup_literalMuJ_2_1 : literalMu .J (some 1) (some 0) = (7215811393 / 30000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 1` to `some 1`. -/
@[simp] theorem lookup_literalMuJ_2_2 : literalMu .J (some 1) (some 1) = 0 := rfl

/-- Exact interpolation weight for block `J`
from `some 1` to `some 2`. -/
@[simp] theorem lookup_literalMuJ_2_3 : literalMu .J (some 1) (some 2) = (57582303 / 5000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 1` to `some 3`. -/
@[simp] theorem lookup_literalMuJ_2_4 : literalMu .J (some 1) (some 3) = (35475149 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 1` to `some 4`. -/
@[simp] theorem lookup_literalMuJ_2_5 : literalMu .J (some 1) (some 4) = (15897243 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 1` to `some 5`. -/
@[simp] theorem lookup_literalMuJ_2_6 : literalMu .J (some 1) (some 5) = (1182189 / 1250000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 1` to `some 6`. -/
@[simp] theorem lookup_literalMuJ_2_7 : literalMu .J (some 1) (some 6) = (3890951 / 5000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 1` to `some 7`. -/
@[simp] theorem lookup_literalMuJ_2_8 : literalMu .J (some 1) (some 7) = (1127977 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 2` to `none`. -/
@[simp] theorem lookup_literalMuJ_3_0 : literalMu .J (some 2) none = (4970899 / 5000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 2` to `some 0`. -/
@[simp] theorem lookup_literalMuJ_3_1 : literalMu .J (some 2) (some 0) = (3619507 / 2500000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 2` to `some 1`. -/
@[simp] theorem lookup_literalMuJ_3_2 : literalMu .J (some 2) (some 1) = (18206181 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 2` to `some 2`. -/
@[simp] theorem lookup_literalMuJ_3_3 : literalMu .J (some 2) (some 2) = 0 := rfl

/-- Exact interpolation weight for block `J`
from `some 2` to `some 3`. -/
@[simp] theorem lookup_literalMuJ_3_4 : literalMu .J (some 2) (some 3) = (6585663 / 1250000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 2` to `some 4`. -/
@[simp] theorem lookup_literalMuJ_3_5 : literalMu .J (some 2) (some 4) = (6268689 / 2000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 2` to `some 5`. -/
@[simp] theorem lookup_literalMuJ_3_6 : literalMu .J (some 2) (some 5) = (7523557 / 5000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 2` to `some 6`. -/
@[simp] theorem lookup_literalMuJ_3_7 : literalMu .J (some 2) (some 6) = (1742899 / 2500000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 2` to `some 7`. -/
@[simp] theorem lookup_literalMuJ_3_8 : literalMu .J (some 2) (some 7) = (637551 / 5000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 3` to `none`. -/
@[simp] theorem lookup_literalMuJ_4_0 : literalMu .J (some 3) none = (1253821 / 2500000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 3` to `some 0`. -/
@[simp] theorem lookup_literalMuJ_4_1 : literalMu .J (some 3) (some 0) = (3327591 / 5000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 3` to `some 1`. -/
@[simp] theorem lookup_literalMuJ_4_2 : literalMu .J (some 3) (some 1) = (7683879 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 3` to `some 2`. -/
@[simp] theorem lookup_literalMuJ_4_3 : literalMu .J (some 3) (some 2) = (2873453 / 2000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 3` to `some 3`. -/
@[simp] theorem lookup_literalMuJ_4_4 : literalMu .J (some 3) (some 3) = 0 := rfl

/-- Exact interpolation weight for block `J`
from `some 3` to `some 4`. -/
@[simp] theorem lookup_literalMuJ_4_5 : literalMu .J (some 3) (some 4) = (11412823 / 5000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 3` to `some 5`. -/
@[simp] theorem lookup_literalMuJ_4_6 : literalMu .J (some 3) (some 5) = (608621 / 400000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 3` to `some 6`. -/
@[simp] theorem lookup_literalMuJ_4_7 : literalMu .J (some 3) (some 6) = (10055521 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 3` to `some 7`. -/
@[simp] theorem lookup_literalMuJ_4_8 : literalMu .J (some 3) (some 7) = (257699 / 2000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 4` to `none`. -/
@[simp] theorem lookup_literalMuJ_5_0 : literalMu .J (some 4) none = (2049317 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 4` to `some 0`. -/
@[simp] theorem lookup_literalMuJ_5_1 : literalMu .J (some 4) (some 0) = (2393681 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 4` to `some 1`. -/
@[simp] theorem lookup_literalMuJ_5_2 : literalMu .J (some 4) (some 1) = (269183 / 1000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 4` to `some 2`. -/
@[simp] theorem lookup_literalMuJ_5_3 : literalMu .J (some 4) (some 2) = (1013963 / 2000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 4` to `some 3`. -/
@[simp] theorem lookup_literalMuJ_5_4 : literalMu .J (some 4) (some 3) = (697981 / 1000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 4` to `some 4`. -/
@[simp] theorem lookup_literalMuJ_5_5 : literalMu .J (some 4) (some 4) = 0 := rfl

/-- Exact interpolation weight for block `J`
from `some 4` to `some 5`. -/
@[simp] theorem lookup_literalMuJ_5_6 : literalMu .J (some 4) (some 5) = (15958847 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 4` to `some 6`. -/
@[simp] theorem lookup_literalMuJ_5_7 : literalMu .J (some 4) (some 6) = (5645671 / 5000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 4` to `some 7`. -/
@[simp] theorem lookup_literalMuJ_5_8 : literalMu .J (some 4) (some 7) = (1735709 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 5` to `none`. -/
@[simp] theorem lookup_literalMuJ_6_0 : literalMu .J (some 5) none = (587757 / 5000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 5` to `some 0`. -/
@[simp] theorem lookup_literalMuJ_6_1 : literalMu .J (some 5) (some 0) = (1347161 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 5` to `some 1`. -/
@[simp] theorem lookup_literalMuJ_6_2 : literalMu .J (some 5) (some 1) = (1400941 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 5` to `some 2`. -/
@[simp] theorem lookup_literalMuJ_6_3 : literalMu .J (some 5) (some 2) = (934813 / 5000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 5` to `some 3`. -/
@[simp] theorem lookup_literalMuJ_6_4 : literalMu .J (some 5) (some 3) = (421609 / 1250000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 5` to `some 4`. -/
@[simp] theorem lookup_literalMuJ_6_5 : literalMu .J (some 5) (some 4) = (532317 / 1250000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 5` to `some 5`. -/
@[simp] theorem lookup_literalMuJ_6_6 : literalMu .J (some 5) (some 5) = 0 := rfl

/-- Exact interpolation weight for block `J`
from `some 5` to `some 6`. -/
@[simp] theorem lookup_literalMuJ_6_7 : literalMu .J (some 5) (some 6) = (2547257 / 2000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 5` to `some 7`. -/
@[simp] theorem lookup_literalMuJ_6_8 : literalMu .J (some 5) (some 7) = (975219 / 5000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 6` to `none`. -/
@[simp] theorem lookup_literalMuJ_7_0 : literalMu .J (some 6) none = (74951 / 1000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 6` to `some 0`. -/
@[simp] theorem lookup_literalMuJ_7_1 : literalMu .J (some 6) (some 0) = (83473 / 1000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 6` to `some 1`. -/
@[simp] theorem lookup_literalMuJ_7_2 : literalMu .J (some 6) (some 1) = (87131 / 1000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 6` to `some 2`. -/
@[simp] theorem lookup_literalMuJ_7_3 : literalMu .J (some 6) (some 2) = (1095443 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 6` to `some 3`. -/
@[simp] theorem lookup_literalMuJ_7_4 : literalMu .J (some 6) (some 3) = (701429 / 5000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 6` to `some 4`. -/
@[simp] theorem lookup_literalMuJ_7_5 : literalMu .J (some 6) (some 4) = (821387 / 2500000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 6` to `some 5`. -/
@[simp] theorem lookup_literalMuJ_7_6 : literalMu .J (some 6) (some 5) = (3794283 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 6` to `some 6`. -/
@[simp] theorem lookup_literalMuJ_7_7 : literalMu .J (some 6) (some 6) = 0 := rfl

/-- Exact interpolation weight for block `J`
from `some 6` to `some 7`. -/
@[simp] theorem lookup_literalMuJ_7_8 : literalMu .J (some 6) (some 7) = (2041181 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 7` to `none`. -/
@[simp] theorem lookup_literalMuJ_8_0 : literalMu .J (some 7) none = (84579 / 2000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 7` to `some 0`. -/
@[simp] theorem lookup_literalMuJ_8_1 : literalMu .J (some 7) (some 0) = (58061 / 1250000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 7` to `some 1`. -/
@[simp] theorem lookup_literalMuJ_8_2 : literalMu .J (some 7) (some 1) = (470191 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 7` to `some 2`. -/
@[simp] theorem lookup_literalMuJ_8_3 : literalMu .J (some 7) (some 2) = (549261 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 7` to `some 3`. -/
@[simp] theorem lookup_literalMuJ_8_4 : literalMu .J (some 7) (some 3) = (174191 / 2500000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 7` to `some 4`. -/
@[simp] theorem lookup_literalMuJ_8_5 : literalMu .J (some 7) (some 4) = (234883 / 2500000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 7` to `some 5`. -/
@[simp] theorem lookup_literalMuJ_8_6 : literalMu .J (some 7) (some 5) = (3278167 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 7` to `some 6`. -/
@[simp] theorem lookup_literalMuJ_8_7 : literalMu .J (some 7) (some 6) = (4516119 / 10000000000) := rfl

/-- Exact interpolation weight for block `J`
from `some 7` to `some 7`. -/
@[simp] theorem lookup_literalMuJ_8_8 : literalMu .J (some 7) (some 7) = 0 := rfl

section

open MatrixAssembly

/-- Exact entry of the rational descent candidate
at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_0_0 : literalDescent (0, 0) (0, 0) = (9177683 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_0_0 : previousPadding literalP (0, 0) (0, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_0_0 : currentPadding literalP (0, 0) (0, 0) = (52008611 / 400000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_0_1 : literalDescent (0, 0) (0, 1) = (30078329 / 60000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_0_1 : previousPadding literalP (0, 0) (0, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_0_1 : currentPadding literalP (0, 0) (0, 1) = (1266767 / 625000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_0_2 : literalDescent (0, 0) (1, 0) = (-1638793 / 500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_0_2 : previousPadding literalP (0, 0) (1, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_0_2 : currentPadding literalP (0, 0) (1, 0) = (-313254757 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_0_3 : literalDescent (0, 0) (1, 1) = (-76579589 / 75000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_0_3 : previousPadding literalP (0, 0) (1, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_0_3 : currentPadding literalP (0, 0) (1, 1) = (177460931291 / 1500000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_0_4 : literalDescent (0, 0) (2, 0) = (-20991371 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_0_4 : previousPadding literalP (0, 0) (2, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_0_4 : currentPadding literalP (0, 0) (2, 0) = (-261845017 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_0_5 : literalDescent (0, 0) (2, 1) = (789992021 / 1500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_0_5 : previousPadding literalP (0, 0) (2, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_0_5 : currentPadding literalP (0, 0) (2, 1) = (52006018157 / 500000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_0_6 : literalDescent (0, 0) (3, 0) = (4186237 / 800000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_0_6 : previousPadding literalP (0, 0) (3, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_0_6 : currentPadding literalP (0, 0) (3, 0) = (387565431 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_0_7 : literalDescent (0, 0) (3, 1) = (19934297 / 125000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_0_7 : previousPadding literalP (0, 0) (3, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_0_7 : currentPadding literalP (0, 0) (3, 1) = (739383 / 1000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_descent_0_8 : literalDescent (0, 0) (4, 0) = (-41558817 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_previous_0_8 : previousPadding literalP (0, 0) (4, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_current_0_8 : currentPadding literalP (0, 0) (4, 0) = (-1926173 / 1250000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_descent_0_9 : literalDescent (0, 0) (4, 1) = (-723530193 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_previous_0_9 : previousPadding literalP (0, 0) (4, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_current_0_9 : currentPadding literalP (0, 0) (4, 1) = (-33312251 / 2000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_descent_0_10 : literalDescent (0, 0) (5, 0) = (7184263 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_previous_0_10 : previousPadding literalP (0, 0) (5, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_current_0_10 : currentPadding literalP (0, 0) (5, 0) = (392181 / 625000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_descent_0_11 : literalDescent (0, 0) (5, 1) = (52016533 / 31250000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_previous_0_11 : previousPadding literalP (0, 0) (5, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_current_0_11 : currentPadding literalP (0, 0) (5, 1) = (17421309 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_descent_0_12 : literalDescent (0, 0) (6, 0) = (-2531581 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_previous_0_12 : previousPadding literalP (0, 0) (6, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_current_0_12 : currentPadding literalP (0, 0) (6, 0) = (16845107 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_descent_0_13 : literalDescent (0, 0) (6, 1) = (3130629 / 125000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_previous_0_13 : previousPadding literalP (0, 0) (6, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_current_0_13 : currentPadding literalP (0, 0) (6, 1) = (-10863883 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_descent_0_14 : literalDescent (0, 0) (7, 0) = (-14438377 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_previous_0_14 : previousPadding literalP (0, 0) (7, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_current_0_14 : currentPadding literalP (0, 0) (7, 0) = (614573 / 625000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_descent_0_15 : literalDescent (0, 0) (7, 1) = (-7674837 / 62500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_previous_0_15 : previousPadding literalP (0, 0) (7, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_current_0_15 : currentPadding literalP (0, 0) (7, 1) = (3647523 / 1250000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_descent_0_16 : literalDescent (0, 0) (8, 0) = (2596341 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_previous_0_16 : previousPadding literalP (0, 0) (8, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_current_0_16 : currentPadding literalP (0, 0) (8, 0) = (-8449483 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_descent_0_17 : literalDescent (0, 0) (8, 1) = (-24718453 / 125000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_previous_0_17 : previousPadding literalP (0, 0) (8, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_current_0_17 : currentPadding literalP (0, 0) (8, 1) = (119153 / 400000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_descent_0_18 : literalDescent (0, 0) (9, 0) = (9147513 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_previous_0_18 : previousPadding literalP (0, 0) (9, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_current_0_18 : currentPadding literalP (0, 0) (9, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_descent_0_19 : literalDescent (0, 0) (9, 1) = (-44174353 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_previous_0_19 : previousPadding literalP (0, 0) (9, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_current_0_19 : currentPadding literalP (0, 0) (9, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_1_0 : literalDescent (0, 1) (0, 0) = (30078329 / 60000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_1_0 : previousPadding literalP (0, 1) (0, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_1_0 : currentPadding literalP (0, 1) (0, 0) = (1266767 / 625000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_1_1 : literalDescent (0, 1) (0, 1) = (160215273 / 250000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_1_1 : previousPadding literalP (0, 1) (0, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_1_1 : currentPadding literalP (0, 1) (0, 1) = (511782043 / 3906250000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_1_2 : literalDescent (0, 1) (1, 0) = (-486490757 / 250000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_1_2 : previousPadding literalP (0, 1) (1, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_1_2 : currentPadding literalP (0, 1) (1, 0) = (-31990750611 / 500000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_1_3 : literalDescent (0, 1) (1, 1) = (-77551087 / 125000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_1_3 : previousPadding literalP (0, 1) (1, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_1_3 : currentPadding literalP (0, 1) (1, 1) = (-14182041 / 2000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_1_4 : literalDescent (0, 1) (2, 0) = (-4731163 / 12000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_1_4 : previousPadding literalP (0, 1) (2, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_1_4 : currentPadding literalP (0, 1) (2, 0) = (112404541 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_1_5 : literalDescent (0, 1) (2, 1) = (-2464639 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_1_5 : previousPadding literalP (0, 1) (2, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_1_5 : currentPadding literalP (0, 1) (2, 1) = (-1055411169 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_1_6 : literalDescent (0, 1) (3, 0) = (2020820139 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_1_6 : previousPadding literalP (0, 1) (3, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_1_6 : currentPadding literalP (0, 1) (3, 0) = (19973856411 / 500000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_1_7 : literalDescent (0, 1) (3, 1) = (87875689 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_1_7 : previousPadding literalP (0, 1) (3, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_1_7 : currentPadding literalP (0, 1) (3, 1) = (1807571 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_descent_1_8 : literalDescent (0, 1) (4, 0) = (-20724103 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_previous_1_8 : previousPadding literalP (0, 1) (4, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_current_1_8 : currentPadding literalP (0, 1) (4, 0) = (-15464601 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_descent_1_9 : literalDescent (0, 1) (4, 1) = (-99155713 / 100000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_previous_1_9 : previousPadding literalP (0, 1) (4, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_current_1_9 : currentPadding literalP (0, 1) (4, 1) = (-85558501 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_descent_1_10 : literalDescent (0, 1) (5, 0) = (8014933 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_previous_1_10 : previousPadding literalP (0, 1) (5, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_current_1_10 : currentPadding literalP (0, 1) (5, 0) = (926073 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_descent_1_11 : literalDescent (0, 1) (5, 1) = (585318937 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_previous_1_11 : previousPadding literalP (0, 1) (5, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_current_1_11 : currentPadding literalP (0, 1) (5, 1) = (310779 / 78125000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_descent_1_12 : literalDescent (0, 1) (6, 0) = (118271 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_previous_1_12 : previousPadding literalP (0, 1) (6, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_current_1_12 : currentPadding literalP (0, 1) (6, 0) = (832461 / 1250000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_descent_1_13 : literalDescent (0, 1) (6, 1) = (24641457 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_previous_1_13 : previousPadding literalP (0, 1) (6, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_current_1_13 : currentPadding literalP (0, 1) (6, 1) = (-1098609 / 500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_descent_1_14 : literalDescent (0, 1) (7, 0) = (-29303481 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_previous_1_14 : previousPadding literalP (0, 1) (7, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_current_1_14 : currentPadding literalP (0, 1) (7, 0) = (1255821 / 1250000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_descent_1_15 : literalDescent (0, 1) (7, 1) = (34092427 / 250000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_previous_1_15 : previousPadding literalP (0, 1) (7, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_current_1_15 : currentPadding literalP (0, 1) (7, 1) = (2305799 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_descent_1_16 : literalDescent (0, 1) (8, 0) = (-7745859 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_previous_1_16 : previousPadding literalP (0, 1) (8, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_current_1_16 : currentPadding literalP (0, 1) (8, 0) = (-7833271 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_descent_1_17 : literalDescent (0, 1) (8, 1) = (-113038573 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_previous_1_17 : previousPadding literalP (0, 1) (8, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_current_1_17 : currentPadding literalP (0, 1) (8, 1) = (-18106771 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_descent_1_18 : literalDescent (0, 1) (9, 0) = (9147513 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_previous_1_18 : previousPadding literalP (0, 1) (9, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_current_1_18 : currentPadding literalP (0, 1) (9, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(0, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_descent_1_19 : literalDescent (0, 1) (9, 1) = (-44198047 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(0, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_previous_1_19 : previousPadding literalP (0, 1) (9, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(0, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_current_1_19 : currentPadding literalP (0, 1) (9, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_2_0 : literalDescent (1, 0) (0, 0) = (-1638793 / 500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_2_0 : previousPadding literalP (1, 0) (0, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_2_0 : currentPadding literalP (1, 0) (0, 0) = (-313254757 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_2_1 : literalDescent (1, 0) (0, 1) = (-486490757 / 250000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_2_1 : previousPadding literalP (1, 0) (0, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_2_1 : currentPadding literalP (1, 0) (0, 1) = (-31990750611 / 500000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_2_2 : literalDescent (1, 0) (1, 0) = (106579047 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_2_2 : previousPadding literalP (1, 0) (1, 0) = (52008611 / 400000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_2_2 : currentPadding literalP (1, 0) (1, 0) = (238727267 / 2000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_2_3 : literalDescent (1, 0) (1, 1) = (353019351 / 125000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_2_3 : previousPadding literalP (1, 0) (1, 1) = (1266767 / 625000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_2_3 : currentPadding literalP (1, 0) (1, 1) = (-260812432391 / 1500000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_2_4 : literalDescent (1, 0) (2, 0) = (-3645547 / 2000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_2_4 : previousPadding literalP (1, 0) (2, 0) = (-313254757 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_2_4 : currentPadding literalP (1, 0) (2, 0) = (-67344007 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_2_5 : literalDescent (1, 0) (2, 1) = (-508237667 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_2_5 : previousPadding literalP (1, 0) (2, 1) = (177460931291 / 1500000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_2_5 : currentPadding literalP (1, 0) (2, 1) = (-92271799 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_2_6 : literalDescent (1, 0) (3, 0) = (-323197091 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_2_6 : previousPadding literalP (1, 0) (3, 0) = (-261845017 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_2_6 : currentPadding literalP (1, 0) (3, 0) = (-885781507 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_2_7 : literalDescent (1, 0) (3, 1) = (4353293 / 7812500000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_2_7 : previousPadding literalP (1, 0) (3, 1) = (52006018157 / 500000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_2_7 : currentPadding literalP (1, 0) (3, 1) = (4936103541 / 100000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_descent_2_8 : literalDescent (1, 0) (4, 0) = (100337397 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_previous_2_8 : previousPadding literalP (1, 0) (4, 0) = (387565431 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_current_2_8 : currentPadding literalP (1, 0) (4, 0) = (187797661 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_descent_2_9 : literalDescent (1, 0) (4, 1) = (64684911 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_previous_2_9 : previousPadding literalP (1, 0) (4, 1) = (739383 / 1000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_current_2_9 : currentPadding literalP (1, 0) (4, 1) = (63418647 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_descent_2_10 : literalDescent (1, 0) (5, 0) = (-2801751 / 4000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_previous_2_10 : previousPadding literalP (1, 0) (5, 0) = (-1926173 / 1250000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_current_2_10 : currentPadding literalP (1, 0) (5, 0) = (-8404979 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_descent_2_11 : literalDescent (1, 0) (5, 1) = (-103318071 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_previous_2_11 : previousPadding literalP (1, 0) (5, 1) = (-33312251 / 2000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_current_2_11 : currentPadding literalP (1, 0) (5, 1) = (-5081737 / 250000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_descent_2_12 : literalDescent (1, 0) (6, 0) = (40168437 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_previous_2_12 : previousPadding literalP (1, 0) (6, 0) = (392181 / 625000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_current_2_12 : currentPadding literalP (1, 0) (6, 0) = (-1106201 / 2000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_descent_2_13 : literalDescent (1, 0) (6, 1) = (2142083 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_previous_2_13 : previousPadding literalP (1, 0) (6, 1) = (17421309 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_current_2_13 : currentPadding literalP (1, 0) (6, 1) = (134971 / 39062500) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_descent_2_14 : literalDescent (1, 0) (7, 0) = (-3126711 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_previous_2_14 : previousPadding literalP (1, 0) (7, 0) = (16845107 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_current_2_14 : currentPadding literalP (1, 0) (7, 0) = (19971869 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_descent_2_15 : literalDescent (1, 0) (7, 1) = (-10258293 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_previous_2_15 : previousPadding literalP (1, 0) (7, 1) = (-10863883 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_current_2_15 : currentPadding literalP (1, 0) (7, 1) = (-12438443 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_descent_2_16 : literalDescent (1, 0) (8, 0) = (5052613 / 4000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_previous_2_16 : previousPadding literalP (1, 0) (8, 0) = (614573 / 625000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_current_2_16 : currentPadding literalP (1, 0) (8, 0) = (2183743 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_descent_2_17 : literalDescent (1, 0) (8, 1) = (31750081 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_previous_2_17 : previousPadding literalP (1, 0) (8, 1) = (3647523 / 1250000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_current_2_17 : currentPadding literalP (1, 0) (8, 1) = (20470943 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_descent_2_18 : literalDescent (1, 0) (9, 0) = (-8449483 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_previous_2_18 : previousPadding literalP (1, 0) (9, 0) = (-8449483 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_current_2_18 : currentPadding literalP (1, 0) (9, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_descent_2_19 : literalDescent (1, 0) (9, 1) = (-8374051 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_previous_2_19 : previousPadding literalP (1, 0) (9, 1) = (119153 / 400000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_current_2_19 : currentPadding literalP (1, 0) (9, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_3_0 : literalDescent (1, 1) (0, 0) = (-76579589 / 75000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_3_0 : previousPadding literalP (1, 1) (0, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_3_0 : currentPadding literalP (1, 1) (0, 0) = (177460931291 / 1500000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_3_1 : literalDescent (1, 1) (0, 1) = (-77551087 / 125000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_3_1 : previousPadding literalP (1, 1) (0, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_3_1 : currentPadding literalP (1, 1) (0, 1) = (-14182041 / 2000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_3_2 : literalDescent (1, 1) (1, 0) = (353019351 / 125000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_3_2 : previousPadding literalP (1, 1) (1, 0) = (1266767 / 625000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_3_2 : currentPadding literalP (1, 1) (1, 0) = (-260812432391 / 1500000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_3_3 : literalDescent (1, 1) (1, 1) = (722344921 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_3_3 : previousPadding literalP (1, 1) (1, 1) = (511782043 / 3906250000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_3_3 : currentPadding literalP (1, 1) (1, 1) = (6668654471 / 500000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_3_4 : literalDescent (1, 1) (2, 0) = (-580744139 / 375000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_3_4 : previousPadding literalP (1, 1) (2, 0) = (-31990750611 / 500000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_3_4 : currentPadding literalP (1, 1) (2, 0) = (135469317 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_3_5 : literalDescent (1, 1) (2, 1) = (-3118601 / 7812500000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_3_5 : previousPadding literalP (1, 1) (2, 1) = (-14182041 / 2000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_3_5 : currentPadding literalP (1, 1) (2, 1) = (-6501411 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_3_6 : literalDescent (1, 1) (3, 0) = (-1245269191 / 250000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_3_6 : previousPadding literalP (1, 1) (3, 0) = (112404541 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_3_6 : currentPadding literalP (1, 1) (3, 0) = (-41318363 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_3_7 : literalDescent (1, 1) (3, 1) = (-228199803 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_3_7 : previousPadding literalP (1, 1) (3, 1) = (-1055411169 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_3_7 : currentPadding literalP (1, 1) (3, 1) = (-21435959 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_descent_3_8 : literalDescent (1, 1) (4, 0) = (1459960829 / 250000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_previous_3_8 : previousPadding literalP (1, 1) (4, 0) = (19973856411 / 500000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_current_3_8 : currentPadding literalP (1, 1) (4, 0) = (26392133 / 1250000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_descent_3_9 : literalDescent (1, 1) (4, 1) = (434951 / 400000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_previous_3_9 : previousPadding literalP (1, 1) (4, 1) = (1807571 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_current_3_9 : currentPadding literalP (1, 1) (4, 1) = (1125861 / 1000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_descent_3_10 : literalDescent (1, 1) (5, 0) = (-153170061 / 125000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_previous_3_10 : previousPadding literalP (1, 1) (5, 0) = (-15464601 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_current_3_10 : currentPadding literalP (1, 1) (5, 0) = (-1307803 / 1000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_descent_3_11 : literalDescent (1, 1) (5, 1) = (-20319797 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_previous_3_11 : previousPadding literalP (1, 1) (5, 1) = (-85558501 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_current_3_11 : currentPadding literalP (1, 1) (5, 1) = (-18076423 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_descent_3_12 : literalDescent (1, 1) (6, 0) = (118622537 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_previous_3_12 : previousPadding literalP (1, 1) (6, 0) = (926073 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_current_3_12 : currentPadding literalP (1, 1) (6, 0) = (-22802289 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_descent_3_13 : literalDescent (1, 1) (6, 1) = (228280233 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_previous_3_13 : previousPadding literalP (1, 1) (6, 1) = (310779 / 78125000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_current_3_13 : currentPadding literalP (1, 1) (6, 1) = (41130273 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_descent_3_14 : literalDescent (1, 1) (7, 0) = (23829057 / 31250000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_previous_3_14 : previousPadding literalP (1, 1) (7, 0) = (832461 / 1250000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_current_3_14 : currentPadding literalP (1, 1) (7, 0) = (727907 / 2000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_descent_3_15 : literalDescent (1, 1) (7, 1) = (-5497253 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_previous_3_15 : previousPadding literalP (1, 1) (7, 1) = (-1098609 / 500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_current_3_15 : currentPadding literalP (1, 1) (7, 1) = (-996859 / 1000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_descent_3_16 : literalDescent (1, 1) (8, 0) = (405227427 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_previous_3_16 : previousPadding literalP (1, 1) (8, 0) = (1255821 / 1250000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_current_3_16 : currentPadding literalP (1, 1) (8, 0) = (88289 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_descent_3_17 : literalDescent (1, 1) (8, 1) = (45271837 / 50000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_previous_3_17 : previousPadding literalP (1, 1) (8, 1) = (2305799 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_current_3_17 : currentPadding literalP (1, 1) (8, 1) = (147271 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_descent_3_18 : literalDescent (1, 1) (9, 0) = (-1061299 / 625000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_previous_3_18 : previousPadding literalP (1, 1) (9, 0) = (-7833271 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_current_3_18 : currentPadding literalP (1, 1) (9, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(1, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_descent_3_19 : literalDescent (1, 1) (9, 1) = (-46887639 / 125000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(1, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_previous_3_19 : previousPadding literalP (1, 1) (9, 1) = (-18106771 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(1, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_current_3_19 : currentPadding literalP (1, 1) (9, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_4_0 : literalDescent (2, 0) (0, 0) = (-20991371 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_4_0 : previousPadding literalP (2, 0) (0, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_4_0 : currentPadding literalP (2, 0) (0, 0) = (-261845017 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_4_1 : literalDescent (2, 0) (0, 1) = (-4731163 / 12000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_4_1 : previousPadding literalP (2, 0) (0, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_4_1 : currentPadding literalP (2, 0) (0, 1) = (112404541 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_4_2 : literalDescent (2, 0) (1, 0) = (-3645547 / 2000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_4_2 : previousPadding literalP (2, 0) (1, 0) = (-313254757 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_4_2 : currentPadding literalP (2, 0) (1, 0) = (-67344007 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_4_3 : literalDescent (2, 0) (1, 1) = (-580744139 / 375000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_4_3 : previousPadding literalP (2, 0) (1, 1) = (-31990750611 / 500000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_4_3 : currentPadding literalP (2, 0) (1, 1) = (135469317 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_4_4 : literalDescent (2, 0) (2, 0) = (67886217 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_4_4 : previousPadding literalP (2, 0) (2, 0) = (238727267 / 2000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_4_4 : currentPadding literalP (2, 0) (2, 0) = (261467483 / 1250000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_4_5 : literalDescent (2, 0) (2, 1) = (703250681 / 300000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_4_5 : previousPadding literalP (2, 0) (2, 1) = (-260812432391 / 1500000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_4_5 : currentPadding literalP (2, 0) (2, 1) = (-36415770457 / 500000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_4_6 : literalDescent (2, 0) (3, 0) = (-97407771 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_4_6 : previousPadding literalP (2, 0) (3, 0) = (-67344007 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_4_6 : currentPadding literalP (2, 0) (3, 0) = (-535578103 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_4_7 : literalDescent (2, 0) (3, 1) = (-900115213 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_4_7 : previousPadding literalP (2, 0) (3, 1) = (-92271799 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_4_7 : currentPadding literalP (2, 0) (3, 1) = (-516397 / 12500000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_descent_4_8 : literalDescent (2, 0) (4, 0) = (-132626917 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_previous_4_8 : previousPadding literalP (2, 0) (4, 0) = (-885781507 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_current_4_8 : currentPadding literalP (2, 0) (4, 0) = (-75315459 / 1000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_descent_4_9 : literalDescent (2, 0) (4, 1) = (279669641 / 100000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_previous_4_9 : previousPadding literalP (2, 0) (4, 1) = (4936103541 / 100000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_current_4_9 : currentPadding literalP (2, 0) (4, 1) = (46564339 / 1000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_descent_4_10 : literalDescent (2, 0) (5, 0) = (57363421 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_previous_4_10 : previousPadding literalP (2, 0) (5, 0) = (187797661 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_current_4_10 : currentPadding literalP (2, 0) (5, 0) = (318231901 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_descent_4_11 : literalDescent (2, 0) (5, 1) = (5220089 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_previous_4_11 : previousPadding literalP (2, 0) (5, 1) = (63418647 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_current_4_11 : currentPadding literalP (2, 0) (5, 1) = (42538291 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_descent_4_12 : literalDescent (2, 0) (6, 0) = (-36401319 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_previous_4_12 : previousPadding literalP (2, 0) (6, 0) = (-8404979 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_current_4_12 : currentPadding literalP (2, 0) (6, 0) = (1399817 / 500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_descent_4_13 : literalDescent (2, 0) (6, 1) = (-40776583 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_previous_4_13 : previousPadding literalP (2, 0) (6, 1) = (-5081737 / 250000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_current_4_13 : currentPadding literalP (2, 0) (6, 1) = (-162492897 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_descent_4_14 : literalDescent (2, 0) (7, 0) = (19273403 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_previous_4_14 : previousPadding literalP (2, 0) (7, 0) = (-1106201 / 2000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_current_4_14 : currentPadding literalP (2, 0) (7, 0) = (-82624617 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_descent_4_15 : literalDescent (2, 0) (7, 1) = (3987261 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_previous_4_15 : previousPadding literalP (2, 0) (7, 1) = (134971 / 39062500) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_current_4_15 : currentPadding literalP (2, 0) (7, 1) = (4650883 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_descent_4_16 : literalDescent (2, 0) (8, 0) = (-28141411 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_previous_4_16 : previousPadding literalP (2, 0) (8, 0) = (19971869 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_current_4_16 : currentPadding literalP (2, 0) (8, 0) = (75177 / 15625000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_descent_4_17 : literalDescent (2, 0) (8, 1) = (-30500963 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_previous_4_17 : previousPadding literalP (2, 0) (8, 1) = (-12438443 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_current_4_17 : currentPadding literalP (2, 0) (8, 1) = (5624077 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_descent_4_18 : literalDescent (2, 0) (9, 0) = (2183743 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_previous_4_18 : previousPadding literalP (2, 0) (9, 0) = (2183743 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_current_4_18 : currentPadding literalP (2, 0) (9, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_descent_4_19 : literalDescent (2, 0) (9, 1) = (20470943 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_previous_4_19 : previousPadding literalP (2, 0) (9, 1) = (20470943 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_current_4_19 : currentPadding literalP (2, 0) (9, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_5_0 : literalDescent (2, 1) (0, 0) = (789992021 / 1500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_5_0 : previousPadding literalP (2, 1) (0, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_5_0 : currentPadding literalP (2, 1) (0, 0) = (52006018157 / 500000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_5_1 : literalDescent (2, 1) (0, 1) = (-2464639 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_5_1 : previousPadding literalP (2, 1) (0, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_5_1 : currentPadding literalP (2, 1) (0, 1) = (-1055411169 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_5_2 : literalDescent (2, 1) (1, 0) = (-508237667 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_5_2 : previousPadding literalP (2, 1) (1, 0) = (177460931291 / 1500000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_5_2 : currentPadding literalP (2, 1) (1, 0) = (-92271799 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_5_3 : literalDescent (2, 1) (1, 1) = (-3118601 / 7812500000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_5_3 : previousPadding literalP (2, 1) (1, 1) = (-14182041 / 2000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_5_3 : currentPadding literalP (2, 1) (1, 1) = (-6501411 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_5_4 : literalDescent (2, 1) (2, 0) = (703250681 / 300000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_5_4 : previousPadding literalP (2, 1) (2, 0) = (-260812432391 / 1500000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_5_4 : currentPadding literalP (2, 1) (2, 0) = (-36415770457 / 500000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_5_5 : literalDescent (2, 1) (2, 1) = (716899603 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_5_5 : previousPadding literalP (2, 1) (2, 1) = (6668654471 / 500000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_5_5 : currentPadding literalP (2, 1) (2, 1) = (28822774859 / 250000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_5_6 : literalDescent (2, 1) (3, 0) = (-37795499 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_5_6 : previousPadding literalP (2, 1) (3, 0) = (135469317 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_5_6 : currentPadding literalP (2, 1) (3, 0) = (10959259 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_5_7 : literalDescent (2, 1) (3, 1) = (-249758189 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_5_7 : previousPadding literalP (2, 1) (3, 1) = (-6501411 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_5_7 : currentPadding literalP (2, 1) (3, 1) = (-41521519 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_descent_5_8 : literalDescent (2, 1) (4, 0) = (-758293 / 250000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_previous_5_8 : previousPadding literalP (2, 1) (4, 0) = (-41318363 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_current_5_8 : currentPadding literalP (2, 1) (4, 0) = (-33735433 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_descent_5_9 : literalDescent (2, 1) (4, 1) = (-1712479 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_previous_5_9 : previousPadding literalP (2, 1) (4, 1) = (-21435959 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_current_5_9 : currentPadding literalP (2, 1) (4, 1) = (-493087 / 125000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_descent_5_10 : literalDescent (2, 1) (5, 0) = (9988391 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_previous_5_10 : previousPadding literalP (2, 1) (5, 0) = (26392133 / 1250000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_current_5_10 : currentPadding literalP (2, 1) (5, 0) = (342367 / 20000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_descent_5_11 : literalDescent (2, 1) (5, 1) = (1851903 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_previous_5_11 : previousPadding literalP (2, 1) (5, 1) = (1125861 / 1000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_current_5_11 : currentPadding literalP (2, 1) (5, 1) = (1888701 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_descent_5_12 : literalDescent (2, 1) (6, 0) = (-1721729 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_previous_5_12 : previousPadding literalP (2, 1) (6, 0) = (-1307803 / 1000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_current_5_12 : currentPadding literalP (2, 1) (6, 0) = (-3095557 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_descent_5_13 : literalDescent (2, 1) (6, 1) = (-9333933 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_previous_5_13 : previousPadding literalP (2, 1) (6, 1) = (-18076423 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_current_5_13 : currentPadding literalP (2, 1) (6, 1) = (-26818913 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_descent_5_14 : literalDescent (2, 1) (7, 0) = (-846131 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_previous_5_14 : previousPadding literalP (2, 1) (7, 0) = (-22802289 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_current_5_14 : currentPadding literalP (2, 1) (7, 0) = (-21110027 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_descent_5_15 : literalDescent (2, 1) (7, 1) = (8201799 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_previous_5_15 : previousPadding literalP (2, 1) (7, 1) = (41130273 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_current_5_15 : currentPadding literalP (2, 1) (7, 1) = (16464237 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_descent_5_16 : literalDescent (2, 1) (8, 0) = (-216261 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_previous_5_16 : previousPadding literalP (2, 1) (8, 0) = (727907 / 2000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_current_5_16 : currentPadding literalP (2, 1) (8, 0) = (4504579 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_descent_5_17 : literalDescent (2, 1) (8, 1) = (-436073 / 2000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_previous_5_17 : previousPadding literalP (2, 1) (8, 1) = (-996859 / 1000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_current_5_17 : currentPadding literalP (2, 1) (8, 1) = (-311529 / 400000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_descent_5_18 : literalDescent (2, 1) (9, 0) = (88289 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_previous_5_18 : previousPadding literalP (2, 1) (9, 0) = (88289 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_current_5_18 : currentPadding literalP (2, 1) (9, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(2, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_descent_5_19 : literalDescent (2, 1) (9, 1) = (147271 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(2, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_previous_5_19 : previousPadding literalP (2, 1) (9, 1) = (147271 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(2, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_current_5_19 : currentPadding literalP (2, 1) (9, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_6_0 : literalDescent (3, 0) (0, 0) = (4186237 / 800000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_6_0 : previousPadding literalP (3, 0) (0, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_6_0 : currentPadding literalP (3, 0) (0, 0) = (387565431 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_6_1 : literalDescent (3, 0) (0, 1) = (2020820139 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_6_1 : previousPadding literalP (3, 0) (0, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_6_1 : currentPadding literalP (3, 0) (0, 1) = (19973856411 / 500000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_6_2 : literalDescent (3, 0) (1, 0) = (-323197091 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_6_2 : previousPadding literalP (3, 0) (1, 0) = (-261845017 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_6_2 : currentPadding literalP (3, 0) (1, 0) = (-885781507 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_6_3 : literalDescent (3, 0) (1, 1) = (-1245269191 / 250000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_6_3 : previousPadding literalP (3, 0) (1, 1) = (112404541 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_6_3 : currentPadding literalP (3, 0) (1, 1) = (-41318363 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_6_4 : literalDescent (3, 0) (2, 0) = (-97407771 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_6_4 : previousPadding literalP (3, 0) (2, 0) = (-67344007 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_6_4 : currentPadding literalP (3, 0) (2, 0) = (-535578103 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_6_5 : literalDescent (3, 0) (2, 1) = (-37795499 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_6_5 : previousPadding literalP (3, 0) (2, 1) = (135469317 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_6_5 : currentPadding literalP (3, 0) (2, 1) = (10959259 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_6_6 : literalDescent (3, 0) (3, 0) = (82850627 / 2000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_6_6 : previousPadding literalP (3, 0) (3, 0) = (261467483 / 1250000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_6_6 : currentPadding literalP (3, 0) (3, 0) = (915787937 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_6_7 : literalDescent (3, 0) (3, 1) = (1595222843 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_6_7 : previousPadding literalP (3, 0) (3, 1) = (-36415770457 / 500000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_6_7 : currentPadding literalP (3, 0) (3, 1) = (-17838673 / 2000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_descent_6_8 : literalDescent (3, 0) (4, 0) = (-354959661 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_previous_6_8 : previousPadding literalP (3, 0) (4, 0) = (-535578103 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_current_6_8 : currentPadding literalP (3, 0) (4, 0) = (-87028569 / 2000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_descent_6_9 : literalDescent (3, 0) (4, 1) = (-3945616407 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_previous_6_9 : previousPadding literalP (3, 0) (4, 1) = (-516397 / 12500000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_current_6_9 : currentPadding literalP (3, 0) (4, 1) = (-343451171 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_descent_6_10 : literalDescent (3, 0) (5, 0) = (-73920867 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_previous_6_10 : previousPadding literalP (3, 0) (5, 0) = (-75315459 / 1000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_current_6_10 : currentPadding literalP (3, 0) (5, 0) = (-75664107 / 1250000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_descent_6_11 : literalDescent (3, 0) (5, 1) = (618332979 / 62500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_previous_6_11 : previousPadding literalP (3, 0) (5, 1) = (46564339 / 1000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_current_6_11 : currentPadding literalP (3, 0) (5, 1) = (4583876417 / 125000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_descent_6_12 : literalDescent (3, 0) (6, 0) = (354953 / 40000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_previous_6_12 : previousPadding literalP (3, 0) (6, 0) = (318231901 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_current_6_12 : currentPadding literalP (3, 0) (6, 0) = (229493651 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_descent_6_13 : literalDescent (3, 0) (6, 1) = (6894833 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_previous_6_13 : previousPadding literalP (3, 0) (6, 1) = (42538291 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_current_6_13 : currentPadding literalP (3, 0) (6, 1) = (14958959 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_descent_6_14 : literalDescent (3, 0) (7, 0) = (-10816011 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_previous_6_14 : previousPadding literalP (3, 0) (7, 0) = (1399817 / 500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_current_6_14 : currentPadding literalP (3, 0) (7, 0) = (2226887 / 312500000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_descent_6_15 : literalDescent (3, 0) (7, 1) = (-10065821 / 2000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_previous_6_15 : previousPadding literalP (3, 0) (7, 1) = (-162492897 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_current_6_15 : currentPadding literalP (3, 0) (7, 1) = (-7010237 / 625000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_descent_6_16 : literalDescent (3, 0) (8, 0) = (-6136147 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_previous_6_16 : previousPadding literalP (3, 0) (8, 0) = (-82624617 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_current_6_16 : currentPadding literalP (3, 0) (8, 0) = (-58080029 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_descent_6_17 : literalDescent (3, 0) (8, 1) = (-1301519 / 2000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_previous_6_17 : previousPadding literalP (3, 0) (8, 1) = (4650883 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_current_6_17 : currentPadding literalP (3, 0) (8, 1) = (25111127 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_descent_6_18 : literalDescent (3, 0) (9, 0) = (75177 / 15625000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_previous_6_18 : previousPadding literalP (3, 0) (9, 0) = (75177 / 15625000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_current_6_18 : currentPadding literalP (3, 0) (9, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_descent_6_19 : literalDescent (3, 0) (9, 1) = (5624077 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_previous_6_19 : previousPadding literalP (3, 0) (9, 1) = (5624077 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_current_6_19 : currentPadding literalP (3, 0) (9, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_7_0 : literalDescent (3, 1) (0, 0) = (19934297 / 125000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_7_0 : previousPadding literalP (3, 1) (0, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_7_0 : currentPadding literalP (3, 1) (0, 0) = (739383 / 1000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_7_1 : literalDescent (3, 1) (0, 1) = (87875689 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_7_1 : previousPadding literalP (3, 1) (0, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_7_1 : currentPadding literalP (3, 1) (0, 1) = (1807571 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_7_2 : literalDescent (3, 1) (1, 0) = (4353293 / 7812500000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_7_2 : previousPadding literalP (3, 1) (1, 0) = (52006018157 / 500000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_7_2 : currentPadding literalP (3, 1) (1, 0) = (4936103541 / 100000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_7_3 : literalDescent (3, 1) (1, 1) = (-228199803 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_7_3 : previousPadding literalP (3, 1) (1, 1) = (-1055411169 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_7_3 : currentPadding literalP (3, 1) (1, 1) = (-21435959 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_7_4 : literalDescent (3, 1) (2, 0) = (-900115213 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_7_4 : previousPadding literalP (3, 1) (2, 0) = (-92271799 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_7_4 : currentPadding literalP (3, 1) (2, 0) = (-516397 / 12500000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_7_5 : literalDescent (3, 1) (2, 1) = (-249758189 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_7_5 : previousPadding literalP (3, 1) (2, 1) = (-6501411 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_7_5 : currentPadding literalP (3, 1) (2, 1) = (-41521519 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_7_6 : literalDescent (3, 1) (3, 0) = (1595222843 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_7_6 : previousPadding literalP (3, 1) (3, 0) = (-36415770457 / 500000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_7_6 : currentPadding literalP (3, 1) (3, 0) = (-17838673 / 2000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_7_7 : literalDescent (3, 1) (3, 1) = (520991469 / 250000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_7_7 : previousPadding literalP (3, 1) (3, 1) = (28822774859 / 250000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_7_7 : currentPadding literalP (3, 1) (3, 1) = (9408740829 / 250000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_descent_7_8 : literalDescent (3, 1) (4, 0) = (-15298693 / 4000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_previous_7_8 : previousPadding literalP (3, 1) (4, 0) = (10959259 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_current_7_8 : currentPadding literalP (3, 1) (4, 0) = (1259799 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_descent_7_9 : literalDescent (3, 1) (4, 1) = (-132974287 / 100000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_previous_7_9 : previousPadding literalP (3, 1) (4, 1) = (-41521519 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_current_7_9 : currentPadding literalP (3, 1) (4, 1) = (-39495479 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_descent_7_10 : literalDescent (3, 1) (5, 0) = (-1025087 / 1000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_previous_7_10 : previousPadding literalP (3, 1) (5, 0) = (-33735433 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_current_7_10 : currentPadding literalP (3, 1) (5, 0) = (-62345431 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_descent_7_11 : literalDescent (3, 1) (5, 1) = (-286833 / 2000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_previous_7_11 : previousPadding literalP (3, 1) (5, 1) = (-493087 / 125000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_current_7_11 : currentPadding literalP (3, 1) (5, 1) = (-7602559 / 2000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_descent_7_12 : literalDescent (3, 1) (6, 0) = (15623841 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_previous_7_12 : previousPadding literalP (3, 1) (6, 0) = (342367 / 20000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_current_7_12 : currentPadding literalP (3, 1) (6, 0) = (13586017 / 1250000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_descent_7_13 : literalDescent (3, 1) (6, 1) = (892851 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_previous_7_13 : previousPadding literalP (3, 1) (6, 1) = (1888701 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_current_7_13 : currentPadding literalP (3, 1) (6, 1) = (2884551 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_descent_7_14 : literalDescent (3, 1) (7, 0) = (-401709279 / 100000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_previous_7_14 : previousPadding literalP (3, 1) (7, 0) = (-3095557 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_current_7_14 : currentPadding literalP (3, 1) (7, 0) = (339798139 / 100000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_descent_7_15 : literalDescent (3, 1) (7, 1) = (-1968693 / 2000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_previous_7_15 : previousPadding literalP (3, 1) (7, 1) = (-26818913 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_current_7_15 : currentPadding literalP (3, 1) (7, 1) = (-2121931 / 1250000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_descent_7_16 : literalDescent (3, 1) (8, 0) = (149869 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_previous_7_16 : previousPadding literalP (3, 1) (8, 0) = (-21110027 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_current_7_16 : currentPadding literalP (3, 1) (8, 0) = (-21709503 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_descent_7_17 : literalDescent (3, 1) (8, 1) = (17539569 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_previous_7_17 : previousPadding literalP (3, 1) (8, 1) = (16464237 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_current_7_17 : currentPadding literalP (3, 1) (8, 1) = (3077781 / 2000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_descent_7_18 : literalDescent (3, 1) (9, 0) = (4504579 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_previous_7_18 : previousPadding literalP (3, 1) (9, 0) = (4504579 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_current_7_18 : currentPadding literalP (3, 1) (9, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(3, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_descent_7_19 : literalDescent (3, 1) (9, 1) = (-311529 / 400000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(3, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_previous_7_19 : previousPadding literalP (3, 1) (9, 1) = (-311529 / 400000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(3, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_current_7_19 : currentPadding literalP (3, 1) (9, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_8_0 : literalDescent (4, 0) (0, 0) = (-41558817 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_8_0 : previousPadding literalP (4, 0) (0, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_8_0 : currentPadding literalP (4, 0) (0, 0) = (-1926173 / 1250000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_8_1 : literalDescent (4, 0) (0, 1) = (-20724103 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_8_1 : previousPadding literalP (4, 0) (0, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_8_1 : currentPadding literalP (4, 0) (0, 1) = (-15464601 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_8_2 : literalDescent (4, 0) (1, 0) = (100337397 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_8_2 : previousPadding literalP (4, 0) (1, 0) = (387565431 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_8_2 : currentPadding literalP (4, 0) (1, 0) = (187797661 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_8_3 : literalDescent (4, 0) (1, 1) = (1459960829 / 250000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_8_3 : previousPadding literalP (4, 0) (1, 1) = (19973856411 / 500000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_8_3 : currentPadding literalP (4, 0) (1, 1) = (26392133 / 1250000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_8_4 : literalDescent (4, 0) (2, 0) = (-132626917 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_8_4 : previousPadding literalP (4, 0) (2, 0) = (-885781507 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_8_4 : currentPadding literalP (4, 0) (2, 0) = (-75315459 / 1000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_8_5 : literalDescent (4, 0) (2, 1) = (-758293 / 250000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_8_5 : previousPadding literalP (4, 0) (2, 1) = (-41318363 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_8_5 : currentPadding literalP (4, 0) (2, 1) = (-33735433 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_8_6 : literalDescent (4, 0) (3, 0) = (-354959661 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_8_6 : previousPadding literalP (4, 0) (3, 0) = (-535578103 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_8_6 : currentPadding literalP (4, 0) (3, 0) = (-87028569 / 2000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_8_7 : literalDescent (4, 0) (3, 1) = (-15298693 / 4000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_8_7 : previousPadding literalP (4, 0) (3, 1) = (10959259 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_8_7 : currentPadding literalP (4, 0) (3, 1) = (1259799 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_descent_8_8 : literalDescent (4, 0) (4, 0) = (122558029 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_previous_8_8 : previousPadding literalP (4, 0) (4, 0) = (915787937 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_current_8_8 : currentPadding literalP (4, 0) (4, 0) = (173884489 / 1250000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_descent_8_9 : literalDescent (4, 0) (4, 1) = (146882979 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_previous_8_9 : previousPadding literalP (4, 0) (4, 1) = (-17838673 / 2000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_current_8_9 : currentPadding literalP (4, 0) (4, 1) = (-8964573 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_descent_8_10 : literalDescent (4, 0) (5, 0) = (-51461671 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_previous_8_10 : previousPadding literalP (4, 0) (5, 0) = (-87028569 / 2000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_current_8_10 : currentPadding literalP (4, 0) (5, 0) = (-127081119 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_descent_8_11 : literalDescent (4, 0) (5, 1) = (-124359479 / 12500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_previous_8_11 : previousPadding literalP (4, 0) (5, 1) = (-343451171 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_current_8_11 : currentPadding literalP (4, 0) (5, 1) = (-3086845767 / 125000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_descent_8_12 : literalDescent (4, 0) (6, 0) = (-118903137 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_previous_8_12 : previousPadding literalP (4, 0) (6, 0) = (-75664107 / 1250000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_current_8_12 : currentPadding literalP (4, 0) (6, 0) = (-183753291 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_descent_8_13 : literalDescent (4, 0) (6, 1) = (451990619 / 62500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_previous_8_13 : previousPadding literalP (4, 0) (6, 1) = (4583876417 / 125000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_current_8_13 : currentPadding literalP (4, 0) (6, 1) = (3679895179 / 125000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_descent_8_14 : literalDescent (4, 0) (7, 0) = (44383001 / 2000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_previous_8_14 : previousPadding literalP (4, 0) (7, 0) = (229493651 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_current_8_14 : currentPadding literalP (4, 0) (7, 0) = (3789323 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_descent_8_15 : literalDescent (4, 0) (7, 1) = (1477499 / 1000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_previous_8_15 : previousPadding literalP (4, 0) (7, 1) = (14958959 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_current_8_15 : currentPadding literalP (4, 0) (7, 1) = (183969 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_descent_8_16 : literalDescent (4, 0) (8, 0) = (161077 / 80000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_previous_8_16 : previousPadding literalP (4, 0) (8, 0) = (2226887 / 312500000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_current_8_16 : currentPadding literalP (4, 0) (8, 0) = (51125759 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_descent_8_17 : literalDescent (4, 0) (8, 1) = (-17267 / 3125000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_previous_8_17 : previousPadding literalP (4, 0) (8, 1) = (-7010237 / 625000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_current_8_17 : currentPadding literalP (4, 0) (8, 1) = (-3556837 / 625000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_descent_8_18 : literalDescent (4, 0) (9, 0) = (-58080029 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_previous_8_18 : previousPadding literalP (4, 0) (9, 0) = (-58080029 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_current_8_18 : currentPadding literalP (4, 0) (9, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_descent_8_19 : literalDescent (4, 0) (9, 1) = (25111127 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_previous_8_19 : previousPadding literalP (4, 0) (9, 1) = (25111127 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_current_8_19 : currentPadding literalP (4, 0) (9, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_9_0 : literalDescent (4, 1) (0, 0) = (-723530193 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_9_0 : previousPadding literalP (4, 1) (0, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_9_0 : currentPadding literalP (4, 1) (0, 0) = (-33312251 / 2000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_9_1 : literalDescent (4, 1) (0, 1) = (-99155713 / 100000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_9_1 : previousPadding literalP (4, 1) (0, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_9_1 : currentPadding literalP (4, 1) (0, 1) = (-85558501 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_9_2 : literalDescent (4, 1) (1, 0) = (64684911 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_9_2 : previousPadding literalP (4, 1) (1, 0) = (739383 / 1000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_9_2 : currentPadding literalP (4, 1) (1, 0) = (63418647 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_9_3 : literalDescent (4, 1) (1, 1) = (434951 / 400000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_9_3 : previousPadding literalP (4, 1) (1, 1) = (1807571 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_9_3 : currentPadding literalP (4, 1) (1, 1) = (1125861 / 1000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_9_4 : literalDescent (4, 1) (2, 0) = (279669641 / 100000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_9_4 : previousPadding literalP (4, 1) (2, 0) = (4936103541 / 100000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_9_4 : currentPadding literalP (4, 1) (2, 0) = (46564339 / 1000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_9_5 : literalDescent (4, 1) (2, 1) = (-1712479 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_9_5 : previousPadding literalP (4, 1) (2, 1) = (-21435959 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_9_5 : currentPadding literalP (4, 1) (2, 1) = (-493087 / 125000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_9_6 : literalDescent (4, 1) (3, 0) = (-3945616407 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_9_6 : previousPadding literalP (4, 1) (3, 0) = (-516397 / 12500000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_9_6 : currentPadding literalP (4, 1) (3, 0) = (-343451171 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_9_7 : literalDescent (4, 1) (3, 1) = (-132974287 / 100000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_9_7 : previousPadding literalP (4, 1) (3, 1) = (-41521519 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_9_7 : currentPadding literalP (4, 1) (3, 1) = (-39495479 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_descent_9_8 : literalDescent (4, 1) (4, 0) = (146882979 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_previous_9_8 : previousPadding literalP (4, 1) (4, 0) = (-17838673 / 2000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_current_9_8 : currentPadding literalP (4, 1) (4, 0) = (-8964573 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_descent_9_9 : literalDescent (4, 1) (4, 1) = (567232603 / 125000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_previous_9_9 : previousPadding literalP (4, 1) (4, 1) = (9408740829 / 250000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_current_9_9 : currentPadding literalP (4, 1) (4, 1) = (6127618283 / 250000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_descent_9_10 : literalDescent (4, 1) (5, 0) = (-28518929 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_previous_9_10 : previousPadding literalP (4, 1) (5, 0) = (1259799 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_current_9_10 : currentPadding literalP (4, 1) (5, 0) = (37210977 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_descent_9_11 : literalDescent (4, 1) (5, 1) = (-592954781 / 250000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_previous_9_11 : previousPadding literalP (4, 1) (5, 1) = (-39495479 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_current_9_11 : currentPadding literalP (4, 1) (5, 1) = (-7282087 / 1250000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_descent_9_12 : literalDescent (4, 1) (6, 0) = (-66965541 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_previous_9_12 : previousPadding literalP (4, 1) (6, 0) = (-62345431 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_current_9_12 : currentPadding literalP (4, 1) (6, 0) = (-57725321 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_descent_9_13 : literalDescent (4, 1) (6, 1) = (-1213993 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_previous_9_13 : previousPadding literalP (4, 1) (6, 1) = (-7602559 / 2000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_current_9_13 : currentPadding literalP (4, 1) (6, 1) = (-33156823 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_descent_9_14 : literalDescent (4, 1) (7, 0) = (106364901 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_previous_9_14 : previousPadding literalP (4, 1) (7, 0) = (13586017 / 1250000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_current_9_14 : currentPadding literalP (4, 1) (7, 0) = (464647 / 2000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_descent_9_15 : literalDescent (4, 1) (7, 1) = (555111 / 1250000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_previous_9_15 : previousPadding literalP (4, 1) (7, 1) = (2884551 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_current_9_15 : currentPadding literalP (4, 1) (7, 1) = (664107 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_descent_9_16 : literalDescent (4, 1) (8, 0) = (-10199761 / 100000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_previous_9_16 : previousPadding literalP (4, 1) (8, 0) = (339798139 / 100000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_current_9_16 : currentPadding literalP (4, 1) (8, 0) = (3499979 / 1000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_descent_9_17 : literalDescent (4, 1) (8, 1) = (-4174011 / 2000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_previous_9_17 : previousPadding literalP (4, 1) (8, 1) = (-2121931 / 1250000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_current_9_17 : currentPadding literalP (4, 1) (8, 1) = (3894607 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_descent_9_18 : literalDescent (4, 1) (9, 0) = (-21709503 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_previous_9_18 : previousPadding literalP (4, 1) (9, 0) = (-21709503 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_current_9_18 : currentPadding literalP (4, 1) (9, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(4, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_descent_9_19 : literalDescent (4, 1) (9, 1) = (3077781 / 2000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(4, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_previous_9_19 : previousPadding literalP (4, 1) (9, 1) = (3077781 / 2000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(4, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_current_9_19 : currentPadding literalP (4, 1) (9, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_10_0 : literalDescent (5, 0) (0, 0) = (7184263 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_10_0 : previousPadding literalP (5, 0) (0, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_10_0 : currentPadding literalP (5, 0) (0, 0) = (392181 / 625000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_10_1 : literalDescent (5, 0) (0, 1) = (8014933 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_10_1 : previousPadding literalP (5, 0) (0, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_10_1 : currentPadding literalP (5, 0) (0, 1) = (926073 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_10_2 : literalDescent (5, 0) (1, 0) = (-2801751 / 4000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_10_2 : previousPadding literalP (5, 0) (1, 0) = (-1926173 / 1250000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_10_2 : currentPadding literalP (5, 0) (1, 0) = (-8404979 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_10_3 : literalDescent (5, 0) (1, 1) = (-153170061 / 125000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_10_3 : previousPadding literalP (5, 0) (1, 1) = (-15464601 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_10_3 : currentPadding literalP (5, 0) (1, 1) = (-1307803 / 1000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_10_4 : literalDescent (5, 0) (2, 0) = (57363421 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_10_4 : previousPadding literalP (5, 0) (2, 0) = (187797661 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_10_4 : currentPadding literalP (5, 0) (2, 0) = (318231901 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_10_5 : literalDescent (5, 0) (2, 1) = (9988391 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_10_5 : previousPadding literalP (5, 0) (2, 1) = (26392133 / 1250000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_10_5 : currentPadding literalP (5, 0) (2, 1) = (342367 / 20000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_10_6 : literalDescent (5, 0) (3, 0) = (-73920867 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_10_6 : previousPadding literalP (5, 0) (3, 0) = (-75315459 / 1000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_10_6 : currentPadding literalP (5, 0) (3, 0) = (-75664107 / 1250000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_10_7 : literalDescent (5, 0) (3, 1) = (-1025087 / 1000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_10_7 : previousPadding literalP (5, 0) (3, 1) = (-33735433 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_10_7 : currentPadding literalP (5, 0) (3, 1) = (-62345431 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_descent_10_8 : literalDescent (5, 0) (4, 0) = (-51461671 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_previous_10_8 : previousPadding literalP (5, 0) (4, 0) = (-87028569 / 2000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_current_10_8 : currentPadding literalP (5, 0) (4, 0) = (-127081119 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_descent_10_9 : literalDescent (5, 0) (4, 1) = (-28518929 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_previous_10_9 : previousPadding literalP (5, 0) (4, 1) = (1259799 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_current_10_9 : currentPadding literalP (5, 0) (4, 1) = (37210977 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_descent_10_10 : literalDescent (5, 0) (5, 0) = (254495849 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_previous_10_10 : previousPadding literalP (5, 0) (5, 0) = (173884489 / 1250000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_current_10_10 : currentPadding literalP (5, 0) (5, 0) = (456041129 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_descent_10_11 : literalDescent (5, 0) (5, 1) = (51977781 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_previous_10_11 : previousPadding literalP (5, 0) (5, 1) = (-8964573 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_current_10_11 : currentPadding literalP (5, 0) (5, 1) = (-1396947 / 2000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_descent_10_12 : literalDescent (5, 0) (6, 0) = (4783079 / 1000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_previous_10_12 : previousPadding literalP (5, 0) (6, 0) = (-127081119 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_current_10_12 : currentPadding literalP (5, 0) (6, 0) = (-6339841 / 200000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_descent_10_13 : literalDescent (5, 0) (6, 1) = (-1858963859 / 250000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_previous_10_13 : previousPadding literalP (5, 0) (6, 1) = (-3086845767 / 125000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_current_10_13 : currentPadding literalP (5, 0) (6, 1) = (-2179880779 / 125000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_descent_10_14 : literalDescent (5, 0) (7, 0) = (-167163191 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_previous_10_14 : previousPadding literalP (5, 0) (7, 0) = (-183753291 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_current_10_14 : currentPadding literalP (5, 0) (7, 0) = (-165901 / 50000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_descent_10_15 : literalDescent (5, 0) (7, 1) = (3845579287 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_previous_10_15 : previousPadding literalP (5, 0) (7, 1) = (3679895179 / 125000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_current_10_15 : currentPadding literalP (5, 0) (7, 1) = (10874001429 / 500000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_descent_10_16 : literalDescent (5, 0) (8, 0) = (13057689 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_previous_10_16 : previousPadding literalP (5, 0) (8, 0) = (3789323 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_current_10_16 : currentPadding literalP (5, 0) (8, 0) = (-4634183 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_descent_10_17 : literalDescent (5, 0) (8, 1) = (29970653 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_previous_10_17 : previousPadding literalP (5, 0) (8, 1) = (183969 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_current_10_17 : currentPadding literalP (5, 0) (8, 1) = (-59757337 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_descent_10_18 : literalDescent (5, 0) (9, 0) = (51125759 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_previous_10_18 : previousPadding literalP (5, 0) (9, 0) = (51125759 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_current_10_18 : currentPadding literalP (5, 0) (9, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_descent_10_19 : literalDescent (5, 0) (9, 1) = (-3556837 / 625000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_previous_10_19 : previousPadding literalP (5, 0) (9, 1) = (-3556837 / 625000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_current_10_19 : currentPadding literalP (5, 0) (9, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_11_0 : literalDescent (5, 1) (0, 0) = (52016533 / 31250000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_11_0 : previousPadding literalP (5, 1) (0, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_11_0 : currentPadding literalP (5, 1) (0, 0) = (17421309 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_11_1 : literalDescent (5, 1) (0, 1) = (585318937 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_11_1 : previousPadding literalP (5, 1) (0, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_11_1 : currentPadding literalP (5, 1) (0, 1) = (310779 / 78125000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_11_2 : literalDescent (5, 1) (1, 0) = (-103318071 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_11_2 : previousPadding literalP (5, 1) (1, 0) = (-33312251 / 2000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_11_2 : currentPadding literalP (5, 1) (1, 0) = (-5081737 / 250000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_11_3 : literalDescent (5, 1) (1, 1) = (-20319797 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_11_3 : previousPadding literalP (5, 1) (1, 1) = (-85558501 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_11_3 : currentPadding literalP (5, 1) (1, 1) = (-18076423 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_11_4 : literalDescent (5, 1) (2, 0) = (5220089 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_11_4 : previousPadding literalP (5, 1) (2, 0) = (63418647 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_11_4 : currentPadding literalP (5, 1) (2, 0) = (42538291 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_11_5 : literalDescent (5, 1) (2, 1) = (1851903 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_11_5 : previousPadding literalP (5, 1) (2, 1) = (1125861 / 1000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_11_5 : currentPadding literalP (5, 1) (2, 1) = (1888701 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_11_6 : literalDescent (5, 1) (3, 0) = (618332979 / 62500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_11_6 : previousPadding literalP (5, 1) (3, 0) = (46564339 / 1000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_11_6 : currentPadding literalP (5, 1) (3, 0) = (4583876417 / 125000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_11_7 : literalDescent (5, 1) (3, 1) = (-286833 / 2000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_11_7 : previousPadding literalP (5, 1) (3, 1) = (-493087 / 125000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_11_7 : currentPadding literalP (5, 1) (3, 1) = (-7602559 / 2000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_descent_11_8 : literalDescent (5, 1) (4, 0) = (-124359479 / 12500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_previous_11_8 : previousPadding literalP (5, 1) (4, 0) = (-343451171 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_current_11_8 : currentPadding literalP (5, 1) (4, 0) = (-3086845767 / 125000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_descent_11_9 : literalDescent (5, 1) (4, 1) = (-592954781 / 250000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_previous_11_9 : previousPadding literalP (5, 1) (4, 1) = (-39495479 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_current_11_9 : currentPadding literalP (5, 1) (4, 1) = (-7282087 / 1250000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_descent_11_10 : literalDescent (5, 1) (5, 0) = (51977781 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_previous_11_10 : previousPadding literalP (5, 1) (5, 0) = (-8964573 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_current_11_10 : currentPadding literalP (5, 1) (5, 0) = (-1396947 / 2000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_descent_11_11 : literalDescent (5, 1) (5, 1) = (2557290657 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_previous_11_11 : previousPadding literalP (5, 1) (5, 1) = (6127618283 / 250000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_current_11_11 : currentPadding literalP (5, 1) (5, 1) = (9009633333 / 500000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_descent_11_12 : literalDescent (5, 1) (6, 0) = (2280301 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_previous_11_12 : previousPadding literalP (5, 1) (6, 0) = (37210977 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_current_11_12 : currentPadding literalP (5, 1) (6, 0) = (17651353 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_descent_11_13 : literalDescent (5, 1) (6, 1) = (-97092041 / 250000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_previous_11_13 : previousPadding literalP (5, 1) (6, 1) = (-7282087 / 1250000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_current_11_13 : currentPadding literalP (5, 1) (6, 1) = (-56172897 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_descent_11_14 : literalDescent (5, 1) (7, 0) = (-23064697 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_previous_11_14 : previousPadding literalP (5, 1) (7, 0) = (-57725321 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_current_11_14 : currentPadding literalP (5, 1) (7, 0) = (-11595927 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_descent_11_15 : literalDescent (5, 1) (7, 1) = (-12710103 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_previous_11_15 : previousPadding literalP (5, 1) (7, 1) = (-33156823 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_current_11_15 : currentPadding literalP (5, 1) (7, 1) = (-7987 / 3906250) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_descent_11_16 : literalDescent (5, 1) (8, 0) = (-4732193 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_previous_11_16 : previousPadding literalP (5, 1) (8, 0) = (464647 / 2000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_current_11_16 : currentPadding literalP (5, 1) (8, 0) = (1763857 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_descent_11_17 : literalDescent (5, 1) (8, 1) = (-8384667 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_previous_11_17 : previousPadding literalP (5, 1) (8, 1) = (664107 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_current_11_17 : currentPadding literalP (5, 1) (8, 1) = (9712881 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_descent_11_18 : literalDescent (5, 1) (9, 0) = (3499979 / 1000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_previous_11_18 : previousPadding literalP (5, 1) (9, 0) = (3499979 / 1000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_current_11_18 : currentPadding literalP (5, 1) (9, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(5, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_descent_11_19 : literalDescent (5, 1) (9, 1) = (3894607 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(5, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_previous_11_19 : previousPadding literalP (5, 1) (9, 1) = (3894607 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(5, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_current_11_19 : currentPadding literalP (5, 1) (9, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_12_0 : literalDescent (6, 0) (0, 0) = (-2531581 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_12_0 : previousPadding literalP (6, 0) (0, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_12_0 : currentPadding literalP (6, 0) (0, 0) = (16845107 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_12_1 : literalDescent (6, 0) (0, 1) = (118271 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_12_1 : previousPadding literalP (6, 0) (0, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_12_1 : currentPadding literalP (6, 0) (0, 1) = (832461 / 1250000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_12_2 : literalDescent (6, 0) (1, 0) = (40168437 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_12_2 : previousPadding literalP (6, 0) (1, 0) = (392181 / 625000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_12_2 : currentPadding literalP (6, 0) (1, 0) = (-1106201 / 2000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_12_3 : literalDescent (6, 0) (1, 1) = (118622537 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_12_3 : previousPadding literalP (6, 0) (1, 1) = (926073 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_12_3 : currentPadding literalP (6, 0) (1, 1) = (-22802289 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_12_4 : literalDescent (6, 0) (2, 0) = (-36401319 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_12_4 : previousPadding literalP (6, 0) (2, 0) = (-8404979 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_12_4 : currentPadding literalP (6, 0) (2, 0) = (1399817 / 500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_12_5 : literalDescent (6, 0) (2, 1) = (-1721729 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_12_5 : previousPadding literalP (6, 0) (2, 1) = (-1307803 / 1000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_12_5 : currentPadding literalP (6, 0) (2, 1) = (-3095557 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_12_6 : literalDescent (6, 0) (3, 0) = (354953 / 40000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_12_6 : previousPadding literalP (6, 0) (3, 0) = (318231901 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_12_6 : currentPadding literalP (6, 0) (3, 0) = (229493651 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_12_7 : literalDescent (6, 0) (3, 1) = (15623841 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_12_7 : previousPadding literalP (6, 0) (3, 1) = (342367 / 20000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_12_7 : currentPadding literalP (6, 0) (3, 1) = (13586017 / 1250000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_descent_12_8 : literalDescent (6, 0) (4, 0) = (-118903137 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_previous_12_8 : previousPadding literalP (6, 0) (4, 0) = (-75664107 / 1250000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_current_12_8 : currentPadding literalP (6, 0) (4, 0) = (-183753291 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_descent_12_9 : literalDescent (6, 0) (4, 1) = (-66965541 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_previous_12_9 : previousPadding literalP (6, 0) (4, 1) = (-62345431 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_current_12_9 : currentPadding literalP (6, 0) (4, 1) = (-57725321 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_descent_12_10 : literalDescent (6, 0) (5, 0) = (4783079 / 1000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_previous_12_10 : previousPadding literalP (6, 0) (5, 0) = (-127081119 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_current_12_10 : currentPadding literalP (6, 0) (5, 0) = (-6339841 / 200000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_descent_12_11 : literalDescent (6, 0) (5, 1) = (2280301 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_previous_12_11 : previousPadding literalP (6, 0) (5, 1) = (37210977 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_current_12_11 : currentPadding literalP (6, 0) (5, 1) = (17651353 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_descent_12_12 : literalDescent (6, 0) (6, 0) = (76707903 / 2000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_previous_12_12 : previousPadding literalP (6, 0) (6, 0) = (456041129 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_current_12_12 : currentPadding literalP (6, 0) (6, 0) = (264273293 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_descent_12_13 : literalDescent (6, 0) (6, 1) = (-42746263 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_previous_12_13 : previousPadding literalP (6, 0) (6, 1) = (-1396947 / 2000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_current_12_13 : currentPadding literalP (6, 0) (6, 1) = (29390699 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_descent_12_14 : literalDescent (6, 0) (7, 0) = (-525525547 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_previous_12_14 : previousPadding literalP (6, 0) (7, 0) = (-6339841 / 200000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_current_12_14 : currentPadding literalP (6, 0) (7, 0) = (-27115599 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_descent_12_15 : literalDescent (6, 0) (7, 1) = (-1273043483 / 250000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_previous_12_15 : previousPadding literalP (6, 0) (7, 1) = (-2179880779 / 125000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_current_12_15 : currentPadding literalP (6, 0) (7, 1) = (-6173472429 / 500000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_descent_12_16 : literalDescent (6, 0) (8, 0) = (25440649 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_previous_12_16 : previousPadding literalP (6, 0) (8, 0) = (-165901 / 50000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_current_12_16 : currentPadding literalP (6, 0) (8, 0) = (-58620849 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_descent_12_17 : literalDescent (6, 0) (8, 1) = (6820855629 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_previous_12_17 : previousPadding literalP (6, 0) (8, 1) = (10874001429 / 500000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_current_12_17 : currentPadding literalP (6, 0) (8, 1) = (20265729 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_descent_12_18 : literalDescent (6, 0) (9, 0) = (-4634183 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_previous_12_18 : previousPadding literalP (6, 0) (9, 0) = (-4634183 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_current_12_18 : currentPadding literalP (6, 0) (9, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_descent_12_19 : literalDescent (6, 0) (9, 1) = (-59757337 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_previous_12_19 : previousPadding literalP (6, 0) (9, 1) = (-59757337 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_current_12_19 : currentPadding literalP (6, 0) (9, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_13_0 : literalDescent (6, 1) (0, 0) = (3130629 / 125000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_13_0 : previousPadding literalP (6, 1) (0, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_13_0 : currentPadding literalP (6, 1) (0, 0) = (-10863883 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_13_1 : literalDescent (6, 1) (0, 1) = (24641457 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_13_1 : previousPadding literalP (6, 1) (0, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_13_1 : currentPadding literalP (6, 1) (0, 1) = (-1098609 / 500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_13_2 : literalDescent (6, 1) (1, 0) = (2142083 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_13_2 : previousPadding literalP (6, 1) (1, 0) = (17421309 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_13_2 : currentPadding literalP (6, 1) (1, 0) = (134971 / 39062500) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_13_3 : literalDescent (6, 1) (1, 1) = (228280233 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_13_3 : previousPadding literalP (6, 1) (1, 1) = (310779 / 78125000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_13_3 : currentPadding literalP (6, 1) (1, 1) = (41130273 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_13_4 : literalDescent (6, 1) (2, 0) = (-40776583 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_13_4 : previousPadding literalP (6, 1) (2, 0) = (-5081737 / 250000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_13_4 : currentPadding literalP (6, 1) (2, 0) = (-162492897 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_13_5 : literalDescent (6, 1) (2, 1) = (-9333933 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_13_5 : previousPadding literalP (6, 1) (2, 1) = (-18076423 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_13_5 : currentPadding literalP (6, 1) (2, 1) = (-26818913 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_13_6 : literalDescent (6, 1) (3, 0) = (6894833 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_13_6 : previousPadding literalP (6, 1) (3, 0) = (42538291 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_13_6 : currentPadding literalP (6, 1) (3, 0) = (14958959 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_13_7 : literalDescent (6, 1) (3, 1) = (892851 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_13_7 : previousPadding literalP (6, 1) (3, 1) = (1888701 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_13_7 : currentPadding literalP (6, 1) (3, 1) = (2884551 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_descent_13_8 : literalDescent (6, 1) (4, 0) = (451990619 / 62500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_previous_13_8 : previousPadding literalP (6, 1) (4, 0) = (4583876417 / 125000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_current_13_8 : currentPadding literalP (6, 1) (4, 0) = (3679895179 / 125000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_descent_13_9 : literalDescent (6, 1) (4, 1) = (-1213993 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_previous_13_9 : previousPadding literalP (6, 1) (4, 1) = (-7602559 / 2000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_current_13_9 : currentPadding literalP (6, 1) (4, 1) = (-33156823 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_descent_13_10 : literalDescent (6, 1) (5, 0) = (-1858963859 / 250000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_previous_13_10 : previousPadding literalP (6, 1) (5, 0) = (-3086845767 / 125000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_current_13_10 : currentPadding literalP (6, 1) (5, 0) = (-2179880779 / 125000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_descent_13_11 : literalDescent (6, 1) (5, 1) = (-97092041 / 250000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_previous_13_11 : previousPadding literalP (6, 1) (5, 1) = (-7282087 / 1250000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_current_13_11 : currentPadding literalP (6, 1) (5, 1) = (-56172897 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_descent_13_12 : literalDescent (6, 1) (6, 0) = (-42746263 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_previous_13_12 : previousPadding literalP (6, 1) (6, 0) = (-1396947 / 2000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_current_13_12 : currentPadding literalP (6, 1) (6, 0) = (29390699 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_descent_13_13 : literalDescent (6, 1) (6, 1) = (1630328721 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_previous_13_13 : previousPadding literalP (6, 1) (6, 1) = (9009633333 / 500000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_current_13_13 : currentPadding literalP (6, 1) (6, 1) = (3029791413 / 250000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_descent_13_14 : literalDescent (6, 1) (7, 0) = (56736899 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_previous_13_14 : previousPadding literalP (6, 1) (7, 0) = (17651353 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_current_13_14 : currentPadding literalP (6, 1) (7, 0) = (-5359509 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_descent_13_15 : literalDescent (6, 1) (7, 1) = (-656519229 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_previous_13_15 : previousPadding literalP (6, 1) (7, 1) = (-56172897 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_current_13_15 : currentPadding literalP (6, 1) (7, 1) = (-43042743 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_descent_13_16 : literalDescent (6, 1) (8, 0) = (-3816111 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_previous_13_16 : previousPadding literalP (6, 1) (8, 0) = (-11595927 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_current_13_16 : currentPadding literalP (6, 1) (8, 0) = (-792741 / 2000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_descent_13_17 : literalDescent (6, 1) (8, 1) = (-897981 / 500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_previous_13_17 : previousPadding literalP (6, 1) (8, 1) = (-7987 / 3906250) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_current_13_17 : currentPadding literalP (6, 1) (8, 1) = (-24871 / 100000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_descent_13_18 : literalDescent (6, 1) (9, 0) = (1763857 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_previous_13_18 : previousPadding literalP (6, 1) (9, 0) = (1763857 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_current_13_18 : currentPadding literalP (6, 1) (9, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(6, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_descent_13_19 : literalDescent (6, 1) (9, 1) = (9712881 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(6, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_previous_13_19 : previousPadding literalP (6, 1) (9, 1) = (9712881 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(6, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_current_13_19 : currentPadding literalP (6, 1) (9, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_14_0 : literalDescent (7, 0) (0, 0) = (-14438377 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_14_0 : previousPadding literalP (7, 0) (0, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_14_0 : currentPadding literalP (7, 0) (0, 0) = (614573 / 625000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_14_1 : literalDescent (7, 0) (0, 1) = (-29303481 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_14_1 : previousPadding literalP (7, 0) (0, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_14_1 : currentPadding literalP (7, 0) (0, 1) = (1255821 / 1250000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_14_2 : literalDescent (7, 0) (1, 0) = (-3126711 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_14_2 : previousPadding literalP (7, 0) (1, 0) = (16845107 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_14_2 : currentPadding literalP (7, 0) (1, 0) = (19971869 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_14_3 : literalDescent (7, 0) (1, 1) = (23829057 / 31250000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_14_3 : previousPadding literalP (7, 0) (1, 1) = (832461 / 1250000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_14_3 : currentPadding literalP (7, 0) (1, 1) = (727907 / 2000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_14_4 : literalDescent (7, 0) (2, 0) = (19273403 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_14_4 : previousPadding literalP (7, 0) (2, 0) = (-1106201 / 2000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_14_4 : currentPadding literalP (7, 0) (2, 0) = (-82624617 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_14_5 : literalDescent (7, 0) (2, 1) = (-846131 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_14_5 : previousPadding literalP (7, 0) (2, 1) = (-22802289 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_14_5 : currentPadding literalP (7, 0) (2, 1) = (-21110027 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_14_6 : literalDescent (7, 0) (3, 0) = (-10816011 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_14_6 : previousPadding literalP (7, 0) (3, 0) = (1399817 / 500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_14_6 : currentPadding literalP (7, 0) (3, 0) = (2226887 / 312500000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_14_7 : literalDescent (7, 0) (3, 1) = (-401709279 / 100000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_14_7 : previousPadding literalP (7, 0) (3, 1) = (-3095557 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_14_7 : currentPadding literalP (7, 0) (3, 1) = (339798139 / 100000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_descent_14_8 : literalDescent (7, 0) (4, 0) = (44383001 / 2000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_previous_14_8 : previousPadding literalP (7, 0) (4, 0) = (229493651 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_current_14_8 : currentPadding literalP (7, 0) (4, 0) = (3789323 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_descent_14_9 : literalDescent (7, 0) (4, 1) = (106364901 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_previous_14_9 : previousPadding literalP (7, 0) (4, 1) = (13586017 / 1250000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_current_14_9 : currentPadding literalP (7, 0) (4, 1) = (464647 / 2000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_descent_14_10 : literalDescent (7, 0) (5, 0) = (-167163191 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_previous_14_10 : previousPadding literalP (7, 0) (5, 0) = (-183753291 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_current_14_10 : currentPadding literalP (7, 0) (5, 0) = (-165901 / 50000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_descent_14_11 : literalDescent (7, 0) (5, 1) = (-23064697 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_previous_14_11 : previousPadding literalP (7, 0) (5, 1) = (-57725321 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_current_14_11 : currentPadding literalP (7, 0) (5, 1) = (-11595927 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_descent_14_12 : literalDescent (7, 0) (6, 0) = (-525525547 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_previous_14_12 : previousPadding literalP (7, 0) (6, 0) = (-6339841 / 200000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_current_14_12 : currentPadding literalP (7, 0) (6, 0) = (-27115599 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_descent_14_13 : literalDescent (7, 0) (6, 1) = (56736899 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_previous_14_13 : previousPadding literalP (7, 0) (6, 1) = (17651353 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_current_14_13 : currentPadding literalP (7, 0) (6, 1) = (-5359509 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_descent_14_14 : literalDescent (7, 0) (7, 0) = (59469337 / 1250000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_previous_14_14 : previousPadding literalP (7, 0) (7, 0) = (264273293 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_current_14_14 : currentPadding literalP (7, 0) (7, 0) = (62006049 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_descent_14_15 : literalDescent (7, 0) (7, 1) = (19317647 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_previous_14_15 : previousPadding literalP (7, 0) (7, 1) = (29390699 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_current_14_15 : currentPadding literalP (7, 0) (7, 1) = (4665737 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_descent_14_16 : literalDescent (7, 0) (8, 0) = (-116448353 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_previous_14_16 : previousPadding literalP (7, 0) (8, 0) = (-27115599 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_current_14_16 : currentPadding literalP (7, 0) (8, 0) = (-614101 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_descent_14_17 : literalDescent (7, 0) (8, 1) = (-815225399 / 62500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_previous_14_17 : previousPadding literalP (7, 0) (8, 1) = (-6173472429 / 500000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_current_14_17 : currentPadding literalP (7, 0) (8, 1) = (-14954587 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_descent_14_18 : literalDescent (7, 0) (9, 0) = (-58620849 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_previous_14_18 : previousPadding literalP (7, 0) (9, 0) = (-58620849 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_current_14_18 : currentPadding literalP (7, 0) (9, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_descent_14_19 : literalDescent (7, 0) (9, 1) = (20265729 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_previous_14_19 : previousPadding literalP (7, 0) (9, 1) = (20265729 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_current_14_19 : currentPadding literalP (7, 0) (9, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_15_0 : literalDescent (7, 1) (0, 0) = (-7674837 / 62500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_15_0 : previousPadding literalP (7, 1) (0, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_15_0 : currentPadding literalP (7, 1) (0, 0) = (3647523 / 1250000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_15_1 : literalDescent (7, 1) (0, 1) = (34092427 / 250000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_15_1 : previousPadding literalP (7, 1) (0, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_15_1 : currentPadding literalP (7, 1) (0, 1) = (2305799 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_15_2 : literalDescent (7, 1) (1, 0) = (-10258293 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_15_2 : previousPadding literalP (7, 1) (1, 0) = (-10863883 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_15_2 : currentPadding literalP (7, 1) (1, 0) = (-12438443 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_15_3 : literalDescent (7, 1) (1, 1) = (-5497253 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_15_3 : previousPadding literalP (7, 1) (1, 1) = (-1098609 / 500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_15_3 : currentPadding literalP (7, 1) (1, 1) = (-996859 / 1000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_15_4 : literalDescent (7, 1) (2, 0) = (3987261 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_15_4 : previousPadding literalP (7, 1) (2, 0) = (134971 / 39062500) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_15_4 : currentPadding literalP (7, 1) (2, 0) = (4650883 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_15_5 : literalDescent (7, 1) (2, 1) = (8201799 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_15_5 : previousPadding literalP (7, 1) (2, 1) = (41130273 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_15_5 : currentPadding literalP (7, 1) (2, 1) = (16464237 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_15_6 : literalDescent (7, 1) (3, 0) = (-10065821 / 2000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_15_6 : previousPadding literalP (7, 1) (3, 0) = (-162492897 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_15_6 : currentPadding literalP (7, 1) (3, 0) = (-7010237 / 625000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_15_7 : literalDescent (7, 1) (3, 1) = (-1968693 / 2000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_15_7 : previousPadding literalP (7, 1) (3, 1) = (-26818913 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_15_7 : currentPadding literalP (7, 1) (3, 1) = (-2121931 / 1250000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_descent_15_8 : literalDescent (7, 1) (4, 0) = (1477499 / 1000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_previous_15_8 : previousPadding literalP (7, 1) (4, 0) = (14958959 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_current_15_8 : currentPadding literalP (7, 1) (4, 0) = (183969 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_descent_15_9 : literalDescent (7, 1) (4, 1) = (555111 / 1250000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_previous_15_9 : previousPadding literalP (7, 1) (4, 1) = (2884551 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_current_15_9 : currentPadding literalP (7, 1) (4, 1) = (664107 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_descent_15_10 : literalDescent (7, 1) (5, 0) = (3845579287 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_previous_15_10 : previousPadding literalP (7, 1) (5, 0) = (3679895179 / 125000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_current_15_10 : currentPadding literalP (7, 1) (5, 0) = (10874001429 / 500000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_descent_15_11 : literalDescent (7, 1) (5, 1) = (-12710103 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_previous_15_11 : previousPadding literalP (7, 1) (5, 1) = (-33156823 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_current_15_11 : currentPadding literalP (7, 1) (5, 1) = (-7987 / 3906250) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_descent_15_12 : literalDescent (7, 1) (6, 0) = (-1273043483 / 250000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_previous_15_12 : previousPadding literalP (7, 1) (6, 0) = (-2179880779 / 125000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_current_15_12 : currentPadding literalP (7, 1) (6, 0) = (-6173472429 / 500000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_descent_15_13 : literalDescent (7, 1) (6, 1) = (-656519229 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_previous_15_13 : previousPadding literalP (7, 1) (6, 1) = (-56172897 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_current_15_13 : currentPadding literalP (7, 1) (6, 1) = (-43042743 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_descent_15_14 : literalDescent (7, 1) (7, 0) = (19317647 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_previous_15_14 : previousPadding literalP (7, 1) (7, 0) = (29390699 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_current_15_14 : currentPadding literalP (7, 1) (7, 0) = (4665737 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_descent_15_15 : literalDescent (7, 1) (7, 1) = (341356021 / 100000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_previous_15_15 : previousPadding literalP (7, 1) (7, 1) = (3029791413 / 250000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_current_15_15 : currentPadding literalP (7, 1) (7, 1) = (4813341579 / 500000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_descent_15_16 : literalDescent (7, 1) (8, 0) = (-11445547 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_previous_15_16 : previousPadding literalP (7, 1) (8, 0) = (-5359509 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_current_15_16 : currentPadding literalP (7, 1) (8, 0) = (-2400831 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_descent_15_17 : literalDescent (7, 1) (8, 1) = (-493049427 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_previous_15_17 : previousPadding literalP (7, 1) (8, 1) = (-43042743 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_current_15_17 : currentPadding literalP (7, 1) (8, 1) = (-8433651 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_descent_15_18 : literalDescent (7, 1) (9, 0) = (-792741 / 2000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_previous_15_18 : previousPadding literalP (7, 1) (9, 0) = (-792741 / 2000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_current_15_18 : currentPadding literalP (7, 1) (9, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(7, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_descent_15_19 : literalDescent (7, 1) (9, 1) = (-24871 / 100000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(7, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_previous_15_19 : previousPadding literalP (7, 1) (9, 1) = (-24871 / 100000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(7, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_current_15_19 : currentPadding literalP (7, 1) (9, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_16_0 : literalDescent (8, 0) (0, 0) = (2596341 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_16_0 : previousPadding literalP (8, 0) (0, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_16_0 : currentPadding literalP (8, 0) (0, 0) = (-8449483 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_16_1 : literalDescent (8, 0) (0, 1) = (-7745859 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_16_1 : previousPadding literalP (8, 0) (0, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_16_1 : currentPadding literalP (8, 0) (0, 1) = (-7833271 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_16_2 : literalDescent (8, 0) (1, 0) = (5052613 / 4000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_16_2 : previousPadding literalP (8, 0) (1, 0) = (614573 / 625000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_16_2 : currentPadding literalP (8, 0) (1, 0) = (2183743 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_16_3 : literalDescent (8, 0) (1, 1) = (405227427 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_16_3 : previousPadding literalP (8, 0) (1, 1) = (1255821 / 1250000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_16_3 : currentPadding literalP (8, 0) (1, 1) = (88289 / 5000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_16_4 : literalDescent (8, 0) (2, 0) = (-28141411 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_16_4 : previousPadding literalP (8, 0) (2, 0) = (19971869 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_16_4 : currentPadding literalP (8, 0) (2, 0) = (75177 / 15625000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_16_5 : literalDescent (8, 0) (2, 1) = (-216261 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_16_5 : previousPadding literalP (8, 0) (2, 1) = (727907 / 2000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_16_5 : currentPadding literalP (8, 0) (2, 1) = (4504579 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_16_6 : literalDescent (8, 0) (3, 0) = (-6136147 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_16_6 : previousPadding literalP (8, 0) (3, 0) = (-82624617 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_16_6 : currentPadding literalP (8, 0) (3, 0) = (-58080029 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_16_7 : literalDescent (8, 0) (3, 1) = (149869 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_16_7 : previousPadding literalP (8, 0) (3, 1) = (-21110027 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_16_7 : currentPadding literalP (8, 0) (3, 1) = (-21709503 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_descent_16_8 : literalDescent (8, 0) (4, 0) = (161077 / 80000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_previous_16_8 : previousPadding literalP (8, 0) (4, 0) = (2226887 / 312500000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_current_16_8 : currentPadding literalP (8, 0) (4, 0) = (51125759 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_descent_16_9 : literalDescent (8, 0) (4, 1) = (-10199761 / 100000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_previous_16_9 : previousPadding literalP (8, 0) (4, 1) = (339798139 / 100000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_current_16_9 : currentPadding literalP (8, 0) (4, 1) = (3499979 / 1000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_descent_16_10 : literalDescent (8, 0) (5, 0) = (13057689 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_previous_16_10 : previousPadding literalP (8, 0) (5, 0) = (3789323 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_current_16_10 : currentPadding literalP (8, 0) (5, 0) = (-4634183 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_descent_16_11 : literalDescent (8, 0) (5, 1) = (-4732193 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_previous_16_11 : previousPadding literalP (8, 0) (5, 1) = (464647 / 2000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_current_16_11 : currentPadding literalP (8, 0) (5, 1) = (1763857 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_descent_16_12 : literalDescent (8, 0) (6, 0) = (25440649 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_previous_16_12 : previousPadding literalP (8, 0) (6, 0) = (-165901 / 50000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_current_16_12 : currentPadding literalP (8, 0) (6, 0) = (-58620849 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_descent_16_13 : literalDescent (8, 0) (6, 1) = (-3816111 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_previous_16_13 : previousPadding literalP (8, 0) (6, 1) = (-11595927 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_current_16_13 : currentPadding literalP (8, 0) (6, 1) = (-792741 / 2000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_descent_16_14 : literalDescent (8, 0) (7, 0) = (-116448353 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_previous_16_14 : previousPadding literalP (8, 0) (7, 0) = (-27115599 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_current_16_14 : currentPadding literalP (8, 0) (7, 0) = (-614101 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_descent_16_15 : literalDescent (8, 0) (7, 1) = (-11445547 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_previous_16_15 : previousPadding literalP (8, 0) (7, 1) = (-5359509 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_current_16_15 : currentPadding literalP (8, 0) (7, 1) = (-2400831 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_descent_16_16 : literalDescent (8, 0) (8, 0) = (31156923 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_previous_16_16 : previousPadding literalP (8, 0) (8, 0) = (62006049 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_current_16_16 : currentPadding literalP (8, 0) (8, 0) = (6143019 / 1250000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_descent_16_17 : literalDescent (8, 0) (8, 1) = (7798469 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_previous_16_17 : previousPadding literalP (8, 0) (8, 1) = (4665737 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_current_16_17 : currentPadding literalP (8, 0) (8, 1) = (-906643 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_descent_16_18 : literalDescent (8, 0) (9, 0) = (-4880807 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_previous_16_18 : previousPadding literalP (8, 0) (9, 0) = (-614101 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_current_16_18 : currentPadding literalP (8, 0) (9, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_descent_16_19 : literalDescent (8, 0) (9, 1) = (-401319061 / 250000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_previous_16_19 : previousPadding literalP (8, 0) (9, 1) = (-14954587 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_current_16_19 : currentPadding literalP (8, 0) (9, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_17_0 : literalDescent (8, 1) (0, 0) = (-24718453 / 125000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_17_0 : previousPadding literalP (8, 1) (0, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_17_0 : currentPadding literalP (8, 1) (0, 0) = (119153 / 400000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_17_1 : literalDescent (8, 1) (0, 1) = (-113038573 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_17_1 : previousPadding literalP (8, 1) (0, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_17_1 : currentPadding literalP (8, 1) (0, 1) = (-18106771 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_17_2 : literalDescent (8, 1) (1, 0) = (31750081 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_17_2 : previousPadding literalP (8, 1) (1, 0) = (3647523 / 1250000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_17_2 : currentPadding literalP (8, 1) (1, 0) = (20470943 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_17_3 : literalDescent (8, 1) (1, 1) = (45271837 / 50000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_17_3 : previousPadding literalP (8, 1) (1, 1) = (2305799 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_17_3 : currentPadding literalP (8, 1) (1, 1) = (147271 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_17_4 : literalDescent (8, 1) (2, 0) = (-30500963 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_17_4 : previousPadding literalP (8, 1) (2, 0) = (-12438443 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_17_4 : currentPadding literalP (8, 1) (2, 0) = (5624077 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_17_5 : literalDescent (8, 1) (2, 1) = (-436073 / 2000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_17_5 : previousPadding literalP (8, 1) (2, 1) = (-996859 / 1000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_17_5 : currentPadding literalP (8, 1) (2, 1) = (-311529 / 400000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_17_6 : literalDescent (8, 1) (3, 0) = (-1301519 / 2000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_17_6 : previousPadding literalP (8, 1) (3, 0) = (4650883 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_17_6 : currentPadding literalP (8, 1) (3, 0) = (25111127 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_17_7 : literalDescent (8, 1) (3, 1) = (17539569 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_17_7 : previousPadding literalP (8, 1) (3, 1) = (16464237 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_17_7 : currentPadding literalP (8, 1) (3, 1) = (3077781 / 2000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_descent_17_8 : literalDescent (8, 1) (4, 0) = (-17267 / 3125000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_previous_17_8 : previousPadding literalP (8, 1) (4, 0) = (-7010237 / 625000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_current_17_8 : currentPadding literalP (8, 1) (4, 0) = (-3556837 / 625000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_descent_17_9 : literalDescent (8, 1) (4, 1) = (-4174011 / 2000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_previous_17_9 : previousPadding literalP (8, 1) (4, 1) = (-2121931 / 1250000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_current_17_9 : currentPadding literalP (8, 1) (4, 1) = (3894607 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_descent_17_10 : literalDescent (8, 1) (5, 0) = (29970653 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_previous_17_10 : previousPadding literalP (8, 1) (5, 0) = (183969 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_current_17_10 : currentPadding literalP (8, 1) (5, 0) = (-59757337 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_descent_17_11 : literalDescent (8, 1) (5, 1) = (-8384667 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_previous_17_11 : previousPadding literalP (8, 1) (5, 1) = (664107 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_current_17_11 : currentPadding literalP (8, 1) (5, 1) = (9712881 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_descent_17_12 : literalDescent (8, 1) (6, 0) = (6820855629 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_previous_17_12 : previousPadding literalP (8, 1) (6, 0) = (10874001429 / 500000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_current_17_12 : currentPadding literalP (8, 1) (6, 0) = (20265729 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_descent_17_13 : literalDescent (8, 1) (6, 1) = (-897981 / 500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_previous_17_13 : previousPadding literalP (8, 1) (6, 1) = (-7987 / 3906250) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_current_17_13 : currentPadding literalP (8, 1) (6, 1) = (-24871 / 100000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_descent_17_14 : literalDescent (8, 1) (7, 0) = (-815225399 / 62500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_previous_17_14 : previousPadding literalP (8, 1) (7, 0) = (-6173472429 / 500000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_current_17_14 : currentPadding literalP (8, 1) (7, 0) = (-14954587 / 10000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_descent_17_15 : literalDescent (8, 1) (7, 1) = (-493049427 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_previous_17_15 : previousPadding literalP (8, 1) (7, 1) = (-43042743 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_current_17_15 : currentPadding literalP (8, 1) (7, 1) = (-8433651 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_descent_17_16 : literalDescent (8, 1) (8, 0) = (7798469 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_previous_17_16 : previousPadding literalP (8, 1) (8, 0) = (4665737 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_current_17_16 : currentPadding literalP (8, 1) (8, 0) = (-906643 / 2500000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_descent_17_17 : literalDescent (8, 1) (8, 1) = (217983863 / 31250000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_previous_17_17 : previousPadding literalP (8, 1) (8, 1) = (4813341579 / 500000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_current_17_17 : currentPadding literalP (8, 1) (8, 1) = (73397123 / 20000000000) := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_descent_17_18 : literalDescent (8, 1) (9, 0) = (-18750837 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_previous_17_18 : previousPadding literalP (8, 1) (9, 0) = (-2400831 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_current_17_18 : currentPadding literalP (8, 1) (9, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(8, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_descent_17_19 : literalDescent (8, 1) (9, 1) = (-870807639 / 250000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(8, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_previous_17_19 : previousPadding literalP (8, 1) (9, 1) = (-8433651 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(8, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_current_17_19 : currentPadding literalP (8, 1) (9, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_18_0 : literalDescent (9, 0) (0, 0) = (9147513 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_18_0 : previousPadding literalP (9, 0) (0, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_18_0 : currentPadding literalP (9, 0) (0, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_18_1 : literalDescent (9, 0) (0, 1) = (9147513 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_18_1 : previousPadding literalP (9, 0) (0, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_18_1 : currentPadding literalP (9, 0) (0, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_18_2 : literalDescent (9, 0) (1, 0) = (-8449483 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_18_2 : previousPadding literalP (9, 0) (1, 0) = (-8449483 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_18_2 : currentPadding literalP (9, 0) (1, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_18_3 : literalDescent (9, 0) (1, 1) = (-1061299 / 625000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_18_3 : previousPadding literalP (9, 0) (1, 1) = (-7833271 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_18_3 : currentPadding literalP (9, 0) (1, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_18_4 : literalDescent (9, 0) (2, 0) = (2183743 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_18_4 : previousPadding literalP (9, 0) (2, 0) = (2183743 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_18_4 : currentPadding literalP (9, 0) (2, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_18_5 : literalDescent (9, 0) (2, 1) = (88289 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_18_5 : previousPadding literalP (9, 0) (2, 1) = (88289 / 5000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_18_5 : currentPadding literalP (9, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_18_6 : literalDescent (9, 0) (3, 0) = (75177 / 15625000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_18_6 : previousPadding literalP (9, 0) (3, 0) = (75177 / 15625000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_18_6 : currentPadding literalP (9, 0) (3, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_18_7 : literalDescent (9, 0) (3, 1) = (4504579 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_18_7 : previousPadding literalP (9, 0) (3, 1) = (4504579 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_18_7 : currentPadding literalP (9, 0) (3, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_descent_18_8 : literalDescent (9, 0) (4, 0) = (-58080029 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_previous_18_8 : previousPadding literalP (9, 0) (4, 0) = (-58080029 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_current_18_8 : currentPadding literalP (9, 0) (4, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_descent_18_9 : literalDescent (9, 0) (4, 1) = (-21709503 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_previous_18_9 : previousPadding literalP (9, 0) (4, 1) = (-21709503 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_current_18_9 : currentPadding literalP (9, 0) (4, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_descent_18_10 : literalDescent (9, 0) (5, 0) = (51125759 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_previous_18_10 : previousPadding literalP (9, 0) (5, 0) = (51125759 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_current_18_10 : currentPadding literalP (9, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_descent_18_11 : literalDescent (9, 0) (5, 1) = (3499979 / 1000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_previous_18_11 : previousPadding literalP (9, 0) (5, 1) = (3499979 / 1000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_current_18_11 : currentPadding literalP (9, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_descent_18_12 : literalDescent (9, 0) (6, 0) = (-4634183 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_previous_18_12 : previousPadding literalP (9, 0) (6, 0) = (-4634183 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_current_18_12 : currentPadding literalP (9, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_descent_18_13 : literalDescent (9, 0) (6, 1) = (1763857 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_previous_18_13 : previousPadding literalP (9, 0) (6, 1) = (1763857 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_current_18_13 : currentPadding literalP (9, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_descent_18_14 : literalDescent (9, 0) (7, 0) = (-58620849 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_previous_18_14 : previousPadding literalP (9, 0) (7, 0) = (-58620849 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_current_18_14 : currentPadding literalP (9, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_descent_18_15 : literalDescent (9, 0) (7, 1) = (-792741 / 2000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_previous_18_15 : previousPadding literalP (9, 0) (7, 1) = (-792741 / 2000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_current_18_15 : currentPadding literalP (9, 0) (7, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_descent_18_16 : literalDescent (9, 0) (8, 0) = (-4880807 / 5000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_previous_18_16 : previousPadding literalP (9, 0) (8, 0) = (-614101 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_current_18_16 : currentPadding literalP (9, 0) (8, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_descent_18_17 : literalDescent (9, 0) (8, 1) = (-18750837 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_previous_18_17 : previousPadding literalP (9, 0) (8, 1) = (-2400831 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_current_18_17 : currentPadding literalP (9, 0) (8, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_descent_18_18 : literalDescent (9, 0) (9, 0) = (6143019 / 1250000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_previous_18_18 : previousPadding literalP (9, 0) (9, 0) = (6143019 / 1250000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_current_18_18 : currentPadding literalP (9, 0) (9, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_descent_18_19 : literalDescent (9, 0) (9, 1) = (5520941 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_previous_18_19 : previousPadding literalP (9, 0) (9, 1) = (-906643 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_current_18_19 : currentPadding literalP (9, 0) (9, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_19_0 : literalDescent (9, 1) (0, 0) = (-44174353 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_19_0 : previousPadding literalP (9, 1) (0, 0) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_19_0 : currentPadding literalP (9, 1) (0, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_19_1 : literalDescent (9, 1) (0, 1) = (-44198047 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_19_1 : previousPadding literalP (9, 1) (0, 1) = 0 := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_19_1 : currentPadding literalP (9, 1) (0, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_19_2 : literalDescent (9, 1) (1, 0) = (-8374051 / 20000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_19_2 : previousPadding literalP (9, 1) (1, 0) = (119153 / 400000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_19_2 : currentPadding literalP (9, 1) (1, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_19_3 : literalDescent (9, 1) (1, 1) = (-46887639 / 125000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_19_3 : previousPadding literalP (9, 1) (1, 1) = (-18106771 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_19_3 : currentPadding literalP (9, 1) (1, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_19_4 : literalDescent (9, 1) (2, 0) = (20470943 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_19_4 : previousPadding literalP (9, 1) (2, 0) = (20470943 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_19_4 : currentPadding literalP (9, 1) (2, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_19_5 : literalDescent (9, 1) (2, 1) = (147271 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_19_5 : previousPadding literalP (9, 1) (2, 1) = (147271 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_19_5 : currentPadding literalP (9, 1) (2, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_19_6 : literalDescent (9, 1) (3, 0) = (5624077 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_19_6 : previousPadding literalP (9, 1) (3, 0) = (5624077 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_19_6 : currentPadding literalP (9, 1) (3, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_19_7 : literalDescent (9, 1) (3, 1) = (-311529 / 400000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_19_7 : previousPadding literalP (9, 1) (3, 1) = (-311529 / 400000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_19_7 : currentPadding literalP (9, 1) (3, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_descent_19_8 : literalDescent (9, 1) (4, 0) = (25111127 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_previous_19_8 : previousPadding literalP (9, 1) (4, 0) = (25111127 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_current_19_8 : currentPadding literalP (9, 1) (4, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_descent_19_9 : literalDescent (9, 1) (4, 1) = (3077781 / 2000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_previous_19_9 : previousPadding literalP (9, 1) (4, 1) = (3077781 / 2000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_current_19_9 : currentPadding literalP (9, 1) (4, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_descent_19_10 : literalDescent (9, 1) (5, 0) = (-3556837 / 625000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_previous_19_10 : previousPadding literalP (9, 1) (5, 0) = (-3556837 / 625000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_current_19_10 : currentPadding literalP (9, 1) (5, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_descent_19_11 : literalDescent (9, 1) (5, 1) = (3894607 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_previous_19_11 : previousPadding literalP (9, 1) (5, 1) = (3894607 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_current_19_11 : currentPadding literalP (9, 1) (5, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_descent_19_12 : literalDescent (9, 1) (6, 0) = (-59757337 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_previous_19_12 : previousPadding literalP (9, 1) (6, 0) = (-59757337 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_current_19_12 : currentPadding literalP (9, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_descent_19_13 : literalDescent (9, 1) (6, 1) = (9712881 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_previous_19_13 : previousPadding literalP (9, 1) (6, 1) = (9712881 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_current_19_13 : currentPadding literalP (9, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_descent_19_14 : literalDescent (9, 1) (7, 0) = (20265729 / 2500000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_previous_19_14 : previousPadding literalP (9, 1) (7, 0) = (20265729 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_current_19_14 : currentPadding literalP (9, 1) (7, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_descent_19_15 : literalDescent (9, 1) (7, 1) = (-24871 / 100000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_previous_19_15 : previousPadding literalP (9, 1) (7, 1) = (-24871 / 100000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_current_19_15 : currentPadding literalP (9, 1) (7, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_descent_19_16 : literalDescent (9, 1) (8, 0) = (-401319061 / 250000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_previous_19_16 : previousPadding literalP (9, 1) (8, 0) = (-14954587 / 10000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_current_19_16 : currentPadding literalP (9, 1) (8, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_descent_19_17 : literalDescent (9, 1) (8, 1) = (-870807639 / 250000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_previous_19_17 : previousPadding literalP (9, 1) (8, 1) = (-8433651 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_current_19_17 : currentPadding literalP (9, 1) (8, 1) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_descent_19_18 : literalDescent (9, 1) (9, 0) = (5520941 / 10000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_previous_19_18 : previousPadding literalP (9, 1) (9, 0) = (-906643 / 2500000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_current_19_18 : currentPadding literalP (9, 1) (9, 0) = 0 := rfl

/-- Exact entry of the rational descent candidate
at row `(9, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_descent_19_19 : literalDescent (9, 1) (9, 1) = (1029946931 / 500000000000) := rfl

/-- Exact entry of the previous-history padding of `literalP`
at row `(9, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_previous_19_19 : previousPadding literalP (9, 1) (9, 1) = (73397123 / 20000000000) := rfl

/-- Exact entry of the current-history padding of `literalP`
at row `(9, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_current_19_19 : currentPadding literalP (9, 1) (9, 1) = 0 := rfl

end

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.MatrixBridge
