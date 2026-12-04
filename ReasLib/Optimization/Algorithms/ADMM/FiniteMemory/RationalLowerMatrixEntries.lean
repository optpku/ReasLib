/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateData

/-! Exact rational entries and finite coordinate normalizations for finite-memory ADMM
certificates with memory length eight, including lower-endpoint matrix entries and pivots
at `187/100` and exact lower-endpoint descent certificate entries. The module also gives
exact matrix entries and diagonal pivots for the lower-endpoint matrix and descent
certificates and the upper-endpoint lower certificate with memory length two. It also gives
the exact entries and pivots of the memory-eight lower certificate at the upper endpoint
`47/25`. -/

@[expose] public section

set_option linter.style.longLine false

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK0_0 : candidateK (0, 0) (0, 0) = (10389311 / 62500000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK0_1 : candidateK (0, 0) (0, 1) = (-421906573 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK0_2 : candidateK (0, 0) (1, 0) = (-2024543759 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK0_3 : candidateK (0, 0) (1, 1) = (-5407651591 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK0_4 : candidateK (0, 0) (2, 0) = (-1049386037 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK0_5 : candidateK (0, 0) (2, 1) = (1180610847 / 12500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK0_6 : candidateK (0, 0) (3, 0) = (812486553 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK0_7 : candidateK (0, 0) (3, 1) = (355577777 / 50000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK0_8 : candidateK (0, 0) (4, 0) = (3502829 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK0_9 : candidateK (0, 0) (4, 1) = (-844858867 / 62500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK0_10 : candidateK (0, 0) (5, 0) = (-775701 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK0_11 : candidateK (0, 0) (5, 1) = (880509293 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK0_12 : candidateK (0, 0) (6, 0) = (29414141 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK0_13 : candidateK (0, 0) (6, 1) = (-166249721 / 100000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK0_14 : candidateK (0, 0) (7, 0) = (1192677 / 4000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK0_15 : candidateK (0, 0) (7, 1) = (1393688991 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK0_16 : candidateK (0, 0) (8, 0) = (-3456667 / 2500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK0_17 : candidateK (0, 0) (8, 1) = (29548087 / 62500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK1_0 : candidateK (0, 1) (0, 0) = (-421906573 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK1_1 : candidateK (0, 1) (0, 1) = (8408540333 / 50000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK1_2 : candidateK (0, 1) (1, 0) = (807018789 / 50000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK1_3 : candidateK (0, 1) (1, 1) = (-15764582237 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK1_4 : candidateK (0, 1) (2, 0) = (18544357 / 800000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK1_5 : candidateK (0, 1) (2, 1) = (-1871120303 / 15625000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK1_6 : candidateK (0, 1) (3, 0) = (4273444977 / 100000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK1_7 : candidateK (0, 1) (3, 1) = (379825027 / 100000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK1_8 : candidateK (0, 1) (4, 0) = (-520237 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK1_9 : candidateK (0, 1) (4, 1) = (-7644061733 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK1_10 : candidateK (0, 1) (5, 0) = (1902347 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK1_11 : candidateK (0, 1) (5, 1) = (1763889959 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK1_12 : candidateK (0, 1) (6, 0) = (103203 / 2000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK1_13 : candidateK (0, 1) (6, 1) = (-1214375387 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK1_14 : candidateK (0, 1) (7, 0) = (2213907 / 4000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK1_15 : candidateK (0, 1) (7, 1) = (32594281 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK1_16 : candidateK (0, 1) (8, 0) = (-2440561 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK1_17 : candidateK (0, 1) (8, 1) = (-22162557 / 12500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK2_0 : candidateK (1, 0) (0, 0) = (-2024543759 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK2_1 : candidateK (1, 0) (0, 1) = (807018789 / 50000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK2_2 : candidateK (1, 0) (1, 0) = (364433889 / 2000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK2_3 : candidateK (1, 0) (1, 1) = (1205359761 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK2_4 : candidateK (1, 0) (2, 0) = (-573621797 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK2_5 : candidateK (1, 0) (2, 1) = (-11960086937 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK2_6 : candidateK (1, 0) (3, 0) = (-238402689 / 2500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK2_7 : candidateK (1, 0) (3, 1) = (12557682431 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK2_8 : candidateK (1, 0) (4, 0) = (806234883 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK2_9 : candidateK (1, 0) (4, 1) = (3104766067 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK2_10 : candidateK (1, 0) (5, 0) = (31981429 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK2_11 : candidateK (1, 0) (5, 1) = (-9110864803 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK2_12 : candidateK (1, 0) (6, 0) = (-3455879 / 4000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK2_13 : candidateK (1, 0) (6, 1) = (463109413 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK2_14 : candidateK (1, 0) (7, 0) = (51663191 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK2_15 : candidateK (1, 0) (7, 1) = (-563604701 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK2_16 : candidateK (1, 0) (8, 0) = (200759 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK2_17 : candidateK (1, 0) (8, 1) = (7511527 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK3_0 : candidateK (1, 1) (0, 0) = (-5407651591 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK3_1 : candidateK (1, 1) (0, 1) = (-15764582237 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK3_2 : candidateK (1, 1) (1, 0) = (1205359761 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK3_3 : candidateK (1, 1) (1, 1) = (20107804877 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK3_4 : candidateK (1, 1) (2, 0) = (84364347 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK3_5 : candidateK (1, 1) (2, 1) = (174801479 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK3_6 : candidateK (1, 1) (3, 0) = (-6566482959 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK3_7 : candidateK (1, 1) (3, 1) = (-7765793031 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK3_8 : candidateK (1, 1) (4, 0) = (6403370459 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK3_9 : candidateK (1, 1) (4, 1) = (992528619 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK3_10 : candidateK (1, 1) (5, 0) = (-181519799 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK3_11 : candidateK (1, 1) (5, 1) = (-2924047107 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK3_12 : candidateK (1, 1) (6, 0) = (-1109977939 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK3_13 : candidateK (1, 1) (6, 1) = (2221172289 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK3_14 : candidateK (1, 1) (7, 0) = (35802109 / 100000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK3_15 : candidateK (1, 1) (7, 1) = (-26935233 / 25000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK3_16 : candidateK (1, 1) (8, 0) = (-481719 / 1000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK3_17 : candidateK (1, 1) (8, 1) = (31809977 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK4_0 : candidateK (2, 0) (0, 0) = (-1049386037 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK4_1 : candidateK (2, 0) (0, 1) = (18544357 / 800000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK4_2 : candidateK (2, 0) (1, 0) = (-573621797 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK4_3 : candidateK (2, 0) (1, 1) = (84364347 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK4_4 : candidateK (2, 0) (2, 0) = (470502033 / 2000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK4_5 : candidateK (2, 0) (2, 1) = (-7749747573 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK4_6 : candidateK (2, 0) (3, 0) = (-543296909 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK4_7 : candidateK (2, 0) (3, 1) = (-18421307929 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK4_8 : candidateK (2, 0) (4, 0) = (-104761849 / 1250000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK4_9 : candidateK (2, 0) (4, 1) = (3032909281 / 100000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK4_10 : candidateK (2, 0) (5, 0) = (675507591 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK4_11 : candidateK (2, 0) (5, 1) = (1702546943 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK4_12 : candidateK (2, 0) (6, 0) = (76767929 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK4_13 : candidateK (2, 0) (6, 1) = (-6783348451 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK4_14 : candidateK (2, 0) (7, 0) = (-137160089 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK4_15 : candidateK (2, 0) (7, 1) = (459069929 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK4_16 : candidateK (2, 0) (8, 0) = (23149117 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK4_17 : candidateK (2, 0) (8, 1) = (34708139 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK5_0 : candidateK (2, 1) (0, 0) = (1180610847 / 12500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK5_1 : candidateK (2, 1) (0, 1) = (-1871120303 / 15625000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK5_2 : candidateK (2, 1) (1, 0) = (-11960086937 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK5_3 : candidateK (2, 1) (1, 1) = (174801479 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK5_4 : candidateK (2, 1) (2, 0) = (-7749747573 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK5_5 : candidateK (2, 1) (2, 1) = (29746566833 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK5_6 : candidateK (2, 1) (3, 0) = (-12418338571 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK5_7 : candidateK (2, 1) (3, 1) = (-569900597 / 100000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK5_8 : candidateK (2, 1) (4, 0) = (-5854405971 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK5_9 : candidateK (2, 1) (4, 1) = (135099493 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK5_10 : candidateK (2, 1) (5, 0) = (2557094813 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK5_11 : candidateK (2, 1) (5, 1) = (35858913 / 15625000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK5_12 : candidateK (2, 1) (6, 0) = (152640391 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK5_13 : candidateK (2, 1) (6, 1) = (-168692041 / 62500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK5_14 : candidateK (2, 1) (7, 0) = (-64898597 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK5_15 : candidateK (2, 1) (7, 1) = (741962221 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK5_16 : candidateK (2, 1) (8, 0) = (1410133 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK5_17 : candidateK (2, 1) (8, 1) = (-67728217 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK6_0 : candidateK (3, 0) (0, 0) = (812486553 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK6_1 : candidateK (3, 0) (0, 1) = (4273444977 / 100000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK6_2 : candidateK (3, 0) (1, 0) = (-238402689 / 2500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK6_3 : candidateK (3, 0) (1, 1) = (-6566482959 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK6_4 : candidateK (3, 0) (2, 0) = (-543296909 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK6_5 : candidateK (3, 0) (2, 1) = (-12418338571 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK6_6 : candidateK (3, 0) (3, 0) = (985132633 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK6_7 : candidateK (3, 0) (3, 1) = (9067207801 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK6_8 : candidateK (3, 0) (4, 0) = (-949991157 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK6_9 : candidateK (3, 0) (4, 1) = (-8461315269 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK6_10 : candidateK (3, 0) (5, 0) = (-662601663 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK6_11 : candidateK (3, 0) (5, 1) = (7353322341 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK6_12 : candidateK (3, 0) (6, 0) = (27276889 / 1250000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK6_13 : candidateK (3, 0) (6, 1) = (665502799 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK6_14 : candidateK (3, 0) (7, 0) = (135278633 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK6_15 : candidateK (3, 0) (7, 1) = (-4601454237 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK6_16 : candidateK (3, 0) (8, 0) = (-6274529 / 2000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK6_17 : candidateK (3, 0) (8, 1) = (865097379 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK7_0 : candidateK (3, 1) (0, 0) = (355577777 / 50000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK7_1 : candidateK (3, 1) (0, 1) = (379825027 / 100000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK7_2 : candidateK (3, 1) (1, 0) = (12557682431 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK7_3 : candidateK (3, 1) (1, 1) = (-7765793031 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK7_4 : candidateK (3, 1) (2, 0) = (-18421307929 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK7_5 : candidateK (3, 1) (2, 1) = (-569900597 / 100000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK7_6 : candidateK (3, 1) (3, 0) = (9067207801 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK7_7 : candidateK (3, 1) (3, 1) = (1339744467 / 50000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK7_8 : candidateK (3, 1) (4, 0) = (-920420823 / 100000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK7_9 : candidateK (3, 1) (4, 1) = (-3456718799 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK7_10 : candidateK (3, 1) (5, 0) = (-9450082121 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK7_11 : candidateK (3, 1) (5, 1) = (-819505533 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK7_12 : candidateK (3, 1) (6, 0) = (7151653753 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK7_13 : candidateK (3, 1) (6, 1) = (82461737 / 62500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK7_14 : candidateK (3, 1) (7, 0) = (21595727 / 6250000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK7_15 : candidateK (3, 1) (7, 1) = (-554009173 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK7_16 : candidateK (3, 1) (8, 0) = (-6181983 / 2500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK7_17 : candidateK (3, 1) (8, 1) = (185619949 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK8_0 : candidateK (4, 0) (0, 0) = (3502829 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK8_1 : candidateK (4, 0) (0, 1) = (-520237 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK8_2 : candidateK (4, 0) (1, 0) = (806234883 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK8_3 : candidateK (4, 0) (1, 1) = (6403370459 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK8_4 : candidateK (4, 0) (2, 0) = (-104761849 / 1250000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK8_5 : candidateK (4, 0) (2, 1) = (-5854405971 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK8_6 : candidateK (4, 0) (3, 0) = (-949991157 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK8_7 : candidateK (4, 0) (3, 1) = (-920420823 / 100000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK8_8 : candidateK (4, 0) (4, 0) = (316000883 / 2000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK8_9 : candidateK (4, 0) (4, 1) = (668571211 / 50000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK8_10 : candidateK (4, 0) (5, 0) = (-716422591 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK8_11 : candidateK (4, 0) (5, 1) = (-2058883 / 80000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK8_12 : candidateK (4, 0) (6, 0) = (-177792071 / 4000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK8_13 : candidateK (4, 0) (6, 1) = (12071238983 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK8_14 : candidateK (4, 0) (7, 0) = (161818031 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK8_15 : candidateK (4, 0) (7, 1) = (5520279 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK8_16 : candidateK (4, 0) (8, 0) = (42168633 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK8_17 : candidateK (4, 0) (8, 1) = (-571365051 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK9_0 : candidateK (4, 1) (0, 0) = (-844858867 / 62500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK9_1 : candidateK (4, 1) (0, 1) = (-7644061733 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK9_2 : candidateK (4, 1) (1, 0) = (3104766067 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK9_3 : candidateK (4, 1) (1, 1) = (992528619 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK9_4 : candidateK (4, 1) (2, 0) = (3032909281 / 100000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK9_5 : candidateK (4, 1) (2, 1) = (135099493 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK9_6 : candidateK (4, 1) (3, 0) = (-8461315269 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK9_7 : candidateK (4, 1) (3, 1) = (-3456718799 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK9_8 : candidateK (4, 1) (4, 0) = (668571211 / 50000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK9_9 : candidateK (4, 1) (4, 1) = (5142588891 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK9_10 : candidateK (4, 1) (5, 0) = (-2571456393 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK9_11 : candidateK (4, 1) (5, 1) = (-1626049987 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK9_12 : candidateK (4, 1) (6, 0) = (-167497493 / 15625000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK9_13 : candidateK (4, 1) (6, 1) = (-1086037497 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK9_14 : candidateK (4, 1) (7, 0) = (2425365007 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK9_15 : candidateK (4, 1) (7, 1) = (412128491 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK9_16 : candidateK (4, 1) (8, 0) = (12939443 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK9_17 : candidateK (4, 1) (8, 1) = (-2171917 / 31250000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK10_0 : candidateK (5, 0) (0, 0) = (-775701 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK10_1 : candidateK (5, 0) (0, 1) = (1902347 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK10_2 : candidateK (5, 0) (1, 0) = (31981429 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK10_3 : candidateK (5, 0) (1, 1) = (-181519799 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK10_4 : candidateK (5, 0) (2, 0) = (675507591 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK10_5 : candidateK (5, 0) (2, 1) = (2557094813 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK10_6 : candidateK (5, 0) (3, 0) = (-662601663 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK10_7 : candidateK (5, 0) (3, 1) = (-9450082121 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK10_8 : candidateK (5, 0) (4, 0) = (-716422591 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK10_9 : candidateK (5, 0) (4, 1) = (-2571456393 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK10_10 : candidateK (5, 0) (5, 0) = (7064291 / 62500000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK10_11 : candidateK (5, 0) (5, 1) = (5054264521 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK10_12 : candidateK (5, 0) (6, 0) = (-651704341 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK10_13 : candidateK (5, 0) (6, 1) = (-9572641173 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK10_14 : candidateK (5, 0) (7, 0) = (-347145387 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK10_15 : candidateK (5, 0) (7, 1) = (1093606683 / 62500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK10_16 : candidateK (5, 0) (8, 0) = (69290843 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK10_17 : candidateK (5, 0) (8, 1) = (-2030929039 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK11_0 : candidateK (5, 1) (0, 0) = (880509293 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK11_1 : candidateK (5, 1) (0, 1) = (1763889959 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK11_2 : candidateK (5, 1) (1, 0) = (-9110864803 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK11_3 : candidateK (5, 1) (1, 1) = (-2924047107 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK11_4 : candidateK (5, 1) (2, 0) = (1702546943 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK11_5 : candidateK (5, 1) (2, 1) = (35858913 / 15625000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK11_6 : candidateK (5, 1) (3, 0) = (7353322341 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK11_7 : candidateK (5, 1) (3, 1) = (-819505533 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK11_8 : candidateK (5, 1) (4, 0) = (-2058883 / 80000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK11_9 : candidateK (5, 1) (4, 1) = (-1626049987 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK11_10 : candidateK (5, 1) (5, 0) = (5054264521 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK11_11 : candidateK (5, 1) (5, 1) = (249922781 / 15625000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK11_12 : candidateK (5, 1) (6, 0) = (-1246731171 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK11_13 : candidateK (5, 1) (6, 1) = (-2883739579 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK11_14 : candidateK (5, 1) (7, 0) = (-2457568167 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK11_15 : candidateK (5, 1) (7, 1) = (-636292861 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK11_16 : candidateK (5, 1) (8, 0) = (16154991 / 4000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK11_17 : candidateK (5, 1) (8, 1) = (80493881 / 100000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK12_0 : candidateK (6, 0) (0, 0) = (29414141 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK12_1 : candidateK (6, 0) (0, 1) = (103203 / 2000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK12_2 : candidateK (6, 0) (1, 0) = (-3455879 / 4000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK12_3 : candidateK (6, 0) (1, 1) = (-1109977939 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK12_4 : candidateK (6, 0) (2, 0) = (76767929 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK12_5 : candidateK (6, 0) (2, 1) = (152640391 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK12_6 : candidateK (6, 0) (3, 0) = (27276889 / 1250000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK12_7 : candidateK (6, 0) (3, 1) = (7151653753 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK12_8 : candidateK (6, 0) (4, 0) = (-177792071 / 4000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK12_9 : candidateK (6, 0) (4, 1) = (-167497493 / 15625000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK12_10 : candidateK (6, 0) (5, 0) = (-651704341 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK12_11 : candidateK (6, 0) (5, 1) = (-1246731171 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK12_12 : candidateK (6, 0) (6, 0) = (91139961 / 1250000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK12_13 : candidateK (6, 0) (6, 1) = (758551229 / 100000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK12_14 : candidateK (6, 0) (7, 0) = (-44080897 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK12_15 : candidateK (6, 0) (7, 1) = (-6124189053 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK12_16 : candidateK (6, 0) (8, 0) = (-267115883 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK12_17 : candidateK (6, 0) (8, 1) = (1793917301 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK13_0 : candidateK (6, 1) (0, 0) = (-166249721 / 100000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK13_1 : candidateK (6, 1) (0, 1) = (-1214375387 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK13_2 : candidateK (6, 1) (1, 0) = (463109413 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK13_3 : candidateK (6, 1) (1, 1) = (2221172289 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK13_4 : candidateK (6, 1) (2, 0) = (-6783348451 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK13_5 : candidateK (6, 1) (2, 1) = (-168692041 / 62500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK13_6 : candidateK (6, 1) (3, 0) = (665502799 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK13_7 : candidateK (6, 1) (3, 1) = (82461737 / 62500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK13_8 : candidateK (6, 1) (4, 0) = (12071238983 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK13_9 : candidateK (6, 1) (4, 1) = (-1086037497 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK13_10 : candidateK (6, 1) (5, 0) = (-9572641173 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK13_11 : candidateK (6, 1) (5, 1) = (-2883739579 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK13_12 : candidateK (6, 1) (6, 0) = (758551229 / 100000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK13_13 : candidateK (6, 1) (6, 1) = (5709130953 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK13_14 : candidateK (6, 1) (7, 0) = (-327754219 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK13_15 : candidateK (6, 1) (7, 1) = (-139761283 / 31250000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK13_16 : candidateK (6, 1) (8, 0) = (-5769679 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK13_17 : candidateK (6, 1) (8, 1) = (156637637 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK14_0 : candidateK (7, 0) (0, 0) = (1192677 / 4000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK14_1 : candidateK (7, 0) (0, 1) = (2213907 / 4000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK14_2 : candidateK (7, 0) (1, 0) = (51663191 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK14_3 : candidateK (7, 0) (1, 1) = (35802109 / 100000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK14_4 : candidateK (7, 0) (2, 0) = (-137160089 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK14_5 : candidateK (7, 0) (2, 1) = (-64898597 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK14_6 : candidateK (7, 0) (3, 0) = (135278633 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK14_7 : candidateK (7, 0) (3, 1) = (21595727 / 6250000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK14_8 : candidateK (7, 0) (4, 0) = (161818031 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK14_9 : candidateK (7, 0) (4, 1) = (2425365007 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK14_10 : candidateK (7, 0) (5, 0) = (-347145387 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK14_11 : candidateK (7, 0) (5, 1) = (-2457568167 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK14_12 : candidateK (7, 0) (6, 0) = (-44080897 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK14_13 : candidateK (7, 0) (6, 1) = (-327754219 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK14_14 : candidateK (7, 0) (7, 0) = (213079487 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK14_15 : candidateK (7, 0) (7, 1) = (497826599 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK14_16 : candidateK (7, 0) (8, 0) = (-7541861 / 1250000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK14_17 : candidateK (7, 0) (8, 1) = (-1146047011 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK15_0 : candidateK (7, 1) (0, 0) = (1393688991 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK15_1 : candidateK (7, 1) (0, 1) = (32594281 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK15_2 : candidateK (7, 1) (1, 0) = (-563604701 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK15_3 : candidateK (7, 1) (1, 1) = (-26935233 / 25000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK15_4 : candidateK (7, 1) (2, 0) = (459069929 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK15_5 : candidateK (7, 1) (2, 1) = (741962221 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK15_6 : candidateK (7, 1) (3, 0) = (-4601454237 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK15_7 : candidateK (7, 1) (3, 1) = (-554009173 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK15_8 : candidateK (7, 1) (4, 0) = (5520279 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK15_9 : candidateK (7, 1) (4, 1) = (412128491 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK15_10 : candidateK (7, 1) (5, 0) = (1093606683 / 62500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK15_11 : candidateK (7, 1) (5, 1) = (-636292861 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK15_12 : candidateK (7, 1) (6, 0) = (-6124189053 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK15_13 : candidateK (7, 1) (6, 1) = (-139761283 / 31250000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK15_14 : candidateK (7, 1) (7, 0) = (497826599 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK15_15 : candidateK (7, 1) (7, 1) = (1951324069 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK15_16 : candidateK (7, 1) (8, 0) = (-47082233 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK15_17 : candidateK (7, 1) (8, 1) = (-720391351 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK16_0 : candidateK (8, 0) (0, 0) = (-3456667 / 2500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK16_1 : candidateK (8, 0) (0, 1) = (-2440561 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK16_2 : candidateK (8, 0) (1, 0) = (200759 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK16_3 : candidateK (8, 0) (1, 1) = (-481719 / 1000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK16_4 : candidateK (8, 0) (2, 0) = (23149117 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK16_5 : candidateK (8, 0) (2, 1) = (1410133 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK16_6 : candidateK (8, 0) (3, 0) = (-6274529 / 2000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK16_7 : candidateK (8, 0) (3, 1) = (-6181983 / 2500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK16_8 : candidateK (8, 0) (4, 0) = (42168633 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK16_9 : candidateK (8, 0) (4, 1) = (12939443 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK16_10 : candidateK (8, 0) (5, 0) = (69290843 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK16_11 : candidateK (8, 0) (5, 1) = (16154991 / 4000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK16_12 : candidateK (8, 0) (6, 0) = (-267115883 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK16_13 : candidateK (8, 0) (6, 1) = (-5769679 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK16_14 : candidateK (8, 0) (7, 0) = (-7541861 / 1250000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK16_15 : candidateK (8, 0) (7, 1) = (-47082233 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK16_16 : candidateK (8, 0) (8, 0) = (28605031 / 2500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK16_17 : candidateK (8, 0) (8, 1) = (420089 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK17_0 : candidateK (8, 1) (0, 0) = (29548087 / 62500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK17_1 : candidateK (8, 1) (0, 1) = (-22162557 / 12500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK17_2 : candidateK (8, 1) (1, 0) = (7511527 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK17_3 : candidateK (8, 1) (1, 1) = (31809977 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK17_4 : candidateK (8, 1) (2, 0) = (34708139 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK17_5 : candidateK (8, 1) (2, 1) = (-67728217 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK17_6 : candidateK (8, 1) (3, 0) = (865097379 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK17_7 : candidateK (8, 1) (3, 1) = (185619949 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK17_8 : candidateK (8, 1) (4, 0) = (-571365051 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK17_9 : candidateK (8, 1) (4, 1) = (-2171917 / 31250000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK17_10 : candidateK (8, 1) (5, 0) = (-2030929039 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK17_11 : candidateK (8, 1) (5, 1) = (80493881 / 100000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK17_12 : candidateK (8, 1) (6, 0) = (1793917301 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK17_13 : candidateK (8, 1) (6, 1) = (156637637 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK17_14 : candidateK (8, 1) (7, 0) = (-1146047011 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK17_15 : candidateK (8, 1) (7, 1) = (-720391351 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK17_16 : candidateK (8, 1) (8, 0) = (420089 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK17_17 : candidateK (8, 1) (8, 1) = (230792273 / 125000000000) := rfl

/-- Exact entry of the unit lower factor at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL0_0 : candidateL (0, 0) (0, 0) = 1 := rfl

/-- Exact entry of the unit lower factor at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL0_1 : candidateL (0, 0) (0, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL0_2 : candidateL (0, 0) (1, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL0_3 : candidateL (0, 0) (1, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL0_4 : candidateL (0, 0) (2, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL0_5 : candidateL (0, 0) (2, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL0_6 : candidateL (0, 0) (3, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL0_7 : candidateL (0, 0) (3, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL0_8 : candidateL (0, 0) (4, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL0_9 : candidateL (0, 0) (4, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL0_10 : candidateL (0, 0) (5, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL0_11 : candidateL (0, 0) (5, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL0_12 : candidateL (0, 0) (6, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL0_13 : candidateL (0, 0) (6, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL0_14 : candidateL (0, 0) (7, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL0_15 : candidateL (0, 0) (7, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL0_16 : candidateL (0, 0) (8, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL0_17 : candidateL (0, 0) (8, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL1_0 : candidateL (0, 1) (0, 0) = (-421906573 / 831144880) := rfl

/-- Exact entry of the unit lower factor at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL1_1 : candidateL (0, 1) (0, 1) = 1 := rfl

/-- Exact entry of the unit lower factor at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL1_2 : candidateL (0, 1) (1, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL1_3 : candidateL (0, 1) (1, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL1_4 : candidateL (0, 1) (2, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL1_5 : candidateL (0, 1) (2, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL1_6 : candidateL (0, 1) (3, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL1_7 : candidateL (0, 1) (3, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL1_8 : candidateL (0, 1) (4, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL1_9 : candidateL (0, 1) (4, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL1_10 : candidateL (0, 1) (5, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL1_11 : candidateL (0, 1) (5, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL1_12 : candidateL (0, 1) (6, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL1_13 : candidateL (0, 1) (6, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL1_14 : candidateL (0, 1) (7, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL1_15 : candidateL (0, 1) (7, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL1_16 : candidateL (0, 1) (8, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(0, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL1_17 : candidateL (0, 1) (8, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL2_0 : candidateL (1, 0) (0, 0) = (-2024543759 / 3324579520) := rfl

/-- Exact entry of the unit lower factor at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL2_1 : candidateL (1, 0) (0, 1) = (-45066808110135983 / 160266574850473900) := rfl

/-- Exact entry of the unit lower factor at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL2_2 : candidateL (1, 0) (1, 0) = 1 := rfl

/-- Exact entry of the unit lower factor at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL2_3 : candidateL (1, 0) (1, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL2_4 : candidateL (1, 0) (2, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL2_5 : candidateL (1, 0) (2, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL2_6 : candidateL (1, 0) (3, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL2_7 : candidateL (1, 0) (3, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL2_8 : candidateL (1, 0) (4, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL2_9 : candidateL (1, 0) (4, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL2_10 : candidateL (1, 0) (5, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL2_11 : candidateL (1, 0) (5, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL2_12 : candidateL (1, 0) (6, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL2_13 : candidateL (1, 0) (6, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL2_14 : candidateL (1, 0) (7, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL2_15 : candidateL (1, 0) (7, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL2_16 : candidateL (1, 0) (8, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL2_17 : candidateL (1, 0) (8, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL3_0 : candidateL (1, 1) (0, 0) = (-5407651591 / 83114488000) := rfl

/-- Exact entry of the unit lower factor at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL3_1 : candidateL (1, 1) (0, 1) = (-15384175562358304203 / 52086636826404017500) := rfl

/-- Exact entry of the unit lower factor at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL3_2 : candidateL (1, 1) (1, 0) = (-5892207950874811192253957723 / 88677604303712592545808057775) := rfl

/-- Exact entry of the unit lower factor at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL3_3 : candidateL (1, 1) (1, 1) = 1 := rfl

/-- Exact entry of the unit lower factor at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL3_4 : candidateL (1, 1) (2, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL3_5 : candidateL (1, 1) (2, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL3_6 : candidateL (1, 1) (3, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL3_7 : candidateL (1, 1) (3, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL3_8 : candidateL (1, 1) (4, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL3_9 : candidateL (1, 1) (4, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL3_10 : candidateL (1, 1) (5, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL3_11 : candidateL (1, 1) (5, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL3_12 : candidateL (1, 1) (6, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL3_13 : candidateL (1, 1) (6, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL3_14 : candidateL (1, 1) (7, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL3_15 : candidateL (1, 1) (7, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL3_16 : candidateL (1, 1) (8, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(1, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL3_17 : candidateL (1, 1) (8, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL4_0 : candidateL (2, 0) (0, 0) = (-1049386037 / 1662289760) := rfl

/-- Exact entry of the unit lower factor at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL4_1 : candidateL (2, 0) (0, 1) = (-250079774456694201 / 1041732736528080350) := rfl

/-- Exact entry of the unit lower factor at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL4_2 : candidateL (2, 0) (1, 0) = (-3238847450443670542979997832 / 3547104172148503701832322311) := rfl

/-- Exact entry of the unit lower factor at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL4_3 : candidateL (2, 0) (1, 1) = (-34988255053422516303574026924260326769825 / 53969624202068638579675861831419906769113) := rfl

/-- Exact entry of the unit lower factor at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL4_4 : candidateL (2, 0) (2, 0) = 1 := rfl

/-- Exact entry of the unit lower factor at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL4_5 : candidateL (2, 0) (2, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL4_6 : candidateL (2, 0) (3, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL4_7 : candidateL (2, 0) (3, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL4_8 : candidateL (2, 0) (4, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL4_9 : candidateL (2, 0) (4, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL4_10 : candidateL (2, 0) (5, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL4_11 : candidateL (2, 0) (5, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL4_12 : candidateL (2, 0) (6, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL4_13 : candidateL (2, 0) (6, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL4_14 : candidateL (2, 0) (7, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL4_15 : candidateL (2, 0) (7, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL4_16 : candidateL (2, 0) (8, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL4_17 : candidateL (2, 0) (8, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL5_0 : candidateL (2, 1) (0, 0) = (1180610847 / 2077862200) := rfl

/-- Exact entry of the unit lower factor at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL5_1 : candidateL (2, 1) (0, 1) = (-114773872501169474 / 200333218563092375) := rfl

/-- Exact entry of the unit lower factor at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL5_2 : candidateL (2, 1) (1, 0) = (-1685481299612175995893706568 / 17735520860742518509161611555) := rfl

/-- Exact entry of the unit lower factor at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL5_3 : candidateL (2, 1) (1, 1) = (-88840978140935128435560087382754614251370 / 161908872606205915739027585494259720307339) := rfl

/-- Exact entry of the unit lower factor at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL5_4 : candidateL (2, 1) (2, 0) = (196771642337002292358065183180315203052252080841416 / 1557327463677117336753817628160057647098032927934875) := rfl

/-- Exact entry of the unit lower factor at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL5_5 : candidateL (2, 1) (2, 1) = 1 := rfl

/-- Exact entry of the unit lower factor at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL5_6 : candidateL (2, 1) (3, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL5_7 : candidateL (2, 1) (3, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL5_8 : candidateL (2, 1) (4, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL5_9 : candidateL (2, 1) (4, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL5_10 : candidateL (2, 1) (5, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL5_11 : candidateL (2, 1) (5, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL5_12 : candidateL (2, 1) (6, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL5_13 : candidateL (2, 1) (6, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL5_14 : candidateL (2, 1) (7, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL5_15 : candidateL (2, 1) (7, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL5_16 : candidateL (2, 1) (8, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(2, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL5_17 : candidateL (2, 1) (8, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL6_0 : candidateL (3, 0) (0, 0) = (812486553 / 3324579520) := rfl

/-- Exact entry of the unit lower factor at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL6_1 : candidateL (3, 0) (0, 1) = (1053163799703866421 / 2083465473056160700) := rfl

/-- Exact entry of the unit lower factor at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL6_2 : candidateL (3, 0) (1, 0) = (-1692629259686453981907036639 / 3547104172148503701832322311) := rfl

/-- Exact entry of the unit lower factor at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL6_3 : candidateL (3, 0) (1, 1) = (-16175504529971149069549404171126025741175 / 53969624202068638579675861831419906769113) := rfl

/-- Exact entry of the unit lower factor at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL6_4 : candidateL (3, 0) (2, 0) = (-24160428656447949558031222427712389749216327031054 / 20764366182361564490050901708800768627973772372465) := rfl

/-- Exact entry of the unit lower factor at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL6_5 : candidateL (3, 0) (2, 1) = (-14920551869561286546543236308833269582881002066914856573388725 / 16123239573261045820556903196220286178743669928827767560176332) := rfl

/-- Exact entry of the unit lower factor at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL6_6 : candidateL (3, 0) (3, 0) = 1 := rfl

/-- Exact entry of the unit lower factor at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL6_7 : candidateL (3, 0) (3, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL6_8 : candidateL (3, 0) (4, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL6_9 : candidateL (3, 0) (4, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL6_10 : candidateL (3, 0) (5, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL6_11 : candidateL (3, 0) (5, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL6_12 : candidateL (3, 0) (6, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL6_13 : candidateL (3, 0) (6, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(3, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL6_14 : candidateL (3, 0) (7, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(3, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL6_15 : candidateL (3, 0) (7, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(3, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL6_16 : candidateL (3, 0) (8, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(3, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL6_17 : candidateL (3, 0) (8, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL7_0 : candidateL (3, 1) (0, 0) = (355577777 / 8311448800) := rfl

/-- Exact entry of the unit lower factor at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL7_1 : candidateL (3, 1) (0, 1) = (307865414572484101 / 5208663682640401750) := rfl

/-- Exact entry of the unit lower factor at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL7_2 : candidateL (3, 1) (1, 0) = (5053080137756338259888722432 / 17735520860742518509161611555) := rfl

/-- Exact entry of the unit lower factor at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL7_3 : candidateL (3, 1) (1, 1) = (-20723366684837432589584642525937171851255 / 53969624202068638579675861831419906769113) := rfl

/-- Exact entry of the unit lower factor at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL7_4 : candidateL (3, 1) (2, 0) = (-78957012942783018216179894403836402406338502318424 / 519109154559039112251272542720019215699344309311625) := rfl

/-- Exact entry of the unit lower factor at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL7_5 : candidateL (3, 1) (2, 1) = (-8535991111523777974280809994359596143682474511579565367100119 / 16123239573261045820556903196220286178743669928827767560176332) := rfl

/-- Exact entry of the unit lower factor at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL7_6 : candidateL (3, 1) (3, 0) = (30181193504071981573364310422725174615781331662317289691885327009065267 / 150738669069862211875027606327963448679048895861394500218045166263779025) := rfl

/-- Exact entry of the unit lower factor at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL7_7 : candidateL (3, 1) (3, 1) = 1 := rfl

/-- Exact entry of the unit lower factor at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL7_8 : candidateL (3, 1) (4, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL7_9 : candidateL (3, 1) (4, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL7_10 : candidateL (3, 1) (5, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL7_11 : candidateL (3, 1) (5, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL7_12 : candidateL (3, 1) (6, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL7_13 : candidateL (3, 1) (6, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(3, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL7_14 : candidateL (3, 1) (7, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(3, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL7_15 : candidateL (3, 1) (7, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(3, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL7_16 : candidateL (3, 1) (8, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(3, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL7_17 : candidateL (3, 1) (8, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL8_0 : candidateL (4, 0) (0, 0) = (3502829 / 831144880) := rfl

/-- Exact entry of the unit lower factor at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL8_1 : candidateL (4, 0) (0, 1) = (1261670419726737 / 520866368264040175) := rfl

/-- Exact entry of the unit lower factor at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL8_2 : candidateL (4, 0) (1, 0) = (1308535999954732155062689768 / 3547104172148503701832322311) := rfl

/-- Exact entry of the unit lower factor at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL8_3 : candidateL (4, 0) (1, 1) = (164052059743726784831654637363085944512900 / 161908872606205915739027585494259720307339) := rfl

/-- Exact entry of the unit lower factor at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL8_4 : candidateL (4, 0) (2, 0) = (-29755641715902459822921105956685025033587500349473 / 62293098547084693470152705126402305883921317117395) := rfl

/-- Exact entry of the unit lower factor at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL8_5 : candidateL (4, 0) (2, 1) = (-773160344429366099059523595098534016941095867555827593392025 / 16123239573261045820556903196220286178743669928827767560176332) := rfl

/-- Exact entry of the unit lower factor at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL8_6 : candidateL (4, 0) (3, 0) = (-940552699547618456871179548585318653305020430154884819706159021814415 / 669949640310498719444567139235393105240217314939531112080200738950129) := rfl

/-- Exact entry of the unit lower factor at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL8_7 : candidateL (4, 0) (3, 1) = (-300433369240713698637194945670218755530392166573907826446531715897913512880849225 / 469148168135215391979780653713432202725620166843340398153126236899640865097364796) := rfl

/-- Exact entry of the unit lower factor at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL8_8 : candidateL (4, 0) (4, 0) = 1 := rfl

/-- Exact entry of the unit lower factor at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL8_9 : candidateL (4, 0) (4, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL8_10 : candidateL (4, 0) (5, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL8_11 : candidateL (4, 0) (5, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL8_12 : candidateL (4, 0) (6, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL8_13 : candidateL (4, 0) (6, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(4, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL8_14 : candidateL (4, 0) (7, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(4, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL8_15 : candidateL (4, 0) (7, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(4, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL8_16 : candidateL (4, 0) (8, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(4, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL8_17 : candidateL (4, 0) (8, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL9_0 : candidateL (4, 1) (0, 0) = (-844858867 / 10389311000) := rfl

/-- Exact entry of the unit lower factor at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL9_1 : candidateL (4, 1) (0, 1) = (-2301233711435984842 / 13021659206601004375) := rfl

/-- Exact entry of the unit lower factor at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL9_2 : candidateL (4, 1) (1, 0) = (-1635756046521047074185027238 / 88677604303712592545808057775) := rfl

/-- Exact entry of the unit lower factor at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL9_3 : candidateL (4, 1) (1, 1) = (2207185404818863572405348563335436241479 / 161908872606205915739027585494259720307339) := rfl

/-- Exact entry of the unit lower factor at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL9_4 : candidateL (4, 1) (2, 0) = (16042440311238076621591896418907740216354659237862 / 62293098547084693470152705126402305883921317117395) := rfl

/-- Exact entry of the unit lower factor at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL9_5 : candidateL (4, 1) (2, 1) = (-13526501531422894004428658995936315969609635162921705301177825 / 32246479146522091641113806392440572357487339857655535120352664) := rfl

/-- Exact entry of the unit lower factor at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL9_6 : candidateL (4, 1) (3, 0) = (-4444503153996920472867265805453240226643123753063692720535050247359119 / 20098489209314961583337014177061793157206519448185933362406022168503870) := rfl

/-- Exact entry of the unit lower factor at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL9_7 : candidateL (4, 1) (3, 1) = (-259761395860336001051500248699340472406484009235878518968191952596728264830863785 / 469148168135215391979780653713432202725620166843340398153126236899640865097364796) := rfl

/-- Exact entry of the unit lower factor at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL9_8 : candidateL (4, 1) (4, 0) = (1607230762183691510048432955084504547471518850995972193105357612240497196683879083125740587 / 5779536324191356562044367250692666978443604075663309843986959630962960866037250474909909575) := rfl

/-- Exact entry of the unit lower factor at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL9_9 : candidateL (4, 1) (4, 1) = 1 := rfl

/-- Exact entry of the unit lower factor at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL9_10 : candidateL (4, 1) (5, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL9_11 : candidateL (4, 1) (5, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL9_12 : candidateL (4, 1) (6, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL9_13 : candidateL (4, 1) (6, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(4, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL9_14 : candidateL (4, 1) (7, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(4, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL9_15 : candidateL (4, 1) (7, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(4, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL9_16 : candidateL (4, 1) (8, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(4, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL9_17 : candidateL (4, 1) (8, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL10_0 : candidateL (5, 0) (0, 0) = (-775701 / 3324579520) := rfl

/-- Exact entry of the unit lower factor at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL10_1 : candidateL (5, 0) (0, 1) = (1253852618450687 / 2083465473056160700) := rfl

/-- Exact entry of the unit lower factor at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL10_2 : candidateL (5, 0) (1, 0) = (51178356356448821737805267 / 3547104172148503701832322311) := rfl

/-- Exact entry of the unit lower factor at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL10_3 : candidateL (5, 0) (1, 1) = (-1153257149581708817811159231983015769175 / 53969624202068638579675861831419906769113) := rfl

/-- Exact entry of the unit lower factor at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL10_4 : candidateL (5, 0) (2, 0) = (4178182170546834208910740902103010526057361244456 / 6921455394120521496683633902933589542657924124155) := rfl

/-- Exact entry of the unit lower factor at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL10_5 : candidateL (5, 0) (2, 1) = (37241693825855256845519881634377974452915366991275524952594025 / 32246479146522091641113806392440572357487339857655535120352664) := rfl

/-- Exact entry of the unit lower factor at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL10_6 : candidateL (5, 0) (3, 0) = (-3359395857382804530500119122730592685861446894002325406966312394751527 / 12059093525588976950002208506237075894323911668911560017443613301102322) := rfl

/-- Exact entry of the unit lower factor at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL10_7 : candidateL (5, 0) (3, 1) = (-283634899363791878152909066256178046390409099127494557077159039539249265873471625 / 469148168135215391979780653713432202725620166843340398153126236899640865097364796) := rfl

/-- Exact entry of the unit lower factor at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL10_8 : candidateL (5, 0) (4, 0) = (-332459033301455538871667376066263333550940406369985183749152593917180299123043831682411053 / 231181452967654262481774690027706679137744163026532393759478385238518434641490018996396383) := rfl

/-- Exact entry of the unit lower factor at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL10_9 : candidateL (5, 0) (4, 1) = (-7373035470760866036602465802879372306479192488853740690173517907212834714338214807678626403074499425 / 13928187642107118524096100467220022266673437267197198980943848731725418593844155479601456227429142573) := rfl

/-- Exact entry of the unit lower factor at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL10_10 : candidateL (5, 0) (5, 0) = 1 := rfl

/-- Exact entry of the unit lower factor at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL10_11 : candidateL (5, 0) (5, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL10_12 : candidateL (5, 0) (6, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL10_13 : candidateL (5, 0) (6, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(5, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL10_14 : candidateL (5, 0) (7, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(5, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL10_15 : candidateL (5, 0) (7, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(5, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL10_16 : candidateL (5, 0) (8, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(5, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL10_17 : candidateL (5, 0) (8, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL11_0 : candidateL (5, 1) (0, 0) = (880509293 / 41557244000) := rfl

/-- Exact entry of the unit lower factor at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL11_1 : candidateL (5, 1) (0, 1) = (1104516712457412849 / 26043318413202008750) := rfl

/-- Exact entry of the unit lower factor at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL11_2 : candidateL (5, 1) (1, 0) = (-11685187191610519850972713232 / 88677604303712592545808057775) := rfl

/-- Exact entry of the unit lower factor at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL11_3 : candidateL (5, 1) (1, 1) = (-9641026585298131663458079105415848873483 / 53969624202068638579675861831419906769113) := rfl

/-- Exact entry of the unit lower factor at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL11_4 : candidateL (5, 1) (2, 0) = (-56292966049565141283622849735571750996275643157149 / 519109154559039112251272542720019215699344309311625) := rfl

/-- Exact entry of the unit lower factor at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL11_5 : candidateL (5, 1) (2, 1) = (-21465393574832962263351979247031136334751551484103605939513 / 32246479146522091641113806392440572357487339857655535120352664) := rfl

/-- Exact entry of the unit lower factor at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL11_6 : candidateL (5, 1) (3, 0) = (5435069910656586013181130355894473704445690032929687901900707307142461 / 20098489209314961583337014177061793157206519448185933362406022168503870) := rfl

/-- Exact entry of the unit lower factor at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL11_7 : candidateL (5, 1) (3, 1) = (-338903594627004663657784373076065574049587786464721700608558838910105810863982325 / 469148168135215391979780653713432202725620166843340398153126236899640865097364796) := rfl

/-- Exact entry of the unit lower factor at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL11_8 : candidateL (5, 1) (4, 0) = (-1635414420175844941932305176569192732655796336368265995763105106470964083669927488064090521 / 5779536324191356562044367250692666978443604075663309843986959630962960866037250474909909575) := rfl

/-- Exact entry of the unit lower factor at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL11_9 : candidateL (5, 1) (4, 1) = (-25264548992257814969835091497139437682502939098738924456129010079545131521463475310370781750093711867 / 41784562926321355572288301401660066800020311801591596942831546195176255781532466438804368682287427719) := rfl

/-- Exact entry of the unit lower factor at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL11_10 : candidateL (5, 1) (5, 0) = (20288936803617519844390186941946145570523317669716021327248570252819155294038649616501767304992720113703670651 / 114250006344713588159696344602294731959624556920553633699125446495304147715254537275473025805339950350769225050) := rfl

/-- Exact entry of the unit lower factor at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL11_11 : candidateL (5, 1) (5, 1) = 1 := rfl

/-- Exact entry of the unit lower factor at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL11_12 : candidateL (5, 1) (6, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL11_13 : candidateL (5, 1) (6, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(5, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL11_14 : candidateL (5, 1) (7, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(5, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL11_15 : candidateL (5, 1) (7, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(5, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL11_16 : candidateL (5, 1) (8, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(5, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL11_17 : candidateL (5, 1) (8, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL12_0 : candidateL (6, 0) (0, 0) = (29414141 / 3324579520) := rfl

/-- Exact entry of the unit lower factor at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL12_1 : candidateL (6, 0) (0, 1) = (13267785877555193 / 2083465473056160700) := rfl

/-- Exact entry of the unit lower factor at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL12_2 : candidateL (6, 0) (1, 0) = (8208155705411562546953563 / 3547104172148503701832322311) := rfl

/-- Exact entry of the unit lower factor at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL12_3 : candidateL (6, 0) (1, 1) = (-3595820427687743170714526928589249341700 / 53969624202068638579675861831419906769113) := rfl

/-- Exact entry of the unit lower factor at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL12_4 : candidateL (6, 0) (2, 0) = (95441801098838150156455326909686919806715519702 / 1384291078824104299336726780586717908531584824831) := rfl

/-- Exact entry of the unit lower factor at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL12_5 : candidateL (6, 0) (2, 1) = (-773870900191649246411127935340850483992078951885305988279375 / 16123239573261045820556903196220286178743669928827767560176332) := rfl

/-- Exact entry of the unit lower factor at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL12_6 : candidateL (6, 0) (3, 0) = (1324068204990275175128245048732107352002565300459472765216852955879589 / 2009848920931496158333701417706179315720651944818593336240602216850387) := rfl

/-- Exact entry of the unit lower factor at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL12_7 : candidateL (6, 0) (3, 1) = (657468205773265866071425898950821579217154269028122415849067515324842298227799925 / 469148168135215391979780653713432202725620166843340398153126236899640865097364796) := rfl

/-- Exact entry of the unit lower factor at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL12_8 : candidateL (6, 0) (4, 0) = (-5739097292278667076432651630795632369854124859665775797929840378296421722817137194630311 / 231181452967654262481774690027706679137744163026532393759478385238518434641490018996396383) := rfl

/-- Exact entry of the unit lower factor at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL12_9 : candidateL (6, 0) (4, 1) = (-4945352812459167934206782364059364612362824699061027665571840814388962736406183425489408835019705800 / 13928187642107118524096100467220022266673437267197198980943848731725418593844155479601456227429142573) := rfl

/-- Exact entry of the unit lower factor at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL12_10 : candidateL (6, 0) (5, 0) = (-6598551203086904353644857969612527047102324838123332349448554011904106182556064351962694789215145172728414191 / 4570000253788543526387853784091789278384982276822145347965017859812165908610181491018921032213598014030769002) := rfl

/-- Exact entry of the unit lower factor at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL12_11 : candidateL (6, 0) (5, 1) = (-346992939171528949266996273832576884345271157374177464026919583139593041808292206283562505609223717488107102353201121825 / 411941286208348538046695074670140987837403618386939653152992336241745974545068893964162496173838053232418600312437981249) := rfl

/-- Exact entry of the unit lower factor at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL12_12 : candidateL (6, 0) (6, 0) = 1 := rfl

/-- Exact entry of the unit lower factor at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL12_13 : candidateL (6, 0) (6, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(6, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL12_14 : candidateL (6, 0) (7, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(6, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL12_15 : candidateL (6, 0) (7, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(6, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL12_16 : candidateL (6, 0) (8, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(6, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL12_17 : candidateL (6, 0) (8, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL13_0 : candidateL (6, 1) (0, 0) = (-166249721 / 16622897600) := rfl

/-- Exact entry of the unit lower factor at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL13_1 : candidateL (6, 1) (0, 1) = (-4184711186306613 / 160266574850473900) := rfl

/-- Exact entry of the unit lower factor at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL13_2 : candidateL (6, 1) (1, 0) = (56805065181191176697620631 / 3547104172148503701832322311) := rfl

/-- Exact entry of the unit lower factor at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL13_3 : candidateL (6, 1) (1, 1) = (6696523593997909176116642699271338266115 / 53969624202068638579675861831419906769113) := rfl

/-- Exact entry of the unit lower factor at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL13_4 : candidateL (6, 1) (2, 0) = (-103658924513724144407185240314916187552061398193986 / 519109154559039112251272542720019215699344309311625) := rfl

/-- Exact entry of the unit lower factor at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL13_5 : candidateL (6, 1) (2, 1) = (-216020348128322490969744604441062886562757381422823741579957 / 32246479146522091641113806392440572357487339857655535120352664) := rfl

/-- Exact entry of the unit lower factor at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL13_6 : candidateL (6, 1) (3, 0) = (-2219088833633906816074783138790853190339834930451713281129387560920297 / 12059093525588976950002208506237075894323911668911560017443613301102322) := rfl

/-- Exact entry of the unit lower factor at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL13_7 : candidateL (6, 1) (3, 1) = (150240598142184199183497467636044923752171998613835166377620413592557880927787875 / 469148168135215391979780653713432202725620166843340398153126236899640865097364796) := rfl

/-- Exact entry of the unit lower factor at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL13_8 : candidateL (6, 1) (4, 0) = (1425804428627113333362451812920445682878628697685376809011977039923184966574219713337624707 / 5779536324191356562044367250692666978443604075663309843986959630962960866037250474909909575) := rfl

/-- Exact entry of the unit lower factor at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL13_9 : candidateL (6, 1) (4, 1) = (-8013445732637609580495695478831827500758187041476744893511417906521446845400101153607896940934207397 / 13928187642107118524096100467220022266673437267197198980943848731725418593844155479601456227429142573) := rfl

/-- Exact entry of the unit lower factor at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL13_10 : candidateL (6, 1) (5, 0) = (-17769463154949008187074863647288688195196888067066744846079363533127814060301804248574491801618910348628413783 / 57125003172356794079848172301147365979812278460276816849562723247652073857627268637736512902669975175384612525) := rfl

/-- Exact entry of the unit lower factor at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL13_11 : candidateL (6, 1) (5, 1) = (-11883250168980548433433593615109072515126428823522600472931434487895856701393140869753986268116815813332372505414666466 / 21681120326755186212983951298428473044073874651944192271210122960091893397108889156008552430202002801706242121707262171) := rfl

/-- Exact entry of the unit lower factor at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL13_12 : candidateL (6, 1) (6, 0) = (54112602087342644972879692187813732873829247638479039336239888539797952215854789963696749732934932223498007811674892362668408684 / 314247933015237150233159057421531095611701695990025254650532567238080659585089422151017829548988568029127685215611925486075226605) := rfl

/-- Exact entry of the unit lower factor at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL13_13 : candidateL (6, 1) (6, 1) = 1 := rfl

/-- Exact entry of the unit lower factor at row `(6, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL13_14 : candidateL (6, 1) (7, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(6, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL13_15 : candidateL (6, 1) (7, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(6, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL13_16 : candidateL (6, 1) (8, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(6, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL13_17 : candidateL (6, 1) (8, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(7, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL14_0 : candidateL (7, 0) (0, 0) = (1192677 / 664915904) := rfl

/-- Exact entry of the unit lower factor at row `(7, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL14_1 : candidateL (7, 0) (0, 1) = (2343275733612081 / 416693094611232140) := rfl

/-- Exact entry of the unit lower factor at row `(7, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL14_2 : candidateL (7, 0) (1, 0) = (94971791549003277424719605 / 3547104172148503701832322311) := rfl

/-- Exact entry of the unit lower factor at row `(7, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL14_3 : candidateL (7, 0) (1, 1) = (501133371813894252391430599744719850625 / 17989874734022879526558620610473302256371) := rfl

/-- Exact entry of the unit lower factor at row `(7, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL14_4 : candidateL (7, 0) (2, 0) = (-394320709305490821764539133683588945904327279813 / 6921455394120521496683633902933589542657924124155) := rfl

/-- Exact entry of the unit lower factor at row `(7, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL14_5 : candidateL (7, 0) (2, 1) = (-2200712041314836168783765082217136082689470540581566641061475 / 16123239573261045820556903196220286178743669928827767560176332) := rfl

/-- Exact entry of the unit lower factor at row `(7, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL14_6 : candidateL (7, 0) (3, 0) = (389206033058576099539044764119546045586536066346375852611132937078359 / 6029546762794488475001104253118537947161955834455780008721806650551161) := rfl

/-- Exact entry of the unit lower factor at row `(7, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL14_7 : candidateL (7, 0) (3, 1) = (66041755833918400245260090940925504260652299010169289765293077085317411020706925 / 469148168135215391979780653713432202725620166843340398153126236899640865097364796) := rfl

/-- Exact entry of the unit lower factor at row `(7, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL14_8 : candidateL (7, 0) (4, 0) = (79673650958244377402582167682802736207734098710624302249969084552752513428234092521605985 / 231181452967654262481774690027706679137744163026532393759478385238518434641490018996396383) := rfl

/-- Exact entry of the unit lower factor at row `(7, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL14_9 : candidateL (7, 0) (4, 1) = (43433427981454988627487906184579144036232664585192306615415072239128006556981198454760896412167251100 / 41784562926321355572288301401660066800020311801591596942831546195176255781532466438804368682287427719) := rfl

/-- Exact entry of the unit lower factor at row `(7, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL14_10 : candidateL (7, 0) (5, 0) = (607180649771650484330672152383429750014251701952174041774392468945104937741460824733704791944171402558535507 / 4570000253788543526387853784091789278384982276822145347965017859812165908610181491018921032213598014030769002) := rfl

/-- Exact entry of the unit lower factor at row `(7, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL14_11 : candidateL (7, 0) (5, 1) = (-87592428982236100910816105911661578920992034718840100596026569541508275625015412348903833314815076155981078801681984825 / 411941286208348538046695074670140987837403618386939653152992336241745974545068893964162496173838053232418600312437981249) := rfl

/-- Exact entry of the unit lower factor at row `(7, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL14_12 : candidateL (7, 0) (6, 0) = (-59306443662564365109629510635307948190096413554053311874959635262694668709809643402721525168318917006523445147676358065525911852 / 62849586603047430046631811484306219122340339198005050930106513447616131917017884430203565909797713605825537043122385097215045321) := rfl

/-- Exact entry of the unit lower factor at row `(7, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL14_13 : candidateL (7, 0) (6, 1) = (-4417372894082680448561813422994465662164948344813856477869246075496794085451500805405691903486132909288733026427373793412074019624069799 / 4048137730750647501774113107719835378908802821548466322356225276370714952416212789415750312988485626345107892506666199057340850456167102) := rfl

/-- Exact entry of the unit lower factor at row `(7, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL14_14 : candidateL (7, 0) (7, 0) = 1 := rfl

/-- Exact entry of the unit lower factor at row `(7, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL14_15 : candidateL (7, 0) (7, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(7, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL14_16 : candidateL (7, 0) (8, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(7, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL14_17 : candidateL (7, 0) (8, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(7, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL15_0 : candidateL (7, 1) (0, 0) = (1393688991 / 83114488000) := rfl

/-- Exact entry of the unit lower factor at row `(7, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL15_1 : candidateL (7, 1) (0, 1) = (696368825102362963 / 52086636826404017500) := rfl

/-- Exact entry of the unit lower factor at row `(7, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL15_2 : candidateL (7, 1) (1, 0) = (-68761824272552750153966867 / 88677604303712592545808057775) := rfl

/-- Exact entry of the unit lower factor at row `(7, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL15_3 : candidateL (7, 1) (1, 1) = (-2344988429550915178839776708742040132954 / 161908872606205915739027585494259720307339) := rfl

/-- Exact entry of the unit lower factor at row `(7, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL15_4 : candidateL (7, 1) (2, 0) = (98658931492208003065112876819542600955325611964019 / 1557327463677117336753817628160057647098032927934875) := rfl

/-- Exact entry of the unit lower factor at row `(7, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL15_5 : candidateL (7, 1) (2, 1) = (1928109934078464608802296545090367588535952782733521556912063 / 16123239573261045820556903196220286178743669928827767560176332) := rfl

/-- Exact entry of the unit lower factor at row `(7, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL15_6 : candidateL (7, 1) (3, 0) = (-6868936931645894533854770003180689985701872545034659298495793728351481 / 50246223023287403958342535442654482893016298620464833406015055421259675) := rfl

/-- Exact entry of the unit lower factor at row `(7, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL15_7 : candidateL (7, 1) (3, 1) = (-4237276499162929026837798655467126398562630915902971023974438860647753714828987 / 234574084067607695989890326856716101362810083421670199076563118449820432548682398) := rfl

/-- Exact entry of the unit lower factor at row `(7, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL15_8 : candidateL (7, 1) (4, 0) = (-1166668361835506739441456356304117618003140364166343951150697093010617947211972194223860402 / 5779536324191356562044367250692666978443604075663309843986959630962960866037250474909909575) := rfl

/-- Exact entry of the unit lower factor at row `(7, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL15_9 : candidateL (7, 1) (4, 1) = (14937126110064562880555796428109752786226808239567517320719460763817170807977517127670429767719846276 / 41784562926321355572288301401660066800020311801591596942831546195176255781532466438804368682287427719) := rfl

/-- Exact entry of the unit lower factor at row `(7, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL15_10 : candidateL (7, 1) (5, 0) = (754330779672939423320583181576569829045819240709195492055111640596245847147730402518762385818992682014300681 / 2285000126894271763193926892045894639192491138411072673982508929906082954305090745509460516106799007015384501) := rfl

/-- Exact entry of the unit lower factor at row `(7, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL15_11 : candidateL (7, 1) (5, 1) = (-235750742371473808362044116379541249538056423422456148077641750144089989250561347525225414367937133643479229060693717860 / 411941286208348538046695074670140987837403618386939653152992336241745974545068893964162496173838053232418600312437981249) := rfl

/-- Exact entry of the unit lower factor at row `(7, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL15_12 : candidateL (7, 1) (6, 0) = (-404003574820317171046777923872765065131597710709317161678557285938339435195459831565948118173271727797300815725683360226075275039 / 1571239665076185751165795287107655478058508479950126273252662836190403297925447110755089147744942840145638426078059627430376133025) := rfl

/-- Exact entry of the unit lower factor at row `(7, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL15_13 : candidateL (7, 1) (6, 1) = (-100056292549479920200436967885500680432938085107017262655587230305666075207795373781570781031028324303596028637647674321134192757737851294 / 111323787595642806298788110462295472919992077592582823864796195100194661191445851708933133607183354724490467043933320474076873387544595305) := rfl

/-- Exact entry of the unit lower factor at row `(7, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL15_14 : candidateL (7, 1) (7, 0) = (8899600900283888170680262933322492573744681338025685460513991793432101455786862812865527915659750869761606837948818142642387162323254163251434138 / 48256557561834001284657860035282469976607384497402614729189769237536706802322282623025661301729285158174616640683659056211372495696949102033981295) := rfl

/-- Exact entry of the unit lower factor at row `(7, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL15_15 : candidateL (7, 1) (7, 1) = 1 := rfl

/-- Exact entry of the unit lower factor at row `(7, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL15_16 : candidateL (7, 1) (8, 0) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(7, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL15_17 : candidateL (7, 1) (8, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(8, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL16_0 : candidateL (8, 0) (0, 0) = (-3456667 / 415572440) := rfl

/-- Exact entry of the unit lower factor at row `(8, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL16_1 : candidateL (8, 0) (0, 1) = (-4945240835422062 / 520866368264040175) := rfl

/-- Exact entry of the unit lower factor at row `(8, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL16_2 : candidateL (8, 0) (1, 0) = (-36427383175263860463805568 / 3547104172148503701832322311) := rfl

/-- Exact entry of the unit lower factor at row `(8, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL16_3 : candidateL (8, 0) (1, 1) = (-1918777044569670889678894915028174726300 / 53969624202068638579675861831419906769113) := rfl

/-- Exact entry of the unit lower factor at row `(8, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL16_4 : candidateL (8, 0) (2, 0) = (642657428201714977579324310469649158715699362488 / 20764366182361564490050901708800768627973772372465) := rfl

/-- Exact entry of the unit lower factor at row `(8, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL16_5 : candidateL (8, 0) (2, 1) = (-144768728996776590588468899927838328711589678949692596196700 / 4030809893315261455139225799055071544685917482206941890044083) := rfl

/-- Exact entry of the unit lower factor at row `(8, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL16_6 : candidateL (8, 0) (3, 0) = (-228943950077659063917295154956253086326491055685977877631839375348780 / 6029546762794488475001104253118537947161955834455780008721806650551161) := rfl

/-- Exact entry of the unit lower factor at row `(8, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL16_7 : candidateL (8, 0) (3, 1) = (-79494844288566499660233853989656161461611048575875492728629803547209434509763875 / 234574084067607695989890326856716101362810083421670199076563118449820432548682398) := rfl

/-- Exact entry of the unit lower factor at row `(8, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL16_8 : candidateL (8, 0) (4, 0) = (29478921105040038997759902106095595109826480341861513591062645976115671023599658561926746 / 231181452967654262481774690027706679137744163026532393759478385238518434641490018996396383) := rfl

/-- Exact entry of the unit lower factor at row `(8, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL16_9 : candidateL (8, 0) (4, 1) = (-2950808497206439491824634818381422043205594129619935418978624453876596433571681221904241821382649900 / 13928187642107118524096100467220022266673437267197198980943848731725418593844155479601456227429142573) := rfl

/-- Exact entry of the unit lower factor at row `(8, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL16_10 : candidateL (8, 0) (5, 0) = (1503171013295708968900161622088132055743910523624431817348758540436056637385407171089224139900400947216366579 / 4570000253788543526387853784091789278384982276822145347965017859812165908610181491018921032213598014030769002) := rfl

/-- Exact entry of the unit lower factor at row `(8, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL16_11 : candidateL (8, 0) (5, 1) = (396142383404920977131047069330484395426112553583854458651673352440451408966106807623949131272716674623772965532370993775 / 411941286208348538046695074670140987837403618386939653152992336241745974545068893964162496173838053232418600312437981249) := rfl

/-- Exact entry of the unit lower factor at row `(8, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL16_12 : candidateL (8, 0) (6, 0) = (-910843205721886010008674581716239964902114932648160798265724685004122735998305730200111707012623560131765162598659080867786472 / 62849586603047430046631811484306219122340339198005050930106513447616131917017884430203565909797713605825537043122385097215045321) := rfl

/-- Exact entry of the unit lower factor at row `(8, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL16_13 : candidateL (8, 0) (6, 1) = (22935495854217603208343606475570358951560071912866615090954161000607030249920014198326686676664426948424532904853393990097582153015158390 / 22264757519128561259757622092459094583998415518516564772959239020038932238289170341786626721436670944898093408786664094815374677508919061) := rfl

/-- Exact entry of the unit lower factor at row `(8, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL16_14 : candidateL (8, 0) (7, 0) = (-9243878902083052542325138501111344834054419580038869262588618957806729921630370581926350032954234329002405599692893761027087738930091449633157380 / 9651311512366800256931572007056493995321476899480522945837953847507341360464456524605132260345857031634923328136731811242274499139389820406796259) := rfl

/-- Exact entry of the unit lower factor at row `(8, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL16_15 : candidateL (8, 0) (7, 1) = (-54667443646587025106831205455676684132367430862708862117608068875293597278059916211509051969045667722360824522771943897421065242596507068673912871920030950 / 992575855445609763439941946043102542354489763422223322108524139853949649790268234082077493299512836438354349154532868994111495812777560651773817529450780969) := rfl

/-- Exact entry of the unit lower factor at row `(8, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL16_16 : candidateL (8, 0) (8, 0) = 1 := rfl

/-- Exact entry of the unit lower factor at row `(8, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL16_17 : candidateL (8, 0) (8, 1) = 0 := rfl

/-- Exact entry of the unit lower factor at row `(8, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL17_0 : candidateL (8, 1) (0, 0) = (29548087 / 10389311000) := rfl

/-- Exact entry of the unit lower factor at row `(8, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL17_1 : candidateL (8, 1) (0, 1) = (-12251530271756146 / 1001666092815461875) := rfl

/-- Exact entry of the unit lower factor at row `(8, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL17_2 : candidateL (8, 1) (1, 0) = (1089108552651289361561863128 / 88677604303712592545808057775) := rfl

/-- Exact entry of the unit lower factor at row `(8, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL17_3 : candidateL (8, 1) (1, 1) = (-445222234082320677689983411128375766904 / 161908872606205915739027585494259720307339) := rfl

/-- Exact entry of the unit lower factor at row `(8, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL17_4 : candidateL (8, 1) (2, 0) = (32133132203109448785527964877541983735628923980947 / 1557327463677117336753817628160057647098032927934875) := rfl

/-- Exact entry of the unit lower factor at row `(8, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL17_5 : candidateL (8, 1) (2, 1) = (-3144345885420431949704745290503708595847861696599717820495737 / 32246479146522091641113806392440572357487339857655535120352664) := rfl

/-- Exact entry of the unit lower factor at row `(8, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL17_6 : candidateL (8, 1) (3, 0) = (1695564445055880612158150124180873274022338851306716272086173082225217 / 20098489209314961583337014177061793157206519448185933362406022168503870) := rfl

/-- Exact entry of the unit lower factor at row `(8, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL17_7 : candidateL (8, 1) (3, 1) = (-1863688769964824155891448132765643209011703090205099291225112299034508925581745 / 469148168135215391979780653713432202725620166843340398153126236899640865097364796) := rfl

/-- Exact entry of the unit lower factor at row `(8, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL17_8 : candidateL (8, 1) (4, 0) = (-17524448054711688832450784310772465064077534442272803753696244168355385296079365711651437 / 5779536324191356562044367250692666978443604075663309843986959630962960866037250474909909575) := rfl

/-- Exact entry of the unit lower factor at row `(8, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL17_9 : candidateL (8, 1) (4, 1) = (-1704586931426611938731812200889291172973790349641063805228641543772196041873744986273967333965222243 / 13928187642107118524096100467220022266673437267197198980943848731725418593844155479601456227429142573) := rfl

/-- Exact entry of the unit lower factor at row `(8, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL17_10 : candidateL (8, 1) (5, 0) = (-18970547683548608952499015305037875318034050939357286628165068843459453321020003272516224588934653909542695463 / 114250006344713588159696344602294731959624556920553633699125446495304147715254537275473025805339950350769225050) := rfl

/-- Exact entry of the unit lower factor at row `(8, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL17_11 : candidateL (8, 1) (5, 1) = (81843603751419059130624158192399164741280265641207650267591137499509254725457794780311733680220395435648050201736033903 / 411941286208348538046695074670140987837403618386939653152992336241745974545068893964162496173838053232418600312437981249) := rfl

/-- Exact entry of the unit lower factor at row `(8, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL17_12 : candidateL (8, 1) (6, 0) = (266242741111499397029408854195491398863027418702526753602743879083506385470177371313814550755468665470805354903074339814320846234 / 1571239665076185751165795287107655478058508479950126273252662836190403297925447110755089147744942840145638426078059627430376133025) := rfl

/-- Exact entry of the unit lower factor at row `(8, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL17_13 : candidateL (8, 1) (6, 1) = (6088078249510219891209136969549309348491125987696455756416974680382460751580408346076569733196865205023860019612943648611156607952251897 / 222647575191285612597576220924590945839984155185165647729592390200389322382891703417866267214366709448980934087866640948153746775089190610) := rfl

/-- Exact entry of the unit lower factor at row `(8, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL17_14 : candidateL (8, 1) (7, 0) = (-4285955702778684768632039874626349359237586031528365074454278451209001379745800282620525959948078309622655258286891936803530536332672667454404407 / 48256557561834001284657860035282469976607384497402614729189769237536706802322282623025661301729285158174616640683659056211372495696949102033981295) := rfl

/-- Exact entry of the unit lower factor at row `(8, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL17_15 : candidateL (8, 1) (7, 1) = (-785279490928873389340093668970480755589752767101622982391845307150330671991605447995609680127961190072336482134311487698324737811716329685673173945262156264 / 992575855445609763439941946043102542354489763422223322108524139853949649790268234082077493299512836438354349154532868994111495812777560651773817529450780969) := rfl

/-- Exact entry of the unit lower factor at row `(8, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL17_16 : candidateL (8, 1) (8, 0) = (-1258512455871938070211079920811747009303490964453255194177870675219759463860232358813552554389845769819180616837398381356334042615978540396936038239779834338888997 / 2903008357026872055442113178656486320544593525951327904131592501659097445016136051934239245120671967414494233024321823952290853137604878034117572305548798157536020) := rfl

/-- Exact entry of the unit lower factor at row `(8, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL17_17 : candidateL (8, 1) (8, 1) = 1 := rfl

/-- Exact rational pivot at coordinate `(0, 0)`. -/
@[simp] theorem lookupD0 : candidateD (0, 0) = (10389311 / 62500000) := rfl

/-- Exact rational pivot at coordinate `(0, 1)`. -/
@[simp] theorem lookupD1 : candidateD (0, 1) = (20834654730561607 / 166228976000000000) := rfl

/-- Exact rational pivot at coordinate `(1, 0)`. -/
@[simp] theorem lookupD2 : candidateD (1, 0) = (3547104172148503701832322311 / 32053314970094780000000000000) := rfl

/-- Exact rational pivot at coordinate `(1, 1)`. -/
@[simp] theorem lookupD3 : candidateD (1, 1) = (161908872606205915739027585494259720307339 / 5764044279741318515477523755375000000000000) := rfl

/-- Exact rational pivot at coordinate `(2, 0)`. -/
@[simp] theorem lookupD4 : candidateD (2, 0) = (4152873236472312898010180341760153725594754474493 / 71959498936091518106234482441893209025484000000000) := rfl

/-- Exact rational pivot at coordinate `(2, 1)`. -/
@[simp] theorem lookupD5 : candidateD (2, 1) = (4030809893315261455139225799055071544685917482206941890044083 / 291998899439459500641340805280010808830881173987789062500000000) := rfl

/-- Exact rational pivot at coordinate `(3, 0)`. -/
@[simp] theorem lookupD6 : candidateD (3, 0) = (6029546762794488475001104253118537947161955834455780008721806650551161 / 161232395732610458205569031962202861787436699288277675601763320000000000) := rfl

/-- Exact rational pivot at coordinate `(3, 1)`. -/
@[simp] theorem lookupD7 : candidateD (3, 1) = (117287042033803847994945163428358050681405041710835099538281559224910216274341199 / 18842333633732776484378450790995431084881111982674312527255645782972378125000000000) := rfl

/-- Exact rational pivot at coordinate `(4, 0)`. -/
@[simp] theorem lookupD8 : candidateD (4, 0) = (231181452967654262481774690027706679137744163026532393759478385238518434641490018996396383 / 9382963362704307839595613074268644054512403336866807963062524737992817301947295920000000000) := rfl

/-- Exact rational pivot at coordinate `(4, 1)`. -/
@[simp] theorem lookupD9 : candidateD (4, 1) = (41784562926321355572288301401660066800020311801591596942831546195176255781532466438804368682287427719 / 11559072648382713124088734501385333956887208151326619687973919261925921732074500949819819150000000000000) := rfl

/-- Exact rational pivot at coordinate `(5, 0)`. -/
@[simp] theorem lookupD10 : candidateD (5, 0) = (2285000126894271763193926892045894639192491138411072673982508929906082954305090745509460516106799007015384501 / 139281876421071185240961004672200222666734372671971989809438487317254185938441554796014562274291425730000000000) := rfl

/-- Exact rational pivot at coordinate `(5, 1)`. -/
@[simp] theorem lookupD11 : candidateD (5, 1) = (411941286208348538046695074670140987837403618386939653152992336241745974545068893964162496173838053232418600312437981249 / 171375009517070382239544516903442097939436835380830450548688169742956221572881805913209538708009925526153837575000000000000) := rfl

/-- Exact rational pivot at coordinate `(6, 0)`. -/
@[simp] theorem lookupD12 : candidateD (6, 0) = (62849586603047430046631811484306219122340339198005050930106513447616131917017884430203565909797713605825537043122385097215045321 / 8238825724166970760933901493402819756748072367738793063059846724834919490901377879283249923476761064648372006248759624980000000000) := rfl

/-- Exact rational pivot at coordinate `(6, 1)`. -/
@[simp] theorem lookupD13 : candidateD (6, 1) = (22264757519128561259757622092459094583998415518516564772959239020038932238289170341786626721436670944898093408786664094815374677508919061 / 15712396650761857511657952871076554780585084799501262732526628361904032979254471107550891477449428401456384260780596274303761330250000000000) := rfl

/-- Exact rational pivot at coordinate `(7, 0)`. -/
@[simp] theorem lookupD14 : candidateD (7, 0) = (9651311512366800256931572007056493995321476899480522945837953847507341360464456524605132260345857031634923328136731811242274499139389820406796259 / 2024068865375323750887056553859917689454401410774233161178112638185357476208106394707875156494242813172553946253333099528670425228083551000000000000) := rfl

/-- Exact rational pivot at coordinate `(7, 1)`. -/
@[simp] theorem lookupD15 : candidateD (7, 1) = (992575855445609763439941946043102542354489763422223322108524139853949649790268234082077493299512836438354349154532868994111495812777560651773817529450780969 / 1327055332950435035328091150970267924356703073678571905052718654032259437063862772133205685797555341849801957618800624045812743631666100305934485612500000000000) := rfl

/-- Exact rational pivot at coordinate `(8, 0)`. -/
@[simp] theorem lookupD16 : candidateD (8, 0) = (435451253554030808316316976798472948081689028892699185619738875248864616752420407790135886768100795112174134953648273592843627970640731705117635845832319723630403 / 4962879277228048817199709730215512711772448817111116610542620699269748248951341170410387466497564182191771745772664344970557479063887803258869087647253904845000000000) := rfl

/-- Exact rational pivot at coordinate `(8, 1)`. -/
@[simp] theorem lookupD17 : candidateD (8, 1) = (62909971537670058930280171646320906653355460079328984665983663585859345998094091601703417452855001209797811919497309302473355056401546765681868709091226206500354618373357 / 1451504178513436027721056589328243160272296762975663952065796250829548722508068025967119622560335983707247116512160911976145426568802439017058786152774399078768010000000000000) := rfl

/-- The constructor with value `0` and a proof of `0 < 1` equals the numeral `0` in `Fin 1`. -/
@[simp] theorem finMk1_0 (h : 0 < 1) : (⟨0, h⟩ : Fin 1) = 0 := rfl

/-- The successor of `0` in `Fin 1` equals the numeral `1` in `Fin 2`. -/
@[simp] theorem finSucc1_0 : Fin.succ (0 : Fin 1) = (1 : Fin 2) := rfl

/-- The constructor with value `0` and a proof of `0 < 2` equals the numeral `0` in `Fin 2`. -/
@[simp] theorem finMk2_0 (h : 0 < 2) : (⟨0, h⟩ : Fin 2) = 0 := rfl

/-- The successor of `0` in `Fin 2` equals the numeral `1` in `Fin 3`. -/
@[simp] theorem finSucc2_0 : Fin.succ (0 : Fin 2) = (1 : Fin 3) := rfl

/-- The constructor with value `1` and a proof of `1 < 2` equals the numeral `1` in `Fin 2`. -/
@[simp] theorem finMk2_1 (h : 1 < 2) : (⟨1, h⟩ : Fin 2) = 1 := rfl

/-- The successor of `1` in `Fin 2` equals the numeral `2` in `Fin 3`. -/
@[simp] theorem finSucc2_1 : Fin.succ (1 : Fin 2) = (2 : Fin 3) := rfl

/-- The constructor with value `0` and a proof of `0 < 3` equals the numeral `0` in `Fin 3`. -/
@[simp] theorem finMk3_0 (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl

/-- The successor of `0` in `Fin 3` equals the numeral `1` in `Fin 4`. -/
@[simp] theorem finSucc3_0 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl

/-- The constructor with value `1` and a proof of `1 < 3` equals the numeral `1` in `Fin 3`. -/
@[simp] theorem finMk3_1 (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl

/-- The successor of `1` in `Fin 3` equals the numeral `2` in `Fin 4`. -/
@[simp] theorem finSucc3_1 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := rfl

/-- The constructor with value `2` and a proof of `2 < 3` equals the numeral `2` in `Fin 3`. -/
@[simp] theorem finMk3_2 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl

/-- The successor of `2` in `Fin 3` equals the numeral `3` in `Fin 4`. -/
@[simp] theorem finSucc3_2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl

/-- The constructor with value `0` and a proof of `0 < 4` equals the numeral `0` in `Fin 4`. -/
@[simp] theorem finMk4_0 (h : 0 < 4) : (⟨0, h⟩ : Fin 4) = 0 := rfl

/-- The successor of `0` in `Fin 4` equals the numeral `1` in `Fin 5`. -/
@[simp] theorem finSucc4_0 : Fin.succ (0 : Fin 4) = (1 : Fin 5) := rfl

/-- The constructor with value `1` and a proof of `1 < 4` equals the numeral `1` in `Fin 4`. -/
@[simp] theorem finMk4_1 (h : 1 < 4) : (⟨1, h⟩ : Fin 4) = 1 := rfl

/-- The successor of `1` in `Fin 4` equals the numeral `2` in `Fin 5`. -/
@[simp] theorem finSucc4_1 : Fin.succ (1 : Fin 4) = (2 : Fin 5) := rfl

/-- The constructor with value `2` and a proof of `2 < 4` equals the numeral `2` in `Fin 4`. -/
@[simp] theorem finMk4_2 (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl

/-- The successor of `2` in `Fin 4` equals the numeral `3` in `Fin 5`. -/
@[simp] theorem finSucc4_2 : Fin.succ (2 : Fin 4) = (3 : Fin 5) := rfl

/-- The constructor with value `3` and a proof of `3 < 4` equals the numeral `3` in `Fin 4`. -/
@[simp] theorem finMk4_3 (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl

/-- The successor of `3` in `Fin 4` equals the numeral `4` in `Fin 5`. -/
@[simp] theorem finSucc4_3 : Fin.succ (3 : Fin 4) = (4 : Fin 5) := rfl

/-- The constructor with value `0` and a proof of `0 < 5` equals the numeral `0` in `Fin 5`. -/
@[simp] theorem finMk5_0 (h : 0 < 5) : (⟨0, h⟩ : Fin 5) = 0 := rfl

/-- The successor of `0` in `Fin 5` equals the numeral `1` in `Fin 6`. -/
@[simp] theorem finSucc5_0 : Fin.succ (0 : Fin 5) = (1 : Fin 6) := rfl

/-- The constructor with value `1` and a proof of `1 < 5` equals the numeral `1` in `Fin 5`. -/
@[simp] theorem finMk5_1 (h : 1 < 5) : (⟨1, h⟩ : Fin 5) = 1 := rfl

/-- The successor of `1` in `Fin 5` equals the numeral `2` in `Fin 6`. -/
@[simp] theorem finSucc5_1 : Fin.succ (1 : Fin 5) = (2 : Fin 6) := rfl

/-- The constructor with value `2` and a proof of `2 < 5` equals the numeral `2` in `Fin 5`. -/
@[simp] theorem finMk5_2 (h : 2 < 5) : (⟨2, h⟩ : Fin 5) = 2 := rfl

/-- The successor of `2` in `Fin 5` equals the numeral `3` in `Fin 6`. -/
@[simp] theorem finSucc5_2 : Fin.succ (2 : Fin 5) = (3 : Fin 6) := rfl

/-- The constructor with value `3` and a proof of `3 < 5` equals the numeral `3` in `Fin 5`. -/
@[simp] theorem finMk5_3 (h : 3 < 5) : (⟨3, h⟩ : Fin 5) = 3 := rfl

/-- The successor of `3` in `Fin 5` equals the numeral `4` in `Fin 6`. -/
@[simp] theorem finSucc5_3 : Fin.succ (3 : Fin 5) = (4 : Fin 6) := rfl

/-- The constructor with value `4` and a proof of `4 < 5` equals the numeral `4` in `Fin 5`. -/
@[simp] theorem finMk5_4 (h : 4 < 5) : (⟨4, h⟩ : Fin 5) = 4 := rfl

/-- The successor of `4` in `Fin 5` equals the numeral `5` in `Fin 6`. -/
@[simp] theorem finSucc5_4 : Fin.succ (4 : Fin 5) = (5 : Fin 6) := rfl

/-- The constructor with value `0` and a proof of `0 < 6` equals the numeral `0` in `Fin 6`. -/
@[simp] theorem finMk6_0 (h : 0 < 6) : (⟨0, h⟩ : Fin 6) = 0 := rfl

/-- The successor of `0` in `Fin 6` equals the numeral `1` in `Fin 7`. -/
@[simp] theorem finSucc6_0 : Fin.succ (0 : Fin 6) = (1 : Fin 7) := rfl

/-- The constructor with value `1` and a proof of `1 < 6` equals the numeral `1` in `Fin 6`. -/
@[simp] theorem finMk6_1 (h : 1 < 6) : (⟨1, h⟩ : Fin 6) = 1 := rfl

/-- The successor of `1` in `Fin 6` equals the numeral `2` in `Fin 7`. -/
@[simp] theorem finSucc6_1 : Fin.succ (1 : Fin 6) = (2 : Fin 7) := rfl

/-- The constructor with value `2` and a proof of `2 < 6` equals the numeral `2` in `Fin 6`. -/
@[simp] theorem finMk6_2 (h : 2 < 6) : (⟨2, h⟩ : Fin 6) = 2 := rfl

/-- The successor of `2` in `Fin 6` equals the numeral `3` in `Fin 7`. -/
@[simp] theorem finSucc6_2 : Fin.succ (2 : Fin 6) = (3 : Fin 7) := rfl

/-- The constructor with value `3` and a proof of `3 < 6` equals the numeral `3` in `Fin 6`. -/
@[simp] theorem finMk6_3 (h : 3 < 6) : (⟨3, h⟩ : Fin 6) = 3 := rfl

/-- The successor of `3` in `Fin 6` equals the numeral `4` in `Fin 7`. -/
@[simp] theorem finSucc6_3 : Fin.succ (3 : Fin 6) = (4 : Fin 7) := rfl

/-- The constructor with value `4` and a proof of `4 < 6` equals the numeral `4` in `Fin 6`. -/
@[simp] theorem finMk6_4 (h : 4 < 6) : (⟨4, h⟩ : Fin 6) = 4 := rfl

/-- The successor of `4` in `Fin 6` equals the numeral `5` in `Fin 7`. -/
@[simp] theorem finSucc6_4 : Fin.succ (4 : Fin 6) = (5 : Fin 7) := rfl

/-- The constructor with value `5` and a proof of `5 < 6` equals the numeral `5` in `Fin 6`. -/
@[simp] theorem finMk6_5 (h : 5 < 6) : (⟨5, h⟩ : Fin 6) = 5 := rfl

/-- The successor of `5` in `Fin 6` equals the numeral `6` in `Fin 7`. -/
@[simp] theorem finSucc6_5 : Fin.succ (5 : Fin 6) = (6 : Fin 7) := rfl

/-- The constructor with value `0` and a proof of `0 < 7` equals the numeral `0` in `Fin 7`. -/
@[simp] theorem finMk7_0 (h : 0 < 7) : (⟨0, h⟩ : Fin 7) = 0 := rfl

/-- The successor of `0` in `Fin 7` equals the numeral `1` in `Fin 8`. -/
@[simp] theorem finSucc7_0 : Fin.succ (0 : Fin 7) = (1 : Fin 8) := rfl

/-- The constructor with value `1` and a proof of `1 < 7` equals the numeral `1` in `Fin 7`. -/
@[simp] theorem finMk7_1 (h : 1 < 7) : (⟨1, h⟩ : Fin 7) = 1 := rfl

/-- The successor of `1` in `Fin 7` equals the numeral `2` in `Fin 8`. -/
@[simp] theorem finSucc7_1 : Fin.succ (1 : Fin 7) = (2 : Fin 8) := rfl

/-- The constructor with value `2` and a proof of `2 < 7` equals the numeral `2` in `Fin 7`. -/
@[simp] theorem finMk7_2 (h : 2 < 7) : (⟨2, h⟩ : Fin 7) = 2 := rfl

/-- The successor of `2` in `Fin 7` equals the numeral `3` in `Fin 8`. -/
@[simp] theorem finSucc7_2 : Fin.succ (2 : Fin 7) = (3 : Fin 8) := rfl

/-- The constructor with value `3` and a proof of `3 < 7` equals the numeral `3` in `Fin 7`. -/
@[simp] theorem finMk7_3 (h : 3 < 7) : (⟨3, h⟩ : Fin 7) = 3 := rfl

/-- The successor of `3` in `Fin 7` equals the numeral `4` in `Fin 8`. -/
@[simp] theorem finSucc7_3 : Fin.succ (3 : Fin 7) = (4 : Fin 8) := rfl

/-- The constructor with value `4` and a proof of `4 < 7` equals the numeral `4` in `Fin 7`. -/
@[simp] theorem finMk7_4 (h : 4 < 7) : (⟨4, h⟩ : Fin 7) = 4 := rfl

/-- The successor of `4` in `Fin 7` equals the numeral `5` in `Fin 8`. -/
@[simp] theorem finSucc7_4 : Fin.succ (4 : Fin 7) = (5 : Fin 8) := rfl

/-- The constructor with value `5` and a proof of `5 < 7` equals the numeral `5` in `Fin 7`. -/
@[simp] theorem finMk7_5 (h : 5 < 7) : (⟨5, h⟩ : Fin 7) = 5 := rfl

/-- The successor of `5` in `Fin 7` equals the numeral `6` in `Fin 8`. -/
@[simp] theorem finSucc7_5 : Fin.succ (5 : Fin 7) = (6 : Fin 8) := rfl

/-- The constructor with value `6` and a proof of `6 < 7` equals the numeral `6` in `Fin 7`. -/
@[simp] theorem finMk7_6 (h : 6 < 7) : (⟨6, h⟩ : Fin 7) = 6 := rfl

/-- The successor of `6` in `Fin 7` equals the numeral `7` in `Fin 8`. -/
@[simp] theorem finSucc7_6 : Fin.succ (6 : Fin 7) = (7 : Fin 8) := rfl

/-- The constructor with value `0` and a proof of `0 < 8` equals the numeral `0` in `Fin 8`. -/
@[simp] theorem finMk8_0 (h : 0 < 8) : (⟨0, h⟩ : Fin 8) = 0 := rfl

/-- The successor of `0` in `Fin 8` equals the numeral `1` in `Fin 9`. -/
@[simp] theorem finSucc8_0 : Fin.succ (0 : Fin 8) = (1 : Fin 9) := rfl

/-- The constructor with value `1` and a proof of `1 < 8` equals the numeral `1` in `Fin 8`. -/
@[simp] theorem finMk8_1 (h : 1 < 8) : (⟨1, h⟩ : Fin 8) = 1 := rfl

/-- The successor of `1` in `Fin 8` equals the numeral `2` in `Fin 9`. -/
@[simp] theorem finSucc8_1 : Fin.succ (1 : Fin 8) = (2 : Fin 9) := rfl

/-- The constructor with value `2` and a proof of `2 < 8` equals the numeral `2` in `Fin 8`. -/
@[simp] theorem finMk8_2 (h : 2 < 8) : (⟨2, h⟩ : Fin 8) = 2 := rfl

/-- The successor of `2` in `Fin 8` equals the numeral `3` in `Fin 9`. -/
@[simp] theorem finSucc8_2 : Fin.succ (2 : Fin 8) = (3 : Fin 9) := rfl

/-- The constructor with value `3` and a proof of `3 < 8` equals the numeral `3` in `Fin 8`. -/
@[simp] theorem finMk8_3 (h : 3 < 8) : (⟨3, h⟩ : Fin 8) = 3 := rfl

/-- The successor of `3` in `Fin 8` equals the numeral `4` in `Fin 9`. -/
@[simp] theorem finSucc8_3 : Fin.succ (3 : Fin 8) = (4 : Fin 9) := rfl

/-- The constructor with value `4` and a proof of `4 < 8` equals the numeral `4` in `Fin 8`. -/
@[simp] theorem finMk8_4 (h : 4 < 8) : (⟨4, h⟩ : Fin 8) = 4 := rfl

/-- The successor of `4` in `Fin 8` equals the numeral `5` in `Fin 9`. -/
@[simp] theorem finSucc8_4 : Fin.succ (4 : Fin 8) = (5 : Fin 9) := rfl

/-- The constructor with value `5` and a proof of `5 < 8` equals the numeral `5` in `Fin 8`. -/
@[simp] theorem finMk8_5 (h : 5 < 8) : (⟨5, h⟩ : Fin 8) = 5 := rfl

/-- The successor of `5` in `Fin 8` equals the numeral `6` in `Fin 9`. -/
@[simp] theorem finSucc8_5 : Fin.succ (5 : Fin 8) = (6 : Fin 9) := rfl

/-- The constructor with value `6` and a proof of `6 < 8` equals the numeral `6` in `Fin 8`. -/
@[simp] theorem finMk8_6 (h : 6 < 8) : (⟨6, h⟩ : Fin 8) = 6 := rfl

/-- The successor of `6` in `Fin 8` equals the numeral `7` in `Fin 9`. -/
@[simp] theorem finSucc8_6 : Fin.succ (6 : Fin 8) = (7 : Fin 9) := rfl

/-- The constructor with value `7` and a proof of `7 < 8` equals the numeral `7` in `Fin 8`. -/
@[simp] theorem finMk8_7 (h : 7 < 8) : (⟨7, h⟩ : Fin 8) = 7 := rfl

/-- The successor of `7` in `Fin 8` equals the numeral `8` in `Fin 9`. -/
@[simp] theorem finSucc8_7 : Fin.succ (7 : Fin 8) = (8 : Fin 9) := rfl

/-- The constructor with value `0` and a proof of `0 < 9` equals the numeral `0` in `Fin 9`. -/
@[simp] theorem finMk9_0 (h : 0 < 9) : (⟨0, h⟩ : Fin 9) = 0 := rfl

/-- The constructor with value `1` and a proof of `1 < 9` equals the numeral `1` in `Fin 9`. -/
@[simp] theorem finMk9_1 (h : 1 < 9) : (⟨1, h⟩ : Fin 9) = 1 := rfl

/-- The constructor with value `2` and a proof of `2 < 9` equals the numeral `2` in `Fin 9`. -/
@[simp] theorem finMk9_2 (h : 2 < 9) : (⟨2, h⟩ : Fin 9) = 2 := rfl

/-- The constructor with value `3` and a proof of `3 < 9` equals the numeral `3` in `Fin 9`. -/
@[simp] theorem finMk9_3 (h : 3 < 9) : (⟨3, h⟩ : Fin 9) = 3 := rfl

/-- The constructor with value `4` and a proof of `4 < 9` equals the numeral `4` in `Fin 9`. -/
@[simp] theorem finMk9_4 (h : 4 < 9) : (⟨4, h⟩ : Fin 9) = 4 := rfl

/-- The constructor with value `5` and a proof of `5 < 9` equals the numeral `5` in `Fin 9`. -/
@[simp] theorem finMk9_5 (h : 5 < 9) : (⟨5, h⟩ : Fin 9) = 5 := rfl

/-- The constructor with value `6` and a proof of `6 < 9` equals the numeral `6` in `Fin 9`. -/
@[simp] theorem finMk9_6 (h : 6 < 9) : (⟨6, h⟩ : Fin 9) = 6 := rfl

/-- The constructor with value `7` and a proof of `7 < 9` equals the numeral `7` in `Fin 9`. -/
@[simp] theorem finMk9_7 (h : 7 < 9) : (⟨7, h⟩ : Fin 9) = 7 := rfl

/-- The constructor with value `8` and a proof of `8 < 9` equals the numeral `8` in `Fin 9`. -/
@[simp] theorem finMk9_8 (h : 8 < 9) : (⟨8, h⟩ : Fin 9) = 8 := rfl

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.Descent

/-- Exact entry of the rational descent matrix `K` at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK0_0 : candidateK (0, 0) (0, 0) = (3982533 / 100000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK0_1 : candidateK (0, 0) (0, 1) = (3241839 / 100000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK0_2 : candidateK (0, 0) (1, 0) = (-1942941 / 50000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK0_3 : candidateK (0, 0) (1, 1) = (-1404877 / 50000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK0_4 : candidateK (0, 0) (2, 0) = (-4161301 / 100000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK0_5 : candidateK (0, 0) (2, 1) = (-386551 / 10000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK1_0 : candidateK (0, 1) (0, 0) = (3241839 / 100000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK1_1 : candidateK (0, 1) (0, 1) = (3810657 / 100000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK1_2 : candidateK (0, 1) (1, 0) = (-2391359 / 100000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK1_3 : candidateK (0, 1) (1, 1) = (-1851241 / 50000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK1_4 : candidateK (0, 1) (2, 0) = (-491513 / 10000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK1_5 : candidateK (0, 1) (2, 1) = (-4427 / 125000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK2_0 : candidateK (1, 0) (0, 0) = (-1942941 / 50000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK2_1 : candidateK (1, 0) (0, 1) = (-2391359 / 100000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK2_2 : candidateK (1, 0) (1, 0) = (5558923 / 100000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK2_3 : candidateK (1, 0) (1, 1) = (76013 / 4000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK2_4 : candidateK (1, 0) (2, 0) = (273729 / 50000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK2_5 : candidateK (1, 0) (2, 1) = (874281 / 25000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK3_0 : candidateK (1, 1) (0, 0) = (-1404877 / 50000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK3_1 : candidateK (1, 1) (0, 1) = (-1851241 / 50000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK3_2 : candidateK (1, 1) (1, 0) = (76013 / 4000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK3_3 : candidateK (1, 1) (1, 1) = (21571 / 500000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK3_4 : candidateK (1, 1) (2, 0) = (4611849 / 100000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK3_5 : candidateK (1, 1) (2, 1) = (1093091 / 50000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK4_0 : candidateK (2, 0) (0, 0) = (-4161301 / 100000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK4_1 : candidateK (2, 0) (0, 1) = (-491513 / 10000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK4_2 : candidateK (2, 0) (1, 0) = (273729 / 50000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK4_3 : candidateK (2, 0) (1, 1) = (4611849 / 100000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK4_4 : candidateK (2, 0) (2, 0) = (11338169 / 100000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK4_5 : candidateK (2, 0) (2, 1) = (4626251 / 100000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK5_0 : candidateK (2, 1) (0, 0) = (-386551 / 10000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK5_1 : candidateK (2, 1) (0, 1) = (-4427 / 125000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK5_2 : candidateK (2, 1) (1, 0) = (874281 / 25000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK5_3 : candidateK (2, 1) (1, 1) = (1093091 / 50000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK5_4 : candidateK (2, 1) (2, 0) = (4626251 / 100000000) := rfl

/-- Exact entry of the rational descent matrix `K` at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK5_5 : candidateK (2, 1) (2, 1) = (6671593 / 100000000) := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL0_0 : candidateL (0, 0) (0, 0) = 1 := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL0_1 : candidateL (0, 0) (0, 1) = 0 := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL0_2 : candidateL (0, 0) (1, 0) = 0 := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL0_3 : candidateL (0, 0) (1, 1) = 0 := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL0_4 : candidateL (0, 0) (2, 0) = 0 := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL0_5 : candidateL (0, 0) (2, 1) = 0 := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL1_0 : candidateL (0, 1) (0, 0) = (1080613 / 1327511) := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL1_1 : candidateL (0, 1) (0, 1) = 1 := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL1_2 : candidateL (0, 1) (1, 0) = 0 := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL1_3 : candidateL (0, 1) (1, 1) = 0 := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL1_4 : candidateL (0, 1) (2, 0) = 0 := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL1_5 : candidateL (0, 1) (2, 1) = 0 := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL2_0 : candidateL (1, 0) (0, 0) = (-1295294 / 1327511) := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL2_1 : candidateL (1, 0) (0, 1) = (1024579228217 / 1555515717420) := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL2_2 : candidateL (1, 0) (1, 0) = 1 := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL2_3 : candidateL (1, 0) (1, 1) = 0 := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL2_4 : candidateL (1, 0) (2, 0) = 0 := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL2_5 : candidateL (1, 0) (2, 1) = 0 := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL3_0 : candidateL (1, 1) (0, 0) = (-2809754 / 3982533) := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL3_1 : candidateL (1, 1) (0, 1) = (-93941444155 / 77775785871) := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL3_2 : candidateL (1, 1) (1, 0) = (141527149978958480 / 1958360045461650301) := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL3_3 : candidateL (1, 1) (1, 1) = 1 := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL3_4 : candidateL (1, 1) (2, 0) = 0 := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL3_5 : candidateL (1, 1) (2, 1) = 0 := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL4_0 : candidateL (2, 0) (0, 0) = (-4161301 / 3982533) := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL4_1 : candidateL (2, 0) (0, 1) = (-676044394639 / 518505239140) := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL4_2 : candidateL (2, 0) (1, 0) = (-3898976154335161821 / 1958360045461650301) := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL4_3 : candidateL (2, 0) (1, 1) = (17326649157141831981575 / 904493942631276149014996) := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL4_4 : candidateL (2, 0) (2, 0) = 1 := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL4_5 : candidateL (2, 0) (2, 1) = 0 := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL5_0 : candidateL (2, 1) (0, 0) = (-3865510 / 3982533) := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL5_1 : candidateL (2, 1) (0, 1) = (-52439259997 / 155551571742) := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL5_2 : candidateL (2, 1) (1, 0) = (-22377053694484130 / 1958360045461650301) := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL5_3 : candidateL (2, 1) (1, 1) = (-1493877740660299527370171 / 904493942631276149014996) := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL5_4 : candidateL (2, 1) (2, 0) = (1425239014621759655886088789 / 169672809748432952560313382) := rfl

/-- Exact entry of the candidate unit lower-triangular factor `L` at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL5_5 : candidateL (2, 1) (2, 1) = 1 := rfl

/-- Exact diagonal pivot `D` of the rational descent certificate at coordinate `(0, 0)`. -/
@[simp] theorem lookupD0 : candidateD (0, 0) = (3982533 / 100000000) := rfl

/-- Exact diagonal pivot `D` of the rational descent certificate at coordinate `(0, 1)`. -/
@[simp] theorem lookupD1 : candidateD (0, 1) = (77775785871 / 6637555000000) := rfl

/-- Exact diagonal pivot `D` of the rational descent certificate at coordinate `(1, 0)`. -/
@[simp] theorem lookupD2 : candidateD (1, 0) = (1958360045461650301 / 155551571742000000000) := rfl

/-- Exact diagonal pivot `D` of the rational descent certificate at coordinate `(1, 1)`. -/
@[simp] theorem lookupD3 : candidateD (1, 1) = (226123485657819037253749 / 36719250852405943143750000) := rfl

/-- Exact diagonal pivot `D` of the rational descent certificate at coordinate `(2, 0)`. -/
@[simp] theorem lookupD4 : candidateD (2, 0) = (84836404874216476280156691 / 1130617428289095186268745000000) := rfl

/-- Exact diagonal pivot `D` of the rational descent certificate at coordinate `(2, 1)`. -/
@[simp] theorem lookupD5 : candidateD (2, 1) = (9790856746765097002909144645901 / 1696728097484329525603133820000000) := rfl

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.Descent

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.Lower

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK0_0 : candidateK (0, 0) (0, 0) = (13838739 / 100000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK0_1 : candidateK (0, 0) (0, 1) = (-2716557 / 40000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK0_2 : candidateK (0, 0) (1, 0) = (-11865921 / 100000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK0_3 : candidateK (0, 0) (1, 1) = (6287061 / 400000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK0_4 : candidateK (0, 0) (2, 0) = (-2349743 / 200000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK0_5 : candidateK (0, 0) (2, 1) = (20877561 / 400000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK1_0 : candidateK (0, 1) (0, 0) = (-2716557 / 40000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK1_1 : candidateK (0, 1) (0, 1) = (2782123 / 20000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK1_2 : candidateK (0, 1) (1, 0) = (10785607 / 200000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK1_3 : candidateK (0, 1) (1, 1) = (-7469003 / 100000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK1_4 : candidateK (0, 1) (2, 0) = (563143 / 40000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK1_5 : candidateK (0, 1) (2, 1) = (-21955897 / 400000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK2_0 : candidateK (1, 0) (0, 0) = (-11865921 / 100000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK2_1 : candidateK (1, 0) (0, 1) = (10785607 / 200000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK2_2 : candidateK (1, 0) (1, 0) = (16675723 / 100000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK2_3 : candidateK (1, 0) (1, 1) = (8589 / 1000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK2_4 : candidateK (1, 0) (2, 0) = (-1214019 / 25000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK2_5 : candidateK (1, 0) (2, 1) = (-6251381 / 100000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK3_0 : candidateK (1, 1) (0, 0) = (6287061 / 400000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK3_1 : candidateK (1, 1) (0, 1) = (-7469003 / 100000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK3_2 : candidateK (1, 1) (1, 0) = (8589 / 1000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK3_3 : candidateK (1, 1) (1, 1) = (3811729 / 40000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK3_4 : candidateK (1, 1) (2, 0) = (-974097 / 40000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK3_5 : candidateK (1, 1) (2, 1) = (-4121533 / 200000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK4_0 : candidateK (2, 0) (0, 0) = (-2349743 / 200000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK4_1 : candidateK (2, 0) (0, 1) = (563143 / 40000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK4_2 : candidateK (2, 0) (1, 0) = (-1214019 / 25000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK4_3 : candidateK (2, 0) (1, 1) = (-974097 / 40000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK4_4 : candidateK (2, 0) (2, 0) = (235207 / 4000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK4_5 : candidateK (2, 0) (2, 1) = (205477 / 20000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK5_0 : candidateK (2, 1) (0, 0) = (20877561 / 400000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK5_1 : candidateK (2, 1) (0, 1) = (-21955897 / 400000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK5_2 : candidateK (2, 1) (1, 0) = (-6251381 / 100000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK5_3 : candidateK (2, 1) (1, 1) = (-4121533 / 200000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK5_4 : candidateK (2, 1) (2, 0) = (205477 / 20000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate matrix `K`
at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK5_5 : candidateK (2, 1) (2, 1) = (75489 / 1000000) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL0_0 : candidateL (0, 0) (0, 0) = 1 := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL0_1 : candidateL (0, 0) (0, 1) = 0 := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL0_2 : candidateL (0, 0) (1, 0) = 0 := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL0_3 : candidateL (0, 0) (1, 1) = 0 := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL0_4 : candidateL (0, 0) (2, 0) = 0 := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL0_5 : candidateL (0, 0) (2, 1) = 0 := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL1_0 : candidateL (0, 1) (0, 0) = (-4527595 / 9225826) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL1_1 : candidateL (0, 1) (0, 1) = 1 := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL1_2 : candidateL (0, 1) (1, 0) = 0 := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL1_3 : candidateL (0, 1) (1, 1) = 0 := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL1_4 : candidateL (0, 1) (2, 0) = 0 := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL1_5 : candidateL (0, 1) (2, 1) = 0 := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL2_0 : candidateL (1, 0) (0, 0) = (-3955307 / 4612913) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL2_1 : candidateL (1, 0) (0, 1) = (-7942035693608 / 195176477633905) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL2_2 : candidateL (1, 0) (1, 0) = 1 := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL2_3 : candidateL (1, 0) (1, 1) = 0 := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL2_4 : candidateL (1, 0) (2, 0) = 0 := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL2_5 : candidateL (1, 0) (2, 1) = 0 := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL3_0 : candidateL (1, 1) (0, 0) = (2095687 / 18451652) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL3_1 : candidateL (1, 1) (0, 1) = (-247165622337617 / 390352955267810) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL3_2 : candidateL (1, 1) (1, 0) = (1509932099789222685059 / 5061991798110969210752) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL3_3 : candidateL (1, 1) (1, 1) = 1 := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL3_4 : candidateL (1, 1) (2, 0) = 0 := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL3_5 : candidateL (1, 1) (2, 1) = 0 := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL4_0 : candidateL (2, 0) (0, 0) = (-2349743 / 27677478) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL4_1 : candidateL (2, 0) (0, 1) = (3067722399501 / 39035295526781) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL4_2 : candidateL (2, 0) (1, 0) = (-2275614952626826529705 / 2530995899055484605376) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL4_3 : candidateL (2, 0) (1, 1) = (-246586097527046912456480782 / 30594973932845227885571668173) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL4_4 : candidateL (2, 0) (2, 0) = 1 := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL4_5 : candidateL (2, 0) (2, 1) = 0 := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL5_0 : candidateL (2, 1) (0, 0) = (6959187 / 18451652) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL5_1 : candidateL (2, 1) (0, 1) = (-108036144600127 / 390352955267810) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL5_2 : candidateL (2, 1) (1, 0) = (-1479579135222108421741 / 5061991798110969210752) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL5_3 : candidateL (2, 1) (1, 1) = (-79816245783881922160456321417 / 91784921798535683656715004519) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL5_4 : candidateL (2, 1) (2, 0) = (-537817042841646726813820733336227 / 7241699480991238284316969548187817) := rfl

/-- Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L`
at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL5_5 : candidateL (2, 1) (2, 1) = 1 := rfl

/-- Exact candidate diagonal pivot `D` of the memory-two lower-endpoint certificate
at coordinate `(0, 0)`. -/
@[simp] theorem lookupD0 : candidateD (0, 0) = (13838739 / 100000000) := rfl

/-- Exact candidate diagonal pivot `D` of the memory-two lower-endpoint certificate
at coordinate `(0, 1)`. -/
@[simp] theorem lookupD1 : candidateD (0, 1) = (39035295526781 / 369033040000000) := rfl

/-- Exact candidate diagonal pivot `D` of the memory-two lower-endpoint certificate
at coordinate `(1, 0)`. -/
@[simp] theorem lookupD2 : candidateD (1, 0) = (39546810922741946959 / 609926492605953125000) := rfl

/-- Exact candidate diagonal pivot `D` of the memory-two lower-endpoint certificate
at coordinate `(1, 1)`. -/
@[simp] theorem lookupD3 : candidateD (1, 1) = (91784921798535683656715004519 / 2024796719244387684300800000000) := rfl

/-- Exact candidate diagonal pivot `D` of the memory-two lower-endpoint certificate
at coordinate `(2, 0)`. -/
@[simp] theorem lookupD4 : candidateD (2, 0) = (7241699480991238284316969548187817 / 1529748696642261394278583408650000000) := rfl

/-- Exact candidate diagonal pivot `D` of the memory-two lower-endpoint certificate
at coordinate `(2, 1)`. -/
@[simp] theorem lookupD5 : candidateD (2, 1) = (204820387667491645010408994161066552628329 / 26070118131568457823541090373476141200000000) := rfl

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.Lower

/-- Exact entry of the rational lower certificate matrix
at row `(0, 0)` and column `(0, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK0_0 : candidateK (0, 0) (0, 0) = (7340563 / 50000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(0, 0)` and column `(0, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK0_1 : candidateK (0, 0) (0, 1) = (-63024021 / 1000000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(0, 0)` and column `(1, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK0_2 : candidateK (0, 0) (1, 0) = (-2704523 / 20000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(0, 0)` and column `(1, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK0_3 : candidateK (0, 0) (1, 1) = (-20722833 / 2000000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(0, 0)` and column `(2, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK0_4 : candidateK (0, 0) (2, 0) = (-721129 / 200000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(0, 0)` and column `(2, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK0_5 : candidateK (0, 0) (2, 1) = (146765503 / 2000000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(0, 1)` and column `(0, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK1_0 : candidateK (0, 1) (0, 0) = (-63024021 / 1000000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(0, 1)` and column `(0, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK1_1 : candidateK (0, 1) (0, 1) = (73420797 / 500000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(0, 1)` and column `(1, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK1_2 : candidateK (0, 1) (1, 0) = (5576343 / 125000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(0, 1)` and column `(1, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK1_3 : candidateK (0, 1) (1, 1) = (-66455241 / 1000000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(0, 1)` and column `(2, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK1_4 : candidateK (0, 1) (2, 0) = (9252981 / 500000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(0, 1)` and column `(2, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK1_5 : candidateK (0, 1) (2, 1) = (-138912917 / 2000000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(1, 0)` and column `(0, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK2_0 : candidateK (1, 0) (0, 0) = (-2704523 / 20000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(1, 0)` and column `(0, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK2_1 : candidateK (1, 0) (0, 1) = (5576343 / 125000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(1, 0)` and column `(1, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK2_2 : candidateK (1, 0) (1, 0) = (10009669 / 50000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(1, 0)` and column `(1, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK2_3 : candidateK (1, 0) (1, 1) = (21592063 / 500000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(1, 0)` and column `(2, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK2_4 : candidateK (1, 0) (2, 0) = (-6542997 / 100000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(1, 0)` and column `(2, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK2_5 : candidateK (1, 0) (2, 1) = (-17558243 / 200000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(1, 1)` and column `(0, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK3_0 : candidateK (1, 1) (0, 0) = (-20722833 / 2000000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(1, 1)` and column `(0, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK3_1 : candidateK (1, 1) (0, 1) = (-66455241 / 1000000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(1, 1)` and column `(1, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK3_2 : candidateK (1, 1) (1, 0) = (21592063 / 500000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(1, 1)` and column `(1, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK3_3 : candidateK (1, 1) (1, 1) = (69068547 / 1000000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(1, 1)` and column `(2, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK3_4 : candidateK (1, 1) (2, 0) = (-6569989 / 200000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(1, 1)` and column `(2, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK3_5 : candidateK (1, 1) (2, 1) = (-654593 / 250000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(2, 0)` and column `(0, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK4_0 : candidateK (2, 0) (0, 0) = (-721129 / 200000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(2, 0)` and column `(0, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK4_1 : candidateK (2, 0) (0, 1) = (9252981 / 500000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(2, 0)` and column `(1, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK4_2 : candidateK (2, 0) (1, 0) = (-6542997 / 100000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(2, 0)` and column `(1, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK4_3 : candidateK (2, 0) (1, 1) = (-6569989 / 200000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(2, 0)` and column `(2, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK4_4 : candidateK (2, 0) (2, 0) = (6752789 / 100000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(2, 0)` and column `(2, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK4_5 : candidateK (2, 0) (2, 1) = (14343983 / 1000000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(2, 1)` and column `(0, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK5_0 : candidateK (2, 1) (0, 0) = (146765503 / 2000000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(2, 1)` and column `(0, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK5_1 : candidateK (2, 1) (0, 1) = (-138912917 / 2000000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(2, 1)` and column `(1, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK5_2 : candidateK (2, 1) (1, 0) = (-17558243 / 200000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(2, 1)` and column `(1, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK5_3 : candidateK (2, 1) (1, 1) = (-654593 / 250000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(2, 1)` and column `(2, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK5_4 : candidateK (2, 1) (2, 0) = (14343983 / 1000000000) := rfl

/-- Exact entry of the rational lower certificate matrix
at row `(2, 1)` and column `(2, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupK5_5 : candidateK (2, 1) (2, 1) = (36032651 / 500000000) := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(0, 0)` and column `(0, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL0_0 : candidateL (0, 0) (0, 0) = 1 := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(0, 0)` and column `(0, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL0_1 : candidateL (0, 0) (0, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(0, 0)` and column `(1, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL0_2 : candidateL (0, 0) (1, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(0, 0)` and column `(1, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL0_3 : candidateL (0, 0) (1, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(0, 0)` and column `(2, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL0_4 : candidateL (0, 0) (2, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(0, 0)` and column `(2, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL0_5 : candidateL (0, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(0, 1)` and column `(0, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL1_0 : candidateL (0, 1) (0, 0) = (-63024021 / 146811260) := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(0, 1)` and column `(0, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL1_1 : candidateL (0, 1) (0, 1) = 1 := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(0, 1)` and column `(1, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL1_2 : candidateL (0, 1) (1, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(0, 1)` and column `(1, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL1_3 : candidateL (0, 1) (1, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(0, 1)` and column `(2, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL1_4 : candidateL (0, 1) (2, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(0, 1)` and column `(2, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL1_5 : candidateL (0, 1) (2, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(1, 0)` and column `(0, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL2_0 : candidateL (1, 0) (0, 0) = (-13522615 / 14681126) := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(1, 0)` and column `(0, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL2_1 : candidateL (1, 0) (0, 1) = (-657712060390570 / 5861990737513333) := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(1, 0)` and column `(1, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL2_2 : candidateL (1, 0) (1, 0) = 1 := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(1, 0)` and column `(1, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL2_3 : candidateL (1, 0) (1, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(1, 0)` and column `(2, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL2_4 : candidateL (1, 0) (2, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(1, 0)` and column `(2, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL2_5 : candidateL (1, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(1, 1)` and column `(0, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL3_0 : candidateL (1, 1) (0, 0) = (-20722833 / 293622520) := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(1, 1)` and column `(0, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL3_1 : candidateL (1, 1) (0, 1) = (-6939597197266271 / 11723981475026666) := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(1, 1)` and column `(1, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL3_2 : candidateL (1, 1) (1, 0) = (15056546876711025375767 / 43455046123891756535382) := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(1, 1)` and column `(1, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL3_3 : candidateL (1, 1) (1, 1) = 1 := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(1, 1)` and column `(2, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL3_4 : candidateL (1, 1) (2, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(1, 1)` and column `(2, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL3_5 : candidateL (1, 1) (2, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(2, 0)` and column `(0, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL4_0 : candidateL (2, 0) (0, 0) = (-721129 / 29362252) := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(2, 0)` and column `(0, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL4_1 : candidateL (2, 0) (0, 1) = (829880450844525 / 5861990737513333) := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(2, 0)` and column `(1, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL4_2 : candidateL (2, 0) (1, 0) = (-39186468716470464018901 / 43455046123891756535382) := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(2, 0)` and column `(1, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL4_3 : candidateL (2, 0) (1, 1) = (376642860337307972932332994 / 69010960197465229778821425583) := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(2, 0)` and column `(2, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL4_4 : candidateL (2, 0) (2, 0) = 1 := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(2, 0)` and column `(2, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL4_5 : candidateL (2, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(2, 1)` and column `(0, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL5_0 : candidateL (2, 1) (0, 0) = (146765503 / 293622520) := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(2, 1)` and column `(0, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL5_1 : candidateL (2, 1) (0, 1) = (-11144228231897857 / 35171944425079998) := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(2, 1)` and column `(1, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL5_2 : candidateL (2, 1) (1, 0) = (-71685290481178236276101 / 217275230619458782676910) := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(2, 1)` and column `(1, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL5_3 : candidateL (2, 1) (1, 1) = (-993446872202931844432465906253 / 1518241124344235055134071362826) := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(2, 1)` and column `(2, 0)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL5_4 : candidateL (2, 1) (2, 0) = (-32668837735110972423969503117953995 / 328227409756993221864265306855169617) := rfl

/-- Exact entry of the rational candidate unit lower-triangular LDL factor
at row `(2, 1)` and column `(2, 1)` for memory-two ADMM at `17/10`. -/
@[simp] theorem lookupL5_5 : candidateL (2, 1) (2, 1) = 1 := rfl

/-- Exact rational candidate LDL pivot at coordinate `(0, 0)`
for the lower certificate of memory-two ADMM at `17/10`. -/
@[simp] theorem lookupD0 : candidateD (0, 0) = (7340563 / 50000000) := rfl

/-- Exact rational candidate LDL pivot at coordinate `(0, 1)`
for the lower certificate of memory-two ADMM at `17/10`. -/
@[simp] theorem lookupD1 : candidateD (0, 1) = (17585972212539999 / 146811260000000000) := rfl

/-- Exact rational candidate LDL pivot at coordinate `(1, 0)`
for the lower certificate of memory-two ADMM at `17/10`. -/
@[simp] theorem lookupD2 : candidateD (1, 0) = (21727523061945878267691 / 293099536875666650000000) := rfl

/-- Exact rational candidate LDL pivot at coordinate `(1, 1)`
for the lower certificate of memory-two ADMM at `17/10`. -/
@[simp] theorem lookupD3 : candidateD (1, 1) = (759120562172117527567035681413 / 43455046123891756535382000000000) := rfl

/-- Exact rational candidate LDL pivot at coordinate `(2, 0)`
for the lower certificate of memory-two ADMM at `17/10`. -/
@[simp] theorem lookupD4 : candidateD (2, 0) = (328227409756993221864265306855169617 / 69010960197465229778821425583000000000) := rfl

/-- Exact rational candidate LDL pivot at coordinate `(2, 1)`
for the lower certificate of memory-two ADMM at `17/10`. -/
@[simp] theorem lookupD5 : candidateD (2, 1) = (3363640969855870099462453592343304140381047909 / 433260180879231052860830205048823894440000000000) := rfl

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.Lower

/-- Exact rational candidate matrix entry at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK0_0 : candidateK (0, 0) (0, 0) = (17342171 / 100000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK0_1 : candidateK (0, 0) (0, 1) = (-4036711 / 50000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK0_2 : candidateK (0, 0) (1, 0) = (-4144539 / 40000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK0_3 : candidateK (0, 0) (1, 1) = (11326737 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK0_4 : candidateK (0, 0) (2, 0) = (-9799013 / 100000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK0_5 : candidateK (0, 0) (2, 1) = (112415371 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK0_6 : candidateK (0, 0) (3, 0) = (1628927 / 40000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK0_7 : candidateK (0, 0) (3, 1) = (32414313 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK0_8 : candidateK (0, 0) (4, 0) = (-46541 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK0_9 : candidateK (0, 0) (4, 1) = (-8882307 / 1000000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK0_10 : candidateK (0, 0) (5, 0) = (-162173 / 100000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK0_11 : candidateK (0, 0) (5, 1) = (9747221 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK0_12 : candidateK (0, 0) (6, 0) = (-163613 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK0_13 : candidateK (0, 0) (6, 1) = (284457 / 500000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK1_0 : candidateK (0, 1) (0, 0) = (-4036711 / 50000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK1_1 : candidateK (0, 1) (0, 1) = (35993203 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK1_2 : candidateK (0, 1) (1, 0) = (24698017 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK1_3 : candidateK (0, 1) (1, 1) = (-46677541 / 1000000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK1_4 : candidateK (0, 1) (2, 0) = (1885739 / 100000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK1_5 : candidateK (0, 1) (2, 1) = (-27858467 / 250000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK1_6 : candidateK (0, 1) (3, 0) = (85093213 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK1_7 : candidateK (0, 1) (3, 1) = (6153771 / 500000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK1_8 : candidateK (0, 1) (4, 0) = (-74829 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK1_9 : candidateK (0, 1) (4, 1) = (-2409687 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK1_10 : candidateK (0, 1) (5, 0) = (-259 / 8000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK1_11 : candidateK (0, 1) (5, 1) = (34921 / 15625000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK1_12 : candidateK (0, 1) (6, 0) = (4987 / 40000000) := rfl

/-- Exact rational candidate matrix entry at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK1_13 : candidateK (0, 1) (6, 1) = (-10009763 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK2_0 : candidateK (1, 0) (0, 0) = (-4144539 / 40000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK2_1 : candidateK (1, 0) (0, 1) = (24698017 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK2_2 : candidateK (1, 0) (1, 0) = (3671507 / 20000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK2_3 : candidateK (1, 0) (1, 1) = (6529939 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK2_4 : candidateK (1, 0) (2, 0) = (-2888443 / 100000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK2_5 : candidateK (1, 0) (2, 1) = (-95859 / 7812500) := rfl

/-- Exact rational candidate matrix entry at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK2_6 : candidateK (1, 0) (3, 0) = (-230609 / 2500000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK2_7 : candidateK (1, 0) (3, 1) = (-20958343 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK2_8 : candidateK (1, 0) (4, 0) = (4025089 / 100000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK2_9 : candidateK (1, 0) (4, 1) = (19099411 / 1000000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK2_10 : candidateK (1, 0) (5, 0) = (362749 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK2_11 : candidateK (1, 0) (5, 1) = (-25612247 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK2_12 : candidateK (1, 0) (6, 0) = (61593 / 100000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK2_13 : candidateK (1, 0) (6, 1) = (1120207 / 500000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK3_0 : candidateK (1, 1) (0, 0) = (11326737 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK3_1 : candidateK (1, 1) (0, 1) = (-46677541 / 1000000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK3_2 : candidateK (1, 1) (1, 0) = (6529939 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK3_3 : candidateK (1, 1) (1, 1) = (67062469 / 1000000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK3_4 : candidateK (1, 1) (2, 0) = (-233873 / 125000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK3_5 : candidateK (1, 1) (2, 1) = (-885013 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK3_6 : candidateK (1, 1) (3, 0) = (-33021277 / 1000000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK3_7 : candidateK (1, 1) (3, 1) = (-58856513 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK3_8 : candidateK (1, 1) (4, 0) = (27551359 / 1000000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK3_9 : candidateK (1, 1) (4, 1) = (28572833 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK3_10 : candidateK (1, 1) (5, 0) = (495061 / 500000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK3_11 : candidateK (1, 1) (5, 1) = (-9209211 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK3_12 : candidateK (1, 1) (6, 0) = (-658699 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK3_13 : candidateK (1, 1) (6, 1) = (273441 / 100000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK4_0 : candidateK (2, 0) (0, 0) = (-9799013 / 100000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK4_1 : candidateK (2, 0) (0, 1) = (1885739 / 100000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK4_2 : candidateK (2, 0) (1, 0) = (-2888443 / 100000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK4_3 : candidateK (2, 0) (1, 1) = (-233873 / 125000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK4_4 : candidateK (2, 0) (2, 0) = (5326431 / 25000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK4_5 : candidateK (2, 0) (2, 1) = (-14606621 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK4_6 : candidateK (2, 0) (3, 0) = (-2363781 / 50000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK4_7 : candidateK (2, 0) (3, 1) = (-7987299 / 1000000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK4_8 : candidateK (2, 0) (4, 0) = (-7696487 / 100000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK4_9 : candidateK (2, 0) (4, 1) = (-12836599 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK4_10 : candidateK (2, 0) (5, 0) = (3114511 / 100000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK4_11 : candidateK (2, 0) (5, 1) = (22539403 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK4_12 : candidateK (2, 0) (6, 0) = (8571 / 4000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK4_13 : candidateK (2, 0) (6, 1) = (-2315749 / 400000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK5_0 : candidateK (2, 1) (0, 0) = (112415371 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK5_1 : candidateK (2, 1) (0, 1) = (-27858467 / 250000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK5_2 : candidateK (2, 1) (1, 0) = (-95859 / 7812500) := rfl

/-- Exact rational candidate matrix entry at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK5_3 : candidateK (2, 1) (1, 1) = (-885013 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK5_4 : candidateK (2, 1) (2, 0) = (-14606621 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK5_5 : candidateK (2, 1) (2, 1) = (50233971 / 400000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK5_6 : candidateK (2, 1) (3, 0) = (-46978551 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK5_7 : candidateK (2, 1) (3, 1) = (-33487641 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK5_8 : candidateK (2, 1) (4, 0) = (-9893087 / 400000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK5_9 : candidateK (2, 1) (4, 1) = (-4557429 / 400000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK5_10 : candidateK (2, 1) (5, 0) = (34770137 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK5_11 : candidateK (2, 1) (5, 1) = (17774749 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK5_12 : candidateK (2, 1) (6, 0) = (-69569 / 50000000) := rfl

/-- Exact rational candidate matrix entry at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK5_13 : candidateK (2, 1) (6, 1) = (704759 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK6_0 : candidateK (3, 0) (0, 0) = (1628927 / 40000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK6_1 : candidateK (3, 0) (0, 1) = (85093213 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK6_2 : candidateK (3, 0) (1, 0) = (-230609 / 2500000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK6_3 : candidateK (3, 0) (1, 1) = (-33021277 / 1000000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK6_4 : candidateK (3, 0) (2, 0) = (-2363781 / 50000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK6_5 : candidateK (3, 0) (2, 1) = (-46978551 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK6_6 : candidateK (3, 0) (3, 0) = (17374331 / 100000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK6_7 : candidateK (3, 0) (3, 1) = (10325543 / 500000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK6_8 : candidateK (3, 0) (4, 0) = (-8549771 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK6_9 : candidateK (3, 0) (4, 1) = (-12499083 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK6_10 : candidateK (3, 0) (5, 0) = (-10901421 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK6_11 : candidateK (3, 0) (5, 1) = (-988061 / 500000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK6_12 : candidateK (3, 0) (6, 0) = (1052351 / 50000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK6_13 : candidateK (3, 0) (6, 1) = (1184141 / 400000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK7_0 : candidateK (3, 1) (0, 0) = (32414313 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK7_1 : candidateK (3, 1) (0, 1) = (6153771 / 500000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK7_2 : candidateK (3, 1) (1, 0) = (-20958343 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK7_3 : candidateK (3, 1) (1, 1) = (-58856513 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK7_4 : candidateK (3, 1) (2, 0) = (-7987299 / 1000000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK7_5 : candidateK (3, 1) (2, 1) = (-33487641 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK7_6 : candidateK (3, 1) (3, 0) = (10325543 / 500000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK7_7 : candidateK (3, 1) (3, 1) = (109261577 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK7_8 : candidateK (3, 1) (4, 0) = (-10386341 / 1000000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK7_9 : candidateK (3, 1) (4, 1) = (-29776129 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK7_10 : candidateK (3, 1) (5, 0) = (-35381487 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK7_11 : candidateK (3, 1) (5, 1) = (-11250371 / 1000000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK7_12 : candidateK (3, 1) (6, 0) = (563531 / 50000000) := rfl

/-- Exact rational candidate matrix entry at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK7_13 : candidateK (3, 1) (6, 1) = (2078197 / 400000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK8_0 : candidateK (4, 0) (0, 0) = (-46541 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK8_1 : candidateK (4, 0) (0, 1) = (-74829 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK8_2 : candidateK (4, 0) (1, 0) = (4025089 / 100000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK8_3 : candidateK (4, 0) (1, 1) = (27551359 / 1000000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK8_4 : candidateK (4, 0) (2, 0) = (-7696487 / 100000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK8_5 : candidateK (4, 0) (2, 1) = (-9893087 / 400000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK8_6 : candidateK (4, 0) (3, 0) = (-8549771 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK8_7 : candidateK (4, 0) (3, 1) = (-10386341 / 1000000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK8_8 : candidateK (4, 0) (4, 0) = (12734261 / 100000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK8_9 : candidateK (4, 0) (4, 1) = (1193793 / 125000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK8_10 : candidateK (4, 0) (5, 0) = (-5135943 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK8_11 : candidateK (4, 0) (5, 1) = (-19571 / 10000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK8_12 : candidateK (4, 0) (6, 0) = (-4482809 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK8_13 : candidateK (4, 0) (6, 1) = (1094943 / 1000000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK9_0 : candidateK (4, 1) (0, 0) = (-8882307 / 1000000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK9_1 : candidateK (4, 1) (0, 1) = (-2409687 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK9_2 : candidateK (4, 1) (1, 0) = (19099411 / 1000000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK9_3 : candidateK (4, 1) (1, 1) = (28572833 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK9_4 : candidateK (4, 1) (2, 0) = (-12836599 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK9_5 : candidateK (4, 1) (2, 1) = (-4557429 / 400000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK9_6 : candidateK (4, 1) (3, 0) = (-12499083 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK9_7 : candidateK (4, 1) (3, 1) = (-29776129 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK9_8 : candidateK (4, 1) (4, 0) = (1193793 / 125000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK9_9 : candidateK (4, 1) (4, 1) = (74557363 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK9_10 : candidateK (4, 1) (5, 0) = (-5537231 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK9_11 : candidateK (4, 1) (5, 1) = (-22300349 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK9_12 : candidateK (4, 1) (6, 0) = (-704881 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK9_13 : candidateK (4, 1) (6, 1) = (-23573 / 7812500) := rfl

/-- Exact rational candidate matrix entry at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK10_0 : candidateK (5, 0) (0, 0) = (-162173 / 100000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK10_1 : candidateK (5, 0) (0, 1) = (-259 / 8000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK10_2 : candidateK (5, 0) (1, 0) = (362749 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK10_3 : candidateK (5, 0) (1, 1) = (495061 / 500000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK10_4 : candidateK (5, 0) (2, 0) = (3114511 / 100000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK10_5 : candidateK (5, 0) (2, 1) = (34770137 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK10_6 : candidateK (5, 0) (3, 0) = (-10901421 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK10_7 : candidateK (5, 0) (3, 1) = (-35381487 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK10_8 : candidateK (5, 0) (4, 0) = (-5135943 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK10_9 : candidateK (5, 0) (4, 1) = (-5537231 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK10_10 : candidateK (5, 0) (5, 0) = (1628907 / 20000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK10_11 : candidateK (5, 0) (5, 1) = (647237 / 125000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK10_12 : candidateK (5, 0) (6, 0) = (-265007 / 8000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK10_13 : candidateK (5, 0) (6, 1) = (-144669 / 62500000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK11_0 : candidateK (5, 1) (0, 0) = (9747221 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK11_1 : candidateK (5, 1) (0, 1) = (34921 / 15625000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK11_2 : candidateK (5, 1) (1, 0) = (-25612247 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK11_3 : candidateK (5, 1) (1, 1) = (-9209211 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK11_4 : candidateK (5, 1) (2, 0) = (22539403 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK11_5 : candidateK (5, 1) (2, 1) = (17774749 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK11_6 : candidateK (5, 1) (3, 0) = (-988061 / 500000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK11_7 : candidateK (5, 1) (3, 1) = (-11250371 / 1000000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK11_8 : candidateK (5, 1) (4, 0) = (-19571 / 10000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK11_9 : candidateK (5, 1) (4, 1) = (-22300349 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK11_10 : candidateK (5, 1) (5, 0) = (647237 / 125000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK11_11 : candidateK (5, 1) (5, 1) = (13406631 / 500000000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK11_12 : candidateK (5, 1) (6, 0) = (-10967 / 2500000) := rfl

/-- Exact rational candidate matrix entry at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK11_13 : candidateK (5, 1) (6, 1) = (-22193923 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK12_0 : candidateK (6, 0) (0, 0) = (-163613 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK12_1 : candidateK (6, 0) (0, 1) = (4987 / 40000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK12_2 : candidateK (6, 0) (1, 0) = (61593 / 100000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK12_3 : candidateK (6, 0) (1, 1) = (-658699 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK12_4 : candidateK (6, 0) (2, 0) = (8571 / 4000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK12_5 : candidateK (6, 0) (2, 1) = (-69569 / 50000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK12_6 : candidateK (6, 0) (3, 0) = (1052351 / 50000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK12_7 : candidateK (6, 0) (3, 1) = (563531 / 50000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK12_8 : candidateK (6, 0) (4, 0) = (-4482809 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK12_9 : candidateK (6, 0) (4, 1) = (-704881 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK12_10 : candidateK (6, 0) (5, 0) = (-265007 / 8000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK12_11 : candidateK (6, 0) (5, 1) = (-10967 / 2500000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK12_12 : candidateK (6, 0) (6, 0) = (3221293 / 100000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK12_13 : candidateK (6, 0) (6, 1) = (240157 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK13_0 : candidateK (6, 1) (0, 0) = (284457 / 500000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK13_1 : candidateK (6, 1) (0, 1) = (-10009763 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK13_2 : candidateK (6, 1) (1, 0) = (1120207 / 500000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK13_3 : candidateK (6, 1) (1, 1) = (273441 / 100000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK13_4 : candidateK (6, 1) (2, 0) = (-2315749 / 400000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK13_5 : candidateK (6, 1) (2, 1) = (704759 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK13_6 : candidateK (6, 1) (3, 0) = (1184141 / 400000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK13_7 : candidateK (6, 1) (3, 1) = (2078197 / 400000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK13_8 : candidateK (6, 1) (4, 0) = (1094943 / 1000000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK13_9 : candidateK (6, 1) (4, 1) = (-23573 / 7812500) := rfl

/-- Exact rational candidate matrix entry at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK13_10 : candidateK (6, 1) (5, 0) = (-144669 / 62500000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK13_11 : candidateK (6, 1) (5, 1) = (-22193923 / 2000000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK13_12 : candidateK (6, 1) (6, 0) = (240157 / 200000000) := rfl

/-- Exact rational candidate matrix entry at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK13_13 : candidateK (6, 1) (6, 1) = (19845341 / 2000000000) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL0_0 : candidateL (0, 0) (0, 0) = 1 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL0_1 : candidateL (0, 0) (0, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL0_2 : candidateL (0, 0) (1, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL0_3 : candidateL (0, 0) (1, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL0_4 : candidateL (0, 0) (2, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL0_5 : candidateL (0, 0) (2, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL0_6 : candidateL (0, 0) (3, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL0_7 : candidateL (0, 0) (3, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL0_8 : candidateL (0, 0) (4, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL0_9 : candidateL (0, 0) (4, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL0_10 : candidateL (0, 0) (5, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL0_11 : candidateL (0, 0) (5, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL0_12 : candidateL (0, 0) (6, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL0_13 : candidateL (0, 0) (6, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL1_0 : candidateL (0, 1) (0, 0) = (-1153346 / 2477453) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL1_1 : candidateL (0, 1) (0, 1) = 1 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL1_2 : candidateL (0, 1) (1, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL1_3 : candidateL (0, 1) (1, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL1_4 : candidateL (0, 1) (2, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL1_5 : candidateL (0, 1) (2, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL1_6 : candidateL (0, 1) (3, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL1_7 : candidateL (0, 1) (3, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL1_8 : candidateL (0, 1) (4, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL1_9 : candidateL (0, 1) (4, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL1_10 : candidateL (0, 1) (5, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL1_11 : candidateL (0, 1) (5, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL1_12 : candidateL (0, 1) (6, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL1_13 : candidateL (0, 1) (6, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL2_0 : candidateL (1, 0) (0, 0) = (-2960385 / 4954906) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL2_1 : candidateL (1, 0) (0, 1) = (-177816197563999 / 705485708119350) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL2_2 : candidateL (1, 0) (1, 0) = 1 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL2_3 : candidateL (1, 0) (1, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL2_4 : candidateL (1, 0) (2, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL2_5 : candidateL (1, 0) (2, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL2_6 : candidateL (1, 0) (3, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL2_7 : candidateL (1, 0) (3, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL2_8 : candidateL (1, 0) (4, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL2_9 : candidateL (1, 0) (4, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL2_10 : candidateL (1, 0) (5, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL2_11 : candidateL (1, 0) (5, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL2_12 : candidateL (1, 0) (6, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL2_13 : candidateL (1, 0) (6, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL3_0 : candidateL (1, 1) (0, 0) = (11326737 / 346843420) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL3_1 : candidateL (1, 1) (0, 1) = (-109109590577072 / 352742854059675) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL3_2 : candidateL (1, 1) (1, 0) = (-6281382387801020497127 / 158910182178498198268633) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL3_3 : candidateL (1, 1) (1, 1) = 1 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL3_4 : candidateL (1, 1) (2, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL3_5 : candidateL (1, 1) (2, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL3_6 : candidateL (1, 1) (3, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL3_7 : candidateL (1, 1) (3, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL3_8 : candidateL (1, 1) (4, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL3_9 : candidateL (1, 1) (4, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL3_10 : candidateL (1, 1) (5, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL3_11 : candidateL (1, 1) (5, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL3_12 : candidateL (1, 1) (6, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL3_13 : candidateL (1, 1) (6, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL4_0 : candidateL (2, 0) (0, 0) = (-1399859 / 2477453) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL4_1 : candidateL (2, 0) (0, 1) = (-4419881803154 / 23516190270645) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL4_2 : candidateL (2, 0) (1, 0) = (-132878384891182217607960 / 158910182178498198268633) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL4_3 : candidateL (2, 0) (1, 1) = (-474806202996542656792295212044540 / 2361736979000449526731228727420041) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL4_4 : candidateL (2, 0) (2, 0) = 1 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL4_5 : candidateL (2, 0) (2, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL4_6 : candidateL (2, 0) (3, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL4_7 : candidateL (2, 0) (3, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL4_8 : candidateL (2, 0) (4, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL4_9 : candidateL (2, 0) (4, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL4_10 : candidateL (2, 0) (5, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL4_11 : candidateL (2, 0) (5, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL4_12 : candidateL (2, 0) (6, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL4_13 : candidateL (2, 0) (6, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL5_0 : candidateL (2, 1) (0, 0) = (112415371 / 346843420) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL5_1 : candidateL (2, 1) (0, 1) = (-23471695704169 / 39193650451075) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL5_2 : candidateL (2, 1) (1, 0) = (-252847047358408652361 / 158910182178498198268633) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL5_3 : candidateL (2, 1) (1, 1) = (-1452415366171428532396587230330357 / 2361736979000449526731228727420041) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL5_4 : candidateL (2, 1) (2, 0) = (8114733486123994324695316507967707678703 / 338985242513246628120859990337153662847120) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL5_5 : candidateL (2, 1) (2, 1) = 1 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL5_6 : candidateL (2, 1) (3, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL5_7 : candidateL (2, 1) (3, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL5_8 : candidateL (2, 1) (4, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL5_9 : candidateL (2, 1) (4, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL5_10 : candidateL (2, 1) (5, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL5_11 : candidateL (2, 1) (5, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL5_12 : candidateL (2, 1) (6, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL5_13 : candidateL (2, 1) (6, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL6_0 : candidateL (3, 0) (0, 0) = (8144635 / 34684342) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL6_1 : candidateL (3, 0) (0, 1) = (304750257813589 / 705485708119350) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL6_2 : candidateL (3, 0) (1, 0) = (-73950094583192497690663 / 158910182178498198268633) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL6_3 : candidateL (3, 0) (1, 1) = (-774136553810066367962943207236800 / 2361736979000449526731228727420041) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL6_4 : candidateL (3, 0) (2, 0) = (-7088572122522320341521242687358254744215 / 8474631062831165703021499758428841571178) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL6_5 : candidateL (3, 0) (2, 1) = (-6238028784452678884408967933673667872289219640600 / 24534589950111541689430736006472932790447189341591) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL6_6 : candidateL (3, 0) (3, 0) = 1 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL6_7 : candidateL (3, 0) (3, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL6_8 : candidateL (3, 0) (4, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL6_9 : candidateL (3, 0) (4, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL6_10 : candidateL (3, 0) (5, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL6_11 : candidateL (3, 0) (5, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL6_12 : candidateL (3, 0) (6, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL6_13 : candidateL (3, 0) (6, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL7_0 : candidateL (3, 1) (0, 0) = (32414313 / 346843420) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL7_1 : candidateL (3, 1) (0, 1) = (655784212949 / 4703238054129) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL7_2 : candidateL (3, 1) (1, 0) = (5937146957877933105375 / 158910182178498198268633) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL7_3 : candidateL (3, 1) (1, 1) = (-1052323218936005078854329974680991 / 2361736979000449526731228727420041) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL7_4 : candidateL (3, 1) (2, 0) = (8656979634365725763825471320796322220887 / 169492621256623314060429995168576831423560) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL7_5 : candidateL (3, 1) (2, 1) = (-16768421244249666425773619039258001346794072268642 / 24534589950111541689430736006472932790447189341591) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL7_6 : candidateL (3, 1) (3, 0) = (-9164392803061641381164154756677336912922412054859238439 / 674329115624835956231584041566616123239249273155088405555) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL7_7 : candidateL (3, 1) (3, 1) = 1 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL7_8 : candidateL (3, 1) (4, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL7_9 : candidateL (3, 1) (4, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL7_10 : candidateL (3, 1) (5, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL7_11 : candidateL (3, 1) (5, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL7_12 : candidateL (3, 1) (6, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL7_13 : candidateL (3, 1) (6, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL8_0 : candidateL (4, 0) (0, 0) = (-4231 / 3153122) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL8_1 : candidateL (4, 0) (0, 1) = (-239063206723 / 70548570811935) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL8_2 : candidateL (4, 0) (1, 0) = (56425098680053345020160 / 158910182178498198268633) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL8_3 : candidateL (4, 0) (1, 1) = (1289925717221625413831651193755330 / 2361736979000449526731228727420041) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL8_4 : candidateL (4, 0) (2, 0) = (-8955589107015487245114016488542847500843 / 16949262125662331406042999516857683142356) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL8_5 : candidateL (4, 0) (2, 1) = (-4167076931464903828880929632974706530284317505900 / 24534589950111541689430736006472932790447189341591) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL8_6 : candidateL (4, 0) (3, 0) = (-116916693562076429677510737819744757923446779471239988124 / 134865823124967191246316808313323224647849854631017681111) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL8_7 : candidateL (4, 0) (3, 1) = (-2408408318100712200417384632411678039834988353204168517781760580 / 30413984531903529913431199074383552934418508264255070760096934651) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL8_8 : candidateL (4, 0) (4, 0) = 1 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL8_9 : candidateL (4, 0) (4, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL8_10 : candidateL (4, 0) (5, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL8_11 : candidateL (4, 0) (5, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL8_12 : candidateL (4, 0) (6, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL8_13 : candidateL (4, 0) (6, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL9_0 : candidateL (4, 1) (0, 0) = (-1268901 / 24774530) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL9_1 : candidateL (4, 1) (0, 1) = (-4454867187253 / 39193650451075) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL9_2 : candidateL (4, 1) (1, 0) = (13705510448218370222268 / 158910182178498198268633) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL9_3 : candidateL (4, 1) (1, 1) = (442928562446555637855910771966338 / 2361736979000449526731228727420041) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL9_4 : candidateL (4, 1) (2, 0) = (-4114385139710975187779255591458072781927 / 67797048502649325624171998067430732569424) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL9_5 : candidateL (4, 1) (2, 1) = (-8111830582556956409684563725693959227561444668475 / 24534589950111541689430736006472932790447189341591) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL9_6 : candidateL (4, 1) (3, 0) = (192605655728239267415097059083659096488282430001885443119 / 2697316462499343824926336166266464492956997092620353622220) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL9_7 : candidateL (4, 1) (3, 1) = (-21080353850036576952918025025553611170439068454134730129669283459 / 30413984531903529913431199074383552934418508264255070760096934651) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL9_8 : candidateL (4, 1) (4, 0) = (-95546741387742852250473095544942720693050358157007239567281677026438719 / 2115259491972749002143304356056560942627060096052663376486654325928015540) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL9_9 : candidateL (4, 1) (4, 1) = 1 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL9_10 : candidateL (4, 1) (5, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL9_11 : candidateL (4, 1) (5, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL9_12 : candidateL (4, 1) (6, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL9_13 : candidateL (4, 1) (6, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL10_0 : candidateL (5, 0) (0, 0) = (-14743 / 1576561) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL10_1 : candidateL (5, 0) (0, 1) = (-390124669891 / 70548570811935) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL10_2 : candidateL (5, 0) (1, 0) = (912005935893283586470 / 158910182178498198268633) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL10_3 : candidateL (5, 0) (1, 1) = (36712275539916356080501094279000 / 2361736979000449526731228727420041) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL10_4 : candidateL (5, 0) (2, 0) = (7271114008120261178135000289900769295757 / 16949262125662331406042999516857683142356) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL10_5 : candidateL (5, 0) (2, 1) = (11668291867389581723337769123032871051509359279380 / 24534589950111541689430736006472932790447189341591) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL10_6 : candidateL (5, 0) (3, 0) = (-56643663329627712313698565029146975216645896888799301341 / 134865823124967191246316808313323224647849854631017681111) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL10_7 : candidateL (5, 0) (3, 1) = (-9722992351366843764603161257977119988153521608616653091090636895 / 30413984531903529913431199074383552934418508264255070760096934651) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL10_8 : candidateL (5, 0) (4, 0) = (-168857716616198472038234581875336915311704236130097646310628190596168359 / 211525949197274900214330435605656094262706009605266337648665432592801554) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL10_9 : candidateL (5, 0) (4, 1) = (-412961877233276097615189559316835142363683714405530872213168651448399397157555 / 35693609386338730183748531251544280741212506498707454254258200428177700256185052) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL10_10 : candidateL (5, 0) (5, 0) = 1 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL10_11 : candidateL (5, 0) (5, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL10_12 : candidateL (5, 0) (6, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL10_13 : candidateL (5, 0) (6, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL11_0 : candidateL (5, 1) (0, 0) = (886111 / 31531220) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL11_1 : candidateL (5, 1) (0, 1) = (2231585578673 / 70548570811935) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL11_2 : candidateL (5, 1) (1, 0) = (-12358894638047228848985 / 158910182178498198268633) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL11_3 : candidateL (5, 1) (1, 1) = (-165382451311884111066788262841827 / 2361736979000449526731228727420041) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL11_4 : candidateL (5, 1) (2, 0) = (32112358415345121461120504296303278328607 / 338985242513246628120859990337153662847120) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL11_5 : candidateL (5, 1) (2, 1) = (5113569189434293538191431402698842582328497038039 / 24534589950111541689430736006472932790447189341591) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL11_6 : candidateL (5, 1) (3, 0) = (-33812062454208995775352813388523063571457428298196713199 / 674329115624835956231584041566616123239249273155088405555) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL11_7 : candidateL (5, 1) (3, 1) = (-11992827407288035082192483575576318773786579764358193228679534634 / 30413984531903529913431199074383552934418508264255070760096934651) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL11_8 : candidateL (5, 1) (4, 0) = (303197953888287544742339684027003011126396223251466242942164616412070249 / 2115259491972749002143304356056560942627060096052663376486654325928015540) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL11_9 : candidateL (5, 1) (4, 1) = (-16599533724352909455902529429253826256492013963620242798226328407967689184426113 / 23795739590892486789165687501029520494141670999138302836172133618785133504123368) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL11_10 : candidateL (5, 1) (5, 0) = (-372562299744411705577960207433917278013448450766375901503742622482700363024260988093301 / 7382232159465193616529623949986856476483879794563532595262916570257107997633339334169510) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL11_11 : candidateL (5, 1) (5, 1) = 1 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL11_12 : candidateL (5, 1) (6, 0) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL11_13 : candidateL (5, 1) (6, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL12_0 : candidateL (6, 0) (0, 0) = (-163613 / 34684342) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL12_1 : candidateL (6, 0) (0, 1) = (-42309036181 / 23516190270645) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL12_2 : candidateL (6, 0) (1, 0) = (88325004952638577560 / 158910182178498198268633) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL12_3 : candidateL (6, 0) (1, 1) = (-148770383789740069497839099236190 / 2361736979000449526731228727420041) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL12_4 : candidateL (6, 0) (2, 0) = (239130471600822664390891369011530847659 / 16949262125662331406042999516857683142356) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL12_5 : candidateL (6, 0) (2, 1) = (-2277971727972189026756674177925227101603436708740 / 24534589950111541689430736006472932790447189341591) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL12_6 : candidateL (6, 0) (3, 0) = (99490595775888150575231175447090192687646887238298636245 / 269731646249934382492633616626646449295699709262035362222) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL12_7 : candidateL (6, 0) (3, 1) = (10543922624446183063894722252031344221172898508227519028018869550 / 30413984531903529913431199074383552934418508264255070760096934651) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL12_8 : candidateL (6, 0) (4, 0) = (-14912213701700759419376381691968562423776521227142399801791444286440533 / 211525949197274900214330435605656094262706009605266337648665432592801554) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL12_9 : candidateL (6, 0) (4, 1) = (-86165690352550026084756000727371194790355912897975931835274742149981953642190 / 8923402346584682545937132812886070185303126624676863563564550107044425064046263) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL12_10 : candidateL (6, 0) (5, 0) = (-652865942592416498435068041388250354841854099444069900143825053823990334836138995074032 / 738223215946519361652962394998685647648387979456353259526291657025710799763333933416951) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL12_11 : candidateL (6, 0) (5, 1) = (-23541794083164421323076651497023219336951153204210004724582276183142006153498178861472011968780 / 317136502938212974744268826380820156203708121890905824328312165485970980753978822868169766111621) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL12_12 : candidateL (6, 0) (6, 0) = 1 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL12_13 : candidateL (6, 0) (6, 1) = 0 := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL13_0 : candidateL (6, 1) (0, 0) = (284457 / 86710855) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL13_1 : candidateL (6, 1) (0, 1) = (-23486408001151 / 705485708119350) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL13_2 : candidateL (6, 1) (1, 0) = (1955049814675681179967 / 158910182178498198268633) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL13_3 : candidateL (6, 1) (1, 1) = (58040239990828278850642736000574 / 2361736979000449526731228727420041) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL13_4 : candidateL (6, 1) (2, 0) = (-23324225012565885370711856217553616866593 / 338985242513246628120859990337153662847120) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL13_5 : candidateL (6, 1) (2, 1) = (-1185123085932654908714927545284396311731064461481 / 24534589950111541689430736006472932790447189341591) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL13_6 : candidateL (6, 1) (3, 0) = (67319177353479783429275705415451044479995397173089806913 / 2697316462499343824926336166266464492956997092620353622220) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL13_7 : candidateL (6, 1) (3, 1) = (7294650091209723626034854261740834549792639473306627588982333262 / 30413984531903529913431199074383552934418508264255070760096934651) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL13_8 : candidateL (6, 1) (4, 0) = (-85958242592733123170753251988112169857812402627502917973705659107815831 / 2115259491972749002143304356056560942627060096052663376486654325928015540) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL13_9 : candidateL (6, 1) (4, 1) = (-833130771892865193932852584866523912260812393192742264303809917516207006056849 / 11897869795446243394582843750514760247070835499569151418086066809392566752061684) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL13_10 : candidateL (6, 1) (5, 0) = (249776822422781045048554835685366999481649610423883045177919057252203569700754256498543 / 3691116079732596808264811974993428238241939897281766297631458285128553998816669667084755) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL13_11 : candidateL (6, 1) (5, 1) = (-244015983701333939738654467358281525763458211956127296046296594948325185754326495723622133234166 / 317136502938212974744268826380820156203708121890905824328312165485970980753978822868169766111621) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL13_12 : candidateL (6, 1) (6, 0) = (-23769499805164490688011516938979044713940478905839614148810740405766286021484044414862095877659692791 / 65276654127162966011190240351628233448452994544625434672244798111693044734532383288384817188146536936) := rfl

/-- Exact rational candidate unit lower triangular factor entry at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL13_13 : candidateL (6, 1) (6, 1) = 1 := rfl

/-- Exact rational candidate diagonal pivot at coordinate `(0, 0)`. -/
@[simp] theorem lookupD0 : candidateD (0, 0) = (17342171 / 100000000) := rfl

/-- Exact rational candidate diagonal pivot at coordinate `(0, 1)`. -/
@[simp] theorem lookupD1 : candidateD (0, 1) = (14109714162387 / 99098120000000) := rfl

/-- Exact rational candidate diagonal pivot at coordinate `(1, 0)`. -/
@[simp] theorem lookupD2 : candidateD (1, 0) = (158910182178498198268633 / 1410971416238700000000000) := rfl

/-- Exact rational candidate diagonal pivot at coordinate `(1, 1)`. -/
@[simp] theorem lookupD3 : candidateD (1, 1) = (2361736979000449526731228727420041 / 44494851009979495515217240000000000) := rfl

/-- Exact rational candidate diagonal pivot at coordinate `(2, 0)`. -/
@[simp] theorem lookupD4 : candidateD (2, 0) = (4237315531415582851510749879214420785589 / 59043424475011238168280718185501025000000) := rfl

/-- Exact rational candidate diagonal pivot at coordinate `(2, 1)`. -/
@[simp] theorem lookupD5 : candidateD (2, 1) = (24534589950111541689430736006472932790447189341591 / 677970485026493256241719980674307325694240000000000) := rfl

/-- Exact rational candidate diagonal pivot at coordinate `(3, 0)`. -/
@[simp] theorem lookupD6 : candidateD (3, 0) = (134865823124967191246316808313323224647849854631017681111 / 2453458995011154168943073600647293279044718934159100000000) := rfl

/-- Exact rational candidate diagonal pivot at coordinate `(3, 1)`. -/
@[simp] theorem lookupD7 : candidateD (3, 1) = (30413984531903529913431199074383552934418508264255070760096934651 / 1348658231249671912463168083133232246478498546310176811110000000000) := rfl

/-- Exact rational candidate diagonal pivot at coordinate `(4, 0)`. -/
@[simp] theorem lookupD8 : candidateD (4, 0) = (105762974598637450107165217802828047131353004802633168824332716296400777 / 3041398453190352991343119907438355293441850826425507076009693465100000000) := rfl

/-- Exact rational candidate diagonal pivot at coordinate `(4, 1)`. -/
@[simp] theorem lookupD9 : candidateD (4, 1) = (8923402346584682545937132812886070185303126624676863563564550107044425064046263 / 528814872993187250535826089014140235656765024013165844121663581482003885000000000) := rfl

/-- Exact rational candidate diagonal pivot at coordinate `(5, 0)`. -/
@[simp] theorem lookupD10 : candidateD (5, 0) = (738223215946519361652962394998685647648387979456353259526291657025710799763333933416951 / 28554887509070984146998825001235424592970005198965963403406560342542160204948041600000000) := rfl

/-- Exact rational candidate diagonal pivot at coordinate `(5, 1)`. -/
@[simp] theorem lookupD11 : candidateD (5, 1) = (317136502938212974744268826380820156203708121890905824328312165485970980753978822868169766111621 / 29528928637860774466118495799947425905935519178254130381051666281028431990533357336678040000000000) := rfl

/-- Exact rational candidate diagonal pivot at coordinate `(6, 0)`. -/
@[simp] theorem lookupD12 : candidateD (6, 0) = (8159581765895370751398780043953529181056624318078179334030599763961630591816547911048102148518317117 / 7928412573455324368606720659520503905092703047272645608207804137149274518849470571704244152790525000000) := rfl

/-- Exact rational candidate diagonal pivot at coordinate `(6, 1)`. -/
@[simp] theorem lookupD13 : candidateD (6, 1) = (78648404720583499261388673321379149027349345707715320658858923145359079110080244153301156960763604121297691 / 65276654127162966011190240351628233448452994544625434672244798111693044734532383288384817188146536936000000000) := rfl

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.Descent

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK0_0 : candidateK (0, 0) (0, 0) = (120873 / 12500000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK0_1 : candidateK (0, 0) (0, 1) = (220589 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK0_2 : candidateK (0, 0) (1, 0) = (-2128137 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK0_3 : candidateK (0, 0) (1, 1) = (-3148057 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK0_4 : candidateK (0, 0) (2, 0) = (-165777 / 40000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK0_5 : candidateK (0, 0) (2, 1) = (229719 / 250000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK0_6 : candidateK (0, 0) (3, 0) = (1022519 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK0_7 : candidateK (0, 0) (3, 1) = (2585061 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK0_8 : candidateK (0, 0) (4, 0) = (7127 / 50000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK0_9 : candidateK (0, 0) (4, 1) = (-1981327 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK0_10 : candidateK (0, 0) (5, 0) = (-24871 / 20000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK0_11 : candidateK (0, 0) (5, 1) = (-218883 / 400000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK0_12 : candidateK (0, 0) (6, 0) = (-233787 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK0_13 : candidateK (0, 0) (6, 1) = (-6936549 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK1_0 : candidateK (0, 1) (0, 0) = (220589 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK1_1 : candidateK (0, 1) (0, 1) = (605107 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK1_2 : candidateK (0, 1) (1, 0) = (-5308697 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK1_3 : candidateK (0, 1) (1, 1) = (-6719153 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK1_4 : candidateK (0, 1) (2, 0) = (-30559 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK1_5 : candidateK (0, 1) (2, 1) = (-305103 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK1_6 : candidateK (0, 1) (3, 0) = (7495007 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK1_7 : candidateK (0, 1) (3, 1) = (1611977 / 1000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK1_8 : candidateK (0, 1) (4, 0) = (10283 / 20000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK1_9 : candidateK (0, 1) (4, 1) = (1140749 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK1_10 : candidateK (0, 1) (5, 0) = (-1699 / 625000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK1_11 : candidateK (0, 1) (5, 1) = (46531 / 250000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK1_12 : candidateK (0, 1) (6, 0) = (-84467 / 40000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK1_13 : candidateK (0, 1) (6, 1) = (-175381 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK2_0 : candidateK (1, 0) (0, 0) = (-2128137 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK2_1 : candidateK (1, 0) (0, 1) = (-5308697 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK2_2 : candidateK (1, 0) (1, 0) = (1101651 / 50000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK2_3 : candidateK (1, 0) (1, 1) = (493691 / 125000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK2_4 : candidateK (1, 0) (2, 0) = (-228999 / 40000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK2_5 : candidateK (1, 0) (2, 1) = (-117661 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK2_6 : candidateK (1, 0) (3, 0) = (-1292589 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK2_7 : candidateK (1, 0) (3, 1) = (-2844159 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK2_8 : candidateK (1, 0) (4, 0) = (1468321 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK2_9 : candidateK (1, 0) (4, 1) = (587751 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK2_10 : candidateK (1, 0) (5, 0) = (-10759 / 50000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK2_11 : candidateK (1, 0) (5, 1) = (-761049 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK2_12 : candidateK (1, 0) (6, 0) = (226493 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK2_13 : candidateK (1, 0) (6, 1) = (1047477 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK3_0 : candidateK (1, 1) (0, 0) = (-3148057 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK3_1 : candidateK (1, 1) (0, 1) = (-6719153 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK3_2 : candidateK (1, 1) (1, 0) = (493691 / 125000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK3_3 : candidateK (1, 1) (1, 1) = (3342019 / 500000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK3_4 : candidateK (1, 1) (2, 0) = (-1139709 / 500000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK3_5 : candidateK (1, 1) (2, 1) = (-127681 / 80000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK3_6 : candidateK (1, 1) (3, 0) = (-8968363 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK3_7 : candidateK (1, 1) (3, 1) = (-6678959 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK3_8 : candidateK (1, 1) (4, 0) = (1605219 / 400000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK3_9 : candidateK (1, 1) (4, 1) = (565911 / 500000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK3_10 : candidateK (1, 1) (5, 0) = (185801 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK3_11 : candidateK (1, 1) (5, 1) = (-1941061 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK3_12 : candidateK (1, 1) (6, 0) = (338913 / 400000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK3_13 : candidateK (1, 1) (6, 1) = (1314307 / 400000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK4_0 : candidateK (2, 0) (0, 0) = (-165777 / 40000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK4_1 : candidateK (2, 0) (0, 1) = (-30559 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK4_2 : candidateK (2, 0) (1, 0) = (-228999 / 40000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK4_3 : candidateK (2, 0) (1, 1) = (-1139709 / 500000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK4_4 : candidateK (2, 0) (2, 0) = (633457 / 25000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK4_5 : candidateK (2, 0) (2, 1) = (7174967 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK4_6 : candidateK (2, 0) (3, 0) = (-908493 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK4_7 : candidateK (2, 0) (3, 1) = (-3548381 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK4_8 : candidateK (2, 0) (4, 0) = (-752013 / 50000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK4_9 : candidateK (2, 0) (4, 1) = (-1 / 1250000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK4_10 : candidateK (2, 0) (5, 0) = (189903 / 20000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK4_11 : candidateK (2, 0) (5, 1) = (250881 / 50000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK4_12 : candidateK (2, 0) (6, 0) = (-84663 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK4_13 : candidateK (2, 0) (6, 1) = (-126593 / 20000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK5_0 : candidateK (2, 1) (0, 0) = (229719 / 250000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK5_1 : candidateK (2, 1) (0, 1) = (-305103 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK5_2 : candidateK (2, 1) (1, 0) = (-117661 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK5_3 : candidateK (2, 1) (1, 1) = (-127681 / 80000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK5_4 : candidateK (2, 1) (2, 0) = (7174967 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK5_5 : candidateK (2, 1) (2, 1) = (16316589 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK5_6 : candidateK (2, 1) (3, 0) = (-22557 / 5000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK5_7 : candidateK (2, 1) (3, 1) = (-2586697 / 1000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK5_8 : candidateK (2, 1) (4, 0) = (-650629 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK5_9 : candidateK (2, 1) (4, 1) = (-420979 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK5_10 : candidateK (2, 1) (5, 0) = (17667401 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK5_11 : candidateK (2, 1) (5, 1) = (128819 / 50000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK5_12 : candidateK (2, 1) (6, 0) = (128679 / 50000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK5_13 : candidateK (2, 1) (6, 1) = (-6623 / 2500000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK6_0 : candidateK (3, 0) (0, 0) = (1022519 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK6_1 : candidateK (3, 0) (0, 1) = (7495007 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK6_2 : candidateK (3, 0) (1, 0) = (-1292589 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK6_3 : candidateK (3, 0) (1, 1) = (-8968363 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK6_4 : candidateK (3, 0) (2, 0) = (-908493 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK6_5 : candidateK (3, 0) (2, 1) = (-22557 / 5000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK6_6 : candidateK (3, 0) (3, 0) = (3757059 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK6_7 : candidateK (3, 0) (3, 1) = (13021319 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK6_8 : candidateK (3, 0) (4, 0) = (-1867559 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK6_9 : candidateK (3, 0) (4, 1) = (-7773503 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK6_10 : candidateK (3, 0) (5, 0) = (-2185323 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK6_11 : candidateK (3, 0) (5, 1) = (90671 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK6_12 : candidateK (3, 0) (6, 0) = (218549 / 25000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK6_13 : candidateK (3, 0) (6, 1) = (44489 / 6250000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK7_0 : candidateK (3, 1) (0, 0) = (2585061 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK7_1 : candidateK (3, 1) (0, 1) = (1611977 / 1000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK7_2 : candidateK (3, 1) (1, 0) = (-2844159 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK7_3 : candidateK (3, 1) (1, 1) = (-6678959 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK7_4 : candidateK (3, 1) (2, 0) = (-3548381 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK7_5 : candidateK (3, 1) (2, 1) = (-2586697 / 1000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK7_6 : candidateK (3, 1) (3, 0) = (13021319 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK7_7 : candidateK (3, 1) (3, 1) = (2359091 / 250000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK7_8 : candidateK (3, 1) (4, 0) = (-794967 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK7_9 : candidateK (3, 1) (4, 1) = (-6788769 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK7_10 : candidateK (3, 1) (5, 0) = (-155167 / 25000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK7_11 : candidateK (3, 1) (5, 1) = (-440347 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK7_12 : candidateK (3, 1) (6, 0) = (1344777 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK7_13 : candidateK (3, 1) (6, 1) = (318607 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK8_0 : candidateK (4, 0) (0, 0) = (7127 / 50000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK8_1 : candidateK (4, 0) (0, 1) = (10283 / 20000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK8_2 : candidateK (4, 0) (1, 0) = (1468321 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK8_3 : candidateK (4, 0) (1, 1) = (1605219 / 400000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK8_4 : candidateK (4, 0) (2, 0) = (-752013 / 50000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK8_5 : candidateK (4, 0) (2, 1) = (-650629 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK8_6 : candidateK (4, 0) (3, 0) = (-1867559 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK8_7 : candidateK (4, 0) (3, 1) = (-794967 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK8_8 : candidateK (4, 0) (4, 0) = (4358621 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK8_9 : candidateK (4, 0) (4, 1) = (31947 / 3125000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK8_10 : candidateK (4, 0) (5, 0) = (-1600653 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK8_11 : candidateK (4, 0) (5, 1) = (-1335989 / 400000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK8_12 : candidateK (4, 0) (6, 0) = (-3106529 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK8_13 : candidateK (4, 0) (6, 1) = (-147591 / 50000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK9_0 : candidateK (4, 1) (0, 0) = (-1981327 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK9_1 : candidateK (4, 1) (0, 1) = (1140749 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK9_2 : candidateK (4, 1) (1, 0) = (587751 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK9_3 : candidateK (4, 1) (1, 1) = (565911 / 500000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK9_4 : candidateK (4, 1) (2, 0) = (-1 / 1250000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK9_5 : candidateK (4, 1) (2, 1) = (-420979 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK9_6 : candidateK (4, 1) (3, 0) = (-7773503 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK9_7 : candidateK (4, 1) (3, 1) = (-6788769 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK9_8 : candidateK (4, 1) (4, 0) = (31947 / 3125000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK9_9 : candidateK (4, 1) (4, 1) = (13623627 / 1000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK9_10 : candidateK (4, 1) (5, 0) = (-320361 / 50000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK9_11 : candidateK (4, 1) (5, 1) = (-4283709 / 1000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK9_12 : candidateK (4, 1) (6, 0) = (-1284553 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK9_13 : candidateK (4, 1) (6, 1) = (-10029 / 1250000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK10_0 : candidateK (5, 0) (0, 0) = (-24871 / 20000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK10_1 : candidateK (5, 0) (0, 1) = (-1699 / 625000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK10_2 : candidateK (5, 0) (1, 0) = (-10759 / 50000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK10_3 : candidateK (5, 0) (1, 1) = (185801 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK10_4 : candidateK (5, 0) (2, 0) = (189903 / 20000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK10_5 : candidateK (5, 0) (2, 1) = (17667401 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK10_6 : candidateK (5, 0) (3, 0) = (-2185323 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK10_7 : candidateK (5, 0) (3, 1) = (-155167 / 25000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK10_8 : candidateK (5, 0) (4, 0) = (-1600653 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK10_9 : candidateK (5, 0) (4, 1) = (-320361 / 50000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK10_10 : candidateK (5, 0) (5, 0) = (902747 / 20000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK10_11 : candidateK (5, 0) (5, 1) = (637579 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK10_12 : candidateK (5, 0) (6, 0) = (359113 / 50000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK10_13 : candidateK (5, 0) (6, 1) = (173449 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK11_0 : candidateK (5, 1) (0, 0) = (-218883 / 400000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK11_1 : candidateK (5, 1) (0, 1) = (46531 / 250000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK11_2 : candidateK (5, 1) (1, 0) = (-761049 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK11_3 : candidateK (5, 1) (1, 1) = (-1941061 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK11_4 : candidateK (5, 1) (2, 0) = (250881 / 50000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK11_5 : candidateK (5, 1) (2, 1) = (128819 / 50000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK11_6 : candidateK (5, 1) (3, 0) = (90671 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK11_7 : candidateK (5, 1) (3, 1) = (-440347 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK11_8 : candidateK (5, 1) (4, 0) = (-1335989 / 400000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK11_9 : candidateK (5, 1) (4, 1) = (-4283709 / 1000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK11_10 : candidateK (5, 1) (5, 0) = (637579 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK11_11 : candidateK (5, 1) (5, 1) = (22144981 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK11_12 : candidateK (5, 1) (6, 0) = (151933 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK11_13 : candidateK (5, 1) (6, 1) = (-35429 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK12_0 : candidateK (6, 0) (0, 0) = (-233787 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK12_1 : candidateK (6, 0) (0, 1) = (-84467 / 40000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK12_2 : candidateK (6, 0) (1, 0) = (226493 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK12_3 : candidateK (6, 0) (1, 1) = (338913 / 400000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK12_4 : candidateK (6, 0) (2, 0) = (-84663 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK12_5 : candidateK (6, 0) (2, 1) = (128679 / 50000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK12_6 : candidateK (6, 0) (3, 0) = (218549 / 25000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK12_7 : candidateK (6, 0) (3, 1) = (1344777 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK12_8 : candidateK (6, 0) (4, 0) = (-3106529 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK12_9 : candidateK (6, 0) (4, 1) = (-1284553 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK12_10 : candidateK (6, 0) (5, 0) = (359113 / 50000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK12_11 : candidateK (6, 0) (5, 1) = (151933 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK12_12 : candidateK (6, 0) (6, 0) = (491771 / 10000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK12_13 : candidateK (6, 0) (6, 1) = (185561 / 40000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK13_0 : candidateK (6, 1) (0, 0) = (-6936549 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK13_1 : candidateK (6, 1) (0, 1) = (-175381 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK13_2 : candidateK (6, 1) (1, 0) = (1047477 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK13_3 : candidateK (6, 1) (1, 1) = (1314307 / 400000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK13_4 : candidateK (6, 1) (2, 0) = (-126593 / 20000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK13_5 : candidateK (6, 1) (2, 1) = (-6623 / 2500000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK13_6 : candidateK (6, 1) (3, 0) = (44489 / 6250000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK13_7 : candidateK (6, 1) (3, 1) = (318607 / 100000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK13_8 : candidateK (6, 1) (4, 0) = (-147591 / 50000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK13_9 : candidateK (6, 1) (4, 1) = (-10029 / 1250000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK13_10 : candidateK (6, 1) (5, 0) = (173449 / 2000000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK13_11 : candidateK (6, 1) (5, 1) = (-35429 / 200000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK13_12 : candidateK (6, 1) (6, 0) = (185561 / 40000000) := rfl

/-- Exact rational entry of the certificate matrix `candidateK` at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK13_13 : candidateK (6, 1) (6, 1) = (34664907 / 2000000000) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL0_0 : candidateL (0, 0) (0, 0) = 1 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL0_1 : candidateL (0, 0) (0, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL0_2 : candidateL (0, 0) (1, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL0_3 : candidateL (0, 0) (1, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL0_4 : candidateL (0, 0) (2, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL0_5 : candidateL (0, 0) (2, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL0_6 : candidateL (0, 0) (3, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL0_7 : candidateL (0, 0) (3, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL0_8 : candidateL (0, 0) (4, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL0_9 : candidateL (0, 0) (4, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL0_10 : candidateL (0, 0) (5, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL0_11 : candidateL (0, 0) (5, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL0_12 : candidateL (0, 0) (6, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL0_13 : candidateL (0, 0) (6, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL1_0 : candidateL (0, 1) (0, 0) = (220589 / 1933968) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL1_1 : candidateL (0, 1) (0, 1) = 1 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL1_2 : candidateL (0, 1) (1, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL1_3 : candidateL (0, 1) (1, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL1_4 : candidateL (0, 1) (2, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL1_5 : candidateL (0, 1) (2, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL1_6 : candidateL (0, 1) (3, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL1_7 : candidateL (0, 1) (3, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL1_8 : candidateL (0, 1) (4, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL1_9 : candidateL (0, 1) (4, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL1_10 : candidateL (0, 1) (5, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL1_11 : candidateL (0, 1) (5, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL1_12 : candidateL (0, 1) (6, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL1_13 : candidateL (0, 1) (6, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL2_0 : candidateL (1, 0) (0, 0) = (-709379 / 644656) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL2_1 : candidateL (1, 0) (0, 1) = (-2786206996383 / 5607990338275) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL2_2 : candidateL (1, 0) (1, 0) = 1 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL2_3 : candidateL (1, 0) (1, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL2_4 : candidateL (1, 0) (2, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL2_5 : candidateL (1, 0) (2, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL2_6 : candidateL (1, 0) (3, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL2_7 : candidateL (1, 0) (3, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL2_8 : candidateL (1, 0) (4, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL2_9 : candidateL (1, 0) (4, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL2_10 : candidateL (1, 0) (5, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL2_11 : candidateL (1, 0) (5, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL2_12 : candidateL (1, 0) (6, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL2_13 : candidateL (1, 0) (6, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL3_0 : candidateL (1, 1) (0, 0) = (-3148057 / 19339680) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL3_1 : candidateL (1, 1) (0, 1) = (-12300200143531 / 11215980676550) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL3_2 : candidateL (1, 1) (1, 0) = (14301135674008992353 / 215531965730253658008) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL3_3 : candidateL (1, 1) (1, 1) = 1 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL3_4 : candidateL (1, 1) (2, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL3_5 : candidateL (1, 1) (2, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL3_6 : candidateL (1, 1) (3, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL3_7 : candidateL (1, 1) (3, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL3_8 : candidateL (1, 1) (4, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL3_9 : candidateL (1, 1) (4, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL3_10 : candidateL (1, 1) (5, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL3_11 : candidateL (1, 1) (5, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL3_12 : candidateL (1, 1) (6, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL3_13 : candidateL (1, 1) (6, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL4_0 : candidateL (2, 0) (0, 0) = (-276295 / 644656) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL4_1 : candidateL (2, 0) (0, 1) = (9518675781 / 86276774435) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL4_2 : candidateL (2, 0) (1, 0) = (-37859738489430399815 / 35921994288375609668) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL4_3 : candidateL (2, 0) (1, 1) = (-8324990393133987612295433130 / 12492540588338704518800002081) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL4_4 : candidateL (2, 0) (2, 0) = 1 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL4_5 : candidateL (2, 0) (2, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL4_6 : candidateL (2, 0) (3, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL4_7 : candidateL (2, 0) (3, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL4_8 : candidateL (2, 0) (4, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL4_9 : candidateL (2, 0) (4, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL4_10 : candidateL (2, 0) (5, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL4_11 : candidateL (2, 0) (5, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL4_12 : candidateL (2, 0) (6, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL4_13 : candidateL (2, 0) (6, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL5_0 : candidateL (2, 1) (0, 0) = (76573 / 805820) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL5_1 : candidateL (2, 1) (0, 1) = (-3152991131484 / 5607990338275) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL5_2 : candidateL (2, 1) (1, 0) = (-5470422846515000029 / 53882991432563414502) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL5_3 : candidateL (2, 1) (1, 1) = (-13663160739148273467621953876 / 12492540588338704518800002081) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL5_4 : candidateL (2, 1) (2, 0) = (25506040415093035154385925250552521 / 289000267158555170171145052058400680) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL5_5 : candidateL (2, 1) (2, 1) = 1 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL5_6 : candidateL (2, 1) (3, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL5_7 : candidateL (2, 1) (3, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL5_8 : candidateL (2, 1) (4, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL5_9 : candidateL (2, 1) (4, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL5_10 : candidateL (2, 1) (5, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL5_11 : candidateL (2, 1) (5, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL5_12 : candidateL (2, 1) (6, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL5_13 : candidateL (2, 1) (6, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL6_0 : candidateL (3, 0) (0, 0) = (1022519 / 1933968) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL6_1 : candidateL (3, 0) (0, 1) = (6119769630433 / 5607990338275) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL6_2 : candidateL (3, 0) (1, 0) = (-16060868259876117976 / 26941495716281707251) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL6_3 : candidateL (3, 0) (1, 1) = (854972777716200506663262680 / 12492540588338704518800002081) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL6_4 : candidateL (3, 0) (2, 0) = (-16424542008703952752118126409512189 / 14450013357927758508557252602920034) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL6_5 : candidateL (3, 0) (2, 1) = (-1400127790641345918950137062341632849013980 / 2022181064930105482844177894141648512398999) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL6_6 : candidateL (3, 0) (3, 0) = 1 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL6_7 : candidateL (3, 0) (3, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL6_8 : candidateL (3, 0) (4, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL6_9 : candidateL (3, 0) (4, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL6_10 : candidateL (3, 0) (5, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL6_11 : candidateL (3, 0) (5, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL6_12 : candidateL (3, 0) (6, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL6_13 : candidateL (3, 0) (6, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL7_0 : candidateL (3, 1) (0, 0) = (861687 / 6446560) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL7_1 : candidateL (3, 1) (0, 1) = (5664787848543 / 11215980676550) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL7_2 : candidateL (3, 1) (1, 0) = (5442367389549642597 / 71843988576751219336) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL7_3 : candidateL (3, 1) (1, 1) = (-6773114188981461732107639913 / 12492540588338704518800002081) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL7_4 : candidateL (3, 1) (2, 0) = (-41519407455645119440126217836644209 / 289000267158555170171145052058400680) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL7_5 : candidateL (3, 1) (2, 1) = (-1955975489402485888829481253386756840689711 / 2022181064930105482844177894141648512398999) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL7_6 : candidateL (3, 1) (3, 0) = (2178337864233400520976869368682504051209359023849 / 45963959518552159528247639642306712899488725258100) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL7_7 : candidateL (3, 1) (3, 1) = 1 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL7_8 : candidateL (3, 1) (4, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL7_9 : candidateL (3, 1) (4, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL7_10 : candidateL (3, 1) (5, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL7_11 : candidateL (3, 1) (5, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL7_12 : candidateL (3, 1) (6, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL7_13 : candidateL (3, 1) (6, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL8_0 : candidateL (4, 0) (0, 0) = (7127 / 483492) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL8_1 : candidateL (4, 0) (0, 1) = (10135862012 / 59031477245) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL8_2 : candidateL (4, 0) (1, 0) = (14479499350588064405 / 17960997144187804834) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL8_3 : candidateL (4, 0) (1, 1) = (17537038450826543252790757260 / 12492540588338704518800002081) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL8_4 : candidateL (4, 0) (2, 0) = (-10392121112421310686743733524549801 / 28900026715855517017114505205840068) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL8_5 : candidateL (4, 0) (2, 1) = (-368123618531256365584522338107401446091990 / 2022181064930105482844177894141648512398999) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL8_6 : candidateL (4, 0) (3, 0) = (-2181122623105503246476154598493955155985370242061 / 2298197975927607976412381982115335644974436262905) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL8_7 : candidateL (4, 0) (3, 1) = (-102003574888132890106526999880547656760475607778743040760 / 125002554384135184861843783318881654968811206375683399167) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL8_8 : candidateL (4, 0) (4, 0) = 1 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL8_9 : candidateL (4, 0) (4, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL8_10 : candidateL (4, 0) (5, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL8_11 : candidateL (4, 0) (5, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL8_12 : candidateL (4, 0) (6, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL8_13 : candidateL (4, 0) (6, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL9_0 : candidateL (4, 1) (0, 0) = (-1981327 / 19339680) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL9_1 : candidateL (4, 1) (0, 1) = (528646200727 / 2243196135310) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL9_2 : candidateL (4, 1) (1, 0) = (49084427523721638595 / 215531965730253658008) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL9_3 : candidateL (4, 1) (1, 1) = (6788414627496595811914086851 / 12492540588338704518800002081) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL9_4 : candidateL (4, 1) (2, 0) = (17832112585204065347715979206871789 / 72250066789638792542786263014600170) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL9_5 : candidateL (4, 1) (2, 1) = (-392823603091944795044017025286197728843252 / 674060354976701827614725964713882837466333) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL9_6 : candidateL (4, 1) (3, 0) = (-1090752167452677949973040224475250653386567069094 / 11490989879638039882061909910576678224872181314525) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL9_7 : candidateL (4, 1) (3, 1) = (-407232178053877769990678121747381516902472970918804049924 / 375007663152405554585531349956644964906433619127050197501) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL9_8 : candidateL (4, 1) (4, 0) = (108117572626745683549499163562807794661294765262727626770460755 / 848949797798027282965369769492708028765775743260459171573327508) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL9_9 : candidateL (4, 1) (4, 1) = 1 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL9_10 : candidateL (4, 1) (5, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL9_11 : candidateL (4, 1) (5, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL9_12 : candidateL (4, 1) (6, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL9_13 : candidateL (4, 1) (6, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL10_0 : candidateL (5, 0) (0, 0) = (-124355 / 966984) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL10_1 : candidateL (5, 0) (0, 1) = (-199319406410 / 224319613531) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL10_2 : candidateL (5, 0) (1, 0) = (-16059540229057352875 / 53882991432563414502) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL10_3 : candidateL (5, 0) (1, 1) = (-4224545021227980921213356300 / 12492540588338704518800002081) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL10_4 : candidateL (5, 0) (2, 0) = (6964822982784649925375900590051035 / 14450013357927758508557252602920034) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL10_5 : candidateL (5, 0) (2, 1) = (1088298938303129378584115782991663140896260 / 674060354976701827614725964713882837466333) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL10_6 : candidateL (5, 0) (3, 0) = (-395381566874099939446606805743666751898405520515 / 459639595185521595282476396423067128994887252581) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL10_7 : candidateL (5, 0) (3, 1) = (153924376805813327137929980819774844198685503004029891400 / 375007663152405554585531349956644964906433619127050197501) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL10_8 : candidateL (5, 0) (4, 0) = (-418511988661308992384344618077388041841879014230870225058111931 / 424474898899013641482684884746354014382887871630229585786663754) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL10_9 : candidateL (5, 0) (4, 1) = (995184858680915373295278838219584210956421626348218220266342270487890 / 25090872571337429160135043483916533178064517325841307114581132254283823) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL10_10 : candidateL (5, 0) (5, 0) = 1 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL10_11 : candidateL (5, 0) (5, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL10_12 : candidateL (5, 0) (6, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL10_13 : candidateL (5, 0) (6, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL11_0 : candidateL (5, 1) (0, 0) = (-72961 / 1289312) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL11_1 : candidateL (5, 1) (0, 1) = (961331630499 / 11215980676550) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL11_2 : candidateL (5, 1) (1, 0) = (-32032173525700247729 / 71843988576751219336) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL11_3 : candidateL (5, 1) (1, 1) = (-2167345942005582819595022475 / 12492540588338704518800002081) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL11_4 : candidateL (5, 1) (2, 0) = (-117911742648663944742229728136983 / 14450013357927758508557252602920034) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL11_5 : candidateL (5, 1) (2, 1) = (1035557610366169671918706921727060864895700 / 2022181064930105482844177894141648512398999) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL11_6 : candidateL (5, 1) (3, 0) = (-373197244156934918901659812780057689580348693313 / 9192791903710431905649527928461342579897745051620) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL11_7 : candidateL (5, 1) (3, 1) = (-244773453665693624607845985765913971338141997267913060685 / 375007663152405554585531349956644964906433619127050197501) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL11_8 : candidateL (5, 1) (4, 0) = (-76684781890375570006490451043388756226762834123962591862096887 / 848949797798027282965369769492708028765775743260459171573327508) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL11_9 : candidateL (5, 1) (4, 1) = (-24562176802413934911961552334111248363768044824940777721983989912800811 / 25090872571337429160135043483916533178064517325841307114581132254283823) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL11_10 : candidateL (5, 1) (5, 0) = (-15861884854294007646924422317902824971841402335897956823467793802612326586551 / 41014374660854667878507189207915678980618086627995706154057710444821778608136) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL11_11 : candidateL (5, 1) (5, 1) = 1 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL11_12 : candidateL (5, 1) (6, 0) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL11_13 : candidateL (5, 1) (6, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL12_0 : candidateL (6, 0) (0, 0) = (-77929 / 644656) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL12_1 : candidateL (6, 0) (0, 1) = (-58862425749 / 86276774435) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL12_2 : candidateL (6, 0) (1, 0) = (-12749519354280966595 / 107765982865126829004) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL12_3 : candidateL (6, 0) (1, 1) = (-6195060098986231368778366390 / 12492540588338704518800002081) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL12_4 : candidateL (6, 0) (2, 0) = (-8207910701105842198083560899068125 / 28900026715855517017114505205840068) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL12_5 : candidateL (6, 0) (2, 1) = (101190911451968330332035639076595330157250 / 2022181064930105482844177894141648512398999) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL12_6 : candidateL (6, 0) (3, 0) = (1481608688443642533150239588516628929466755877079 / 2298197975927607976412381982115335644974436262905) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL12_7 : candidateL (6, 0) (3, 1) = (26125086905646644928682070581918962937636951805672443040 / 16304681006626328460240493476375868039410157353350008587) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL12_8 : candidateL (6, 0) (4, 0) = (-415923720106231540815666519137077130588611381708435939135185871 / 424474898899013641482684884746354014382887871630229585786663754) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL12_9 : candidateL (6, 0) (4, 1) = (-3229986311950197841321468040141510036929059658587265407410578212373970 / 25090872571337429160135043483916533178064517325841307114581132254283823) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL12_10 : candidateL (6, 0) (5, 0) = (-2930668166902886757249461545391970058065864983979995936471401380758273658922 / 1708932277535611161604466216996486624192420276166487756419071268534240775339) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL12_11 : candidateL (6, 0) (5, 1) = (39385514097272757424670998264473391265038841807038068906063020144257523364189220440 / 72005418652164327363395546271999275939356844299234327631692927536040549645494641653) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL12_12 : candidateL (6, 0) (6, 0) = 1 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL12_13 : candidateL (6, 0) (6, 1) = 0 := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL13_0 : candidateL (6, 1) (0, 0) = (-2312183 / 6446560) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL13_1 : candidateL (6, 1) (0, 1) = (-5253498428799 / 11215980676550) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL13_2 : candidateL (6, 1) (1, 0) = (5578811181566492429 / 71843988576751219336) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL13_3 : candidateL (6, 1) (1, 1) = (5096009233324776140834077887 / 12492540588338704518800002081) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL13_4 : candidateL (6, 1) (2, 0) = (-38053059911326675281393415452469307 / 72250066789638792542786263014600170) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL13_5 : candidateL (6, 1) (2, 1) = (-680234394819367118905830595145839557433532 / 2022181064930105482844177894141648512398999) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL13_6 : candidateL (6, 1) (3, 0) = (12369968046338931299509453089589620064393161255797 / 45963959518552159528247639642306712899488725258100) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL13_7 : candidateL (6, 1) (3, 1) = (253864059533980470464924124575486995199235045446628525253 / 375007663152405554585531349956644964906433619127050197501) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL13_8 : candidateL (6, 1) (4, 0) = (-27215609983101657847010180419097673250763090020518218082245756 / 212237449449506820741342442373177007191443935815114792893331877) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL13_9 : candidateL (6, 1) (4, 1) = (-22853054902170377862181129790312730972489803632068102088417474246784864 / 25090872571337429160135043483916533178064517325841307114581132254283823) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL13_10 : candidateL (6, 1) (5, 0) = (8584337209882713526193672175516869174655990492063149542235685087396641048587 / 10253593665213666969626797301978919745154521656998926538514427611205444652034) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL13_11 : candidateL (6, 1) (5, 1) = (-41433546746906250106807660726981473005072983385139234310030050508462053783194903404 / 72005418652164327363395546271999275939356844299234327631692927536040549645494641653) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL13_12 : candidateL (6, 1) (6, 0) = (-4808193425945510035421927306194591794952505960892421860711429747502413299887431199793927 / 14662667265873598278860238543162383562526178762622784477026400106384834829385909881452101) := rfl

/-- Exact rational entry of the unit lower factor `candidateL` at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL13_13 : candidateL (6, 1) (6, 1) = 1 := rfl

/-- Exact rational diagonal pivot of `candidateD` at coordinate `(0, 0)`. -/
@[simp] theorem lookupD0 : candidateD (0, 0) = (120873 / 12500000) := rfl

/-- Exact rational diagonal pivot of `candidateD` at coordinate `(0, 1)`. -/
@[simp] theorem lookupD1 : candidateD (0, 1) = (224319613531 / 77358720000000) := rfl

/-- Exact rational diagonal pivot of `candidateD` at coordinate `(1, 0)`. -/
@[simp] theorem lookupD2 : candidateD (1, 0) = (26941495716281707251 / 2803995169137500000000) := rfl

/-- Exact rational diagonal pivot of `candidateD` at coordinate `(1, 1)`. -/
@[simp] theorem lookupD3 : candidateD (1, 1) = (12492540588338704518800002081 / 4310639314605073160160000000000) := rfl

/-- Exact rational diagonal pivot of `candidateD` at coordinate `(2, 0)`. -/
@[simp] theorem lookupD4 : candidateD (2, 0) = (7225006678963879254278626301460017 / 624627029416935225940000104050000000) := rfl

/-- Exact rational diagonal pivot of `candidateD` at coordinate `(2, 1)`. -/
@[simp] theorem lookupD5 : candidateD (2, 1) = (2022181064930105482844177894141648512398999 / 578000534317110340342290104116801360000000000) := rfl

/-- Exact rational diagonal pivot of `candidateD` at coordinate `(3, 0)`. -/
@[simp] theorem lookupD6 : candidateD (3, 0) = (459639595185521595282476396423067128994887252581 / 40443621298602109656883557882832970247979980000000) := rfl

/-- Exact rational diagonal pivot of `candidateD` at coordinate `(3, 1)`. -/
@[simp] theorem lookupD7 : candidateD (3, 1) = (375007663152405554585531349956644964906433619127050197501 / 91927919037104319056495279284613425798977450516200000000000) := rfl

/-- Exact rational diagonal pivot of `candidateD` at coordinate `(4, 0)`. -/
@[simp] theorem lookupD8 : candidateD (4, 0) = (70745816483168940247114147457725669063814645271704930964443959 / 4166751812804506162061459443962721832293706879189446638900000000) := rfl

/-- Exact rational diagonal pivot of `candidateD` at coordinate `(4, 1)`. -/
@[simp] theorem lookupD9 : candidateD (4, 1) = (25090872571337429160135043483916533178064517325841307114581132254283823 / 5093698786788163697792218616956248172594654459562755029439965048000000000) := rfl

/-- Exact rational diagonal pivot of `candidateD` at coordinate `(5, 0)`. -/
@[simp] theorem lookupD10 : candidateD (5, 0) = (5126796832606833484813398650989459872577260828499463269257213805602722326017 / 1254543628566871458006752174195826658903225866292065355729056612714191150000000) := rfl

/-- Exact rational diagonal pivot of `candidateD` at coordinate `(5, 1)`. -/
@[simp] theorem lookupD11 : candidateD (5, 1) = (72005418652164327363395546271999275939356844299234327631692927536040549645494641653 / 82028749321709335757014378415831357961236173255991412308115420889643557216272000000000) := rfl

/-- Exact rational diagonal pivot of `candidateD` at coordinate `(6, 0)`. -/
@[simp] theorem lookupD12 : candidateD (6, 0) = (14662667265873598278860238543162383562526178762622784477026400106384834829385909881452101 / 7200541865216432736339554627199927593935684429923432763169292753604054964549464165300000000) := rfl

/-- Exact rational diagonal pivot of `candidateD` at coordinate `(6, 1)`. -/
@[simp] theorem lookupD13 : candidateD (6, 1) = (12837243680104586478352254018700368576485246025441578970876127661254378512029263349263701260229 / 14662667265873598278860238543162383562526178762622784477026400106384834829385909881452101000000000) := rfl

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.Descent

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.Descent

/-- Exact entry of the rational descent matrix at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK0_0 : candidateK (0, 0) (0, 0) = (3926439 / 1250000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK0_1 : candidateK (0, 0) (0, 1) = (989663 / 2400000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK0_2 : candidateK (0, 0) (1, 0) = (-10855219 / 2000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK0_3 : candidateK (0, 0) (1, 1) = (-7054425209 / 6000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK0_4 : candidateK (0, 0) (2, 0) = (-3795193 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK0_5 : candidateK (0, 0) (2, 1) = (542438513 / 400000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK0_6 : candidateK (0, 0) (3, 0) = (92536843 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK0_7 : candidateK (0, 0) (3, 1) = (-1116259227 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK0_8 : candidateK (0, 0) (4, 0) = (-26536701 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK0_9 : candidateK (0, 0) (4, 1) = (-1211312239 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK0_10 : candidateK (0, 0) (5, 0) = (175693 / 800000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK0_11 : candidateK (0, 0) (5, 1) = (1339159969 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK0_12 : candidateK (0, 0) (6, 0) = (-12650727 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK0_13 : candidateK (0, 0) (6, 1) = (150821561 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK0_14 : candidateK (0, 0) (7, 0) = (-2502637 / 2500000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK0_15 : candidateK (0, 0) (7, 1) = (200012567 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK0_16 : candidateK (0, 0) (8, 0) = (769927 / 2500000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK0_17 : candidateK (0, 0) (8, 1) = (-717316127 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK1_0 : candidateK (0, 1) (0, 0) = (989663 / 2400000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK1_1 : candidateK (0, 1) (0, 1) = (181933127 / 250000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK1_2 : candidateK (0, 1) (1, 0) = (-4338513333 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK1_3 : candidateK (0, 1) (1, 1) = (-1318771633 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK1_4 : candidateK (0, 1) (2, 0) = (15563653 / 60000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK1_5 : candidateK (0, 1) (2, 1) = (-20618837 / 80000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK1_6 : candidateK (0, 1) (3, 0) = (6472026433 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK1_7 : candidateK (0, 1) (3, 1) = (-250996881 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK1_8 : candidateK (0, 1) (4, 0) = (-2587887 / 2500000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK1_9 : candidateK (0, 1) (4, 1) = (-198640463 / 400000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK1_10 : candidateK (0, 1) (5, 0) = (-46089 / 2000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK1_11 : candidateK (0, 1) (5, 1) = (774265751 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK1_12 : candidateK (0, 1) (6, 0) = (2078807 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK1_13 : candidateK (0, 1) (6, 1) = (25877267 / 125000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK1_14 : candidateK (0, 1) (7, 0) = (-18622063 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK1_15 : candidateK (0, 1) (7, 1) = (348008459 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK1_16 : candidateK (0, 1) (8, 0) = (-15357991 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(0, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK1_17 : candidateK (0, 1) (8, 1) = (-529102333 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK2_0 : candidateK (1, 0) (0, 0) = (-10855219 / 2000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK2_1 : candidateK (1, 0) (0, 1) = (-4338513333 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK2_2 : candidateK (1, 0) (1, 0) = (159499529 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK2_3 : candidateK (1, 0) (1, 1) = (10400633803 / 3000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK2_4 : candidateK (1, 0) (2, 0) = (-59184843 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK2_5 : candidateK (1, 0) (2, 1) = (-15623772467 / 6000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK2_6 : candidateK (1, 0) (3, 0) = (-55597171 / 4000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK2_7 : candidateK (1, 0) (3, 1) = (133225913 / 50000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK2_8 : candidateK (1, 0) (4, 0) = (82427149 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK2_9 : candidateK (1, 0) (4, 1) = (39839541 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK2_10 : candidateK (1, 0) (5, 0) = (-423479 / 800000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK2_11 : candidateK (1, 0) (5, 1) = (-728569 / 160000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK2_12 : candidateK (1, 0) (6, 0) = (327849 / 160000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK2_13 : candidateK (1, 0) (6, 1) = (8410359 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK2_14 : candidateK (1, 0) (7, 0) = (-327987 / 2000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK2_15 : candidateK (1, 0) (7, 1) = (-720677 / 800000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK2_16 : candidateK (1, 0) (8, 0) = (23512079 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK2_17 : candidateK (1, 0) (8, 1) = (30813587 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK3_0 : candidateK (1, 1) (0, 0) = (-7054425209 / 6000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK3_1 : candidateK (1, 1) (0, 1) = (-1318771633 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK3_2 : candidateK (1, 1) (1, 0) = (10400633803 / 3000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK3_3 : candidateK (1, 1) (1, 1) = (3139212641 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK3_4 : candidateK (1, 1) (2, 0) = (-2505824989 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK3_5 : candidateK (1, 1) (2, 1) = (-1518912019 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK3_6 : candidateK (1, 1) (3, 0) = (-1711904193 / 500000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK3_7 : candidateK (1, 1) (3, 1) = (115896837 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK3_8 : candidateK (1, 1) (4, 0) = (4172755977 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK3_9 : candidateK (1, 1) (4, 1) = (3517497 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK3_10 : candidateK (1, 1) (5, 0) = (-87087103 / 250000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK3_11 : candidateK (1, 1) (5, 1) = (-104732131 / 80000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK3_12 : candidateK (1, 1) (6, 0) = (159508751 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK3_13 : candidateK (1, 1) (6, 1) = (220195267 / 500000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK3_14 : candidateK (1, 1) (7, 0) = (14165477 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK3_15 : candidateK (1, 1) (7, 1) = (-66169397 / 500000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK3_16 : candidateK (1, 1) (8, 0) = (964965721 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(1, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK3_17 : candidateK (1, 1) (8, 1) = (39448533 / 50000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK4_0 : candidateK (2, 0) (0, 0) = (-3795193 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK4_1 : candidateK (2, 0) (0, 1) = (15563653 / 60000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK4_2 : candidateK (2, 0) (1, 0) = (-59184843 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK4_3 : candidateK (2, 0) (1, 1) = (-2505824989 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK4_4 : candidateK (2, 0) (2, 0) = (172515093 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK4_5 : candidateK (2, 0) (2, 1) = (18866212241 / 6000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK4_6 : candidateK (2, 0) (3, 0) = (-99130827 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK4_7 : candidateK (2, 0) (3, 1) = (-5868336873 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK4_8 : candidateK (2, 0) (4, 0) = (-13748689 / 1000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK4_9 : candidateK (2, 0) (4, 1) = (1720134901 / 500000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK4_10 : candidateK (2, 0) (5, 0) = (15288967 / 2500000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK4_11 : candidateK (2, 0) (5, 1) = (22425197 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK4_12 : candidateK (2, 0) (6, 0) = (-21767951 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK4_13 : candidateK (2, 0) (6, 1) = (-8698681 / 2000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK4_14 : candidateK (2, 0) (7, 0) = (26578337 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK4_15 : candidateK (2, 0) (7, 1) = (6125423 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK4_16 : candidateK (2, 0) (8, 0) = (-17740091 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK4_17 : candidateK (2, 0) (8, 1) = (-4586827 / 2000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK5_0 : candidateK (2, 1) (0, 0) = (542438513 / 400000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK5_1 : candidateK (2, 1) (0, 1) = (-20618837 / 80000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK5_2 : candidateK (2, 1) (1, 0) = (-15623772467 / 6000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK5_3 : candidateK (2, 1) (1, 1) = (-1518912019 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK5_4 : candidateK (2, 1) (2, 0) = (18866212241 / 6000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK5_5 : candidateK (2, 1) (2, 1) = (4683271663 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK5_6 : candidateK (2, 1) (3, 0) = (-41833657 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK5_7 : candidateK (2, 1) (3, 1) = (-2223985719 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK5_8 : candidateK (2, 1) (4, 0) = (-29068501 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK5_9 : candidateK (2, 1) (4, 1) = (-2616127 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK5_10 : candidateK (2, 1) (5, 0) = (8871209677 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK5_11 : candidateK (2, 1) (5, 1) = (2631679 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK5_12 : candidateK (2, 1) (6, 0) = (-1245337 / 625000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK5_13 : candidateK (2, 1) (6, 1) = (-13300741 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK5_14 : candidateK (2, 1) (7, 0) = (1533097 / 2500000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK5_15 : candidateK (2, 1) (7, 1) = (354779 / 312500000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK5_16 : candidateK (2, 1) (8, 0) = (3547419 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(2, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK5_17 : candidateK (2, 1) (8, 1) = (-1892563 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK6_0 : candidateK (3, 0) (0, 0) = (92536843 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK6_1 : candidateK (3, 0) (0, 1) = (6472026433 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK6_2 : candidateK (3, 0) (1, 0) = (-55597171 / 4000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK6_3 : candidateK (3, 0) (1, 1) = (-1711904193 / 500000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK6_4 : candidateK (3, 0) (2, 0) = (-99130827 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK6_5 : candidateK (3, 0) (2, 1) = (-41833657 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK6_6 : candidateK (3, 0) (3, 0) = (170682071 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK6_7 : candidateK (3, 0) (3, 1) = (1113087187 / 500000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK6_8 : candidateK (3, 0) (4, 0) = (-219171183 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK6_9 : candidateK (3, 0) (4, 1) = (-5553811961 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK6_10 : candidateK (3, 0) (5, 0) = (-6814203 / 400000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK6_11 : candidateK (3, 0) (5, 1) = (13599221613 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK6_12 : candidateK (3, 0) (6, 0) = (104202629 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK6_13 : candidateK (3, 0) (6, 1) = (3210901 / 1000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK6_14 : candidateK (3, 0) (7, 0) = (-26563309 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK6_15 : candidateK (3, 0) (7, 1) = (-49239659 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK6_16 : candidateK (3, 0) (8, 0) = (-35522463 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK6_17 : candidateK (3, 0) (8, 1) = (113213 / 312500000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK7_0 : candidateK (3, 1) (0, 0) = (-1116259227 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK7_1 : candidateK (3, 1) (0, 1) = (-250996881 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK7_2 : candidateK (3, 1) (1, 0) = (133225913 / 50000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK7_3 : candidateK (3, 1) (1, 1) = (115896837 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK7_4 : candidateK (3, 1) (2, 0) = (-5868336873 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK7_5 : candidateK (3, 1) (2, 1) = (-2223985719 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK7_6 : candidateK (3, 1) (3, 0) = (1113087187 / 500000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK7_7 : candidateK (3, 1) (3, 1) = (331315003 / 125000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK7_8 : candidateK (3, 1) (4, 0) = (-43014771 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK7_9 : candidateK (3, 1) (4, 1) = (-419044057 / 400000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK7_10 : candidateK (3, 1) (5, 0) = (-27690857 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK7_11 : candidateK (3, 1) (5, 1) = (-880241 / 1250000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK7_12 : candidateK (3, 1) (6, 0) = (3029583733 / 500000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK7_13 : candidateK (3, 1) (6, 1) = (1032661 / 2000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK7_14 : candidateK (3, 1) (7, 0) = (-13040791 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK7_15 : candidateK (3, 1) (7, 1) = (-6695353 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK7_16 : candidateK (3, 1) (8, 0) = (-301837 / 1250000000) := rfl

/-- Exact entry of the rational descent matrix at row `(3, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK7_17 : candidateK (3, 1) (8, 1) = (4378961 / 2500000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK8_0 : candidateK (4, 0) (0, 0) = (-26536701 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK8_1 : candidateK (4, 0) (0, 1) = (-2587887 / 2500000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK8_2 : candidateK (4, 0) (1, 0) = (82427149 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK8_3 : candidateK (4, 0) (1, 1) = (4172755977 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK8_4 : candidateK (4, 0) (2, 0) = (-13748689 / 1000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK8_5 : candidateK (4, 0) (2, 1) = (-29068501 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK8_6 : candidateK (4, 0) (3, 0) = (-219171183 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK8_7 : candidateK (4, 0) (3, 1) = (-43014771 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK8_8 : candidateK (4, 0) (4, 0) = (37540709 / 1000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK8_9 : candidateK (4, 0) (4, 1) = (70453329 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK8_10 : candidateK (4, 0) (5, 0) = (-116427657 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK8_11 : candidateK (4, 0) (5, 1) = (-6846210273 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK8_12 : candidateK (4, 0) (6, 0) = (-51368313 / 2500000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK8_13 : candidateK (4, 0) (6, 1) = (855749037 / 125000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK8_14 : candidateK (4, 0) (7, 0) = (5544039 / 400000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK8_15 : candidateK (4, 0) (7, 1) = (4515853 / 2000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK8_16 : candidateK (4, 0) (8, 0) = (3991059 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK8_17 : candidateK (4, 0) (8, 1) = (-7617889 / 1250000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK9_0 : candidateK (4, 1) (0, 0) = (-1211312239 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK9_1 : candidateK (4, 1) (0, 1) = (-198640463 / 400000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK9_2 : candidateK (4, 1) (1, 0) = (39839541 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK9_3 : candidateK (4, 1) (1, 1) = (3517497 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK9_4 : candidateK (4, 1) (2, 0) = (1720134901 / 500000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK9_5 : candidateK (4, 1) (2, 1) = (-2616127 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK9_6 : candidateK (4, 1) (3, 0) = (-5553811961 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK9_7 : candidateK (4, 1) (3, 1) = (-419044057 / 400000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK9_8 : candidateK (4, 1) (4, 0) = (70453329 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK9_9 : candidateK (4, 1) (4, 1) = (3875731201 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK9_10 : candidateK (4, 1) (5, 0) = (-34440669 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK9_11 : candidateK (4, 1) (5, 1) = (-1327019601 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK9_12 : candidateK (4, 1) (6, 0) = (-28279929 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK9_13 : candidateK (4, 1) (6, 1) = (-9500077 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK9_14 : candidateK (4, 1) (7, 0) = (4338496799 / 500000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK9_15 : candidateK (4, 1) (7, 1) = (3489649 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK9_16 : candidateK (4, 1) (8, 0) = (-252843 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(4, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK9_17 : candidateK (4, 1) (8, 1) = (-67201 / 31250000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK10_0 : candidateK (5, 0) (0, 0) = (175693 / 800000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK10_1 : candidateK (5, 0) (0, 1) = (-46089 / 2000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK10_2 : candidateK (5, 0) (1, 0) = (-423479 / 800000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK10_3 : candidateK (5, 0) (1, 1) = (-87087103 / 250000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK10_4 : candidateK (5, 0) (2, 0) = (15288967 / 2500000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK10_5 : candidateK (5, 0) (2, 1) = (8871209677 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK10_6 : candidateK (5, 0) (3, 0) = (-6814203 / 400000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK10_7 : candidateK (5, 0) (3, 1) = (-27690857 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK10_8 : candidateK (5, 0) (4, 0) = (-116427657 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK10_9 : candidateK (5, 0) (4, 1) = (-34440669 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK10_10 : candidateK (5, 0) (5, 0) = (218262301 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK10_11 : candidateK (5, 0) (5, 1) = (29346099 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK10_12 : candidateK (5, 0) (6, 0) = (-7252517 / 2500000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK10_13 : candidateK (5, 0) (6, 1) = (-14595691353 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK10_14 : candidateK (5, 0) (7, 0) = (-51686991 / 2000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK10_15 : candidateK (5, 0) (7, 1) = (16292303 / 2000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK10_16 : candidateK (5, 0) (8, 0) = (11384479 / 2000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK10_17 : candidateK (5, 0) (8, 1) = (27818559 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK11_0 : candidateK (5, 1) (0, 0) = (1339159969 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK11_1 : candidateK (5, 1) (0, 1) = (774265751 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK11_2 : candidateK (5, 1) (1, 0) = (-728569 / 160000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK11_3 : candidateK (5, 1) (1, 1) = (-104732131 / 80000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK11_4 : candidateK (5, 1) (2, 0) = (22425197 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK11_5 : candidateK (5, 1) (2, 1) = (2631679 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK11_6 : candidateK (5, 1) (3, 0) = (13599221613 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK11_7 : candidateK (5, 1) (3, 1) = (-880241 / 1250000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK11_8 : candidateK (5, 1) (4, 0) = (-6846210273 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK11_9 : candidateK (5, 1) (4, 1) = (-1327019601 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK11_10 : candidateK (5, 1) (5, 0) = (29346099 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK11_11 : candidateK (5, 1) (5, 1) = (7818813547 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK11_12 : candidateK (5, 1) (6, 0) = (7311217 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK11_13 : candidateK (5, 1) (6, 1) = (-472229993 / 500000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK11_14 : candidateK (5, 1) (7, 0) = (-16816941 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK11_15 : candidateK (5, 1) (7, 1) = (-12269171 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK11_16 : candidateK (5, 1) (8, 0) = (311810599 / 400000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(5, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK11_17 : candidateK (5, 1) (8, 1) = (702827 / 2000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK12_0 : candidateK (6, 0) (0, 0) = (-12650727 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK12_1 : candidateK (6, 0) (0, 1) = (2078807 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK12_2 : candidateK (6, 0) (1, 0) = (327849 / 160000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK12_3 : candidateK (6, 0) (1, 1) = (159508751 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK12_4 : candidateK (6, 0) (2, 0) = (-21767951 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK12_5 : candidateK (6, 0) (2, 1) = (-1245337 / 625000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK12_6 : candidateK (6, 0) (3, 0) = (104202629 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK12_7 : candidateK (6, 0) (3, 1) = (3029583733 / 500000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK12_8 : candidateK (6, 0) (4, 0) = (-51368313 / 2500000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK12_9 : candidateK (6, 0) (4, 1) = (-28279929 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK12_10 : candidateK (6, 0) (5, 0) = (-7252517 / 2500000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK12_11 : candidateK (6, 0) (5, 1) = (7311217 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK12_12 : candidateK (6, 0) (6, 0) = (371485861 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK12_13 : candidateK (6, 0) (6, 1) = (20979931 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK12_14 : candidateK (6, 0) (7, 0) = (-455743847 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK12_15 : candidateK (6, 0) (7, 1) = (-6405985717 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK12_16 : candidateK (6, 0) (8, 0) = (-304707 / 80000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK12_17 : candidateK (6, 0) (8, 1) = (104081599 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK13_0 : candidateK (6, 1) (0, 0) = (150821561 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK13_1 : candidateK (6, 1) (0, 1) = (25877267 / 125000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK13_2 : candidateK (6, 1) (1, 0) = (8410359 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK13_3 : candidateK (6, 1) (1, 1) = (220195267 / 500000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK13_4 : candidateK (6, 1) (2, 0) = (-8698681 / 2000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK13_5 : candidateK (6, 1) (2, 1) = (-13300741 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK13_6 : candidateK (6, 1) (3, 0) = (3210901 / 1000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK13_7 : candidateK (6, 1) (3, 1) = (1032661 / 2000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK13_8 : candidateK (6, 1) (4, 0) = (855749037 / 125000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK13_9 : candidateK (6, 1) (4, 1) = (-9500077 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK13_10 : candidateK (6, 1) (5, 0) = (-14595691353 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK13_11 : candidateK (6, 1) (5, 1) = (-472229993 / 500000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK13_12 : candidateK (6, 1) (6, 0) = (20979931 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK13_13 : candidateK (6, 1) (6, 1) = (9715388591 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK13_14 : candidateK (6, 1) (7, 0) = (-6211379 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK13_15 : candidateK (6, 1) (7, 1) = (-2913642159 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK13_16 : candidateK (6, 1) (8, 0) = (-3788077 / 1000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(6, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK13_17 : candidateK (6, 1) (8, 1) = (-5720063 / 2500000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK14_0 : candidateK (7, 0) (0, 0) = (-2502637 / 2500000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK14_1 : candidateK (7, 0) (0, 1) = (-18622063 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK14_2 : candidateK (7, 0) (1, 0) = (-327987 / 2000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK14_3 : candidateK (7, 0) (1, 1) = (14165477 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK14_4 : candidateK (7, 0) (2, 0) = (26578337 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK14_5 : candidateK (7, 0) (2, 1) = (1533097 / 2500000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK14_6 : candidateK (7, 0) (3, 0) = (-26563309 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK14_7 : candidateK (7, 0) (3, 1) = (-13040791 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK14_8 : candidateK (7, 0) (4, 0) = (5544039 / 400000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK14_9 : candidateK (7, 0) (4, 1) = (4338496799 / 500000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK14_10 : candidateK (7, 0) (5, 0) = (-51686991 / 2000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK14_11 : candidateK (7, 0) (5, 1) = (-16816941 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK14_12 : candidateK (7, 0) (6, 0) = (-455743847 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK14_13 : candidateK (7, 0) (6, 1) = (-6211379 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK14_14 : candidateK (7, 0) (7, 0) = (474598673 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK14_15 : candidateK (7, 0) (7, 1) = (21332463 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK14_16 : candidateK (7, 0) (8, 0) = (-69377969 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK14_17 : candidateK (7, 0) (8, 1) = (-23089536173 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK15_0 : candidateK (7, 1) (0, 0) = (200012567 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK15_1 : candidateK (7, 1) (0, 1) = (348008459 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK15_2 : candidateK (7, 1) (1, 0) = (-720677 / 800000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK15_3 : candidateK (7, 1) (1, 1) = (-66169397 / 500000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK15_4 : candidateK (7, 1) (2, 0) = (6125423 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK15_5 : candidateK (7, 1) (2, 1) = (354779 / 312500000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK15_6 : candidateK (7, 1) (3, 0) = (-49239659 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK15_7 : candidateK (7, 1) (3, 1) = (-6695353 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK15_8 : candidateK (7, 1) (4, 0) = (4515853 / 2000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK15_9 : candidateK (7, 1) (4, 1) = (3489649 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK15_10 : candidateK (7, 1) (5, 0) = (16292303 / 2000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK15_11 : candidateK (7, 1) (5, 1) = (-12269171 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK15_12 : candidateK (7, 1) (6, 0) = (-6405985717 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK15_13 : candidateK (7, 1) (6, 1) = (-2913642159 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK15_14 : candidateK (7, 1) (7, 0) = (21332463 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK15_15 : candidateK (7, 1) (7, 1) = (1686428671 / 400000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK15_16 : candidateK (7, 1) (8, 0) = (-1640463 / 4000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(7, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK15_17 : candidateK (7, 1) (8, 1) = (-2603595067 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK16_0 : candidateK (8, 0) (0, 0) = (769927 / 2500000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK16_1 : candidateK (8, 0) (0, 1) = (-15357991 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK16_2 : candidateK (8, 0) (1, 0) = (23512079 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK16_3 : candidateK (8, 0) (1, 1) = (964965721 / 1000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK16_4 : candidateK (8, 0) (2, 0) = (-17740091 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK16_5 : candidateK (8, 0) (2, 1) = (3547419 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK16_6 : candidateK (8, 0) (3, 0) = (-35522463 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK16_7 : candidateK (8, 0) (3, 1) = (-301837 / 1250000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK16_8 : candidateK (8, 0) (4, 0) = (3991059 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK16_9 : candidateK (8, 0) (4, 1) = (-252843 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK16_10 : candidateK (8, 0) (5, 0) = (11384479 / 2000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK16_11 : candidateK (8, 0) (5, 1) = (311810599 / 400000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK16_12 : candidateK (8, 0) (6, 0) = (-304707 / 80000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK16_13 : candidateK (8, 0) (6, 1) = (-3788077 / 1000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK16_14 : candidateK (8, 0) (7, 0) = (-69377969 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK16_15 : candidateK (8, 0) (7, 1) = (-1640463 / 4000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK16_16 : candidateK (8, 0) (8, 0) = (65820423 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK16_17 : candidateK (8, 0) (8, 1) = (6087867 / 1250000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK17_0 : candidateK (8, 1) (0, 0) = (-717316127 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK17_1 : candidateK (8, 1) (0, 1) = (-529102333 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK17_2 : candidateK (8, 1) (1, 0) = (30813587 / 20000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK17_3 : candidateK (8, 1) (1, 1) = (39448533 / 50000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK17_4 : candidateK (8, 1) (2, 0) = (-4586827 / 2000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK17_5 : candidateK (8, 1) (2, 1) = (-1892563 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK17_6 : candidateK (8, 1) (3, 0) = (113213 / 312500000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK17_7 : candidateK (8, 1) (3, 1) = (4378961 / 2500000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK17_8 : candidateK (8, 1) (4, 0) = (-7617889 / 1250000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK17_9 : candidateK (8, 1) (4, 1) = (-67201 / 31250000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK17_10 : candidateK (8, 1) (5, 0) = (27818559 / 5000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK17_11 : candidateK (8, 1) (5, 1) = (702827 / 2000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK17_12 : candidateK (8, 1) (6, 0) = (104081599 / 10000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK17_13 : candidateK (8, 1) (6, 1) = (-5720063 / 2500000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK17_14 : candidateK (8, 1) (7, 0) = (-23089536173 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK17_15 : candidateK (8, 1) (7, 1) = (-2603595067 / 2000000000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK17_16 : candidateK (8, 1) (8, 0) = (6087867 / 1250000000) := rfl

/-- Exact entry of the rational descent matrix at row `(8, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK17_17 : candidateK (8, 1) (8, 1) = (7040162709 / 1000000000000) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL0_0 : candidateL (0, 0) (0, 0) = 1 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL0_1 : candidateL (0, 0) (0, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL0_2 : candidateL (0, 0) (1, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL0_3 : candidateL (0, 0) (1, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL0_4 : candidateL (0, 0) (2, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL0_5 : candidateL (0, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL0_6 : candidateL (0, 0) (3, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL0_7 : candidateL (0, 0) (3, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL0_8 : candidateL (0, 0) (4, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL0_9 : candidateL (0, 0) (4, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL0_10 : candidateL (0, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL0_11 : candidateL (0, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL0_12 : candidateL (0, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL0_13 : candidateL (0, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL0_14 : candidateL (0, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL0_15 : candidateL (0, 0) (7, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL0_16 : candidateL (0, 0) (8, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL0_17 : candidateL (0, 0) (8, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL1_0 : candidateL (0, 1) (0, 0) = (24741575 / 188469072) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL1_1 : candidateL (0, 1) (0, 1) = 1 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL1_2 : candidateL (0, 1) (1, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL1_3 : candidateL (0, 1) (1, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL1_4 : candidateL (0, 1) (2, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL1_5 : candidateL (0, 1) (2, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL1_6 : candidateL (0, 1) (3, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL1_7 : candidateL (0, 1) (3, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL1_8 : candidateL (0, 1) (4, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL1_9 : candidateL (0, 1) (4, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL1_10 : candidateL (0, 1) (5, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL1_11 : candidateL (0, 1) (5, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL1_12 : candidateL (0, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL1_13 : candidateL (0, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL1_14 : candidateL (0, 1) (7, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL1_15 : candidateL (0, 1) (7, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL1_16 : candidateL (0, 1) (8, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(0, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL1_17 : candidateL (0, 1) (8, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL2_0 : candidateL (1, 0) (0, 0) = (-54276095 / 31411512) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL2_1 : candidateL (1, 0) (0, 1) = (-411825275025158982 / 190428967333473239) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL2_2 : candidateL (1, 0) (1, 0) = 1 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL2_3 : candidateL (1, 0) (1, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL2_4 : candidateL (1, 0) (2, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL2_5 : candidateL (1, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL2_6 : candidateL (1, 0) (3, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL2_7 : candidateL (1, 0) (3, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL2_8 : candidateL (1, 0) (4, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL2_9 : candidateL (1, 0) (4, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL2_10 : candidateL (1, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL2_11 : candidateL (1, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL2_12 : candidateL (1, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL2_13 : candidateL (1, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL2_14 : candidateL (1, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL2_15 : candidateL (1, 0) (7, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL2_16 : candidateL (1, 0) (8, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL2_17 : candidateL (1, 0) (8, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL3_0 : candidateL (1, 1) (0, 0) = (-7054425209 / 18846907200) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL3_1 : candidateL (1, 1) (0, 1) = (-571105407163939553 / 761715869333892956) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL3_2 : candidateL (1, 1) (1, 0) = (1568108432582727903161367649 / 15635853654818859285698855328) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL3_3 : candidateL (1, 1) (1, 1) = 1 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL3_4 : candidateL (1, 1) (2, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL3_5 : candidateL (1, 1) (2, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL3_6 : candidateL (1, 1) (3, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL3_7 : candidateL (1, 1) (3, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL3_8 : candidateL (1, 1) (4, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL3_9 : candidateL (1, 1) (4, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL3_10 : candidateL (1, 1) (5, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL3_11 : candidateL (1, 1) (5, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL3_12 : candidateL (1, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL3_13 : candidateL (1, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL3_14 : candidateL (1, 1) (7, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL3_15 : candidateL (1, 1) (7, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL3_16 : candidateL (1, 1) (8, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(1, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL3_17 : candidateL (1, 1) (8, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL4_0 : candidateL (2, 0) (0, 0) = (-3795193 / 62823024) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL4_1 : candidateL (2, 0) (0, 1) = (80374109864673525 / 190428967333473239) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL4_2 : candidateL (2, 0) (1, 0) = (-2144811760877124532919673575 / 1302987804568238273808237944) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL4_3 : candidateL (2, 0) (1, 1) = (-16876490192506507553220877349213703374100 / 6721449777766978436695925744481937813681) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL4_4 : candidateL (2, 0) (2, 0) = 1 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL4_5 : candidateL (2, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL4_6 : candidateL (2, 0) (3, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL4_7 : candidateL (2, 0) (3, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL4_8 : candidateL (2, 0) (4, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL4_9 : candidateL (2, 0) (4, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL4_10 : candidateL (2, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL4_11 : candidateL (2, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL4_12 : candidateL (2, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL4_13 : candidateL (2, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL4_14 : candidateL (2, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL4_15 : candidateL (2, 0) (7, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL4_16 : candidateL (2, 0) (8, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL4_17 : candidateL (2, 0) (8, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL5_0 : candidateL (2, 1) (0, 0) = (542438513 / 1256460480) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL5_1 : candidateL (2, 1) (0, 1) = (-492762727917364425 / 761715869333892956) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL5_2 : candidateL (2, 1) (1, 0) = (-5498696112157943264694407827 / 15635853654818859285698855328) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL5_3 : candidateL (2, 1) (1, 1) = (-4295990056651731265142377957616243383555 / 6721449777766978436695925744481937813681) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL5_4 : candidateL (2, 1) (2, 0) = (3763927418542626566643897316531265689500066698917 / 44810229857417544399892742880368188106694657642600) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL5_5 : candidateL (2, 1) (2, 1) = 1 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL5_6 : candidateL (2, 1) (3, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL5_7 : candidateL (2, 1) (3, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL5_8 : candidateL (2, 1) (4, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL5_9 : candidateL (2, 1) (4, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL5_10 : candidateL (2, 1) (5, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL5_11 : candidateL (2, 1) (5, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL5_12 : candidateL (2, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL5_13 : candidateL (2, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL5_14 : candidateL (2, 1) (7, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL5_15 : candidateL (2, 1) (7, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL5_16 : candidateL (2, 1) (8, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(2, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL5_17 : candidateL (2, 1) (8, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL6_0 : candidateL (3, 0) (0, 0) = (92536843 / 62823024) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL6_1 : candidateL (3, 0) (0, 1) = (743119568739155757 / 190428967333473239) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL6_2 : candidateL (3, 0) (1, 0) = (-83733118088230941354408169 / 1302987804568238273808237944) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL6_3 : candidateL (3, 0) (1, 1) = (2823000604052449600214757990764204838900 / 6721449777766978436695925744481937813681) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL6_4 : candidateL (3, 0) (2, 0) = (-724954417732866886076210433783294011279894607541 / 448102298574175443998927428803681881066946576426) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL6_5 : candidateL (3, 0) (2, 1) = (-163172485607501282242668376169261146521014712647662969147700 / 65869033668542221995646422167171036227469910104492467412231) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL6_6 : candidateL (3, 0) (3, 0) = 1 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL6_7 : candidateL (3, 0) (3, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL6_8 : candidateL (3, 0) (4, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL6_9 : candidateL (3, 0) (4, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL6_10 : candidateL (3, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL6_11 : candidateL (3, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL6_12 : candidateL (3, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL6_13 : candidateL (3, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL6_14 : candidateL (3, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL6_15 : candidateL (3, 0) (7, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL6_16 : candidateL (3, 0) (8, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL6_17 : candidateL (3, 0) (8, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL7_0 : candidateL (3, 1) (0, 0) = (-124028803 / 698033600) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL7_1 : candidateL (3, 1) (0, 1) = (-8437344794015103 / 108816552761984708) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL7_2 : candidateL (3, 1) (1, 0) = (2417948090808234153973173307 / 5211951218272953095232951776) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL7_3 : candidateL (3, 1) (1, 1) = (-142474993964559683921568128426076575577 / 292236946859433845073735901933997296247) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL7_4 : candidateL (3, 1) (2, 0) = (-16269519952980867859092821762967215959052001870751 / 44810229857417544399892742880368188106694657642600) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL7_5 : candidateL (3, 1) (2, 1) = (-41965042771402772771055418794502223561197161433541091303893 / 65869033668542221995646422167171036227469910104492467412231) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL7_6 : candidateL (3, 1) (3, 0) = (50432145120382814198867744648850495756723479847599740386751641589611 / 485835036986650274709960851496810564442452239396373714837208429089200) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL7_7 : candidateL (3, 1) (3, 1) = 1 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL7_8 : candidateL (3, 1) (4, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL7_9 : candidateL (3, 1) (4, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL7_10 : candidateL (3, 1) (5, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL7_11 : candidateL (3, 1) (5, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL7_12 : candidateL (3, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL7_13 : candidateL (3, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL7_14 : candidateL (3, 1) (7, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL7_15 : candidateL (3, 1) (7, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL7_16 : candidateL (3, 1) (8, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(3, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL7_17 : candidateL (3, 1) (8, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL8_0 : candidateL (4, 0) (0, 0) = (-8845567 / 20941008) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL8_1 : candidateL (4, 0) (0, 1) = (-243400013445212775 / 190428967333473239) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL8_2 : candidateL (4, 0) (1, 0) = (1556991165555255787054259125 / 1302987804568238273808237944) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL8_3 : candidateL (4, 0) (1, 1) = (24585203534634032204753847046591582266300 / 6721449777766978436695925744481937813681) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL8_4 : candidateL (4, 0) (2, 0) = (-3499852690308082716432036028695889786791376760 / 74683716429029240666487904800613646844491096071) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL8_5 : candidateL (4, 0) (2, 1) = (21037800280369827952875905749534409040475984608511477074000 / 65869033668542221995646422167171036227469910104492467412231) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL8_6 : candidateL (4, 0) (3, 0) = (-8106497734131061821003322441470422724452164062584768874087472627981 / 4858350369866502747099608514968105644424522393963737148372084290892) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL8_7 : candidateL (4, 0) (3, 1) = (-2274286355624583231179177970013046208176038957626780446549864991916084618023100 / 838744375740694428906995237567530808186171866983508167028682545534222529193009) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL8_8 : candidateL (4, 0) (4, 0) = 1 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL8_9 : candidateL (4, 0) (4, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL8_10 : candidateL (4, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL8_11 : candidateL (4, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL8_12 : candidateL (4, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL8_13 : candidateL (4, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL8_14 : candidateL (4, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL8_15 : candidateL (4, 0) (7, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL8_16 : candidateL (4, 0) (8, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL8_17 : candidateL (4, 0) (8, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL9_0 : candidateL (4, 1) (0, 0) = (-1211312239 / 3141151200) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL9_1 : candidateL (4, 1) (0, 1) = (-190872560095543245 / 380857934666946478) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL9_2 : candidateL (4, 1) (1, 0) = (-633077994420095089542704325 / 2605975609136476547616475888) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL9_3 : candidateL (4, 1) (1, 1) = (-2546156315638822409297601589280379646494 / 6721449777766978436695925744481937813681) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL9_4 : candidateL (4, 1) (2, 0) = (2453407023289016094352770352858727779344538712974 / 5601278732177193049986592860046023513336832205325) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL9_5 : candidateL (4, 1) (2, 1) = (-48882557685236621680188489536607676144678590890372953133144 / 65869033668542221995646422167171036227469910104492467412231) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL9_6 : candidateL (4, 1) (3, 0) = (-90945106379747286780315468699648712966081204172543147692267126286039 / 242917518493325137354980425748405282221226119698186857418604214544600) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL9_7 : candidateL (4, 1) (3, 1) = (-229904638548730391168251614088480670938995618916480754830657458166219816647694 / 279581458580231476302331745855843602728723955661169389009560848511407509731003) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL9_8 : candidateL (4, 1) (4, 0) = (121511712105653896408387859101592427128606283197491602913081433678411096121272804900619 / 988219711897363885484886801152537276089714047774104176974509615742075119693170179789500) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL9_9 : candidateL (4, 1) (4, 1) = 1 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL9_10 : candidateL (4, 1) (5, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL9_11 : candidateL (4, 1) (5, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL9_12 : candidateL (4, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL9_13 : candidateL (4, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL9_14 : candidateL (4, 1) (7, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL9_15 : candidateL (4, 1) (7, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL9_16 : candidateL (4, 1) (8, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(4, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL9_17 : candidateL (4, 1) (8, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL10_0 : candidateL (5, 0) (0, 0) = (4392325 / 62823024) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL10_1 : candidateL (5, 0) (0, 1) = (-14665241175446625 / 190428967333473239) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL10_2 : candidateL (5, 0) (1, 0) = (-99807103636984944810753625 / 1302987804568238273808237944) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL10_3 : candidateL (5, 0) (1, 1) = (-2615170858576470559801161918099821909100 / 6721449777766978436695925744481937813681) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL10_4 : candidateL (5, 0) (2, 0) = (337380798343462547046914829893823733618756396091 / 224051149287087721999463714401840940533473288213) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL10_5 : candidateL (5, 0) (2, 1) = (324003735617965461574145083047267676469428107383071700610800 / 65869033668542221995646422167171036227469910104492467412231) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL10_6 : candidateL (5, 0) (3, 0) = (13313182914600450624608285681162310604331587541813396895229779507 / 2429175184933251373549804257484052822212261196981868574186042145446) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL10_7 : candidateL (5, 0) (3, 1) = (1336268148934117015484786542777738982823959832699250272539512768047930875647000 / 838744375740694428906995237567530808186171866983508167028682545534222529193009) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL10_8 : candidateL (5, 0) (4, 0) = (-24962007135086194767166002125023217773827823633287221258447759805847120438112038186859 / 15811515390357822167758188818440596417435424764385666831592153851873201915090722876632) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL10_9 : candidateL (5, 0) (4, 1) = (-167492241806098309788099363005047158061697158303251898025775586203897385161706093614675103475375 / 118348072644119435826792928569303740718232098121432021917590245351059446692765740312203408214164) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL10_10 : candidateL (5, 0) (5, 0) = 1 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL10_11 : candidateL (5, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL10_12 : candidateL (5, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL10_13 : candidateL (5, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL10_14 : candidateL (5, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL10_15 : candidateL (5, 0) (7, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL10_16 : candidateL (5, 0) (8, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL10_17 : candidateL (5, 0) (8, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL11_0 : candidateL (5, 1) (0, 0) = (1339159969 / 3141151200) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL11_1 : candidateL (5, 1) (0, 1) = (48339523183860813 / 54408276380992354) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL11_2 : candidateL (5, 1) (1, 0) = (-720098032034458365102788057 / 2605975609136476547616475888) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL11_3 : candidateL (5, 1) (1, 1) = (-2480339041285368508738242945752950980726 / 6721449777766978436695925744481937813681) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL11_4 : candidateL (5, 1) (2, 0) = (-250609984280029331222981078486821085168826342991 / 5601278732177193049986592860046023513336832205325) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL11_5 : candidateL (5, 1) (2, 1) = (-13762423938768579194487804784648506418602459739151881649104 / 65869033668542221995646422167171036227469910104492467412231) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL11_6 : candidateL (5, 1) (3, 0) = (252968155459302856706709806657238105247916249480645268918403394798827 / 485835036986650274709960851496810564442452239396373714837208429089200) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL11_7 : candidateL (5, 1) (3, 1) = (-149468137397025282754241052741972796723540382343004380162012613798111364004629 / 279581458580231476302331745855843602728723955661169389009560848511407509731003) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL11_8 : candidateL (5, 1) (4, 0) = (-47778668153793270167787731889493881424172641500994093095436671356940076386077002332447 / 158115153903578221677581888184405964174354247643856668315921538518732019150907228766320) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL11_9 : candidateL (5, 1) (4, 1) = (-123390617280627799507150868150603277193207520293503976214955744302347124166865404972214270076025 / 236696145288238871653585857138607481436464196242864043835180490702118893385531480624406816428328) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL11_10 : candidateL (5, 1) (5, 0) = (3232488651322834073446799064975289808886763153895269542652746039645577840794043530377680538409862704623 / 52762976118317009105558938720833994573324952194653896550142686022970086972479066495312958485713571445578) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL11_11 : candidateL (5, 1) (5, 1) = 1 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL11_12 : candidateL (5, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL11_13 : candidateL (5, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL11_14 : candidateL (5, 1) (7, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL11_15 : candidateL (5, 1) (7, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL11_16 : candidateL (5, 1) (8, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(5, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL11_17 : candidateL (5, 1) (8, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL12_0 : candidateL (6, 0) (0, 0) = (-4216909 / 10470504) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL12_1 : candidateL (6, 0) (0, 1) = (76334148593036550 / 190428967333473239) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL12_2 : candidateL (6, 0) (1, 0) = (85135150728259342923123825 / 651493902284119136904118972) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL12_3 : candidateL (6, 0) (1, 1) = (-1467263404647722854004589539342102327400 / 6721449777766978436695925744481937813681) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL12_4 : candidateL (6, 0) (2, 0) = (-8002352938858313259533425817625022740981144334 / 13179479369828689529380218494225937678439605189) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL12_5 : candidateL (6, 0) (2, 1) = (-93603147991846953111794478899398657193313441573868764144800 / 65869033668542221995646422167171036227469910104492467412231) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL12_6 : candidateL (6, 0) (3, 0) = (7196400087203032921392612173472870274028665916935750876039046301713 / 4858350369866502747099608514968105644424522393963737148372084290892) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL12_7 : candidateL (6, 0) (3, 1) = (3502237810127278358444813234912304883541874371491327732657895552065684833339500 / 838744375740694428906995237567530808186171866983508167028682545534222529193009) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL12_8 : candidateL (6, 0) (4, 0) = (-13183745245021130597753272888365194061768715040668726505846154269779395994774906188811 / 39528788475894555419395472046101491043588561910964167078980384629683004787726807191580) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL12_9 : candidateL (6, 0) (4, 1) = (-159446832467252329545137119398103134387235710316624255641724957147889923464911131450125038599975 / 177522108966179153740189392853955611077348147182148032876385368026589170039148610468305112321246) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL12_10 : candidateL (6, 0) (5, 0) = (-35980973754329519946875807613819132530625542200119638856116649423256961270090212899144456415409703574474 / 26381488059158504552779469360416997286662476097326948275071343011485043486239533247656479242856785722789) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL12_11 : candidateL (6, 0) (5, 1) = (-74753420782615256236791655847726767400450804414256278671576851778671923013399147974556320623090002600902289919628 / 55570545143829581623307177578535490201088758693724170703307612500326834978248353847358029735849513324630026642217) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL12_12 : candidateL (6, 0) (6, 0) = 1 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL12_13 : candidateL (6, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL12_14 : candidateL (6, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL12_15 : candidateL (6, 0) (7, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL12_16 : candidateL (6, 0) (8, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL12_17 : candidateL (6, 0) (8, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL13_0 : candidateL (6, 1) (0, 0) = (13711051 / 571118400) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL13_1 : candidateL (6, 1) (0, 1) = (222904406985243027 / 761715869333892956) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL13_2 : candidateL (6, 1) (1, 0) = (2129194882699576061062046751 / 5211951218272953095232951776) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL13_3 : candidateL (6, 1) (1, 1) = (4467864673726647372879639008748959143053 / 6721449777766978436695925744481937813681) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL13_4 : candidateL (6, 1) (2, 0) = (-6261805741916191572991013686444099810734563644933 / 22405114928708772199946371440184094053347328821300) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL13_5 : candidateL (6, 1) (2, 1) = (-32349702554863989006386480533440926090545345071438243716038 / 65869033668542221995646422167171036227469910104492467412231) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL13_6 : candidateL (6, 1) (3, 0) = (-1490226482100631446193727279062314614467037967815937220626353724667 / 30364689811665642169372553218550660277653264962273357177325526818075) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL13_7 : candidateL (6, 1) (3, 1) = (-136236410397144513471113448422582112084568242945558609069765856290943841423456 / 279581458580231476302331745855843602728723955661169389009560848511407509731003) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL13_8 : candidateL (6, 1) (4, 0) = (1968401149449314428774590614737995582290752056976189949165182823942475137386827406359141 / 3952878847589455541939547204610149104358856191096416707898038462968300478772680719158000) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL13_9 : candidateL (6, 1) (4, 1) = (-854060297231362008525152274230510697851849594486821307511159595598341409680638421832089721280031 / 710088435864716614960757571415822444309392588728592131505541472106356680156594441873220449284984) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL13_10 : candidateL (6, 1) (5, 0) = (-44916486793306791299356521411911716674103072020227674892959577127149250971144663639260944266248642592851 / 188439200422560746805567638288692837761874829266621059107652450082036024901710951768974851734691326591350) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL13_11 : candidateL (6, 1) (5, 1) = (-56795305442599700735314956825174194447591777234888313919629779933876111911120214731285462723186362725456342962999 / 55570545143829581623307177578535490201088758693724170703307612500326834978248353847358029735849513324630026642217) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL13_12 : candidateL (6, 1) (6, 0) = (40701573702065380009261431204718703956468942490827166973385621635900372677515303917956057523035396146846510743871816387583 / 557385345094748654085537531467457663471004297899588614774535164416839519763838224258082526704096247802902821689491771913508) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL13_13 : candidateL (6, 1) (6, 1) = 1 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL13_14 : candidateL (6, 1) (7, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL13_15 : candidateL (6, 1) (7, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL13_16 : candidateL (6, 1) (8, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(6, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL13_17 : candidateL (6, 1) (8, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL14_0 : candidateL (7, 0) (0, 0) = (-2502637 / 7852878) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL14_1 : candidateL (7, 0) (0, 1) = (-226074711305200200 / 190428967333473239) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL14_2 : candidateL (7, 0) (1, 0) = (-172487760385770497604924825 / 162873475571029784226029743) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL14_3 : candidateL (7, 0) (1, 1) = (-5664809211354571063501313227491278364000 / 6721449777766978436695925744481937813681) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL14_4 : candidateL (7, 0) (2, 0) = (-84571448628755703629547237683434362495540472793 / 149367432858058481332975809601227293688982192142) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL14_5 : candidateL (7, 0) (2, 1) = (-87243189810913506385287125495940223771753346073789431378700 / 65869033668542221995646422167171036227469910104492467412231) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL14_6 : candidateL (7, 0) (3, 0) = (-4617808345740090101912606343955242516395573718101305770742301667079 / 4858350369866502747099608514968105644424522393963737148372084290892) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL14_7 : candidateL (7, 0) (3, 1) = (-2335059512493367249455016077090953953816269012213797011155087241555834503619700 / 838744375740694428906995237567530808186171866983508167028682545534222529193009) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL14_8 : candidateL (7, 0) (4, 0) = (22849457754899776945101858031630002713964868768705466624143337133677673731988094730593 / 15811515390357822167758188818440596417435424764385666831592153851873201915090722876632) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL14_9 : candidateL (7, 0) (4, 1) = (1363543171882103330929639426709457872679320894850207959660842366324126347455872359669349093665875 / 355044217932358307480378785707911222154696294364296065752770736053178340078297220936610224642492) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL14_10 : candidateL (7, 0) (5, 0) = (-2004190120156576845269858817283579921724220278962570008249600131599559366733079225197451917171238742483 / 26381488059158504552779469360416997286662476097326948275071343011485043486239533247656479242856785722789) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL14_11 : candidateL (7, 0) (5, 1) = (32926853653279183445075652732024858292550542214248035922713806819670891609198310593451016849015380829989352753594 / 55570545143829581623307177578535490201088758693724170703307612500326834978248353847358029735849513324630026642217) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL14_12 : candidateL (7, 0) (6, 0) = (-412582634250251773409427516729166730207859425495074526657155906057239410274768240851908132269772959506085418204545038020567 / 278692672547374327042768765733728831735502148949794307387267582208419759881919112129041263352048123901451410844745885956754) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL14_13 : candidateL (7, 0) (6, 1) = (528061731257838640138358824298395037866357963611218903592903273480631777144961975173948108396337144799385883192857041010635147579900 / 4526612405321093295813356636943641788237338895353062156753182098693064229713783418964730609637089091067509677192763418578463413405981) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL14_14 : candidateL (7, 0) (7, 0) = 1 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL14_15 : candidateL (7, 0) (7, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL14_16 : candidateL (7, 0) (8, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL14_17 : candidateL (7, 0) (8, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL15_0 : candidateL (7, 1) (0, 0) = (200012567 / 3141151200) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL15_1 : candidateL (7, 1) (0, 1) = (83537369191700997 / 380857934666946478) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL15_2 : candidateL (7, 1) (1, 0) = (-10561979292360574575876787 / 153292682890380973389204464) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL15_3 : candidateL (7, 1) (1, 1) = (721831359009484724688621418378246612782 / 6721449777766978436695925744481937813681) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL15_4 : candidateL (7, 1) (2, 0) = (3293444885731448271579893841356609344872939843649 / 11202557464354386099973185720092047026673664410650) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL15_5 : candidateL (7, 1) (2, 1) = (92173515569931112262935190300618104136460139239716064832628 / 65869033668542221995646422167171036227469910104492467412231) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL15_6 : candidateL (7, 1) (3, 0) = (-56297081079763353254541853708811554652134098312304405755437639704817 / 121458759246662568677490212874202641110613059849093428709302107272300) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL15_7 : candidateL (7, 1) (3, 1) = (37256334869788487631504361795926879044985426231533121513924886744440061252 / 742909101630375933487152557632888226914235488913647623586078428285405251721) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL15_8 : candidateL (7, 1) (4, 0) = (-101881653351803980432685160614117128313331045426618126516546549545800691329775269421603 / 988219711897363885484886801152537276089714047774104176974509615742075119693170179789500) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL15_9 : candidateL (7, 1) (4, 1) = (10764120639085402883687702116837554506275995171042624097079712931080372588769679239496692286558 / 29587018161029858956698232142325935179558024530358005479397561337764861673191435078050852053541) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL15_10 : candidateL (7, 1) (5, 0) = (30613362711718397245346419537440635417073731463802028011651767259823994738714630691618507926073104955164 / 73281911275440290424387414890047214685173544714797078541864841698569565239554259021267997896824404785525) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL15_11 : candidateL (7, 1) (5, 1) = (-41169138227813622197463312586143084788484301211370096798208833592142653364377796886080089045624133138514205912956 / 55570545143829581623307177578535490201088758693724170703307612500326834978248353847358029735849513324630026642217) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL15_12 : candidateL (7, 1) (6, 0) = (-132326499832877464319504532047790500324779664834150651638008144543388035727543360945384103352194030590073155635965191224555 / 557385345094748654085537531467457663471004297899588614774535164416839519763838224258082526704096247802902821689491771913508) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL15_13 : candidateL (7, 1) (6, 1) = (-3489860267430188918864748431161962658759885170196877014604663220647063203049861153909607772999229210728022455274209418159614638455141 / 4526612405321093295813356636943641788237338895353062156753182098693064229713783418964730609637089091067509677192763418578463413405981) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL15_14 : candidateL (7, 1) (7, 0) = (3673406774093111478493144174714748339629376276109001224643826272859873045097911679866525136143264867213812209075155969208258813347193421759313 / 13509441115378131503724478109970093793648641077838952075623982409933999561411376603710175394049181215078835116799978329379177892804352556142600) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL15_15 : candidateL (7, 1) (7, 1) = 1 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL15_16 : candidateL (7, 1) (8, 0) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(7, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL15_17 : candidateL (7, 1) (8, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL16_0 : candidateL (8, 0) (0, 0) = (769927 / 7852878) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL16_1 : candidateL (8, 0) (0, 1) = (-228517497335591400 / 190428967333473239) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL16_2 : candidateL (8, 0) (1, 0) = (-3842782689885182547094775 / 325746951142059568452059486) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL16_3 : candidateL (8, 0) (1, 1) = (4486550295508377504707125598286238359600 / 6721449777766978436695925744481937813681) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL16_4 : candidateL (8, 0) (2, 0) = (-6271131144577738547758432530875186758293041386 / 74683716429029240666487904800613646844491096071) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL16_5 : candidateL (8, 0) (2, 1) = (33033041032842976362859862492224431589388438849680557547200 / 65869033668542221995646422167171036227469910104492467412231) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL16_6 : candidateL (8, 0) (3, 0) = (-8802900321217246426786067440932075461131215641507943508504442573 / 54588206402994412888759646235596692633983397684985810655866115628) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL16_7 : candidateL (8, 0) (3, 1) = (63932373620389732011639013366986893447228889297975197484707839929100504154700 / 279581458580231476302331745855843602728723955661169389009560848511407509731003) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL16_8 : candidateL (8, 0) (4, 0) = (-20078050431529267471248882713866433785814994709613342709067376488085419747605010439847 / 39528788475894555419395472046101491043588561910964167078980384629683004787726807191580) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL16_9 : candidateL (8, 0) (4, 1) = (40341731314688352542206357572036505647194278213051767699310301001559910091568507830025784440975 / 59174036322059717913396464284651870359116049060716010958795122675529723346382870156101704107082) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL16_10 : candidateL (8, 0) (5, 0) = (9493941720355804058117523125976125988772070014385615929199479412628356007735756406311711613858778013550 / 26381488059158504552779469360416997286662476097326948275071343011485043486239533247656479242856785722789) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL16_11 : candidateL (8, 0) (5, 1) = (156386974304962165648909754302317979809666782932218266850184541119393339699915320160071709909634978972297867265434 / 55570545143829581623307177578535490201088758693724170703307612500326834978248353847358029735849513324630026642217) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL16_12 : candidateL (8, 0) (6, 0) = (13520079116238073616704001107634802045109833013538612441519392380730024929947482277660709893534538835884373911267417935913 / 278692672547374327042768765733728831735502148949794307387267582208419759881919112129041263352048123901451410844745885956754) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL16_13 : candidateL (8, 0) (6, 1) = (-2333845497795145577373018178193017959412834275649191806471727685010796941344611252246112831670391395238347864500225909755714584007700 / 4526612405321093295813356636943641788237338895353062156753182098693064229713783418964730609637089091067509677192763418578463413405981) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL16_14 : candidateL (8, 0) (7, 0) = (-118613681488174870669333325631533659128680508023444387674134137187083458092390419563834912287231422985610783395855226165777185821708506360499 / 67547205576890657518622390549850468968243205389194760378119912049669997807056883018550876970245906075394175583999891646895889464021762780713) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL16_15 : candidateL (8, 0) (7, 1) = (-4045179443843159152656774421861239923374877147414530563421454963340453380264707178555524518188843793997152914089608346400541547150342507399993768584400 / 5735707884960982180998182711248281259477520852656839928601805095470773714985492650267855578836906101965688635782545078586244975389059108845940230728851) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL16_16 : candidateL (8, 0) (8, 0) = 1 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL16_17 : candidateL (8, 0) (8, 1) = 0 := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL17_0 : candidateL (8, 1) (0, 0) = (-65210557 / 571118400) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL17_1 : candidateL (8, 1) (0, 1) = (-245915684815994853 / 761715869333892956) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL17_2 : candidateL (8, 1) (1, 0) = (686538413619978487234256431 / 5211951218272953095232951776) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL17_3 : candidateL (8, 1) (1, 1) = (4188655615463067030167138656474859968029 / 6721449777766978436695925744481937813681) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL17_4 : candidateL (8, 1) (2, 0) = (-2422731553595430068366796970958872031485574221469 / 22405114928708772199946371440184094053347328821300) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL17_5 : candidateL (8, 1) (2, 1) = (9837564736924190872165028942907705273315122255949421494466 / 65869033668542221995646422167171036227469910104492467412231) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL17_6 : candidateL (8, 1) (3, 0) = (41808026492349613565092057214333226344433719104868309293798253837551 / 121458759246662568677490212874202641110613059849093428709302107272300) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL17_7 : candidateL (8, 1) (3, 1) = (1444767128950331566315018426505723024063137465795745480763578585387373518420276 / 838744375740694428906995237567530808186171866983508167028682545534222529193009) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL17_8 : candidateL (8, 1) (4, 0) = (-2178581884217840893933943658445062253553491537254930981123350019500435256346609471619089 / 3952878847589455541939547204610149104358856191096416707898038462968300478772680719158000) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL17_9 : candidateL (8, 1) (4, 1) = (45312220597253958902434800781977203661437049194111290500874995398726786293207787348770311766133 / 236696145288238871653585857138607481436464196242864043835180490702118893385531480624406816428328) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL17_10 : candidateL (8, 1) (5, 0) = (-236074066985196038283078325718198752271594904692995445989222595422218270640797067544026680432122649281531 / 1319074402957925227638973468020849864333123804866347413753567150574252174311976662382823962142839286139450) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL17_11 : candidateL (8, 1) (5, 1) = (46952643416433822750850206808147405896547393869469823039869141439461021737884042225816654032361978972805900412354 / 55570545143829581623307177578535490201088758693724170703307612500326834978248353847358029735849513324630026642217) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL17_12 : candidateL (8, 1) (6, 0) = (235609294412113153179687066424784092385750423572789174768010723755104751008409517473337433319709990146356748205482367084343 / 557385345094748654085537531467457663471004297899588614774535164416839519763838224258082526704096247802902821689491771913508) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL17_13 : candidateL (8, 1) (6, 1) = (-3693880681030803636773866968676328317441421854247156170196767218950518638917018571735365251574597621151453577305266414446269974387127 / 4526612405321093295813356636943641788237338895353062156753182098693064229713783418964730609637089091067509677192763418578463413405981) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL17_14 : candidateL (8, 1) (7, 0) = (-6603194525994323672483065347606541527468753177801397580359515128904541971192418646925122383527481577471876506625737887346700812129153657113603 / 13509441115378131503724478109970093793648641077838952075623982409933999561411376603710175394049181215078835116799978329379177892804352556142600) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL17_15 : candidateL (8, 1) (7, 1) = (-2092808675563536506467643749057674097293228759161807760224882778899845177019385914078888977010936952273337289869530889153338530178837745068329414332827 / 1911902628320327393666060903749427086492506950885613309533935031823591238328497550089285192945635367321896211927515026195414991796353036281980076909617) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL17_16 : candidateL (8, 1) (8, 0) = (-1040371402907064281173884719284611429647712904313540018917148354718447649983411253370019031516951532764455678432553821677656895546058747244758616192017853485 / 140473341187578124119055516314055611792776344499202393807835568149039974788616756137500153558032028216581512154495894038509459314033891781439026481948995915036) := rfl

/-- Exact entry of the rational LDL lower-factor candidate at row `(8, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL17_17 : candidateL (8, 1) (8, 1) = 1 := rfl

/-- Exact rational LDL pivot at coordinate `(0, 0)`. -/
@[simp] theorem lookupD0 : candidateD (0, 0) = (3926439 / 1250000000) := rfl

/-- Exact rational LDL pivot at coordinate `(0, 1)`. -/
@[simp] theorem lookupD1 : candidateD (0, 1) = (190428967333473239 / 282703608000000000000) := rfl

/-- Exact rational LDL pivot at coordinate `(1, 0)`. -/
@[simp] theorem lookupD2 : candidateD (1, 0) = (162873475571029784226029743 / 47607241833368309750000000000) := rfl

/-- Exact rational LDL pivot at coordinate `(1, 1)`. -/
@[simp] theorem lookupD3 : candidateD (1, 1) = (6721449777766978436695925744481937813681 / 9381512192891315571419313196800000000000000) := rfl

/-- Exact rational LDL pivot at coordinate `(2, 0)`. -/
@[simp] theorem lookupD4 : candidateD (2, 0) = (224051149287087721999463714401840940533473288213 / 67214497777669784366959257444819378136810000000000) := rfl

/-- Exact rational LDL pivot at coordinate `(2, 1)`. -/
@[simp] theorem lookupD5 : candidateD (2, 1) = (65869033668542221995646422167171036227469910104492467412231 / 89620459714835088799785485760736376213389315285200000000000000) := rfl

/-- Exact rational LDL pivot at coordinate `(3, 0)`. -/
@[simp] theorem lookupD6 : candidateD (3, 0) = (1214587592466625686774902128742026411106130598490934287093021072723 / 329345168342711109978232110835855181137349550522462337061155000000000) := rfl

/-- Exact rational LDL pivot at coordinate `(3, 1)`. -/
@[simp] theorem lookupD7 : candidateD (3, 1) = (838744375740694428906995237567530808186171866983508167028682545534222529193009 / 971670073973300549419921702993621128884904478792747429674416858178400000000000000) := rfl

/-- Exact rational LDL pivot at coordinate `(4, 0)`. -/
@[simp] theorem lookupD8 : candidateD (4, 0) = (1976439423794727770969773602305074552179428095548208353949019231484150239386340359579 / 419372187870347214453497618783765404093085933491754083514341272767111264596504500000000) := rfl

/-- Exact rational LDL pivot at coordinate `(4, 1)`. -/
@[simp] theorem lookupD9 : candidateD (4, 1) = (88761054483089576870094696426977805538674073591074016438192684013294585019574305234152556160623 / 123527463987170485685610850144067159511214255971763022121813701967759389961646272473687500000000000) := rfl

/-- Exact rational LDL pivot at coordinate `(5, 0)`. -/
@[simp] theorem lookupD10 : candidateD (5, 0) = (26381488059158504552779469360416997286662476097326948275071343011485043486239533247656479242856785722789 / 9467845811529554866143434285544299257458567849714561753407219628084755735421259224976272657133120000000000) := rfl

/-- Exact rational LDL pivot at coordinate `(5, 1)`. -/
@[simp] theorem lookupD11 : candidateD (5, 1) = (55570545143829581623307177578535490201088758693724170703307612500326834978248353847358029735849513324630026642217 / 105525952236634018211117877441667989146649904389307793100285372045940173944958132990625916971427142891156000000000000) := rfl

/-- Exact rational LDL pivot at coordinate `(6, 0)`. -/
@[simp] theorem lookupD12 : candidateD (6, 0) = (139346336273687163521384382866864415867751074474897153693633791104209879940959556064520631676024061950725705422372942978377 / 41677908857872186217480383183901617650816569020293128027480709375245126233686265385518522301887134993472519981662750000000000) := rfl

/-- Exact rational LDL pivot at coordinate `(6, 1)`. -/
@[simp] theorem lookupD13 : candidateD (6, 1) = (4526612405321093295813356636943641788237338895353062156753182098693064229713783418964730609637089091067509677192763418578463413405981 / 13934633627368716352138438286686441586775107447489715369363379110420987994095955606452063167602406195072570542237294297837700000000000000) := rfl

/-- Exact rational LDL pivot at coordinate `(7, 0)`. -/
@[simp] theorem lookupD14 : candidateD (7, 0) = (67547205576890657518622390549850468968243205389194760378119912049669997807056883018550876970245906075394175583999891646895889464021762780713 / 45266124053210932958133566369436417882373388953530621567531820986930642297137834189647306096370890910675096771927634185784634134059810000000000) := rfl

/-- Exact rational LDL pivot at coordinate `(7, 1)`. -/
@[simp] theorem lookupD15 : candidateD (7, 1) = (5735707884960982180998182711248281259477520852656839928601805095470773714985492650267855578836906101965688635782545078586244975389059108845940230728851 / 27018882230756263007448956219940187587297282155677904151247964819867999122822753207420350788098362430157670233599956658758355785608705112285200000000000000) := rfl

/-- Exact rational LDL pivot at coordinate `(8, 0)`. -/
@[simp] theorem lookupD16 : candidateD (8, 0) = (35118335296894531029763879078513902948194086124800598451958892037259993697154189034375038389508007054145378038623973509627364828508472945359756620487248978759 / 57357078849609821809981827112482812594775208526568399286018050954707737149854926502678555788369061019656886357825450785862449753890591088459402307288510000000000) := rfl

/-- Exact rational LDL pivot at coordinate `(8, 1)`. -/
@[simp] theorem lookupD17 : candidateD (8, 1) = (13357145706969086798588897470227139370323088218660754155593090046820833945729089454752609859636457590159028805997542712938433893719694871964574806441825530286315951801 / 70236670593789062059527758157027805896388172249601196903917784074519987394308378068750076779016014108290756077247947019254729657016945890719513240974497957518000000000000) := rfl

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.Descent

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.Lower

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK0_0 : candidateK (0, 0) (0, 0) = (844344421 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK0_1 : candidateK (0, 0) (0, 1) = (-264473549 / 3000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK0_2 : candidateK (0, 0) (1, 0) = (-125565741 / 1250000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK0_3 : candidateK (0, 0) (1, 1) = (-917781649 / 75000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK0_4 : candidateK (0, 0) (2, 0) = (-1019301369 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK0_5 : candidateK (0, 0) (2, 1) = (194508882597 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK0_6 : candidateK (0, 0) (3, 0) = (396475173 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK0_7 : candidateK (0, 0) (3, 1) = (15061928619 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK0_8 : candidateK (0, 0) (4, 0) = (-51842851 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK0_9 : candidateK (0, 0) (4, 1) = (-30672641021 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK0_10 : candidateK (0, 0) (5, 0) = (2683631 / 4000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK0_11 : candidateK (0, 0) (5, 1) = (2171758013 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK0_12 : candidateK (0, 0) (6, 0) = (36281053 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK0_13 : candidateK (0, 0) (6, 1) = (-305054579 / 200000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK0_14 : candidateK (0, 0) (7, 0) = (383559 / 800000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK0_15 : candidateK (0, 0) (7, 1) = (1091057617 / 400000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK0_16 : candidateK (0, 0) (8, 0) = (-5655653 / 4000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 0)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK0_17 : candidateK (0, 0) (8, 1) = (1078594791 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK1_0 : candidateK (0, 1) (0, 0) = (-264473549 / 3000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK1_1 : candidateK (0, 1) (0, 1) = (42770575723 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK1_2 : candidateK (0, 1) (1, 0) = (99321904399 / 6000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK1_3 : candidateK (0, 1) (1, 1) = (-60218902169 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK1_4 : candidateK (0, 1) (2, 0) = (131094153 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK1_5 : candidateK (0, 1) (2, 1) = (-23067012093 / 200000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK1_6 : candidateK (0, 1) (3, 0) = (82742238167 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK1_7 : candidateK (0, 1) (3, 1) = (52276093 / 12500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK1_8 : candidateK (0, 1) (4, 0) = (-27641299 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK1_9 : candidateK (0, 1) (4, 1) = (-34995775887 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK1_10 : candidateK (0, 1) (5, 0) = (9809317 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK1_11 : candidateK (0, 1) (5, 1) = (7999150983 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK1_12 : candidateK (0, 1) (6, 0) = (9735603 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK1_13 : candidateK (0, 1) (6, 1) = (-4611949603 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK1_14 : candidateK (0, 1) (7, 0) = (8654503 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK1_15 : candidateK (0, 1) (7, 1) = (8330639 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK1_16 : candidateK (0, 1) (8, 0) = (-6760691 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(0, 1)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK1_17 : candidateK (0, 1) (8, 1) = (-3425374753 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK2_0 : candidateK (1, 0) (0, 0) = (-125565741 / 1250000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK2_1 : candidateK (1, 0) (0, 1) = (99321904399 / 6000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK2_2 : candidateK (1, 0) (1, 0) = (226873269 / 1250000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK2_3 : candidateK (1, 0) (1, 1) = (42753919781 / 6000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK2_4 : candidateK (1, 0) (2, 0) = (-306239743 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK2_5 : candidateK (1, 0) (2, 1) = (-49116728989 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK2_6 : candidateK (1, 0) (3, 0) = (-229483147 / 2500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK2_7 : candidateK (1, 0) (3, 1) = (58585223709 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK2_8 : candidateK (1, 0) (4, 0) = (209892223 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK2_9 : candidateK (1, 0) (4, 1) = (2858964109 / 200000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK2_10 : candidateK (1, 0) (5, 0) = (-27540551 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK2_11 : candidateK (1, 0) (5, 1) = (-42523691651 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK2_12 : candidateK (1, 0) (6, 0) = (-6131259 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK2_13 : candidateK (1, 0) (6, 1) = (8586640961 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK2_14 : candidateK (1, 0) (7, 0) = (2031047 / 1000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK2_15 : candidateK (1, 0) (7, 1) = (-833859453 / 400000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK2_16 : candidateK (1, 0) (8, 0) = (6459889 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 0)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK2_17 : candidateK (1, 0) (8, 1) = (798014139 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK3_0 : candidateK (1, 1) (0, 0) = (-917781649 / 75000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK3_1 : candidateK (1, 1) (0, 1) = (-60218902169 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK3_2 : candidateK (1, 1) (1, 0) = (42753919781 / 6000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK3_3 : candidateK (1, 1) (1, 1) = (81213254449 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK3_4 : candidateK (1, 1) (2, 0) = (5206836069 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK3_5 : candidateK (1, 1) (2, 1) = (-3442475853 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK3_6 : candidateK (1, 1) (3, 0) = (-1749331649 / 80000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK3_7 : candidateK (1, 1) (3, 1) = (-32551388563 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK3_8 : candidateK (1, 1) (4, 0) = (12558593437 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK3_9 : candidateK (1, 1) (4, 1) = (8101351437 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK3_10 : candidateK (1, 1) (5, 0) = (-1820717083 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK3_11 : candidateK (1, 1) (5, 1) = (-2283752763 / 400000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK3_12 : candidateK (1, 1) (6, 0) = (-1352564267 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK3_13 : candidateK (1, 1) (6, 1) = (1951155043 / 400000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK3_14 : candidateK (1, 1) (7, 0) = (73716903 / 100000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK3_15 : candidateK (1, 1) (7, 1) = (-2394411703 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK3_16 : candidateK (1, 1) (8, 0) = (-4869647 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(1, 1)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK3_17 : candidateK (1, 1) (8, 1) = (136163653 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK4_0 : candidateK (2, 0) (0, 0) = (-1019301369 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK4_1 : candidateK (2, 0) (0, 1) = (131094153 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK4_2 : candidateK (2, 0) (1, 0) = (-306239743 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK4_3 : candidateK (2, 0) (1, 1) = (5206836069 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK4_4 : candidateK (2, 0) (2, 0) = (2285828381 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK4_5 : candidateK (2, 0) (2, 1) = (-41317371277 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK4_6 : candidateK (2, 0) (3, 0) = (-273931519 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK4_7 : candidateK (2, 0) (3, 1) = (-7724295287 / 200000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK4_8 : candidateK (2, 0) (4, 0) = (-1570731083 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK4_9 : candidateK (2, 0) (4, 1) = (69353449809 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK4_10 : candidateK (2, 0) (5, 0) = (708482861 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK4_11 : candidateK (2, 0) (5, 1) = (3988767059 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK4_12 : candidateK (2, 0) (6, 0) = (4917279 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK4_13 : candidateK (2, 0) (6, 1) = (-32944421623 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK4_14 : candidateK (2, 0) (7, 0) = (-2837839 / 500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK4_15 : candidateK (2, 0) (7, 1) = (1392204789 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK4_16 : candidateK (2, 0) (8, 0) = (3959233 / 1000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 0)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK4_17 : candidateK (2, 0) (8, 1) = (795157 / 7812500000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK5_0 : candidateK (2, 1) (0, 0) = (194508882597 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK5_1 : candidateK (2, 1) (0, 1) = (-23067012093 / 200000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK5_2 : candidateK (2, 1) (1, 0) = (-49116728989 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK5_3 : candidateK (2, 1) (1, 1) = (-3442475853 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK5_4 : candidateK (2, 1) (2, 0) = (-41317371277 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK5_5 : candidateK (2, 1) (2, 1) = (56616653521 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK5_6 : candidateK (2, 1) (3, 0) = (-42902251511 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK5_7 : candidateK (2, 1) (3, 1) = (-6005572407 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK5_8 : candidateK (2, 1) (4, 0) = (-1840186709 / 100000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK5_9 : candidateK (2, 1) (4, 1) = (2466253723 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK5_10 : candidateK (2, 1) (5, 0) = (39083082403 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK5_11 : candidateK (2, 1) (5, 1) = (1030628379 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK5_12 : candidateK (2, 1) (6, 0) = (-2962785231 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK5_13 : candidateK (2, 1) (6, 1) = (-1581183043 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK5_14 : candidateK (2, 1) (7, 0) = (-3877055399 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK5_15 : candidateK (2, 1) (7, 1) = (1840534257 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK5_16 : candidateK (2, 1) (8, 0) = (3093697 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(2, 1)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK5_17 : candidateK (2, 1) (8, 1) = (-736571123 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK6_0 : candidateK (3, 0) (0, 0) = (396475173 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK6_1 : candidateK (3, 0) (0, 1) = (82742238167 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK6_2 : candidateK (3, 0) (1, 0) = (-229483147 / 2500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK6_3 : candidateK (3, 0) (1, 1) = (-1749331649 / 80000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK6_4 : candidateK (3, 0) (2, 0) = (-273931519 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK6_5 : candidateK (3, 0) (2, 1) = (-42902251511 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK6_6 : candidateK (3, 0) (3, 0) = (481461203 / 2500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK6_7 : candidateK (3, 0) (3, 1) = (23223133547 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK6_8 : candidateK (3, 0) (4, 0) = (-994885641 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK6_9 : candidateK (3, 0) (4, 1) = (-73323341181 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK6_10 : candidateK (3, 0) (5, 0) = (-77327907 / 1250000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK6_11 : candidateK (3, 0) (5, 1) = (1353249371 / 40000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK6_12 : candidateK (3, 0) (6, 0) = (475921137 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK6_13 : candidateK (3, 0) (6, 1) = (2073282699 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK6_14 : candidateK (3, 0) (7, 0) = (4087907 / 1250000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK6_15 : candidateK (3, 0) (7, 1) = (-5949821927 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK6_16 : candidateK (3, 0) (8, 0) = (-8372729 / 4000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 0)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK6_17 : candidateK (3, 0) (8, 1) = (2226091473 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK7_0 : candidateK (3, 1) (0, 0) = (15061928619 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK7_1 : candidateK (3, 1) (0, 1) = (52276093 / 12500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK7_2 : candidateK (3, 1) (1, 0) = (58585223709 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK7_3 : candidateK (3, 1) (1, 1) = (-32551388563 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK7_4 : candidateK (3, 1) (2, 0) = (-7724295287 / 200000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK7_5 : candidateK (3, 1) (2, 1) = (-6005572407 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK7_6 : candidateK (3, 1) (3, 0) = (23223133547 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK7_7 : candidateK (3, 1) (3, 1) = (1129278783 / 40000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK7_8 : candidateK (3, 1) (4, 0) = (-2546979039 / 400000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK7_9 : candidateK (3, 1) (4, 1) = (-867405967 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK7_10 : candidateK (3, 1) (5, 0) = (-15057176769 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK7_11 : candidateK (3, 1) (5, 1) = (-1749013293 / 400000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK7_12 : candidateK (3, 1) (6, 0) = (6687180439 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK7_13 : candidateK (3, 1) (6, 1) = (1484048293 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK7_14 : candidateK (3, 1) (7, 0) = (2944891153 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK7_15 : candidateK (3, 1) (7, 1) = (-4895091717 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK7_16 : candidateK (3, 1) (8, 0) = (-34026863 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(3, 1)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK7_17 : candidateK (3, 1) (8, 1) = (3551215717 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK8_0 : candidateK (4, 0) (0, 0) = (-51842851 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK8_1 : candidateK (4, 0) (0, 1) = (-27641299 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK8_2 : candidateK (4, 0) (1, 0) = (209892223 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK8_3 : candidateK (4, 0) (1, 1) = (12558593437 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK8_4 : candidateK (4, 0) (2, 0) = (-1570731083 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK8_5 : candidateK (4, 0) (2, 1) = (-1840186709 / 100000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK8_6 : candidateK (4, 0) (3, 0) = (-994885641 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK8_7 : candidateK (4, 0) (3, 1) = (-2546979039 / 400000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK8_8 : candidateK (4, 0) (4, 0) = (96823881 / 625000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK8_9 : candidateK (4, 0) (4, 1) = (3474642717 / 400000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK8_10 : candidateK (4, 0) (5, 0) = (-759263649 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK8_11 : candidateK (4, 0) (5, 1) = (-56753971471 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK8_12 : candidateK (4, 0) (6, 0) = (-102613339 / 2500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK8_13 : candidateK (4, 0) (6, 1) = (5376263711 / 200000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK8_14 : candidateK (4, 0) (7, 0) = (100835559 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK8_15 : candidateK (4, 0) (7, 1) = (89452197 / 62500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK8_16 : candidateK (4, 0) (8, 0) = (23658989 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 0)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK8_17 : candidateK (4, 0) (8, 1) = (-11639059593 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK9_0 : candidateK (4, 1) (0, 0) = (-30672641021 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK9_1 : candidateK (4, 1) (0, 1) = (-34995775887 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK9_2 : candidateK (4, 1) (1, 0) = (2858964109 / 200000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK9_3 : candidateK (4, 1) (1, 1) = (8101351437 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK9_4 : candidateK (4, 1) (2, 0) = (69353449809 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK9_5 : candidateK (4, 1) (2, 1) = (2466253723 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK9_6 : candidateK (4, 1) (3, 0) = (-73323341181 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK9_7 : candidateK (4, 1) (3, 1) = (-867405967 / 125000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK9_8 : candidateK (4, 1) (4, 0) = (3474642717 / 400000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK9_9 : candidateK (4, 1) (4, 1) = (11436210041 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK9_10 : candidateK (4, 1) (5, 0) = (-5774465419 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK9_11 : candidateK (4, 1) (5, 1) = (-2817763703 / 400000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK9_12 : candidateK (4, 1) (6, 0) = (-16433502891 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK9_13 : candidateK (4, 1) (6, 1) = (-3377404327 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK9_14 : candidateK (4, 1) (7, 0) = (1866743299 / 400000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK9_15 : candidateK (4, 1) (7, 1) = (1367529827 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK9_16 : candidateK (4, 1) (8, 0) = (27464233 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(4, 1)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK9_17 : candidateK (4, 1) (8, 1) = (172198411 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK10_0 : candidateK (5, 0) (0, 0) = (2683631 / 4000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK10_1 : candidateK (5, 0) (0, 1) = (9809317 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK10_2 : candidateK (5, 0) (1, 0) = (-27540551 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK10_3 : candidateK (5, 0) (1, 1) = (-1820717083 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK10_4 : candidateK (5, 0) (2, 0) = (708482861 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK10_5 : candidateK (5, 0) (2, 1) = (39083082403 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK10_6 : candidateK (5, 0) (3, 0) = (-77327907 / 1250000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK10_7 : candidateK (5, 0) (3, 1) = (-15057176769 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK10_8 : candidateK (5, 0) (4, 0) = (-759263649 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK10_9 : candidateK (5, 0) (4, 1) = (-5774465419 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK10_10 : candidateK (5, 0) (5, 0) = (1106251877 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK10_11 : candidateK (5, 0) (5, 1) = (7475608723 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK10_12 : candidateK (5, 0) (6, 0) = (-350172479 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK10_13 : candidateK (5, 0) (6, 1) = (-41039787673 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK10_14 : candidateK (5, 0) (7, 0) = (-296517597 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK10_15 : candidateK (5, 0) (7, 1) = (37673221491 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK10_16 : candidateK (5, 0) (8, 0) = (16064757 / 4000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 0)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK10_17 : candidateK (5, 0) (8, 1) = (-8610063933 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK11_0 : candidateK (5, 1) (0, 0) = (2171758013 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK11_1 : candidateK (5, 1) (0, 1) = (7999150983 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK11_2 : candidateK (5, 1) (1, 0) = (-42523691651 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK11_3 : candidateK (5, 1) (1, 1) = (-2283752763 / 400000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK11_4 : candidateK (5, 1) (2, 0) = (3988767059 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK11_5 : candidateK (5, 1) (2, 1) = (1030628379 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK11_6 : candidateK (5, 1) (3, 0) = (1353249371 / 40000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK11_7 : candidateK (5, 1) (3, 1) = (-1749013293 / 400000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK11_8 : candidateK (5, 1) (4, 0) = (-56753971471 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK11_9 : candidateK (5, 1) (4, 1) = (-2817763703 / 400000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK11_10 : candidateK (5, 1) (5, 0) = (7475608723 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK11_11 : candidateK (5, 1) (5, 1) = (36450217693 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK11_12 : candidateK (5, 1) (6, 0) = (-1546664289 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK11_13 : candidateK (5, 1) (6, 1) = (-3008493759 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK11_14 : candidateK (5, 1) (7, 0) = (-4617128689 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK11_15 : candidateK (5, 1) (7, 1) = (-1159742621 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK11_16 : candidateK (5, 1) (8, 0) = (75553661 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(5, 1)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK11_17 : candidateK (5, 1) (8, 1) = (2265382299 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK12_0 : candidateK (6, 0) (0, 0) = (36281053 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK12_1 : candidateK (6, 0) (0, 1) = (9735603 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK12_2 : candidateK (6, 0) (1, 0) = (-6131259 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK12_3 : candidateK (6, 0) (1, 1) = (-1352564267 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK12_4 : candidateK (6, 0) (2, 0) = (4917279 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK12_5 : candidateK (6, 0) (2, 1) = (-2962785231 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK12_6 : candidateK (6, 0) (3, 0) = (475921137 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK12_7 : candidateK (6, 0) (3, 1) = (6687180439 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK12_8 : candidateK (6, 0) (4, 0) = (-102613339 / 2500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK12_9 : candidateK (6, 0) (4, 1) = (-16433502891 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK12_10 : candidateK (6, 0) (5, 0) = (-350172479 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK12_11 : candidateK (6, 0) (5, 1) = (-1546664289 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK12_12 : candidateK (6, 0) (6, 0) = (728820321 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK12_13 : candidateK (6, 0) (6, 1) = (3115494379 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK12_14 : candidateK (6, 0) (7, 0) = (-59813159 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK12_15 : candidateK (6, 0) (7, 1) = (-56000459 / 4000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK12_16 : candidateK (6, 0) (8, 0) = (-42787287 / 4000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 0)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK12_17 : candidateK (6, 0) (8, 1) = (8265591017 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK13_0 : candidateK (6, 1) (0, 0) = (-305054579 / 200000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK13_1 : candidateK (6, 1) (0, 1) = (-4611949603 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK13_2 : candidateK (6, 1) (1, 0) = (8586640961 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK13_3 : candidateK (6, 1) (1, 1) = (1951155043 / 400000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK13_4 : candidateK (6, 1) (2, 0) = (-32944421623 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK13_5 : candidateK (6, 1) (2, 1) = (-1581183043 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK13_6 : candidateK (6, 1) (3, 0) = (2073282699 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK13_7 : candidateK (6, 1) (3, 1) = (1484048293 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK13_8 : candidateK (6, 1) (4, 0) = (5376263711 / 200000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK13_9 : candidateK (6, 1) (4, 1) = (-3377404327 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK13_10 : candidateK (6, 1) (5, 0) = (-41039787673 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK13_11 : candidateK (6, 1) (5, 1) = (-3008493759 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK13_12 : candidateK (6, 1) (6, 0) = (3115494379 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK13_13 : candidateK (6, 1) (6, 1) = (3310568753 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK13_14 : candidateK (6, 1) (7, 0) = (-5499468429 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK13_15 : candidateK (6, 1) (7, 1) = (-9774658143 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK13_16 : candidateK (6, 1) (8, 0) = (-1924523 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(6, 1)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK13_17 : candidateK (6, 1) (8, 1) = (-52167129 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK14_0 : candidateK (7, 0) (0, 0) = (383559 / 800000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK14_1 : candidateK (7, 0) (0, 1) = (8654503 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK14_2 : candidateK (7, 0) (1, 0) = (2031047 / 1000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK14_3 : candidateK (7, 0) (1, 1) = (73716903 / 100000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK14_4 : candidateK (7, 0) (2, 0) = (-2837839 / 500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK14_5 : candidateK (7, 0) (2, 1) = (-3877055399 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK14_6 : candidateK (7, 0) (3, 0) = (4087907 / 1250000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK14_7 : candidateK (7, 0) (3, 1) = (2944891153 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK14_8 : candidateK (7, 0) (4, 0) = (100835559 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK14_9 : candidateK (7, 0) (4, 1) = (1866743299 / 400000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK14_10 : candidateK (7, 0) (5, 0) = (-296517597 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK14_11 : candidateK (7, 0) (5, 1) = (-4617128689 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK14_12 : candidateK (7, 0) (6, 0) = (-59813159 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK14_13 : candidateK (7, 0) (6, 1) = (-5499468429 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK14_14 : candidateK (7, 0) (7, 0) = (125721649 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK14_15 : candidateK (7, 0) (7, 1) = (1190335509 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK14_16 : candidateK (7, 0) (8, 0) = (-170891741 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 0)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK14_17 : candidateK (7, 0) (8, 1) = (-2599022751 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK15_0 : candidateK (7, 1) (0, 0) = (1091057617 / 400000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK15_1 : candidateK (7, 1) (0, 1) = (8330639 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK15_2 : candidateK (7, 1) (1, 0) = (-833859453 / 400000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK15_3 : candidateK (7, 1) (1, 1) = (-2394411703 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK15_4 : candidateK (7, 1) (2, 0) = (1392204789 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK15_5 : candidateK (7, 1) (2, 1) = (1840534257 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK15_6 : candidateK (7, 1) (3, 0) = (-5949821927 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK15_7 : candidateK (7, 1) (3, 1) = (-4895091717 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK15_8 : candidateK (7, 1) (4, 0) = (89452197 / 62500000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK15_9 : candidateK (7, 1) (4, 1) = (1367529827 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK15_10 : candidateK (7, 1) (5, 0) = (37673221491 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK15_11 : candidateK (7, 1) (5, 1) = (-1159742621 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK15_12 : candidateK (7, 1) (6, 0) = (-56000459 / 4000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK15_13 : candidateK (7, 1) (6, 1) = (-9774658143 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK15_14 : candidateK (7, 1) (7, 0) = (1190335509 / 250000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK15_15 : candidateK (7, 1) (7, 1) = (3685977337 / 400000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK15_16 : candidateK (7, 1) (8, 0) = (-24822881 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(7, 1)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK15_17 : candidateK (7, 1) (8, 1) = (-7046558359 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK16_0 : candidateK (8, 0) (0, 0) = (-5655653 / 4000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK16_1 : candidateK (8, 0) (0, 1) = (-6760691 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK16_2 : candidateK (8, 0) (1, 0) = (6459889 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK16_3 : candidateK (8, 0) (1, 1) = (-4869647 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK16_4 : candidateK (8, 0) (2, 0) = (3959233 / 1000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK16_5 : candidateK (8, 0) (2, 1) = (3093697 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK16_6 : candidateK (8, 0) (3, 0) = (-8372729 / 4000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK16_7 : candidateK (8, 0) (3, 1) = (-34026863 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK16_8 : candidateK (8, 0) (4, 0) = (23658989 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK16_9 : candidateK (8, 0) (4, 1) = (27464233 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK16_10 : candidateK (8, 0) (5, 0) = (16064757 / 4000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK16_11 : candidateK (8, 0) (5, 1) = (75553661 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK16_12 : candidateK (8, 0) (6, 0) = (-42787287 / 4000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK16_13 : candidateK (8, 0) (6, 1) = (-1924523 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK16_14 : candidateK (8, 0) (7, 0) = (-170891741 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK16_15 : candidateK (8, 0) (7, 1) = (-24822881 / 10000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK16_16 : candidateK (8, 0) (8, 0) = (59665867 / 5000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 0)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK16_17 : candidateK (8, 0) (8, 1) = (1759111 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK17_0 : candidateK (8, 1) (0, 0) = (1078594791 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK17_1 : candidateK (8, 1) (0, 1) = (-3425374753 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK17_2 : candidateK (8, 1) (1, 0) = (798014139 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK17_3 : candidateK (8, 1) (1, 1) = (136163653 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK17_4 : candidateK (8, 1) (2, 0) = (795157 / 7812500000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK17_5 : candidateK (8, 1) (2, 1) = (-736571123 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK17_6 : candidateK (8, 1) (3, 0) = (2226091473 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK17_7 : candidateK (8, 1) (3, 1) = (3551215717 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK17_8 : candidateK (8, 1) (4, 0) = (-11639059593 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK17_9 : candidateK (8, 1) (4, 1) = (172198411 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK17_10 : candidateK (8, 1) (5, 0) = (-8610063933 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK17_11 : candidateK (8, 1) (5, 1) = (2265382299 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK17_12 : candidateK (8, 1) (6, 0) = (8265591017 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK17_13 : candidateK (8, 1) (6, 1) = (-52167129 / 500000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK17_14 : candidateK (8, 1) (7, 0) = (-2599022751 / 1000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK17_15 : candidateK (8, 1) (7, 1) = (-7046558359 / 2000000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK17_16 : candidateK (8, 1) (8, 0) = (1759111 / 20000000000) := rfl

/-- Exact entry of the rational certificate matrix at row `(8, 1)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupK17_17 : candidateK (8, 1) (8, 1) = (4744714281 / 2000000000000) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 0)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL0_0 : candidateL (0, 0) (0, 0) = 1 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 0)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL0_1 : candidateL (0, 0) (0, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 0)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL0_2 : candidateL (0, 0) (1, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 0)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL0_3 : candidateL (0, 0) (1, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 0)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL0_4 : candidateL (0, 0) (2, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 0)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL0_5 : candidateL (0, 0) (2, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 0)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL0_6 : candidateL (0, 0) (3, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 0)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL0_7 : candidateL (0, 0) (3, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 0)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL0_8 : candidateL (0, 0) (4, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 0)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL0_9 : candidateL (0, 0) (4, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 0)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL0_10 : candidateL (0, 0) (5, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 0)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL0_11 : candidateL (0, 0) (5, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 0)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL0_12 : candidateL (0, 0) (6, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 0)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL0_13 : candidateL (0, 0) (6, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 0)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL0_14 : candidateL (0, 0) (7, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 0)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL0_15 : candidateL (0, 0) (7, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 0)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL0_16 : candidateL (0, 0) (8, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 0)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL0_17 : candidateL (0, 0) (8, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 1)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL1_0 : candidateL (0, 1) (0, 0) = (-1322367745 / 2533033263) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 1)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL1_1 : candidateL (0, 1) (0, 1) = 1 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 1)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL1_2 : candidateL (0, 1) (1, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 1)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL1_3 : candidateL (0, 1) (1, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 1)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL1_4 : candidateL (0, 1) (2, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 1)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL1_5 : candidateL (0, 1) (2, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 1)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL1_6 : candidateL (0, 1) (3, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 1)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL1_7 : candidateL (0, 1) (3, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 1)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL1_8 : candidateL (0, 1) (4, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 1)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL1_9 : candidateL (0, 1) (4, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 1)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL1_10 : candidateL (0, 1) (5, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 1)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL1_11 : candidateL (0, 1) (5, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 1)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL1_12 : candidateL (0, 1) (6, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 1)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL1_13 : candidateL (0, 1) (6, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 1)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL1_14 : candidateL (0, 1) (7, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 1)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL1_15 : candidateL (0, 1) (7, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 1)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL1_16 : candidateL (0, 1) (8, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(0, 1)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL1_17 : candidateL (0, 1) (8, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 0)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL2_0 : candidateL (1, 0) (0, 0) = (-502262964 / 844344421) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 0)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL2_1 : candidateL (1, 0) (0, 1) = (-545425924134862392063 / 1900680402409908569576) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 0)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL2_2 : candidateL (1, 0) (1, 0) = 1 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 0)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL2_3 : candidateL (1, 0) (1, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 0)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL2_4 : candidateL (1, 0) (2, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 0)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL2_5 : candidateL (1, 0) (2, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 0)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL2_6 : candidateL (1, 0) (3, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 0)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL2_7 : candidateL (1, 0) (3, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 0)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL2_8 : candidateL (1, 0) (4, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 0)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL2_9 : candidateL (1, 0) (4, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 0)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL2_10 : candidateL (1, 0) (5, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 0)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL2_11 : candidateL (1, 0) (5, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 0)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL2_12 : candidateL (1, 0) (6, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 0)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL2_13 : candidateL (1, 0) (6, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 0)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL2_14 : candidateL (1, 0) (7, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 0)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL2_15 : candidateL (1, 0) (7, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 0)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL2_16 : candidateL (1, 0) (8, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 0)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL2_17 : candidateL (1, 0) (8, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 1)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL3_0 : candidateL (1, 1) (0, 0) = (-917781649 / 12665166315) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 1)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL3_1 : candidateL (1, 1) (0, 1) = (-554701034733500462741 / 1900680402409908569576) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 1)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL3_2 : candidateL (1, 1) (1, 0) = (-40397772838768801194824052800255 / 423644250660944516101737235336379) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 1)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL3_3 : candidateL (1, 1) (1, 1) = 1 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 1)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL3_4 : candidateL (1, 1) (2, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 1)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL3_5 : candidateL (1, 1) (2, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 1)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL3_6 : candidateL (1, 1) (3, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 1)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL3_7 : candidateL (1, 1) (3, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 1)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL3_8 : candidateL (1, 1) (4, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 1)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL3_9 : candidateL (1, 1) (4, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 1)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL3_10 : candidateL (1, 1) (5, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 1)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL3_11 : candidateL (1, 1) (5, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 1)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL3_12 : candidateL (1, 1) (6, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 1)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL3_13 : candidateL (1, 1) (6, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 1)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL3_14 : candidateL (1, 1) (7, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 1)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL3_15 : candidateL (1, 1) (7, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 1)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL3_16 : candidateL (1, 1) (8, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(1, 1)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL3_17 : candidateL (1, 1) (8, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 0)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL4_0 : candidateL (2, 0) (0, 0) = (-1019301369 / 1688688842) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 0)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL4_1 : candidateL (2, 0) (0, 1) = (-51281966439924032025 / 237585050301238571197) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 0)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL4_2 : candidateL (2, 0) (1, 0) = (-376349508969103611122204081738200 / 423644250660944516101737235336379) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 0)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL4_3 : candidateL (2, 0) (1, 1) = (-16520651444318175380686692510555210161789818 / 23770539632734526952135925734415220790286229) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 0)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL4_4 : candidateL (2, 0) (2, 0) = 1 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 0)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL4_5 : candidateL (2, 0) (2, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 0)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL4_6 : candidateL (2, 0) (3, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 0)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL4_7 : candidateL (2, 0) (3, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 0)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL4_8 : candidateL (2, 0) (4, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 0)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL4_9 : candidateL (2, 0) (4, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 0)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL4_10 : candidateL (2, 0) (5, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 0)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL4_11 : candidateL (2, 0) (5, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 0)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL4_12 : candidateL (2, 0) (6, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 0)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL4_13 : candidateL (2, 0) (6, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 0)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL4_14 : candidateL (2, 0) (7, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 0)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL4_15 : candidateL (2, 0) (7, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 0)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL4_16 : candidateL (2, 0) (8, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 0)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL4_17 : candidateL (2, 0) (8, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 1)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL5_0 : candidateL (2, 1) (0, 0) = (8456907939 / 14684250800) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 1)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL5_1 : candidateL (2, 1) (0, 1) = (-140178349985853368925 / 271525771772844081368) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 1)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL5_2 : candidateL (2, 1) (1, 0) = (-37221952067807827126808897971705 / 423644250660944516101737235336379) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 1)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL5_3 : candidateL (2, 1) (1, 1) = (-61215885124740043560004302042797074603215161 / 118852698163672634760679628672076103951431145) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 1)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL5_4 : candidateL (2, 1) (2, 0) = (2551748406098916998300960954924029809964711648518238731 / 28395369813337353197278537957780771484903989232166587440) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 1)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL5_5 : candidateL (2, 1) (2, 1) = 1 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 1)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL5_6 : candidateL (2, 1) (3, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 1)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL5_7 : candidateL (2, 1) (3, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 1)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL5_8 : candidateL (2, 1) (4, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 1)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL5_9 : candidateL (2, 1) (4, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 1)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL5_10 : candidateL (2, 1) (5, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 1)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL5_11 : candidateL (2, 1) (5, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 1)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL5_12 : candidateL (2, 1) (6, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 1)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL5_13 : candidateL (2, 1) (6, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 1)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL5_14 : candidateL (2, 1) (7, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 1)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL5_15 : candidateL (2, 1) (7, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 1)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL5_16 : candidateL (2, 1) (8, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(2, 1)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL5_17 : candidateL (2, 1) (8, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 0)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL6_0 : candidateL (3, 0) (0, 0) = (17238051 / 73421254) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 0)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL6_1 : candidateL (3, 0) (0, 1) = (134762587553904911109 / 271525771772844081368) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 0)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL6_2 : candidateL (3, 0) (1, 0) = (-191577768970776100375826184045679 / 423644250660944516101737235336379) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 0)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL6_3 : candidateL (3, 0) (1, 1) = (-4816749626091826039821800667213315699856642 / 23770539632734526952135925734415220790286229) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 0)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL6_4 : candidateL (3, 0) (2, 0) = (-393280051648438439794391269733565334966621911988175058 / 354942122666716914965981724472259643561299865402082343) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 0)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL6_5 : candidateL (3, 0) (2, 1) = (-7751775044893343322133561835746190769949428771195479506323841730800 / 8578833436281581511032552402181023031781097743395257798276791667141) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 0)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL6_6 : candidateL (3, 0) (3, 0) = 1 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 0)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL6_7 : candidateL (3, 0) (3, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 0)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL6_8 : candidateL (3, 0) (4, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 0)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL6_9 : candidateL (3, 0) (4, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 0)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL6_10 : candidateL (3, 0) (5, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 0)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL6_11 : candidateL (3, 0) (5, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 0)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL6_12 : candidateL (3, 0) (6, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 0)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL6_13 : candidateL (3, 0) (6, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 0)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL6_14 : candidateL (3, 0) (7, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 0)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL6_15 : candidateL (3, 0) (7, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 0)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL6_16 : candidateL (3, 0) (8, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 0)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL6_17 : candidateL (3, 0) (8, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 1)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL7_0 : candidateL (3, 1) (0, 0) = (15061928619 / 337737768400) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 1)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL7_1 : candidateL (3, 1) (0, 1) = (123312425315541082785 / 1900680402409908569576) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 1)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL7_2 : candidateL (3, 1) (1, 0) = (12475637931313595924070738966825 / 38513113696449501463794294121489) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 1)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL7_3 : candidateL (3, 1) (1, 1) = (-42023679044827949075556558222881782652542812 / 118852698163672634760679628672076103951431145) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 1)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL7_4 : candidateL (3, 1) (2, 0) = (-3398261073562189763708656210150598645790591512731531213 / 28395369813337353197278537957780771484903989232166587440) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 1)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL7_5 : candidateL (3, 1) (2, 1) = (-248842001277076214296046808745835060713473680815381212526936703799 / 504637260957740088884267788363589590104770455493838694016281862773) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 1)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL7_6 : candidateL (3, 1) (3, 0) = (47018585254763388828703763546235674144553843340652290378169531328996057318089 / 367744134129837658732057471564235811174075593469375937379453938246864596143100) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 1)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL7_7 : candidateL (3, 1) (3, 1) = 1 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 1)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL7_8 : candidateL (3, 1) (4, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 1)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL7_9 : candidateL (3, 1) (4, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 1)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL7_10 : candidateL (3, 1) (5, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 1)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL7_11 : candidateL (3, 1) (5, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 1)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL7_12 : candidateL (3, 1) (6, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 1)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL7_13 : candidateL (3, 1) (6, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 1)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL7_14 : candidateL (3, 1) (7, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 1)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL7_15 : candidateL (3, 1) (7, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 1)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL7_16 : candidateL (3, 1) (8, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(3, 1)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL7_17 : candidateL (3, 1) (8, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 0)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL8_0 : candidateL (4, 0) (0, 0) = (-2254037 / 146842508) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 0)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL8_1 : candidateL (4, 0) (0, 1) = (-15644098017772370175 / 475170100602477142394) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 0)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL8_2 : candidateL (4, 0) (1, 0) = (149222279253528965717727477873900 / 423644250660944516101737235336379) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 0)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL8_3 : candidateL (4, 0) (1, 1) = (23275854000918992454536756186463948769895452 / 23770539632734526952135925734415220790286229) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 0)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL8_4 : candidateL (4, 0) (2, 0) = (-642393977714984061822936722118974632081710942857555533 / 1419768490666867659863926897889038574245199461608329372) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 0)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL8_5 : candidateL (4, 0) (2, 1) = (563394381684649431972812644206314611091713886042055771441005244900 / 8578833436281581511032552402181023031781097743395257798276791667141) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 0)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL8_6 : candidateL (4, 0) (3, 0) = (-4531454302549348163742780894019053438897435734573160029563799713739448590195 / 3677441341298376587320574715642358111740755934693759373794539382468645961431) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 0)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL8_7 : candidateL (4, 0) (3, 1) = (-3662004946175877352746552721583709117169645418935568311253265005743924860478798404932900 / 5103417837585506453131985489853233000913906983341856008103928116878206110492216795074613) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 0)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL8_8 : candidateL (4, 0) (4, 0) = 1 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 0)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL8_9 : candidateL (4, 0) (4, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 0)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL8_10 : candidateL (4, 0) (5, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 0)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL8_11 : candidateL (4, 0) (5, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 0)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL8_12 : candidateL (4, 0) (6, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 0)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL8_13 : candidateL (4, 0) (6, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 0)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL8_14 : candidateL (4, 0) (7, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 0)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL8_15 : candidateL (4, 0) (7, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 0)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL8_16 : candidateL (4, 0) (8, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 0)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL8_17 : candidateL (4, 0) (8, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 1)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL9_0 : candidateL (4, 1) (0, 0) = (-30672641021 / 337737768400) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 1)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL9_1 : candidateL (4, 1) (0, 1) = (-193808963289597895389 / 950340201204954284788) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 1)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL9_2 : candidateL (4, 1) (1, 0) = (-8160950358188713631172104514350 / 423644250660944516101737235336379) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 1)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL9_3 : candidateL (4, 1) (1, 1) = (-2787354116387989115868774124006216768505767 / 118852698163672634760679628672076103951431145) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 1)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL9_4 : candidateL (4, 1) (2, 0) = (8343547916861037383196816465171471133064029854052104277 / 28395369813337353197278537957780771484903989232166587440) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 1)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL9_5 : candidateL (4, 1) (2, 1) = (-2956480515807153944052111455980537364879412332257640237122658746293 / 8578833436281581511032552402181023031781097743395257798276791667141) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 1)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL9_6 : candidateL (4, 1) (3, 0) = (-2901876916527812998341642864216080397018588219792859682514613742524312744391 / 18387206706491882936602873578211790558703779673468796868972696912343229807155) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 1)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL9_7 : candidateL (4, 1) (3, 1) = (-2750440318616575334968908617407573847998967212546268584722195490131965710197372765436540 / 5103417837585506453131985489853233000913906983341856008103928116878206110492216795074613) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 1)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL9_8 : candidateL (4, 1) (4, 0) = (64047873149911664105039558108813612367279533696505999267455867272433584336811451440848983613149401 / 337467858899710648745614854889305530358889986849299020563563416444965285941039828602565863391707900) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 1)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL9_9 : candidateL (4, 1) (4, 1) = 1 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 1)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL9_10 : candidateL (4, 1) (5, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 1)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL9_11 : candidateL (4, 1) (5, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 1)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL9_12 : candidateL (4, 1) (6, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 1)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL9_13 : candidateL (4, 1) (6, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 1)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL9_14 : candidateL (4, 1) (7, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 1)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL9_15 : candidateL (4, 1) (7, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 1)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL9_16 : candidateL (4, 1) (8, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(4, 1)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL9_17 : candidateL (4, 1) (8, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 0)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL10_0 : candidateL (5, 0) (0, 0) = (13418155 / 3377377684) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 0)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL10_1 : candidateL (5, 0) (0, 1) = (52143083401572075 / 4898660830953372602) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 0)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL10_2 : candidateL (5, 0) (1, 0) = (-2265362800027680558695787443900 / 423644250660944516101737235336379) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 0)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL10_3 : candidateL (5, 0) (1, 1) = (-2763133340010398311862441369408181911331528 / 23770539632734526952135925734415220790286229) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 0)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL10_4 : candidateL (5, 0) (2, 0) = (792046643958880279530106455304458404938566385603044837 / 1419768490666867659863926897889038574245199461608329372) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 0)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL10_5 : candidateL (5, 0) (2, 1) = (8584492816655050984539122752118254014005620556830905979806917399900 / 8578833436281581511032552402181023031781097743395257798276791667141) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 0)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL10_6 : candidateL (5, 0) (3, 0) = (-1118044761938061878137482927999125168784780037449217593918094098336805822804 / 3677441341298376587320574715642358111740755934693759373794539382468645961431) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 0)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL10_7 : candidateL (5, 0) (3, 1) = (-2225317024034860669801770225528782006173725052427134935039317812299169753603272949290100 / 5103417837585506453131985489853233000913906983341856008103928116878206110492216795074613) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 0)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL10_8 : candidateL (5, 0) (4, 0) = (-3945194590849835606417526989672619993544815413049910523122826087789872282558146758711586925901883 / 3374678588997106487456148548893055303588899868492990205635634164449652859410398286025658633917079) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 0)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL10_9 : candidateL (5, 0) (4, 1) = (-2413415790919245611593774882734405775240334379923313909265493234741830577188218157173044743853121525766054100 / 3372380286939087898627030094994726994740819004418165725092519412672061973736996571938644155995339714831864123) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 0)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL10_10 : candidateL (5, 0) (5, 0) = 1 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 0)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL10_11 : candidateL (5, 0) (5, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 0)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL10_12 : candidateL (5, 0) (6, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 0)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL10_13 : candidateL (5, 0) (6, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 0)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL10_14 : candidateL (5, 0) (7, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 0)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL10_15 : candidateL (5, 0) (7, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 0)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL10_16 : candidateL (5, 0) (8, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 0)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL10_17 : candidateL (5, 0) (8, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 1)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL11_0 : candidateL (5, 1) (0, 0) = (2171758013 / 84434442100) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 1)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL11_1 : candidateL (5, 1) (0, 1) = (95248699503132330807 / 1900680402409908569576) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 1)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL11_2 : candidateL (5, 1) (1, 0) = (-64165643707938676005682322960139 / 423644250660944516101737235336379) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 1)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL11_3 : candidateL (5, 1) (1, 1) = (-21924529819754157662968212033177585546654981 / 118852698163672634760679628672076103951431145) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 1)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL11_4 : candidateL (5, 1) (2, 0) = (-197295842427094576036675396529286381384052433915777819 / 1774710613333584574829908622361298217806499327010411715) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 1)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL11_5 : candidateL (5, 1) (2, 1) = (-429723695407270706023205753140574597922076590300480406066790871624 / 8578833436281581511032552402181023031781097743395257798276791667141) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 1)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL11_6 : candidateL (5, 1) (3, 0) = (222674808119485805073615030068602034221182559799885917783794016146736390358111 / 735488268259675317464114943128471622348151186938751874758907876493729192286200) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 1)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL11_7 : candidateL (5, 1) (3, 1) = (-3061060200678339816594339918546546961945260122739132717729482049532530073215462029108069 / 5103417837585506453131985489853233000913906983341856008103928116878206110492216795074613) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 1)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL11_8 : candidateL (5, 1) (4, 0) = (-71855100026951033791964595277965299967987704103220443862965197567633293696511171068448033414813303 / 337467858899710648745614854889305530358889986849299020563563416444965285941039828602565863391707900) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 1)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL11_9 : candidateL (5, 1) (4, 1) = (-2015906069662275756027397543762929504056135180104109762212025721183189970745242515614375916433212177857306469 / 3372380286939087898627030094994726994740819004418165725092519412672061973736996571938644155995339714831864123) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 1)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL11_10 : candidateL (5, 1) (5, 0) = (19725988553294266458550964112337608495222222781510471048708551076376232989650890781914859326146979342958896069931664741 / 158394254821326641205935600008468795694613260941320563702146148830808199332895636921407383229391505293571149263700701500) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 1)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL11_11 : candidateL (5, 1) (5, 1) = 1 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 1)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL11_12 : candidateL (5, 1) (6, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 1)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL11_13 : candidateL (5, 1) (6, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 1)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL11_14 : candidateL (5, 1) (7, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 1)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL11_15 : candidateL (5, 1) (7, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 1)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL11_16 : candidateL (5, 1) (8, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(5, 1)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL11_17 : candidateL (5, 1) (8, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 0)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL12_0 : candidateL (6, 0) (0, 0) = (36281053 / 3377377684) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 0)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL12_1 : candidateL (6, 0) (0, 1) = (2723906267857427775 / 237585050301238571197) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 0)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL12_2 : candidateL (6, 0) (1, 0) = (4500757861753155392743750944200 / 423644250660944516101737235336379) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 0)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL12_3 : candidateL (6, 0) (1, 1) = (-584425866681253417182462252375964002504666 / 23770539632734526952135925734415220790286229) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 0)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL12_4 : candidateL (6, 0) (2, 0) = (58680024108722253634980555705874491015892442667487139 / 1419768490666867659863926897889038574245199461608329372) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 0)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL12_5 : candidateL (6, 0) (2, 1) = (-1282901476916226160660270787908685054686515010570168932350499927100 / 8578833436281581511032552402181023031781097743395257798276791667141) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 0)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL12_6 : candidateL (6, 0) (3, 0) = (679106161323962194687297214160593916130608608060369583296234255340590036572 / 1225813780432792195773524905214119370580251978231253124598179794156215320477) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 0)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL12_7 : candidateL (6, 0) (3, 1) = (6412098891195124994666252357235605381323950192922555305572924735274093223645863974999700 / 5103417837585506453131985489853233000913906983341856008103928116878206110492216795074613) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 0)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL12_8 : candidateL (6, 0) (4, 0) = (-400880789795848698352330308613527658436356441985833784836236698372555953489323336565699875010550 / 3374678588997106487456148548893055303588899868492990205635634164449652859410398286025658633917079) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 0)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL12_9 : candidateL (6, 0) (4, 1) = (-2576797170057689558362567311611819441891722551958281587824821444951718915056150818252221538819344183354000 / 198375310996416935213354711470278058514165823789303866181912906627768351396293915996390832705608218519521419) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 0)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL12_10 : candidateL (6, 0) (5, 0) = (-1878188259003899123186630347244161984984294009301033298130295639259796875365795923876393402579266987073082060710791207 / 1583942548213266412059356000084687956946132609413205637021461488308081993328956369214073832293915052935711492637007015) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 0)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL12_11 : candidateL (6, 0) (5, 1) = (-1499267270177787503777511299099836111787356428840374236613943350515214684118925607805578032183785290400251054952545816627498469200 / 2178086320028428890630996274523324139276218472240515640652571155194888671327765522539610392543674863805412151879587631901205192331) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 0)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL12_12 : candidateL (6, 0) (6, 0) = 1 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 0)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL12_13 : candidateL (6, 0) (6, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 0)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL12_14 : candidateL (6, 0) (7, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 0)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL12_15 : candidateL (6, 0) (7, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 0)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL12_16 : candidateL (6, 0) (8, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 0)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL12_17 : candidateL (6, 0) (8, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 1)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL13_0 : candidateL (6, 1) (0, 0) = (-305054579 / 33773776840) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 1)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL13_1 : candidateL (6, 1) (0, 1) = (-47148495327060564417 / 1900680402409908569576) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 1)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL13_2 : candidateL (6, 1) (1, 0) = (9487334161581397264257531950637 / 423644250660944516101737235336379) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 1)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL13_3 : candidateL (6, 1) (1, 1) = (3473866867673775841641308754734328627859067 / 23770539632734526952135925734415220790286229) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 1)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL13_4 : candidateL (6, 1) (2, 0) = (-77229433789507924015235650308306710273806726599684206 / 354942122666716914965981724472259643561299865402082343) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 1)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL13_5 : candidateL (6, 1) (2, 1) = (-219570303636816349095307644040430167827147443289759910637864833340 / 8578833436281581511032552402181023031781097743395257798276791667141) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 1)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL13_6 : candidateL (6, 1) (3, 0) = (-28932512418206046838397553856230613652212445019368245601907511020844741557739 / 183872067064918829366028735782117905587037796734687968689726969123432298071550) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 1)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL13_7 : candidateL (6, 1) (3, 1) = (1111320657405199564109121708518397973540666275054754784912209435318763961362202602307049 / 5103417837585506453131985489853233000913906983341856008103928116878206110492216795074613) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 1)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL13_8 : candidateL (6, 1) (4, 0) = (17923179424365710002641353383533340174793481446511657201530545914366236898665621580159471211798271 / 67493571779942129749122970977861106071777997369859804112712683288993057188207965720513172678341580) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 1)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL13_9 : candidateL (6, 1) (4, 1) = (-88753965727540331969285804912412464237535215181832046020924857865009049261941450560487971619180314269245755 / 198375310996416935213354711470278058514165823789303866181912906627768351396293915996390832705608218519521419) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 1)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL13_10 : candidateL (6, 1) (5, 0) = (-8568111290299479821455100243295944636870873262087819829748151492862437980323700278556790000659995753330226327617398192 / 39598563705331660301483900002117198923653315235330140925536537207702049833223909230351845807347876323392787315925175375) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 1)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL13_11 : candidateL (6, 1) (5, 1) = (-1291024254502022948592796748297348992510292666657905413578689196772247005817863672469543021078857379027676630081043817590288617838 / 2178086320028428890630996274523324139276218472240515640652571155194888671327765522539610392543674863805412151879587631901205192331) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 1)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL13_12 : candidateL (6, 1) (6, 0) = (3282979748913667017757811628877991887099370380711347021828997917728294257177611355768883722274721438445155292228259577706613756143076299543 / 19095212880602851836088625649443707484151763306200210541380887219814413294294386345987752869472123908489266177269305781221506847203351049700) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 1)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL13_13 : candidateL (6, 1) (6, 1) = 1 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 1)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL13_14 : candidateL (6, 1) (7, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 1)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL13_15 : candidateL (6, 1) (7, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 1)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL13_16 : candidateL (6, 1) (8, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(6, 1)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL13_17 : candidateL (6, 1) (8, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 0)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL14_0 : candidateL (7, 0) (0, 0) = (9588975 / 3377377684) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 0)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL14_1 : candidateL (7, 0) (0, 1) = (1297586070800424900 / 237585050301238571197) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 0)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL14_2 : candidateL (7, 0) (1, 0) = (9549975666440554748856521890400 / 423644250660944516101737235336379) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 0)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL14_3 : candidateL (7, 0) (1, 1) = (1025905556600524472625368078580277788137440 / 23770539632734526952135925734415220790286229) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 0)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL14_4 : candidateL (7, 0) (2, 0) = (-51476136544787844976304910101299969816915599961524385 / 1419768490666867659863926897889038574245199461608329372) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 0)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL14_5 : candidateL (7, 0) (2, 1) = (-467422178438874212455429384565123486397508493916225985502047159100 / 8578833436281581511032552402181023031781097743395257798276791667141) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 0)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL14_6 : candidateL (7, 0) (3, 0) = (90681122560112153615905047886070725742061486413979841772405898825264547540 / 3677441341298376587320574715642358111740755934693759373794539382468645961431) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 0)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL14_7 : candidateL (7, 0) (3, 1) = (162464556003019464566134950433448170870073510778824688529888619736396885913929257712100 / 5103417837585506453131985489853233000913906983341856008103928116878206110492216795074613) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 0)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL14_8 : candidateL (7, 0) (4, 0) = (875554872964370947841172127342927795896013053299138572812769621273113878063114243960580516458586 / 3374678588997106487456148548893055303588899868492990205635634164449652859410398286025658633917079) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 0)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL14_9 : candidateL (7, 0) (4, 1) = (379601368070615686993445413241755299536875767414523239268008791890672397521187182193481827821276740369939000 / 481768612419869699803861442142103856391545572059737960727502773238865996248142367419806307999334244975980589) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 0)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL14_10 : candidateL (7, 0) (5, 0) = (8286591291653549392165556870254747338581737933588006262393034777418796541507787029805040843348569484767090352092582 / 316788509642653282411871200016937591389226521882641127404292297661616398665791273842814766458783010587142298527401403) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 0)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL14_11 : candidateL (7, 0) (5, 1) = (-269862216132464110035042445884643119588151419723842467418209026220893574001201803327462885150594539531563887055202053560075045000 / 2178086320028428890630996274523324139276218472240515640652571155194888671327765522539610392543674863805412151879587631901205192331) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 0)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL14_12 : candidateL (7, 0) (6, 0) = (-495030369901341284032634316094552942606380782143019635560322362163882417265804579001610962914546583776828121098447993313908544350250827473 / 572856386418085555082658769483311224524552899186006316241426616594432398828831590379632586084163717254677985318079173436645205416100531491) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 0)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL14_13 : candidateL (7, 0) (6, 1) = (-77069068856342266213001147703412578746416914895610615460379529366904689647782031971555020051795126537996266411524325437427565305722549540624975869200 / 85577417306982645473619674302146982270938935899074035933895063209817531629474267396312347583447783726757947359477559308852918218007197337005862584963) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 0)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL14_14 : candidateL (7, 0) (7, 0) = 1 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 0)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL14_15 : candidateL (7, 0) (7, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 0)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL14_16 : candidateL (7, 0) (8, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 0)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL14_17 : candidateL (7, 0) (8, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 1)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL15_0 : candidateL (7, 1) (0, 0) = (1091057617 / 67547553680) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 1)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL15_1 : candidateL (7, 1) (0, 1) = (22148133866397536343 / 1900680402409908569576) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 1)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL15_2 : candidateL (7, 1) (1, 0) = (-166903813675194999811727794619 / 423644250660944516101737235336379) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 1)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL15_3 : candidateL (7, 1) (1, 1) = (-490100775646882266608455373452242356382950 / 23770539632734526952135925734415220790286229) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 1)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL15_4 : candidateL (7, 1) (2, 0) = (409267903039191478112982834261798323603009418476275133 / 5679073962667470639455707591556154296980797846433317488) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 1)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL15_5 : candidateL (7, 1) (2, 1) = (1234584220813496674814355108057175150326249471732659963285872195595 / 8578833436281581511032552402181023031781097743395257798276791667141) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 1)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL15_6 : candidateL (7, 1) (3, 0) = (-114386201204671279366486795517480831142825626882016866543390130404200402459657 / 735488268259675317464114943128471622348151186938751874758907876493729192286200) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 1)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL15_7 : candidateL (7, 1) (3, 1) = (-304881209034620228452527308103393942159319599308733406569820211565097552045662843964172 / 5103417837585506453131985489853233000913906983341856008103928116878206110492216795074613) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 1)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL15_8 : candidateL (7, 1) (4, 0) = (-46999388962986523755588154783997888709829474883204633147084078360191918019414576267675781626749199 / 337467858899710648745614854889305530358889986849299020563563416444965285941039828602565863391707900) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 1)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL15_9 : candidateL (7, 1) (4, 1) = (661984585574001483510853015028152111187224023031704377255036498854394178592832845035373812306718906211554923 / 3372380286939087898627030094994726994740819004418165725092519412672061973736996571938644155995339714831864123) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 1)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL15_10 : candidateL (7, 1) (5, 0) = (12270872219837552839264487665597255721235890225624357999794018216949166867867526764445467261870165083491759120317669492 / 39598563705331660301483900002117198923653315235330140925536537207702049833223909230351845807347876323392787315925175375) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 1)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL15_11 : candidateL (7, 1) (5, 1) = (-137511376889492332606003159273544596088293716681112905948258741432712995354079016140446289829001405178135501892960132045664024191 / 311155188575489841518713753503332019896602638891502234378938736456412667332537931791372913220524980543630307411369661700172170333) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 1)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL15_12 : candidateL (7, 1) (6, 0) = (-11540884092510593536041301889412318274115804178404175534080849396072824071260577837864658042199960825355939517402325161284526006846509290489 / 57285638641808555508265876948331122452455289918600631624142661659443239882883159037963258608416371725467798531807917343664520541610053149100) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 1)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL15_13 : candidateL (7, 1) (6, 1) = (-73187909304537084647756642657151680858321536933020899709222482472716894766890560837860194517932131346770943002463218767966430735027991611861909228133 / 85577417306982645473619674302146982270938935899074035933895063209817531629474267396312347583447783726757947359477559308852918218007197337005862584963) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 1)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL15_14 : candidateL (7, 1) (7, 0) = (321354631905798214876207612059104577015612230557875914070698095920639702375433988456127206111082119057665778554141967549717822690200305110227781190300457150477 / 2012775238856486051686521767119209085155241012970416652418473335853642339618673264540845106306706479908531227793194961577978984163666068668204823970339916280050) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 1)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL15_15 : candidateL (7, 1) (7, 1) = 1 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 1)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL15_16 : candidateL (7, 1) (8, 0) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(7, 1)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL15_17 : candidateL (7, 1) (8, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 0)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL16_0 : candidateL (8, 0) (0, 0) = (-28278265 / 3377377684) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 0)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL16_1 : candidateL (8, 0) (0, 1) = (-2044474526416018425 / 237585050301238571197) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 0)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL16_2 : candidateL (8, 0) (1, 0) = (-3143346264863576561151730865400 / 423644250660944516101737235336379) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 0)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL16_3 : candidateL (8, 0) (1, 1) = (-832331727186238294147321098862508363064600 / 23770539632734526952135925734415220790286229) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 0)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL16_4 : candidateL (8, 0) (2, 0) = (34614110515907276820762948857771839715225585740978775 / 1419768490666867659863926897889038574245199461608329372) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 0)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL16_5 : candidateL (8, 0) (2, 1) = (-168145337342121989628246474992299445224338195004973688315188469500 / 8578833436281581511032552402181023031781097743395257798276791667141) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 0)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL16_6 : candidateL (8, 0) (3, 0) = (-38962357268870478582979488181564001574204937755088181296065266309384918978 / 3677441341298376587320574715642358111740755934693759373794539382468645961431) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 0)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL16_7 : candidateL (8, 0) (3, 1) = (-1148542455753206615328269108248952053359401130887843703563360998728716445689350259335100 / 5103417837585506453131985489853233000913906983341856008103928116878206110492216795074613) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 0)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL16_8 : candidateL (8, 0) (4, 0) = (261300985019151098984135507476666229749815916567332610002168261394589504028189794627711745870535 / 3374678588997106487456148548893055303588899868492990205635634164449652859410398286025658633917079) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 0)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL16_9 : candidateL (8, 0) (4, 1) = (-636267236293438193949161739999330402952323884540153562931017048420697859427706069495259416141022884102659500 / 3372380286939087898627030094994726994740819004418165725092519412672061973736996571938644155995339714831864123) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 0)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL16_10 : candidateL (8, 0) (5, 0) = (330343055131126881021882385931262008676722126065394849242095911384682987553526200802469420585996320850424379176190037 / 1583942548213266412059356000084687956946132609413205637021461488308081993328956369214073832293915052935711492637007015) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 0)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL16_11 : candidateL (8, 0) (5, 1) = (1445216442841210758327685548827682870246539187101411370028411987020169971157716107849690747981569069054735827856034698643243829200 / 2178086320028428890630996274523324139276218472240515640652571155194888671327765522539610392543674863805412151879587631901205192331) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 0)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL16_12 : candidateL (8, 0) (6, 0) = (-39459766410987587109619302454030011514681997145732566456455767835483406003219567640154842738154125543461847044445591567037724963230342918 / 572856386418085555082658769483311224524552899186006316241426616594432398828831590379632586084163717254677985318079173436645205416100531491) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 0)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL16_13 : candidateL (8, 0) (6, 1) = (68036114617266283604099323241276421673487629897823219556268053034076288507368211982223225089779123400461354750056647604670981124049336672003292140400 / 85577417306982645473619674302146982270938935899074035933895063209817531629474267396312347583447783726757947359477559308852918218007197337005862584963) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 0)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL16_14 : candidateL (8, 0) (7, 0) = (-37592735909201567049589149788792212893090163187084385351188600412820861425913303379958658875463922901401522862125090461234374661599495103091123794740916142384 / 40255504777129721033730435342384181703104820259408333048369466717072846792373465290816902126134129598170624555863899231559579683273321373364096479406798325601) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 0)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL16_15 : candidateL (8, 0) (7, 1) = (-1222184626870489177494718679641525851031711941438598852579877479705955894510199006578226421888059118601218973729965594269906441622666012385107380449047224913096116055100 / 10663075235692588536925737641941960982306449605673137969373533055664596376351798118694114589850546252986016189522760312773278148004109905523287433273587647820442876372381) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 0)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL16_16 : candidateL (8, 0) (8, 0) = 1 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 0)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL16_17 : candidateL (8, 0) (8, 1) = 0 := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 1)` and column `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL17_0 : candidateL (8, 1) (0, 0) = (1078594791 / 337737768400) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 1)` and column `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL17_1 : candidateL (8, 1) (0, 1) = (-2718858459767247279 / 237585050301238571197) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 1)` and column `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL17_2 : candidateL (8, 1) (1, 0) = (5725401210251231887780763970456 / 423644250660944516101737235336379) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 1)` and column `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL17_3 : candidateL (8, 1) (1, 1) = (-418579560645332022552731729872668083863943 / 118852698163672634760679628672076103951431145) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 1)` and column `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL17_4 : candidateL (8, 1) (2, 0) = (659740339527058457414557275657941405580990471386879223 / 28395369813337353197278537957780771484903989232166587440) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 1)` and column `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL17_5 : candidateL (8, 1) (2, 1) = (-829706296444729811674753201824249789621310850553093450849201272907 / 8578833436281581511032552402181023031781097743395257798276791667141) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 1)` and column `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL17_6 : candidateL (8, 1) (3, 0) = (31641584769303619676364165403910513963344464515804467664210475544874363683151 / 367744134129837658732057471564235811174075593469375937379453938246864596143100) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 1)` and column `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL17_7 : candidateL (8, 1) (3, 1) = (217450189355040961701105599724381128856894092949690346035761990433115959800992806408617 / 5103417837585506453131985489853233000913906983341856008103928116878206110492216795074613) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 1)` and column `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL17_8 : candidateL (8, 1) (4, 0) = (-828051404786958122372946457062774340187979115338716332610928228722323535447093846857960226990909 / 33746785889971064874561485488930553035888998684929902056356341644496528594103982860256586339170790) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 1)` and column `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL17_9 : candidateL (8, 1) (4, 1) = (-98500062550355260290810156777287445070657950778297384641263399371006499128147467800017913923904349870553770 / 3372380286939087898627030094994726994740819004418165725092519412672061973736996571938644155995339714831864123) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 1)` and column `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL17_10 : candidateL (8, 1) (5, 0) = (-23000855334491651676468588758101442016728816550902670727224289236558545784162692441967687017079008986932618794721989169 / 158394254821326641205935600008468795694613260941320563702146148830808199332895636921407383229391505293571149263700701500) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 1)` and column `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL17_11 : candidateL (8, 1) (5, 1) = (40716406708300957004236502812953287490800057017941537315362213930880729838527319771468468623327384899383971319187526603619975286 / 198007847275311717330090570411211285388747133840046876422961014108626242847978683867237308413061351255037468352689784718291381121) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 1)` and column `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL17_12 : candidateL (8, 1) (6, 0) = (8327962883793111128407345295089213494302894051024711150009998727955246241820863639718955784227010034184420045008212715369381930151263313587 / 57285638641808555508265876948331122452455289918600631624142661659443239882883159037963258608416371725467798531807917343664520541610053149100) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 1)` and column `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL17_13 : candidateL (8, 1) (6, 1) = (4921670540074435595764851536619838606357586132204304217677774554210121213096687013785831845067248698806752899663952311639719184025724338892577951139 / 85577417306982645473619674302146982270938935899074035933895063209817531629474267396312347583447783726757947359477559308852918218007197337005862584963) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 1)` and column `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL17_14 : candidateL (8, 1) (7, 0) = (-61836090117721282367218204880371725663969490542115276076473024784738279717110129274824528449273986129234139027244492306968872832762204022869949063689748019573 / 1006387619428243025843260883559604542577620506485208326209236667926821169809336632270422553153353239954265613896597480788989492081833034334102411985169958140025) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 1)` and column `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL17_15 : candidateL (8, 1) (7, 1) = (-7714010179368198527915293270685940814356563111029725828946006276849477440649724927645070478940795881221379822873986636777028879621993681663983374229126267750652368249513 / 10663075235692588536925737641941960982306449605673137969373533055664596376351798118694114589850546252986016189522760312773278148004109905523287433273587647820442876372381) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 1)` and column `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL17_16 : candidateL (8, 1) (8, 0) = (-4335369071432902452553994780933153090933084445479697249171316324668556010338865532020525906764970423933706626632586943818910828604681291306286853217246043725421532038423159311 / 8163080076047423919956114309262919058223045947651844619054469958340213575706872783820605583579124225652662302833997503259566888699382777543318649622081116892772173681179670518) := rfl

/-- Exact entry of the candidate rational LDL lower factor at row `(8, 1)` and column `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupL17_17 : candidateL (8, 1) (8, 1) = 1 := rfl

/-- Exact rational candidate LDL pivot at coordinate `(0, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupD0 : candidateD (0, 0) = (844344421 / 5000000000) := rfl

/-- Exact rational candidate LDL pivot at coordinate `(0, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupD1 : candidateD (0, 1) = (237585050301238571197 / 1899774947250000000000) := rfl

/-- Exact rational candidate LDL pivot at coordinate `(1, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupD2 : candidateD (1, 0) = (423644250660944516101737235336379 / 3801360804819817139152000000000000) := rfl

/-- Exact rational candidate LDL pivot at coordinate `(1, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupD3 : candidateD (1, 1) = (23770539632734526952135925734415220790286229 / 847288501321889032203474470672758000000000000) := rfl

/-- Exact rational candidate LDL pivot at coordinate `(2, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupD4 : candidateD (2, 0) = (354942122666716914965981724472259643561299865402082343 / 5942634908183631738033981433603805197571557250000000000) := rfl

/-- Exact rational candidate LDL pivot at coordinate `(2, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupD5 : candidateD (2, 1) = (8578833436281581511032552402181023031781097743395257798276791667141 / 567907396266747063945570759155615429698079784643331748800000000000000) := rfl

/-- Exact rational candidate LDL pivot at coordinate `(3, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupD6 : candidateD (3, 0) = (3677441341298376587320574715642358111740755934693759373794539382468645961431 / 85788334362815815110325524021810230317810977433952577982767916671410000000000) := rfl

/-- Exact rational candidate LDL pivot at coordinate `(3, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupD7 : candidateD (3, 1) = (5103417837585506453131985489853233000913906983341856008103928116878206110492216795074613 / 735488268259675317464114943128471622348151186938751874758907876493729192286200000000000000) := rfl

/-- Exact rational candidate LDL pivot at coordinate `(4, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupD8 : candidateD (4, 0) = (3374678588997106487456148548893055303588899868492990205635634164449652859410398286025658633917079 / 102068356751710129062639709797064660018278139666837120162078562337564122209844335901492260000000000) := rfl

/-- Exact rational candidate LDL pivot at coordinate `(4, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupD9 : candidateD (4, 1) = (3372380286939087898627030094994726994740819004418165725092519412672061973736996571938644155995339714831864123 / 674935717799421297491229709778611060717779973698598041127126832889930571882079657205131726783415800000000000000) := rfl

/-- Exact rational candidate LDL pivot at coordinate `(5, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupD10 : candidateD (5, 0) = (316788509642653282411871200016937591389226521882641127404292297661616398665791273842814766458783010587142298527401403 / 13489521147756351594508120379978907978963276017672662900370077650688247894947986287754576623981358859327456492000000000) := rfl

/-- Exact rational candidate LDL pivot at coordinate `(5, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupD11 : candidateD (5, 1) = (2178086320028428890630996274523324139276218472240515640652571155194888671327765522539610392543674863805412151879587631901205192331 / 633577019285306564823742400033875182778453043765282254808584595323232797331582547685629532917566021174284597054802806000000000000000) := rfl

/-- Exact rational candidate LDL pivot at coordinate `(6, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupD12 : candidateD (6, 0) = (572856386418085555082658769483311224524552899186006316241426616594432398828831590379632586084163717254677985318079173436645205416100531491 / 43561726400568577812619925490466482785524369444810312813051423103897773426555310450792207850873497276108243037591752638024103846620000000000) := rfl

/-- Exact rational candidate LDL pivot at coordinate `(6, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupD13 : candidateD (6, 1) = (28525805768994215157873224767382327423646311966358011977965021069939177209824755798770782527815927908919315786492519769617639406002399112335287528321 / 12730141920401901224059083766295804989434508870800140360920591479876275529529590897325168579648082605659510784846203854147671231468900699800000000000000) := rfl

/-- Exact rational candidate LDL pivot at coordinate `(7, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupD14 : candidateD (7, 0) = (40255504777129721033730435342384181703104820259408333048369466717072846792373465290816902126134129598170624555863899231559579683273321373364096479406798325601 / 5134645038418958728417180458128818936256336153944442156033703792589051897768456043778740855006867023605476841568653558531175093080431840220351755097780000000000) := rfl

/-- Exact rational candidate LDL pivot at coordinate `(7, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupD15 : candidateD (7, 1) = (10663075235692588536925737641941960982306449605673137969373533055664596376351798118694114589850546252986016189522760312773278148004109905523287433273587647820442876372381 / 8051100955425944206746087068476836340620964051881666609673893343414569358474693058163380425226825919634124911172779846311915936654664274672819295881359665120200000000000000) := rfl

/-- Exact rational candidate LDL pivot at coordinate `(8, 0)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupD16 : candidateD (8, 0) = (12244620114071135879934171463894378587334568921477766928581704937510320363560309175730908375368686338478993454250996254889350333049074166314977974433121675339158260521769505777 / 53315376178462942684628688209709804911532248028365689846867665278322981881758990593470572949252731264930080947613801563866390740020549527616437166367938239102214381861905000000000) := rfl

/-- Exact rational candidate LDL pivot at coordinate `(8, 1)`
for the lower certificate of memory-eight ADMM at `187/100`. -/
@[simp] theorem lookupD17 : candidateD (8, 1) = (377429665136554443048974215198751220750394804810435918228891855266444227005647727174610646634325632071753689252383805761199309176952155047212890628605876374648078688099379730314259517 / 4081540038023711959978057154631459529111522973825922309527234979170106787853436391910302791789562112826331151416998751629783444349691388771659324811040558446386086840589835259000000000000) := rfl

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.Lower

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK0_0 : candidateK (0, 0) (0, 0) = (425436247 / 2500000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK0_1 : candidateK (0, 0) (0, 1) = (-2647403867 / 30000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK0_2 : candidateK (0, 0) (1, 0) = (-1026026163 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK0_3 : candidateK (0, 0) (1, 1) = (-21195405119 / 1500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK0_4 : candidateK (0, 0) (2, 0) = (-12633791 / 125000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK0_5 : candidateK (0, 0) (2, 1) = (10040520243 / 100000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK0_6 : candidateK (0, 0) (3, 0) = (24400977 / 625000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK0_7 : candidateK (0, 0) (3, 1) = (393671133 / 62500000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK0_8 : candidateK (0, 0) (4, 0) = (-7364147 / 4000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK0_9 : candidateK (0, 0) (4, 1) = (-1896491169 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK0_10 : candidateK (0, 0) (5, 0) = (10626217 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK0_11 : candidateK (0, 0) (5, 1) = (998772681 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK0_12 : candidateK (0, 0) (6, 0) = (31232247 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK0_13 : candidateK (0, 0) (6, 1) = (-37167427 / 25000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK0_14 : candidateK (0, 0) (7, 0) = (18444633 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK0_15 : candidateK (0, 0) (7, 1) = (305206367 / 100000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK0_16 : candidateK (0, 0) (8, 0) = (-32504213 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK0_17 : candidateK (0, 0) (8, 1) = (49741949 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK1_0 : candidateK (0, 1) (0, 0) = (-2647403867 / 30000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK1_1 : candidateK (0, 1) (0, 1) = (42792293577 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK1_2 : candidateK (0, 1) (1, 0) = (12247767821 / 750000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK1_3 : candidateK (0, 1) (1, 1) = (-7321844507 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK1_4 : candidateK (0, 1) (2, 0) = (67181221 / 2500000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK1_5 : candidateK (0, 1) (2, 1) = (-11546217901 / 100000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK1_6 : candidateK (0, 1) (3, 0) = (20282746011 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK1_7 : candidateK (0, 1) (3, 1) = (83613069 / 25000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK1_8 : candidateK (0, 1) (4, 0) = (-2158593 / 1250000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK1_9 : candidateK (0, 1) (4, 1) = (-8542289397 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK1_10 : candidateK (0, 1) (5, 0) = (1563939 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK1_11 : candidateK (0, 1) (5, 1) = (1787315373 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK1_12 : candidateK (0, 1) (6, 0) = (11696139 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK1_13 : candidateK (0, 1) (6, 1) = (-1082159293 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK1_14 : candidateK (0, 1) (7, 0) = (19335921 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK1_15 : candidateK (0, 1) (7, 1) = (34903647 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK1_16 : candidateK (0, 1) (8, 0) = (-14372823 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(0, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK1_17 : candidateK (0, 1) (8, 1) = (-219551917 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK2_0 : candidateK (1, 0) (0, 0) = (-1026026163 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK2_1 : candidateK (1, 0) (0, 1) = (12247767821 / 750000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK2_2 : candidateK (1, 0) (1, 0) = (94048139 / 500000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK2_3 : candidateK (1, 0) (1, 1) = (2640051487 / 300000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK2_4 : candidateK (1, 0) (2, 0) = (-184348543 / 5000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK2_5 : candidateK (1, 0) (2, 1) = (-26851866843 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK2_6 : candidateK (1, 0) (3, 0) = (-886728881 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK2_7 : candidateK (1, 0) (3, 1) = (1729426543 / 50000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK2_8 : candidateK (1, 0) (4, 0) = (395814657 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK2_9 : candidateK (1, 0) (4, 1) = (1180848243 / 100000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK2_10 : candidateK (1, 0) (5, 0) = (-1819331 / 4000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK2_11 : candidateK (1, 0) (5, 1) = (-5122818153 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK2_12 : candidateK (1, 0) (6, 0) = (-8110509 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK2_13 : candidateK (1, 0) (6, 1) = (491095729 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK2_14 : candidateK (1, 0) (7, 0) = (19272843 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK2_15 : candidateK (1, 0) (7, 1) = (-243489603 / 100000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK2_16 : candidateK (1, 0) (8, 0) = (13564561 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK2_17 : candidateK (1, 0) (8, 1) = (467540343 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK3_0 : candidateK (1, 1) (0, 0) = (-21195405119 / 1500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK3_1 : candidateK (1, 1) (0, 1) = (-7321844507 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK3_2 : candidateK (1, 1) (1, 0) = (2640051487 / 300000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK3_3 : candidateK (1, 1) (1, 1) = (19466252519 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK3_4 : candidateK (1, 1) (2, 0) = (2355809303 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK3_5 : candidateK (1, 1) (2, 1) = (-400606409 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK3_6 : candidateK (1, 1) (3, 0) = (-393286323 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK3_7 : candidateK (1, 1) (3, 1) = (-1841995307 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK3_8 : candidateK (1, 1) (4, 0) = (11276702713 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK3_9 : candidateK (1, 1) (4, 1) = (3260788869 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK3_10 : candidateK (1, 1) (5, 0) = (-865040667 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK3_11 : candidateK (1, 1) (5, 1) = (-445982113 / 100000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK3_12 : candidateK (1, 1) (6, 0) = (-282982551 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK3_13 : candidateK (1, 1) (6, 1) = (444745633 / 100000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK3_14 : candidateK (1, 1) (7, 0) = (123233 / 1562500000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK3_15 : candidateK (1, 1) (7, 1) = (-583955893 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK3_16 : candidateK (1, 1) (8, 0) = (1944513 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(1, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK3_17 : candidateK (1, 1) (8, 1) = (13528843 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK4_0 : candidateK (2, 0) (0, 0) = (-12633791 / 125000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK4_1 : candidateK (2, 0) (0, 1) = (67181221 / 2500000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK4_2 : candidateK (2, 0) (1, 0) = (-184348543 / 5000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK4_3 : candidateK (2, 0) (1, 1) = (2355809303 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK4_4 : candidateK (2, 0) (2, 0) = (597136917 / 2500000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK4_5 : candidateK (2, 0) (2, 1) = (-9653258357 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK4_6 : candidateK (2, 0) (3, 0) = (-611181909 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK4_7 : candidateK (2, 0) (3, 1) = (-1099162311 / 25000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK4_8 : candidateK (2, 0) (4, 0) = (-303608723 / 4000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK4_9 : candidateK (2, 0) (4, 1) = (10165746237 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK4_10 : candidateK (2, 0) (5, 0) = (668128177 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK4_11 : candidateK (2, 0) (5, 1) = (707148179 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK4_12 : candidateK (2, 0) (6, 0) = (5754519 / 2000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK4_13 : candidateK (2, 0) (6, 1) = (-3991843869 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK4_14 : candidateK (2, 0) (7, 0) = (-81683343 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK4_15 : candidateK (2, 0) (7, 1) = (1025322911 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK4_16 : candidateK (2, 0) (8, 0) = (48956023 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK4_17 : candidateK (2, 0) (8, 1) = (63211813 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK5_0 : candidateK (2, 1) (0, 0) = (10040520243 / 100000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK5_1 : candidateK (2, 1) (0, 1) = (-11546217901 / 100000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK5_2 : candidateK (2, 1) (1, 0) = (-26851866843 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK5_3 : candidateK (2, 1) (1, 1) = (-400606409 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK5_4 : candidateK (2, 1) (2, 0) = (-9653258357 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK5_5 : candidateK (2, 1) (2, 1) = (28122250077 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK5_6 : candidateK (2, 1) (3, 0) = (-2770740929 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK5_7 : candidateK (2, 1) (3, 1) = (-3109609009 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK5_8 : candidateK (2, 1) (4, 0) = (-1606578881 / 100000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK5_9 : candidateK (2, 1) (4, 1) = (1481662713 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK5_10 : candidateK (2, 1) (5, 0) = (1741650101 / 100000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK5_11 : candidateK (2, 1) (5, 1) = (161103673 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK5_12 : candidateK (2, 1) (6, 0) = (-27246821 / 31250000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK5_13 : candidateK (2, 1) (6, 1) = (-1150167157 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK5_14 : candidateK (2, 1) (7, 0) = (-1033675619 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK5_15 : candidateK (2, 1) (7, 1) = (1783030893 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK5_16 : candidateK (2, 1) (8, 0) = (1173011 / 4000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(2, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK5_17 : candidateK (2, 1) (8, 1) = (-124136569 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK6_0 : candidateK (3, 0) (0, 0) = (24400977 / 625000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK6_1 : candidateK (3, 0) (0, 1) = (20282746011 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK6_2 : candidateK (3, 0) (1, 0) = (-886728881 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK6_3 : candidateK (3, 0) (1, 1) = (-393286323 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK6_4 : candidateK (3, 0) (2, 0) = (-611181909 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK6_5 : candidateK (3, 0) (2, 1) = (-2770740929 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK6_6 : candidateK (3, 0) (3, 0) = (977837553 / 5000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK6_7 : candidateK (3, 0) (3, 1) = (6003365657 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK6_8 : candidateK (3, 0) (4, 0) = (-197146981 / 4000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK6_9 : candidateK (3, 0) (4, 1) = (-19817984161 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK6_10 : candidateK (3, 0) (5, 0) = (-614792863 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK6_11 : candidateK (3, 0) (5, 1) = (9179382483 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK6_12 : candidateK (3, 0) (6, 0) = (466495211 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK6_13 : candidateK (3, 0) (6, 1) = (284781119 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK6_14 : candidateK (3, 0) (7, 0) = (73259307 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK6_15 : candidateK (3, 0) (7, 1) = (-5644994073 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK6_16 : candidateK (3, 0) (8, 0) = (-113672521 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK6_17 : candidateK (3, 0) (8, 1) = (312835119 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK7_0 : candidateK (3, 1) (0, 0) = (393671133 / 62500000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK7_1 : candidateK (3, 1) (0, 1) = (83613069 / 25000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK7_2 : candidateK (3, 1) (1, 0) = (1729426543 / 50000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK7_3 : candidateK (3, 1) (1, 1) = (-1841995307 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK7_4 : candidateK (3, 1) (2, 0) = (-1099162311 / 25000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK7_5 : candidateK (3, 1) (2, 1) = (-3109609009 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK7_6 : candidateK (3, 1) (3, 0) = (6003365657 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK7_7 : candidateK (3, 1) (3, 1) = (54574533 / 2000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK7_8 : candidateK (3, 1) (4, 0) = (-267034837 / 50000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK7_9 : candidateK (3, 1) (4, 1) = (-1722288191 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK7_10 : candidateK (3, 1) (5, 0) = (-1807963057 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK7_11 : candidateK (3, 1) (5, 1) = (-40939011 / 12500000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK7_12 : candidateK (3, 1) (6, 0) = (553123069 / 50000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK7_13 : candidateK (3, 1) (6, 1) = (203792041 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK7_14 : candidateK (3, 1) (7, 0) = (1745745063 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK7_15 : candidateK (3, 1) (7, 1) = (-486651501 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK7_16 : candidateK (3, 1) (8, 0) = (-8523391 / 4000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(3, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK7_17 : candidateK (3, 1) (8, 1) = (207230563 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK8_0 : candidateK (4, 0) (0, 0) = (-7364147 / 4000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK8_1 : candidateK (4, 0) (0, 1) = (-2158593 / 1250000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK8_2 : candidateK (4, 0) (1, 0) = (395814657 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK8_3 : candidateK (4, 0) (1, 1) = (11276702713 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK8_4 : candidateK (4, 0) (2, 0) = (-303608723 / 4000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK8_5 : candidateK (4, 0) (2, 1) = (-1606578881 / 100000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK8_6 : candidateK (4, 0) (3, 0) = (-197146981 / 4000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK8_7 : candidateK (4, 0) (3, 1) = (-267034837 / 50000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK8_8 : candidateK (4, 0) (4, 0) = (366046841 / 2500000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK8_9 : candidateK (4, 0) (4, 1) = (525754897 / 100000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK8_10 : candidateK (4, 0) (5, 0) = (-571274859 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK8_11 : candidateK (4, 0) (5, 1) = (-14115470617 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK8_12 : candidateK (4, 0) (6, 0) = (-374289941 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK8_13 : candidateK (4, 0) (6, 1) = (1836208847 / 62500000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK8_14 : candidateK (4, 0) (7, 0) = (6404283 / 5000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK8_15 : candidateK (4, 0) (7, 1) = (85653687 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK8_16 : candidateK (4, 0) (8, 0) = (52062533 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK8_17 : candidateK (4, 0) (8, 1) = (-361259751 / 62500000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK9_0 : candidateK (4, 1) (0, 0) = (-1896491169 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK9_1 : candidateK (4, 1) (0, 1) = (-8542289397 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK9_2 : candidateK (4, 1) (1, 0) = (1180848243 / 100000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK9_3 : candidateK (4, 1) (1, 1) = (3260788869 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK9_4 : candidateK (4, 1) (2, 0) = (10165746237 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK9_5 : candidateK (4, 1) (2, 1) = (1481662713 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK9_6 : candidateK (4, 1) (3, 0) = (-19817984161 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK9_7 : candidateK (4, 1) (3, 1) = (-1722288191 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK9_8 : candidateK (4, 1) (4, 0) = (525754897 / 100000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK9_9 : candidateK (4, 1) (4, 1) = (2658467721 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK9_10 : candidateK (4, 1) (5, 0) = (199066761 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK9_11 : candidateK (4, 1) (5, 1) = (-595907993 / 100000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK9_12 : candidateK (4, 1) (6, 0) = (-3291301621 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK9_13 : candidateK (4, 1) (6, 1) = (-1374958249 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK9_14 : candidateK (4, 1) (7, 0) = (3954801 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK9_15 : candidateK (4, 1) (7, 1) = (99338499 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK9_16 : candidateK (4, 1) (8, 0) = (69385591 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(4, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK9_17 : candidateK (4, 1) (8, 1) = (131643883 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK10_0 : candidateK (5, 0) (0, 0) = (10626217 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK10_1 : candidateK (5, 0) (0, 1) = (1563939 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK10_2 : candidateK (5, 0) (1, 0) = (-1819331 / 4000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK10_3 : candidateK (5, 0) (1, 1) = (-865040667 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK10_4 : candidateK (5, 0) (2, 0) = (668128177 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK10_5 : candidateK (5, 0) (2, 1) = (1741650101 / 100000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK10_6 : candidateK (5, 0) (3, 0) = (-614792863 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK10_7 : candidateK (5, 0) (3, 1) = (-1807963057 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK10_8 : candidateK (5, 0) (4, 0) = (-571274859 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK10_9 : candidateK (5, 0) (4, 1) = (199066761 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK10_10 : candidateK (5, 0) (5, 0) = (948790049 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK10_11 : candidateK (5, 0) (5, 1) = (364255269 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK10_12 : candidateK (5, 0) (6, 0) = (-166509471 / 5000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK10_13 : candidateK (5, 0) (6, 1) = (-10114288479 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK10_14 : candidateK (5, 0) (7, 0) = (-72407913 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK10_15 : candidateK (5, 0) (7, 1) = (435767343 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK10_16 : candidateK (5, 0) (8, 0) = (-34116167 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK10_17 : candidateK (5, 0) (8, 1) = (-728110637 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK11_0 : candidateK (5, 1) (0, 0) = (998772681 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK11_1 : candidateK (5, 1) (0, 1) = (1787315373 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK11_2 : candidateK (5, 1) (1, 0) = (-5122818153 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK11_3 : candidateK (5, 1) (1, 1) = (-445982113 / 100000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK11_4 : candidateK (5, 1) (2, 0) = (707148179 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK11_5 : candidateK (5, 1) (2, 1) = (161103673 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK11_6 : candidateK (5, 1) (3, 0) = (9179382483 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK11_7 : candidateK (5, 1) (3, 1) = (-40939011 / 12500000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK11_8 : candidateK (5, 1) (4, 0) = (-14115470617 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK11_9 : candidateK (5, 1) (4, 1) = (-595907993 / 100000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK11_10 : candidateK (5, 1) (5, 0) = (364255269 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK11_11 : candidateK (5, 1) (5, 1) = (7707737933 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK11_12 : candidateK (5, 1) (6, 0) = (117470207 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK11_13 : candidateK (5, 1) (6, 1) = (-686143229 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK11_14 : candidateK (5, 1) (7, 0) = (-6771431 / 3906250000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK11_15 : candidateK (5, 1) (7, 1) = (-103214613 / 62500000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK11_16 : candidateK (5, 1) (8, 0) = (3038921 / 4000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(5, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK11_17 : candidateK (5, 1) (8, 1) = (288919797 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK12_0 : candidateK (6, 0) (0, 0) = (31232247 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK12_1 : candidateK (6, 0) (0, 1) = (11696139 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK12_2 : candidateK (6, 0) (1, 0) = (-8110509 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK12_3 : candidateK (6, 0) (1, 1) = (-282982551 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK12_4 : candidateK (6, 0) (2, 0) = (5754519 / 2000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK12_5 : candidateK (6, 0) (2, 1) = (-27246821 / 31250000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK12_6 : candidateK (6, 0) (3, 0) = (466495211 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK12_7 : candidateK (6, 0) (3, 1) = (553123069 / 50000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK12_8 : candidateK (6, 0) (4, 0) = (-374289941 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK12_9 : candidateK (6, 0) (4, 1) = (-3291301621 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK12_10 : candidateK (6, 0) (5, 0) = (-166509471 / 5000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK12_11 : candidateK (6, 0) (5, 1) = (117470207 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK12_12 : candidateK (6, 0) (6, 0) = (559304839 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK12_13 : candidateK (6, 0) (6, 1) = (303478487 / 62500000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK12_14 : candidateK (6, 0) (7, 0) = (-67581931 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK12_15 : candidateK (6, 0) (7, 1) = (-7509204129 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK12_16 : candidateK (6, 0) (8, 0) = (-116884799 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK12_17 : candidateK (6, 0) (8, 1) = (3989338229 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK13_0 : candidateK (6, 1) (0, 0) = (-37167427 / 25000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK13_1 : candidateK (6, 1) (0, 1) = (-1082159293 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK13_2 : candidateK (6, 1) (1, 0) = (491095729 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK13_3 : candidateK (6, 1) (1, 1) = (444745633 / 100000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK13_4 : candidateK (6, 1) (2, 0) = (-3991843869 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK13_5 : candidateK (6, 1) (2, 1) = (-1150167157 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK13_6 : candidateK (6, 1) (3, 0) = (284781119 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK13_7 : candidateK (6, 1) (3, 1) = (203792041 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK13_8 : candidateK (6, 1) (4, 0) = (1836208847 / 62500000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK13_9 : candidateK (6, 1) (4, 1) = (-1374958249 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK13_10 : candidateK (6, 1) (5, 0) = (-10114288479 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK13_11 : candidateK (6, 1) (5, 1) = (-686143229 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK13_12 : candidateK (6, 1) (6, 0) = (303478487 / 62500000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK13_13 : candidateK (6, 1) (6, 1) = (3008881147 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK13_14 : candidateK (6, 1) (7, 0) = (-583378237 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK13_15 : candidateK (6, 1) (7, 1) = (-2253082583 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK13_16 : candidateK (6, 1) (8, 0) = (-164497 / 312500000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(6, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK13_17 : candidateK (6, 1) (8, 1) = (33896179 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK14_0 : candidateK (7, 0) (0, 0) = (18444633 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK14_1 : candidateK (7, 0) (0, 1) = (19335921 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK14_2 : candidateK (7, 0) (1, 0) = (19272843 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK14_3 : candidateK (7, 0) (1, 1) = (123233 / 1562500000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK14_4 : candidateK (7, 0) (2, 0) = (-81683343 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK14_5 : candidateK (7, 0) (2, 1) = (-1033675619 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK14_6 : candidateK (7, 0) (3, 0) = (73259307 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK14_7 : candidateK (7, 0) (3, 1) = (1745745063 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK14_8 : candidateK (7, 0) (4, 0) = (6404283 / 5000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK14_9 : candidateK (7, 0) (4, 1) = (3954801 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK14_10 : candidateK (7, 0) (5, 0) = (-72407913 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK14_11 : candidateK (7, 0) (5, 1) = (-6771431 / 3906250000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK14_12 : candidateK (7, 0) (6, 0) = (-67581931 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK14_13 : candidateK (7, 0) (6, 1) = (-583378237 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK14_14 : candidateK (7, 0) (7, 0) = (80771793 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK14_15 : candidateK (7, 0) (7, 1) = (1743584857 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK14_16 : candidateK (7, 0) (8, 0) = (-19732583 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK14_17 : candidateK (7, 0) (8, 1) = (-529609881 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK15_0 : candidateK (7, 1) (0, 0) = (305206367 / 100000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK15_1 : candidateK (7, 1) (0, 1) = (34903647 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK15_2 : candidateK (7, 1) (1, 0) = (-243489603 / 100000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK15_3 : candidateK (7, 1) (1, 1) = (-583955893 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK15_4 : candidateK (7, 1) (2, 0) = (1025322911 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK15_5 : candidateK (7, 1) (2, 1) = (1783030893 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK15_6 : candidateK (7, 1) (3, 0) = (-5644994073 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK15_7 : candidateK (7, 1) (3, 1) = (-486651501 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK15_8 : candidateK (7, 1) (4, 0) = (85653687 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK15_9 : candidateK (7, 1) (4, 1) = (99338499 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK15_10 : candidateK (7, 1) (5, 0) = (435767343 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK15_11 : candidateK (7, 1) (5, 1) = (-103214613 / 62500000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK15_12 : candidateK (7, 1) (6, 0) = (-7509204129 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK15_13 : candidateK (7, 1) (6, 1) = (-2253082583 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK15_14 : candidateK (7, 1) (7, 0) = (1743584857 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK15_15 : candidateK (7, 1) (7, 1) = (881645587 / 100000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK15_16 : candidateK (7, 1) (8, 0) = (-4758491 / 2500000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(7, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK15_17 : candidateK (7, 1) (8, 1) = (-1728641579 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK16_0 : candidateK (8, 0) (0, 0) = (-32504213 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK16_1 : candidateK (8, 0) (0, 1) = (-14372823 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK16_2 : candidateK (8, 0) (1, 0) = (13564561 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK16_3 : candidateK (8, 0) (1, 1) = (1944513 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK16_4 : candidateK (8, 0) (2, 0) = (48956023 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK16_5 : candidateK (8, 0) (2, 1) = (1173011 / 4000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK16_6 : candidateK (8, 0) (3, 0) = (-113672521 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK16_7 : candidateK (8, 0) (3, 1) = (-8523391 / 4000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK16_8 : candidateK (8, 0) (4, 0) = (52062533 / 10000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK16_9 : candidateK (8, 0) (4, 1) = (69385591 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK16_10 : candidateK (8, 0) (5, 0) = (-34116167 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK16_11 : candidateK (8, 0) (5, 1) = (3038921 / 4000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK16_12 : candidateK (8, 0) (6, 0) = (-116884799 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK16_13 : candidateK (8, 0) (6, 1) = (-164497 / 312500000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupK16_14 : candidateK (8, 0) (7, 0) = (-19732583 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupK16_15 : candidateK (8, 0) (7, 1) = (-4758491 / 2500000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupK16_16 : candidateK (8, 0) (8, 0) = (6143019 / 1250000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupK16_17 : candidateK (8, 0) (8, 1) = (11251237 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK17_0 : candidateK (8, 1) (0, 0) = (49741949 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK17_1 : candidateK (8, 1) (0, 1) = (-219551917 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK17_2 : candidateK (8, 1) (1, 0) = (467540343 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK17_3 : candidateK (8, 1) (1, 1) = (13528843 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK17_4 : candidateK (8, 1) (2, 0) = (63211813 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK17_5 : candidateK (8, 1) (2, 1) = (-124136569 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK17_6 : candidateK (8, 1) (3, 0) = (312835119 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK17_7 : candidateK (8, 1) (3, 1) = (207230563 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK17_8 : candidateK (8, 1) (4, 0) = (-361259751 / 62500000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK17_9 : candidateK (8, 1) (4, 1) = (131643883 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK17_10 : candidateK (8, 1) (5, 0) = (-728110637 / 125000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK17_11 : candidateK (8, 1) (5, 1) = (288919797 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK17_12 : candidateK (8, 1) (6, 0) = (3989338229 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK17_13 : candidateK (8, 1) (6, 1) = (33896179 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupK17_14 : candidateK (8, 1) (7, 0) = (-529609881 / 250000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupK17_15 : candidateK (8, 1) (7, 1) = (-1728641579 / 500000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupK17_16 : candidateK (8, 1) (8, 0) = (11251237 / 20000000000) := rfl

/-- Exact entry of the certificate matrix at `47/25`, at row `(8, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupK17_17 : candidateK (8, 1) (8, 1) = (1020735311 / 500000000000) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL0_0 : candidateL (0, 0) (0, 0) = 1 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL0_1 : candidateL (0, 0) (0, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL0_2 : candidateL (0, 0) (1, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL0_3 : candidateL (0, 0) (1, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL0_4 : candidateL (0, 0) (2, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL0_5 : candidateL (0, 0) (2, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL0_6 : candidateL (0, 0) (3, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL0_7 : candidateL (0, 0) (3, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL0_8 : candidateL (0, 0) (4, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL0_9 : candidateL (0, 0) (4, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL0_10 : candidateL (0, 0) (5, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL0_11 : candidateL (0, 0) (5, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL0_12 : candidateL (0, 0) (6, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL0_13 : candidateL (0, 0) (6, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL0_14 : candidateL (0, 0) (7, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL0_15 : candidateL (0, 0) (7, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL0_16 : candidateL (0, 0) (8, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL0_17 : candidateL (0, 0) (8, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL1_0 : candidateL (0, 1) (0, 0) = (-2647403867 / 5105234964) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL1_1 : candidateL (0, 1) (0, 1) = 1 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL1_2 : candidateL (0, 1) (1, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL1_3 : candidateL (0, 1) (1, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL1_4 : candidateL (0, 1) (2, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL1_5 : candidateL (0, 1) (2, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL1_6 : candidateL (0, 1) (3, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL1_7 : candidateL (0, 1) (3, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL1_8 : candidateL (0, 1) (4, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL1_9 : candidateL (0, 1) (4, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL1_10 : candidateL (0, 1) (5, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL1_11 : candidateL (0, 1) (5, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL1_12 : candidateL (0, 1) (6, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL1_13 : candidateL (0, 1) (6, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL1_14 : candidateL (0, 1) (7, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL1_15 : candidateL (0, 1) (7, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL1_16 : candidateL (0, 1) (8, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(0, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL1_17 : candidateL (0, 1) (8, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL2_0 : candidateL (1, 0) (0, 0) = (-1026026163 / 1701744988) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL2_1 : candidateL (1, 0) (0, 1) = (-141195189856979630631 / 480175459201995236459) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL2_2 : candidateL (1, 0) (1, 0) = 1 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL2_3 : candidateL (1, 0) (1, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL2_4 : candidateL (1, 0) (2, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL2_5 : candidateL (1, 0) (2, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL2_6 : candidateL (1, 0) (3, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL2_7 : candidateL (1, 0) (3, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL2_8 : candidateL (1, 0) (4, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL2_9 : candidateL (1, 0) (4, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL2_10 : candidateL (1, 0) (5, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL2_11 : candidateL (1, 0) (5, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL2_12 : candidateL (1, 0) (6, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL2_13 : candidateL (1, 0) (6, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL2_14 : candidateL (1, 0) (7, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL2_15 : candidateL (1, 0) (7, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL2_16 : candidateL (1, 0) (8, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL2_17 : candidateL (1, 0) (8, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL3_0 : candidateL (1, 1) (0, 0) = (-21195405119 / 255261748200) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL3_1 : candidateL (1, 1) (0, 1) = (-280391216943318651661 / 960350918403990472918) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL3_2 : candidateL (1, 1) (1, 0) = (-2517536904707688096697126222475 / 27704003278353749166299564387234) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL3_3 : candidateL (1, 1) (1, 1) = 1 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL3_4 : candidateL (1, 1) (2, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL3_5 : candidateL (1, 1) (2, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL3_6 : candidateL (1, 1) (3, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL3_7 : candidateL (1, 1) (3, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL3_8 : candidateL (1, 1) (4, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL3_9 : candidateL (1, 1) (4, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL3_10 : candidateL (1, 1) (5, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL3_11 : candidateL (1, 1) (5, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL3_12 : candidateL (1, 1) (6, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL3_13 : candidateL (1, 1) (6, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL3_14 : candidateL (1, 1) (7, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL3_15 : candidateL (1, 1) (7, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL3_16 : candidateL (1, 1) (8, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(1, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL3_17 : candidateL (1, 1) (8, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL4_0 : candidateL (2, 0) (0, 0) = (-252675820 / 425436247) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL4_1 : candidateL (2, 0) (0, 1) = (-97787707377595468800 / 480175459201995236459) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL4_2 : candidateL (2, 0) (1, 0) = (-12642708807132945506675603880750 / 13852001639176874583149782193617) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL4_3 : candidateL (2, 0) (1, 1) = (-3585546492148606632465139421373575450911475 / 4521982735642847633950652884960239671353982) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL4_4 : candidateL (2, 0) (2, 0) = 1 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL4_5 : candidateL (2, 0) (2, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL4_6 : candidateL (2, 0) (3, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL4_7 : candidateL (2, 0) (3, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL4_8 : candidateL (2, 0) (4, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL4_9 : candidateL (2, 0) (4, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL4_10 : candidateL (2, 0) (5, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL4_11 : candidateL (2, 0) (5, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL4_12 : candidateL (2, 0) (6, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL4_13 : candidateL (2, 0) (6, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL4_14 : candidateL (2, 0) (7, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL4_15 : candidateL (2, 0) (7, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL4_16 : candidateL (2, 0) (8, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL4_17 : candidateL (2, 0) (8, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL5_0 : candidateL (2, 1) (0, 0) = (10040520243 / 17017449880) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL5_1 : candidateL (2, 1) (0, 1) = (-485472648182068663245 / 960350918403990472918) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL5_2 : candidateL (2, 1) (1, 0) = (-1417501937048606956949886149706 / 13852001639176874583149782193617) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL5_3 : candidateL (2, 1) (1, 1) = (-1112299910935135220659911362922310753739730 / 2260991367821423816975326442480119835676991) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL5_4 : candidateL (2, 1) (2, 0) = (14586301145429163179348804980637788682441889313110806 / 138108755921539296541142746367048194637561805205298975) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL5_5 : candidateL (2, 1) (2, 1) = 1 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL5_6 : candidateL (2, 1) (3, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL5_7 : candidateL (2, 1) (3, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL5_8 : candidateL (2, 1) (4, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL5_9 : candidateL (2, 1) (4, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL5_10 : candidateL (2, 1) (5, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL5_11 : candidateL (2, 1) (5, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL5_12 : candidateL (2, 1) (6, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL5_13 : candidateL (2, 1) (6, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL5_14 : candidateL (2, 1) (7, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL5_15 : candidateL (2, 1) (7, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL5_16 : candidateL (2, 1) (8, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(2, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL5_17 : candidateL (2, 1) (8, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL6_0 : candidateL (3, 0) (0, 0) = (97603908 / 425436247) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL6_1 : candidateL (3, 0) (0, 1) = (232841365193986763706 / 480175459201995236459) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL6_2 : candidateL (3, 0) (1, 0) = (-11344686231616994792190265752809 / 27704003278353749166299564387234) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL6_3 : candidateL (3, 0) (1, 1) = (-512801755057922028411179750214404851379425 / 4521982735642847633950652884960239671353982) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL6_4 : candidateL (3, 0) (2, 0) = (-6423183453152463771542410911325513542258603472949099 / 5524350236861571861645709854681927785502472208211959) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL6_5 : candidateL (3, 0) (2, 1) = (-107655086817823796573029873962860879059598236964160702131168975 / 105539473949538891600641220543941135443426512306027365099419237) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL6_6 : candidateL (3, 0) (3, 0) = 1 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL6_7 : candidateL (3, 0) (3, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL6_8 : candidateL (3, 0) (4, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL6_9 : candidateL (3, 0) (4, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL6_10 : candidateL (3, 0) (5, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL6_11 : candidateL (3, 0) (5, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL6_12 : candidateL (3, 0) (6, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL6_13 : candidateL (3, 0) (6, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL6_14 : candidateL (3, 0) (7, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL6_15 : candidateL (3, 0) (7, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL6_16 : candidateL (3, 0) (8, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL6_17 : candidateL (3, 0) (8, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL7_0 : candidateL (3, 1) (0, 0) = (393671133 / 10635906175) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL7_1 : candidateL (3, 1) (0, 1) = (25312408657149991212 / 480175459201995236459) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL7_2 : candidateL (3, 1) (1, 0) = (4841382814525366426907022828439 / 13852001639176874583149782193617) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL7_3 : candidateL (3, 1) (1, 1) = (-1492189249459506874028618382805915163571451 / 4521982735642847633950652884960239671353982) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL7_4 : candidateL (3, 1) (2, 0) = (-20130146644784012789229669279328664742900070004686937 / 138108755921539296541142746367048194637561805205298975) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL7_5 : candidateL (3, 1) (2, 1) = (-46842412699103273019572408979890947107860153581982556270672324 / 105539473949538891600641220543941135443426512306027365099419237) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL7_6 : candidateL (3, 1) (3, 0) = (117156747926881351222543247774491068181433843706797247579074953579879916 / 727218033654263498686582254884176137599989114810558905790154321283382025) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL7_7 : candidateL (3, 1) (3, 1) = 1 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL7_8 : candidateL (3, 1) (4, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL7_9 : candidateL (3, 1) (4, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL7_10 : candidateL (3, 1) (5, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL7_11 : candidateL (3, 1) (5, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL7_12 : candidateL (3, 1) (6, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL7_13 : candidateL (3, 1) (6, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL7_14 : candidateL (3, 1) (7, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL7_15 : candidateL (3, 1) (7, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL7_16 : candidateL (3, 1) (8, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(3, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL7_17 : candidateL (3, 1) (8, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL8_0 : candidateL (4, 0) (0, 0) = (-36820735 / 3403489976) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL8_1 : candidateL (4, 0) (0, 1) = (-20535101064833450775 / 960350918403990472918) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL8_2 : candidateL (4, 0) (1, 0) = (4523606021998180206053249499725 / 13852001639176874583149782193617) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL8_3 : candidateL (4, 0) (1, 1) = (8672029730291609689808202686724777483389925 / 9043965471285695267901305769920479342707964) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL8_4 : candidateL (4, 0) (2, 0) = (-4213112529231249706663720937379854294759501408188741 / 11048700473723143723291419709363855571004944416423918) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL8_5 : candidateL (4, 0) (2, 1) = (317719291566209528180220009786123914820000081032025707436064575 / 1794171057142161157210900749246999302538250709202465206690127029) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL8_6 : candidateL (4, 0) (3, 0) = (-114043350400101327276364275239099651657263987956063101607028300348762630 / 87266164038511619842389870586101136511998693777267068694818518554005843) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL8_7 : candidateL (4, 0) (3, 1) = (-1348250416377883472607607449333330310662259525038450292949603033243746749008694525 / 1758532462872448993917274505119298969704983814768227150036364492420772576388726436) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL8_8 : candidateL (4, 0) (4, 0) = 1 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL8_9 : candidateL (4, 0) (4, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL8_10 : candidateL (4, 0) (5, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL8_11 : candidateL (4, 0) (5, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL8_12 : candidateL (4, 0) (6, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL8_13 : candidateL (4, 0) (6, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL8_14 : candidateL (4, 0) (7, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL8_15 : candidateL (4, 0) (7, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL8_16 : candidateL (4, 0) (8, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL8_17 : candidateL (4, 0) (8, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL9_0 : candidateL (4, 1) (0, 0) = (-1896491169 / 21271812350) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL9_1 : candidateL (4, 1) (0, 1) = (-95540260080508018200 / 480175459201995236459) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL9_2 : candidateL (4, 1) (1, 0) = (-561355149721765642903033393287 / 13852001639176874583149782193617) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL9_3 : candidateL (4, 1) (1, 1) = (-847878179582520420838765850718589901093907 / 9043965471285695267901305769920479342707964) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL9_4 : candidateL (4, 1) (2, 0) = (92072772766419975783539822394285133015887787070616807 / 276217511843078593082285492734096389275123610410597950) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL9_5 : candidateL (4, 1) (2, 1) = (-625942394600933951592723075471795329567662269941758101258678456 / 1794171057142161157210900749246999302538250709202465206690127029) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL9_6 : candidateL (4, 1) (3, 0) = (-379800535850463615255067880976947063212759518342379592724927195423162994 / 2181654100962790496059746764652528412799967344431676717370462963850146075) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL9_7 : candidateL (4, 1) (3, 1) = (-53764791134955145311948429834884946123941106101961200631142145690984738610515547 / 125609461633746356708376750365664212121784558197730510716883178030055184027766174) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL9_8 : candidateL (4, 1) (4, 0) = (269436991494078483715050487772039202776896869289990723891999856435654276092447464340080797606 / 1223485214469906299338833833841056248553895782487867789414854751626815169366112614450013325325) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL9_9 : candidateL (4, 1) (4, 1) = 1 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL9_10 : candidateL (4, 1) (5, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL9_11 : candidateL (4, 1) (5, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL9_12 : candidateL (4, 1) (6, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL9_13 : candidateL (4, 1) (6, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL9_14 : candidateL (4, 1) (7, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL9_15 : candidateL (4, 1) (7, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL9_16 : candidateL (4, 1) (8, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(4, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL9_17 : candidateL (4, 1) (8, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL10_0 : candidateL (5, 0) (0, 0) = (10626217 / 3403489976) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL10_1 : candidateL (5, 0) (0, 1) = (3307533007958064825 / 960350918403990472918) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL10_2 : candidateL (5, 0) (1, 0) = (-1797715524462300941434828575 / 27704003278353749166299564387234) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL10_3 : candidateL (5, 0) (1, 1) = (-270207548679847494118689192601310404690425 / 4521982735642847633950652884960239671353982) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL10_4 : candidateL (5, 0) (2, 0) = (2945232104822172169163429775713805696798671971077095 / 5524350236861571861645709854681927785502472208211959) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL10_5 : candidateL (5, 0) (2, 1) = (1811084656545718675471491428389782257798942121154136893632576000 / 1794171057142161157210900749246999302538250709202465206690127029) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL10_6 : candidateL (5, 0) (3, 0) = (-22691057053837685874722974195723672217609836518423176776034845580821966 / 87266164038511619842389870586101136511998693777267068694818518554005843) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL10_7 : candidateL (5, 0) (3, 1) = (-494458197873601583911222357884203811976971007220034385992158319485959789442995325 / 879266231436224496958637252559649484852491907384113575018182246210386288194363218) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL10_8 : candidateL (5, 0) (4, 0) = (-59349923050614314063009276629348911853539662098563343992508270246588925178809334700052623522 / 48939408578796251973553353353642249942155831299514711576594190065072606774644504578000533013) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL10_9 : candidateL (5, 0) (4, 1) = (-502973871668556490696018231698239284678089436279208694916518023192725806065521033105556364066103056175 / 826101728208724447712184351641151266765883887671423001206725441703775571470197835064267473962593637237) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL10_10 : candidateL (5, 0) (5, 0) = 1 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL10_11 : candidateL (5, 0) (5, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL10_12 : candidateL (5, 0) (6, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL10_13 : candidateL (5, 0) (6, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL10_14 : candidateL (5, 0) (7, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL10_15 : candidateL (5, 0) (7, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL10_16 : candidateL (5, 0) (8, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL10_17 : candidateL (5, 0) (8, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL11_0 : candidateL (5, 1) (0, 0) = (998772681 / 42543624700) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL11_1 : candidateL (5, 1) (0, 1) = (21619461374701524639 / 480175459201995236459) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL11_2 : candidateL (5, 1) (1, 0) = (-3942774499472188337117383292067 / 27704003278353749166299564387234) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL11_3 : candidateL (5, 1) (1, 1) = (-343864984190263331800447056314515837960504 / 2260991367821423816975326442480119835676991) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL11_4 : candidateL (5, 1) (2, 0) = (-20254117987835511739047228853041009897609360841759164 / 138108755921539296541142746367048194637561805205298975) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL11_5 : candidateL (5, 1) (2, 1) = (-213627805511538132901355514034587192376730296146089936011291951 / 1794171057142161157210900749246999302538250709202465206690127029) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL11_6 : candidateL (5, 1) (3, 0) = (244400426306405042340824294368741270478097481284785662524621075430302301 / 727218033654263498686582254884176137599989114810558905790154321283382025) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL11_7 : candidateL (5, 1) (3, 1) = (-1280719807240510534757791068301917490524184438874661385082174015815082806248691229 / 1758532462872448993917274505119298969704983814768227150036364492420772576388726436) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL11_8 : candidateL (5, 1) (4, 0) = (-295073205050839364014628471670381747860718620530789555267428543549492488238248638736915537019 / 1223485214469906299338833833841056248553895782487867789414854751626815169366112614450013325325) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL11_9 : candidateL (5, 1) (4, 1) = (-434720185792259898483269470351311220002978881709507377359303045746250566003345076104001252644667774551 / 1652203456417448895424368703282302533531767775342846002413450883407551142940395670128534947925187274474) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL11_10 : candidateL (5, 1) (5, 0) = (302964525115637637448480477821468139650013741607976214736711770416338036177184027379549287705826371312180832216 / 2578979146791167414821002960972819461617924540613767613249928750874151377372444452745055499506786847347085786625) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL11_11 : candidateL (5, 1) (5, 1) = 1 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL11_12 : candidateL (5, 1) (6, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL11_13 : candidateL (5, 1) (6, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL11_14 : candidateL (5, 1) (7, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL11_15 : candidateL (5, 1) (7, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL11_16 : candidateL (5, 1) (8, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(5, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL11_17 : candidateL (5, 1) (8, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL12_0 : candidateL (6, 0) (0, 0) = (31232247 / 3403489976) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL12_1 : candidateL (6, 0) (0, 1) = (10679693193712735875 / 960350918403990472918) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL12_2 : candidateL (6, 0) (1, 0) = (113572789045352322747884601525 / 13852001639176874583149782193617) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL12_3 : candidateL (6, 0) (1, 1) = (-284146035960704501069445028749748838981025 / 4521982735642847633950652884960239671353982) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL12_4 : candidateL (6, 0) (2, 0) = (330198920720768431665033415689310078528090006382913 / 5524350236861571861645709854681927785502472208211959) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL12_5 : candidateL (6, 0) (2, 1) = (-301681332709766806127474156110721260459594061712849354096098525 / 1794171057142161157210900749246999302538250709202465206690127029) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL12_6 : candidateL (6, 0) (3, 0) = (51732240333577911194588593019985620303722506667555074681863400394122286 / 87266164038511619842389870586101136511998693777267068694818518554005843) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL12_7 : candidateL (6, 0) (3, 1) = (1031418539749374145494389348278441761508654514283510381548940321419476980953641725 / 879266231436224496958637252559649484852491907384113575018182246210386288194363218) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL12_8 : candidateL (6, 0) (4, 0) = (3658697076217314958820680584894622613143649765495866469641607450729522874292496472249218032 / 48939408578796251973553353353642249942155831299514711576594190065072606774644504578000533013) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL12_9 : candidateL (6, 0) (4, 1) = (-2464989709919489820573119094923546537204304217877684025497071987231281135060798121037827754002960238325 / 3304406912834897790848737406564605067063535550685692004826901766815102285880791340257069895850374548948) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL12_10 : candidateL (6, 0) (5, 0) = (-246079725869379509400797034673474793270210155076319946702026595752344462532316049876780633496403313546099093071 / 206318331743293393185680236877825556929433963249101409059994300069932110189795556219604439960542947787766862930) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL12_11 : candidateL (6, 0) (5, 1) = (-5094925835993031603449294459515004041820989269489895884150158878614096610334229275316307957389296426468162139165923648425 / 7020494513957856045057132900741021374310341760047992756633336078547882219568356643063845677257194919740670979803176053394) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL12_12 : candidateL (6, 0) (6, 0) = 1 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL12_13 : candidateL (6, 0) (6, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL12_14 : candidateL (6, 0) (7, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL12_15 : candidateL (6, 0) (7, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL12_16 : candidateL (6, 0) (8, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL12_17 : candidateL (6, 0) (8, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL13_0 : candidateL (6, 1) (0, 0) = (-37167427 / 4254362470) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL13_1 : candidateL (6, 1) (0, 1) = (-11238931887848886948 / 480175459201995236459) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL13_2 : candidateL (6, 1) (1, 0) = (520818466140051140452033842481 / 27704003278353749166299564387234) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL13_3 : candidateL (6, 1) (1, 1) = (317222548139130385213175038676761775767905 / 2260991367821423816975326442480119835676991) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL13_4 : candidateL (6, 1) (2, 0) = (-28404551067166697377579008803184620929955581340894346 / 138108755921539296541142746367048194637561805205298975) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL13_5 : candidateL (6, 1) (2, 1) = (61375641791975985791778900392812521509299384289968701200222861 / 1794171057142161157210900749246999302538250709202465206690127029) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL13_6 : candidateL (6, 1) (3, 0) = (-464747999926436992595574685244395299194669796336253428142994232620543974 / 2181654100962790496059746764652528412799967344431676717370462963850146075) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL13_7 : candidateL (6, 1) (3, 1) = (155124900134998264697044940243196417551589825488976570666987025311462631139147691 / 879266231436224496958637252559649484852491907384113575018182246210386288194363218) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL13_8 : candidateL (6, 1) (4, 0) = (419462266640734335340088839538462006907972019155198527030858543941942040873013714179233743818 / 1223485214469906299338833833841056248553895782487867789414854751626815169366112614450013325325) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL13_9 : candidateL (6, 1) (4, 1) = (-587380666468439356459042609638601907528906747230733514602914140340718332370175123476657173861730521114 / 826101728208724447712184351641151266765883887671423001206725441703775571470197835064267473962593637237) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL13_10 : candidateL (6, 1) (5, 0) = (-148177310709894719618255993743342724149078628812467364018090319759560693542896337958735786574878935252607000093 / 515795829358233482964200592194563892323584908122753522649985750174830275474488890549011099901357369469417157325) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL13_11 : candidateL (6, 1) (5, 1) = (-725899463663544639752717051550841913757868225546755962029008871535664538105295747534799680326185840660033159953780474280 / 3510247256978928022528566450370510687155170880023996378316668039273941109784178321531922838628597459870335489901588026697) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL13_12 : candidateL (6, 1) (6, 0) = (986965269419675953124855188986925520612936699621266027982559507650736121677098910479773240888491580950607208539685848621031709161 / 3511352228417150886113576735208252143874442403537792210352737183066609235329441883681317683508851272258879400055528267479188659350) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL13_13 : candidateL (6, 1) (6, 1) = 1 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL13_14 : candidateL (6, 1) (7, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL13_15 : candidateL (6, 1) (7, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL13_16 : candidateL (6, 1) (8, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(6, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL13_17 : candidateL (6, 1) (8, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL14_0 : candidateL (7, 0) (0, 0) = (18444633 / 3403489976) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL14_1 : candidateL (7, 0) (0, 1) = (11065860950995324125 / 960350918403990472918) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL14_2 : candidateL (7, 0) (1, 0) = (698231020749428204360384643525 / 27704003278353749166299564387234) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL14_3 : candidateL (7, 0) (1, 1) = (291455691845985914247699584026914397145525 / 9043965471285695267901305769920479342707964) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL14_4 : candidateL (7, 0) (2, 0) = (-724356412052810135007859204987008716067424443240017 / 11048700473723143723291419709363855571004944416423918) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL14_5 : candidateL (7, 0) (2, 1) = (-103084111030658148787728814834507834591897757420197182450423900 / 1794171057142161157210900749246999302538250709202465206690127029) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL14_6 : candidateL (7, 0) (3, 0) = (1605905736686372216276126465383347687097526152635486606239948417009137 / 29088721346170539947463290195367045503999564592422356231606172851335281) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL14_7 : candidateL (7, 0) (3, 1) = (17658044216578166666004230903803649817772310856440953303325051884954424131689225 / 62804730816873178354188375182832106060892279098865255358441589015027592013883087) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL14_8 : candidateL (7, 0) (4, 0) = (3937899097489263694191404914327222992933984157322911340906352040133665056222449654218970790 / 48939408578796251973553353353642249942155831299514711576594190065072606774644504578000533013) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL14_9 : candidateL (7, 0) (4, 1) = (3098302800627772170877342377686385709831952206687882799824083042638785669123801741372585678434707726225 / 3304406912834897790848737406564605067063535550685692004826901766815102285880791340257069895850374548948) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL14_10 : candidateL (7, 0) (5, 0) = (53675430860037633348082024169304789787467794735404728428541413690175896971691345018788624544072352278375278111 / 206318331743293393185680236877825556929433963249101409059994300069932110189795556219604439960542947787766862930) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL14_11 : candidateL (7, 0) (5, 1) = (-5714593869526485218205938377579755253475888365123538283365124329606739145318686883133230694514272526673910555336720331075 / 7020494513957856045057132900741021374310341760047992756633336078547882219568356643063845677257194919740670979803176053394) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL14_12 : candidateL (7, 0) (6, 0) = (-400847096559776519244668635078132491513463322504890061779309650466037616077987049930607151508384289885360708297809189425093046059 / 702270445683430177222715347041650428774888480707558442070547436613321847065888376736263536701770254451775880011105653495837731870) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL14_13 : candidateL (7, 0) (6, 1) = (206014526257914704230336331805353991873831285655812326335481420260749779420554933021739083268721682781408485298088462767110124893167605 / 8331408860174409509052662860755489217343621323279000877054493758827737078260798697490427138091114732635341472086107338732510946307179151) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL14_14 : candidateL (7, 0) (7, 0) = 1 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL14_15 : candidateL (7, 0) (7, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL14_16 : candidateL (7, 0) (8, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL14_17 : candidateL (7, 0) (8, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL15_0 : candidateL (7, 1) (0, 0) = (305206367 / 17017449880) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL15_1 : candidateL (7, 1) (0, 1) = (12654641700538858959 / 960350918403990472918) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL15_2 : candidateL (7, 1) (1, 0) = (-13061965920180451562813613104 / 13852001639176874583149782193617) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL15_3 : candidateL (7, 1) (1, 1) = (-76514439585865900681660869046401286078215 / 4521982735642847633950652884960239671353982) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL15_4 : candidateL (7, 1) (2, 0) = (8479097703555438788783602851043627997192043799442797 / 138108755921539296541142746367048194637561805205298975) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL15_5 : candidateL (7, 1) (2, 1) = (272912872800300734907918470181776481491989015364979721351458373 / 1794171057142161157210900749246999302538250709202465206690127029) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL15_6 : candidateL (7, 1) (3, 0) = (-68707883681217593266355803113244702032671975688171456854693624972543357 / 436330820192558099211949352930505682559993468886335343474092592770029215) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL15_7 : candidateL (7, 1) (3, 1) = (79264423218294161079800336033417998680583062385425322827103605384690042794677555 / 1758532462872448993917274505119298969704983814768227150036364492420772576388726436) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL15_8 : candidateL (7, 1) (4, 0) = (-286558390586088712729137842555043814661119691932690465807227345036964446397899619460928370291 / 1223485214469906299338833833841056248553895782487867789414854751626815169366112614450013325325) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL15_9 : candidateL (7, 1) (4, 1) = (342780833904403945576166020378683949411711500265023018233180411058460117202099308637371748784618865161 / 1652203456417448895424368703282302533531767775342846002413450883407551142940395670128534947925187274474) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL15_10 : candidateL (7, 1) (5, 0) = (3624095673302534922052171194648675803363570334475521934694236475560062682715144668574137493509719525193962630121 / 7736937440373502244463008882918458384853773621841302839749786252622454132117333358235166498520360542041257359875) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL15_11 : candidateL (7, 1) (5, 1) = (-3024408274787023759481781963555849968933070106532514029752253448527464955302956010326587864400361734684959859649821656931 / 3510247256978928022528566450370510687155170880023996378316668039273941109784178321531922838628597459870335489901588026697) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL15_12 : candidateL (7, 1) (6, 0) = (-611091364245809424692389694566301193916473277092691789042319257150287123352558050092104238960895565304632917921281901711202997677 / 3511352228417150886113576735208252143874442403537792210352737183066609235329441883681317683508851272258879400055528267479188659350) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL15_13 : candidateL (7, 1) (6, 1) = (9575610126251068315872732839647525966057985927929398007411346448414601080273792059165625046073486382128024888745202223831404101597612001 / 141633950622964961653895268632843316694841562495743014909926393900071530330433577857337261347548950454800805025463824758452686087222045567) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL15_14 : candidateL (7, 1) (7, 0) = (317032061435961497827258027591566450076022376066771180509619068172978026233553721134915277477636582663392200172253963671249504125785603832672129 / 659075705637284295976289210972449040930771816523208115129398819685288420567379088610161594432851151726442763139030315746680619606285728446700920) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL15_15 : candidateL (7, 1) (7, 1) = 1 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL15_16 : candidateL (7, 1) (8, 0) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(7, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL15_17 : candidateL (7, 1) (8, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL16_0 : candidateL (8, 0) (0, 0) = (-32504213 / 3403489976) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL16_1 : candidateL (8, 0) (0, 1) = (-11957131327573128225 / 960350918403990472918) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL16_2 : candidateL (8, 0) (1, 0) = (-91327943461861074599248271125 / 13852001639176874583149782193617) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL16_3 : candidateL (8, 0) (1, 1) = (-40302001216104373460653145720867984190725 / 2260991367821423816975326442480119835676991) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL16_4 : candidateL (8, 0) (2, 0) = (230520419357216517007255965838179837527894841512246 / 5524350236861571861645709854681927785502472208211959) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL16_5 : candidateL (8, 0) (2, 1) = (-15639231351842326527046745767360410520600162215459110836585275 / 1794171057142161157210900749246999302538250709202465206690127029) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL16_6 : candidateL (8, 0) (3, 0) = (-1456346570148033479690950474125133492171992956299769547460401704127919 / 29088721346170539947463290195367045503999564592422356231606172851335281) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL16_7 : candidateL (8, 0) (3, 1) = (-444104652200925969860601791276016372210699603885899294411035831411441389281464975 / 1758532462872448993917274505119298969704983814768227150036364492420772576388726436) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL16_8 : candidateL (8, 0) (4, 0) = (5741095628826559203190465495547620133057375157804177885694040553403494614273194191612132549 / 48939408578796251973553353353642249942155831299514711576594190065072606774644504578000533013) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL16_9 : candidateL (8, 0) (4, 1) = (565385319764848795093093682932200813420591176820418463342244333242663798723871549343636590337741180425 / 3304406912834897790848737406564605067063535550685692004826901766815102285880791340257069895850374548948) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL16_10 : candidateL (8, 0) (5, 0) = (-330041633857600179145836427318274600470251899210751293834708988108317174905669631201175894718608878022928889 / 206318331743293393185680236877825556929433963249101409059994300069932110189795556219604439960542947787766862930) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL16_11 : candidateL (8, 0) (5, 1) = (9039735329467794384654581459229648722632045608437695019452952690630113974876286565490613470498970258171567361998093113425 / 7020494513957856045057132900741021374310341760047992756633336078547882219568356643063845677257194919740670979803176053394) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL16_12 : candidateL (8, 0) (6, 0) = (-28152405720377385689516420442962692811448092590091027814658128483916066982752083098810353047803402923817359843434218172280722540 / 70227044568343017722271534704165042877488848070755844207054743661332184706588837673626353670177025445177588001110565349583773187) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL16_13 : candidateL (8, 0) (6, 1) = (-32479944152655453205999291397353471164544895512266929723075382565182422384698366505760269059776563928477284031511986546120499805272475250 / 141633950622964961653895268632843316694841562495743014909926393900071530330433577857337261347548950454800805025463824758452686087222045567) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 0)` and column `(7, 0)`. -/
@[simp] theorem lookupL16_14 : candidateL (8, 0) (7, 0) = (-117828361999173514905624152476412817587471671915566042802936837389910663079784742949840488299737778016046256489012470564502810223236111277363531 / 131815141127456859195257842194489808186154363304641623025879763937057684113475817722032318886570230345288552627806063149336123921257145689340184) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 0)` and column `(7, 1)`. -/
@[simp] theorem lookupL16_15 : candidateL (8, 0) (7, 1) = (-19821945294650583961339448662482109096633920147593255911891365230485031784549773517848883760440835436283597609125090831544822401416346754770072502210765 / 19358344343060936450304447941863706000603853376832976701682473086708947909781011047043230847503515943963257175987689129428562101191968113366298458700339) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 0)` and column `(8, 0)`. -/
@[simp] theorem lookupL16_16 : candidateL (8, 0) (8, 0) = 1 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 0)` and column `(8, 1)`. -/
@[simp] theorem lookupL16_17 : candidateL (8, 0) (8, 1) = 0 := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL17_0 : candidateL (8, 1) (0, 0) = (49741949 / 21271812350) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL17_1 : candidateL (8, 1) (0, 1) = (-5935062569681455230 / 480175459201995236459) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL17_2 : candidateL (8, 1) (1, 0) = (198587777072871400048933165679 / 13852001639176874583149782193617) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL17_3 : candidateL (8, 1) (1, 1) = (-37240974153647886100862733719532851519439 / 4521982735642847633950652884960239671353982) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL17_4 : candidateL (8, 1) (2, 0) = (3992232836816176727848008826121000985041460652036331 / 138108755921539296541142746367048194637561805205298975) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL17_5 : candidateL (8, 1) (2, 1) = (-226210891773365551090317632574293708348063929426865068205600346 / 1794171057142161157210900749246999302538250709202465206690127029) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL17_6 : candidateL (8, 1) (3, 0) = (73847642689146126847743851994689968614013010541850469975589823490083494 / 727218033654263498686582254884176137599989114810558905790154321283382025) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL17_7 : candidateL (8, 1) (3, 1) = (-12780938132888733173273945082978007452843310436400981206861543490301419877931763 / 879266231436224496958637252559649484852491907384113575018182246210386288194363218) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL17_8 : candidateL (8, 1) (4, 0) = (11343951352598319036977093765580391689138545817971673079152257968341368329049502141207474222 / 1223485214469906299338833833841056248553895782487867789414854751626815169366112614450013325325) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL17_9 : candidateL (8, 1) (4, 1) = (-65581508923903602096768046607530497848366839076174585490961282281094910382656244700410351094318448881 / 826101728208724447712184351641151266765883887671423001206725441703775571470197835064267473962593637237) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL17_10 : candidateL (8, 1) (5, 0) = (-1608080793571282375660596898535844796910773691203160615393999955746863175965919309725735434363298628863856875144 / 7736937440373502244463008882918458384853773621841302839749786252622454132117333358235166498520360542041257359875) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL17_11 : candidateL (8, 1) (5, 1) = (1244553356602480386911236876110966287222296706083818045904471960848287936108202916094621886198442899364684677646359749234 / 3510247256978928022528566450370510687155170880023996378316668039273941109784178321531922838628597459870335489901588026697) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL17_12 : candidateL (8, 1) (6, 0) = (1238777373808163026628460547021882476657416852174336722714924429614463143176165384603068137823965817790646886631415111762413889329 / 8778380571042877215283941838020630359686106008844480525881842957666523088323604709203294208772128180647198500138820668697971648375) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL17_13 : candidateL (8, 1) (6, 1) = (-337832532349341082623279050502195701977465881301449510467038542490786054511232676586950730836936242285888492635323140216303591729777612254 / 708169753114824808269476343164216583474207812478715074549631969500357651652167889286686306737744752274004025127319123792263430436110227835) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 1)` and column `(7, 0)`. -/
@[simp] theorem lookupL17_14 : candidateL (8, 1) (7, 0) = (-350207098207020086829555963970782976532372590423182249430253586405171204028296650288118855722993458050209712106937197171630748723945008304237099 / 823844632046605369970361513715561301163464770654010143911748524606610525709223860762701993041063939658053453923787894683350774507857160558376150) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 1)` and column `(7, 1)`. -/
@[simp] theorem lookupL17_15 : candidateL (8, 1) (7, 1) = (-6755919251133164206498990941747366936443825562653195228165864427515613606226660119634276252836344578392928414180197103734520097611295537412224859650276 / 96791721715304682251522239709318530003019266884164883508412365433544739548905055235216154237517579719816285879938445647142810505959840566831492293501695) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 1)` and column `(8, 0)`. -/
@[simp] theorem lookupL17_16 : candidateL (8, 1) (8, 0) = (-9226631853270623764085448761780466946151222369443047668621507462518230683102089883807882691473182119521086670789878258645544783947978535035012793178332565444 / 91658519456631952109983258798303617252823559408638064617370923821547580675405513676179492058288344039286966118235570578878104915780747499890368599475881072155) := rfl

/-- Exact entry of the candidate lower factor at `47/25`, at row `(8, 1)` and column `(8, 1)`. -/
@[simp] theorem lookupL17_17 : candidateL (8, 1) (8, 1) = 1 := rfl

/-- Exact diagonal pivot at coordinate `(0, 0)` for the rational certificate at `47/25`. -/
@[simp] theorem lookupD0 : candidateD (0, 0) = (425436247 / 2500000000) := rfl

/-- Exact diagonal pivot at coordinate `(0, 1)` for the rational certificate at `47/25`. -/
@[simp] theorem lookupD1 : candidateD (0, 1) = (480175459201995236459 / 3828926223000000000000) := rfl

/-- Exact diagonal pivot at coordinate `(1, 0)` for the rational certificate at `47/25`. -/
@[simp] theorem lookupD2 : candidateD (1, 0) = (13852001639176874583149782193617 / 120043864800498809114750000000000) := rfl

/-- Exact diagonal pivot at coordinate `(1, 1)` for the rational certificate at `47/25`. -/
@[simp] theorem lookupD3 : candidateD (1, 1) = (2260991367821423816975326442480119835676991 / 86575010244855466144686138710106250000000000) := rfl

/-- Exact diagonal pivot at coordinate `(2, 0)` for the rational certificate at `47/25`. -/
@[simp] theorem lookupD4 : candidateD (2, 0) = (5524350236861571861645709854681927785502472208211959 / 90439654712856952679013057699204793427079640000000000) := rfl

/-- Exact diagonal pivot at coordinate `(2, 1)` for the rational certificate at `47/25`. -/
@[simp] theorem lookupD5 : candidateD (2, 1) = (1794171057142161157210900749246999302538250709202465206690127029 / 138108755921539296541142746367048194637561805205298975000000000000) := rfl

/-- Exact diagonal pivot at coordinate `(3, 0)` for the rational certificate at `47/25`. -/
@[simp] theorem lookupD6 : candidateD (3, 0) = (87266164038511619842389870586101136511998693777267068694818518554005843 / 2110789478990777832012824410878822708868530246120547301988384740000000000) := rfl

/-- Exact diagonal pivot at coordinate `(3, 1)` for the rational certificate at `47/25`. -/
@[simp] theorem lookupD7 : candidateD (3, 1) = (439633115718112248479318626279824742426245953692056787509091123105193144097181609 / 90902254206782937335822781860522017199998639351319863223769290160422753125000000000) := rfl

/-- Exact diagonal pivot at coordinate `(4, 0)` for the rational certificate at `47/25`. -/
@[simp] theorem lookupD8 : candidateD (4, 0) = (48939408578796251973553353353642249942155831299514711576594190065072606774644504578000533013 / 1793703112129897973795619995221684949099083491063591693037091782269188027916500964720000000000) := rfl

/-- Exact diagonal pivot at coordinate `(4, 1)` for the rational certificate at `47/25`. -/
@[simp] theorem lookupD9 : candidateD (4, 1) = (826101728208724447712184351641151266765883887671423001206725441703775571470197835064267473962593637237 / 305871303617476574834708458460264062138473945621966947353713687906703792341528153612503331331250000000000) := rfl

/-- Exact diagonal pivot at coordinate `(5, 0)` for the rational certificate at `47/25`. -/
@[simp] theorem lookupD10 : candidateD (5, 0) = (61895499522988017955704071063347667078830188974730422717998290020979633056938666865881331988162884336330058879 / 3304406912834897790848737406564605067063535550685692004826901766815102285880791340257069895850374548948000000000) := rfl

/-- Exact diagonal pivot at coordinate `(5, 1)` for the rational certificate at `47/25`. -/
@[simp] theorem lookupD11 : candidateD (5, 1) = (3510247256978928022528566450370510687155170880023996378316668039273941109784178321531922838628597459870335489901588026697 / 2578979146791167414821002960972819461617924540613767613249928750874151377372444452745055499506786847347085786625000000000000) := rfl

/-- Exact diagonal pivot at coordinate `(6, 0)` for the rational certificate at `47/25`. -/
@[simp] theorem lookupD12 : candidateD (6, 0) = (70227044568343017722271534704165042877488848070755844207054743661332184706588837673626353670177025445177588001110565349583773187 / 14040989027915712090114265801482042748620683520095985513266672157095764439136713286127691354514389839481341959606352106788000000000) := rfl

/-- Exact diagonal pivot at coordinate `(6, 1)` for the rational certificate at `47/25`. -/
@[simp] theorem lookupD13 : candidateD (6, 1) = (141633950622964961653895268632843316694841562495743014909926393900071530330433577857337261347548950454800805025463824758452686087222045567 / 702270445683430177222715347041650428774888480707558442070547436613321847065888376736263536701770254451775880011105653495837731870000000000000) := rfl

/-- Exact diagonal pivot at coordinate `(7, 0)` for the rational certificate at `47/25`. -/
@[simp] theorem lookupD14 : candidateD (7, 0) = (16476892640932107399407230274311226023269295413080202878234970492132210514184477215254039860821278793161069078475757893667015490157143211167523 / 20828522150436023772631657151888723043359053308197502192636234397069342695651996743726067845227786831588353680215268346831277365767947877500000000) := rfl

/-- Exact diagonal pivot at coordinate `(7, 1)` for the rational certificate at `47/25`. -/
@[simp] theorem lookupD15 : candidateD (7, 1) = (19358344343060936450304447941863706000603853376832976701682473086708947909781011047043230847503515943963257175987689129428562101191968113366298458700339 / 197722711691185288792886763291734712279231544956962434538819645905586526170213726583048478329855345517932828941709094724004185881885718534010276000000000000) := rfl

/-- Exact diagonal pivot at coordinate `(8, 0)` for the rational certificate at `47/25`. -/
@[simp] theorem lookupD16 : candidateD (8, 0) = (568282820631118103081896204549482426967506068333556000627699727693595000187514184792312850761387733043579189933060537589044250477840634499320285316750462647361 / 6581837076640718393103512300233660040205310148123212078572040849481042289325543755994698488151195420947507439835814304005711114405269158544541475958115260000000000) := rfl

/-- Exact diagonal pivot at coordinate `(8, 1)` for the rational certificate at `47/25`. -/
@[simp] theorem lookupD17 : candidateD (8, 1) = (987801137540819506087508923950444700317010020393415957376491736958692801985090537092116071021006728971837130043841932516922124650869587036339631606550528583533498617 / 45829259728315976054991629399151808626411779704319032308685461910773790337702756838089746029144172019643483059117785289439052457890373749945184299737940536077500000000000) := rfl

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.Lower

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK0_0 : candidateK (0, 0) (0, 0) = (3468003 / 20000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK0_1 : candidateK (0, 0) (0, 1) = (-8143719 / 100000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK0_2 : candidateK (0, 0) (1, 0) = (-21277323 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK0_3 : candidateK (0, 0) (1, 1) = (-410196453 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK0_4 : candidateK (0, 0) (2, 0) = (-4795463 / 50000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK0_5 : candidateK (0, 0) (2, 1) = (1854676231 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK0_6 : candidateK (0, 0) (3, 0) = (1579901 / 40000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK0_7 : candidateK (0, 0) (3, 1) = (105827483 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK0_8 : candidateK (0, 0) (4, 0) = (1759563 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK0_9 : candidateK (0, 0) (4, 1) = (-40007831 / 5000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK0_10 : candidateK (0, 0) (5, 0) = (-7223 / 781250) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK0_11 : candidateK (0, 0) (5, 1) = (84624261 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK0_12 : candidateK (0, 0) (6, 0) = (-57079 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK0_13 : candidateK (0, 0) (6, 1) = (9868089 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK1_0 : candidateK (0, 1) (0, 0) = (-8143719 / 100000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK1_1 : candidateK (0, 1) (0, 1) = (363656531 / 2000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK1_2 : candidateK (0, 1) (1, 0) = (57841979 / 5000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK1_3 : candidateK (0, 1) (1, 1) = (-165301503 / 5000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK1_4 : candidateK (0, 1) (2, 0) = (264729 / 12500000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK1_5 : candidateK (0, 1) (2, 1) = (-1140525603 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK1_6 : candidateK (0, 1) (3, 0) = (50455699 / 1250000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK1_7 : candidateK (0, 1) (3, 1) = (29092897 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK1_8 : candidateK (0, 1) (4, 0) = (600417 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK1_9 : candidateK (0, 1) (4, 1) = (-25052413 / 2000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK1_10 : candidateK (0, 1) (5, 0) = (-228119 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK1_11 : candidateK (0, 1) (5, 1) = (18945469 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK1_12 : candidateK (0, 1) (6, 0) = (-159727 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK1_13 : candidateK (0, 1) (6, 1) = (-114097633 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK2_0 : candidateK (1, 0) (0, 0) = (-21277323 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK2_1 : candidateK (1, 0) (0, 1) = (57841979 / 5000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK2_2 : candidateK (1, 0) (1, 0) = (1208617 / 6250000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK2_3 : candidateK (1, 0) (1, 1) = (21563849 / 1000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK2_4 : candidateK (1, 0) (2, 0) = (-914163 / 25000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK2_5 : candidateK (1, 0) (2, 1) = (-136991793 / 2500000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK2_6 : candidateK (1, 0) (3, 0) = (-9302833 / 100000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK2_7 : candidateK (1, 0) (3, 1) = (520279897 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK2_8 : candidateK (1, 0) (4, 0) = (3205349 / 100000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK2_9 : candidateK (1, 0) (4, 1) = (74194281 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK2_10 : candidateK (1, 0) (5, 0) = (779933 / 40000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK2_11 : candidateK (1, 0) (5, 1) = (-245642327 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK2_12 : candidateK (1, 0) (6, 0) = (-371733 / 50000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK2_13 : candidateK (1, 0) (6, 1) = (10257887 / 5000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK3_0 : candidateK (1, 1) (0, 0) = (-410196453 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK3_1 : candidateK (1, 1) (0, 1) = (-165301503 / 5000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK3_2 : candidateK (1, 1) (1, 0) = (21563849 / 1000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK3_3 : candidateK (1, 1) (1, 1) = (379313119 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK3_4 : candidateK (1, 1) (2, 0) = (31834041 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK3_5 : candidateK (1, 1) (2, 1) = (5004443 / 2000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK3_6 : candidateK (1, 1) (3, 0) = (-276555167 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK3_7 : candidateK (1, 1) (3, 1) = (-245077713 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK3_8 : candidateK (1, 1) (4, 0) = (394178137 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK3_9 : candidateK (1, 1) (4, 1) = (104584473 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK3_10 : candidateK (1, 1) (5, 0) = (7770109 / 1250000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK3_11 : candidateK (1, 1) (5, 1) = (-85166561 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK3_12 : candidateK (1, 1) (6, 0) = (-891513 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK3_13 : candidateK (1, 1) (6, 1) = (1100947 / 400000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK4_0 : candidateK (2, 0) (0, 0) = (-4795463 / 50000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK4_1 : candidateK (2, 0) (0, 1) = (264729 / 12500000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK4_2 : candidateK (2, 0) (1, 0) = (-914163 / 25000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK4_3 : candidateK (2, 0) (1, 1) = (31834041 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK4_4 : candidateK (2, 0) (2, 0) = (22243309 / 100000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK4_5 : candidateK (2, 0) (2, 1) = (-168277911 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK4_6 : candidateK (2, 0) (3, 0) = (-4131601 / 100000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK4_7 : candidateK (2, 0) (3, 1) = (-90658601 / 2500000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK4_8 : candidateK (2, 0) (4, 0) = (-7855421 / 100000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK4_9 : candidateK (2, 0) (4, 1) = (544818151 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK4_10 : candidateK (2, 0) (5, 0) = (467793 / 100000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK4_11 : candidateK (2, 0) (5, 1) = (216903 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK4_12 : candidateK (2, 0) (6, 0) = (2046503 / 100000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK4_13 : candidateK (2, 0) (6, 1) = (-24410129 / 4000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK5_0 : candidateK (2, 1) (0, 0) = (1854676231 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK5_1 : candidateK (2, 1) (0, 1) = (-1140525603 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK5_2 : candidateK (2, 1) (1, 0) = (-136991793 / 2500000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK5_3 : candidateK (2, 1) (1, 1) = (5004443 / 2000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK5_4 : candidateK (2, 1) (2, 0) = (-168277911 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK5_5 : candidateK (2, 1) (2, 1) = (401033601 / 4000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK5_6 : candidateK (2, 1) (3, 0) = (-244175671 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK5_7 : candidateK (2, 1) (3, 1) = (-108765871 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK5_8 : candidateK (2, 1) (4, 0) = (-84733657 / 4000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK5_9 : candidateK (2, 1) (4, 1) = (17536891 / 4000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK5_10 : candidateK (2, 1) (5, 0) = (35478847 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK5_11 : candidateK (2, 1) (5, 1) = (36570579 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK5_12 : candidateK (2, 1) (6, 0) = (724377 / 100000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK5_13 : candidateK (2, 1) (6, 1) = (8573429 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK6_0 : candidateK (3, 0) (0, 0) = (1579901 / 40000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK6_1 : candidateK (3, 0) (0, 1) = (50455699 / 1250000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK6_2 : candidateK (3, 0) (1, 0) = (-9302833 / 100000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK6_3 : candidateK (3, 0) (1, 1) = (-276555167 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK6_4 : candidateK (3, 0) (2, 0) = (-4131601 / 100000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK6_5 : candidateK (3, 0) (2, 1) = (-244175671 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK6_6 : candidateK (3, 0) (3, 0) = (190523 / 1250000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK6_7 : candidateK (3, 0) (3, 1) = (23765189 / 2500000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK6_8 : candidateK (3, 0) (4, 0) = (-6969341 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK6_9 : candidateK (3, 0) (4, 1) = (-649318693 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK6_10 : candidateK (3, 0) (5, 0) = (-3684703 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK6_11 : candidateK (3, 0) (5, 1) = (116036571 / 4000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK6_12 : candidateK (3, 0) (6, 0) = (-34769 / 6250000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK6_13 : candidateK (3, 0) (6, 1) = (-19942123 / 4000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK7_0 : candidateK (3, 1) (0, 0) = (105827483 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK7_1 : candidateK (3, 1) (0, 1) = (29092897 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK7_2 : candidateK (3, 1) (1, 0) = (520279897 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK7_3 : candidateK (3, 1) (1, 1) = (-245077713 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK7_4 : candidateK (3, 1) (2, 0) = (-90658601 / 2500000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK7_5 : candidateK (3, 1) (2, 1) = (-108765871 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK7_6 : candidateK (3, 1) (3, 0) = (23765189 / 2500000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK7_7 : candidateK (3, 1) (3, 1) = (390849007 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK7_8 : candidateK (3, 1) (4, 0) = (43543 / 78125000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK7_9 : candidateK (3, 1) (4, 1) = (-126609999 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK7_10 : candidateK (3, 1) (5, 0) = (-71958067 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK7_11 : candidateK (3, 1) (5, 1) = (2556079 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK7_12 : candidateK (3, 1) (6, 0) = (7677 / 25000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK7_13 : candidateK (3, 1) (6, 1) = (4483891 / 4000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK8_0 : candidateK (4, 0) (0, 0) = (1759563 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK8_1 : candidateK (4, 0) (0, 1) = (600417 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK8_2 : candidateK (4, 0) (1, 0) = (3205349 / 100000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK8_3 : candidateK (4, 0) (1, 1) = (394178137 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK8_4 : candidateK (4, 0) (2, 0) = (-7855421 / 100000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK8_5 : candidateK (4, 0) (2, 1) = (-84733657 / 4000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK8_6 : candidateK (4, 0) (3, 0) = (-6969341 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK8_7 : candidateK (4, 0) (3, 1) = (43543 / 78125000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK8_8 : candidateK (4, 0) (4, 0) = (10720579 / 100000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK8_9 : candidateK (4, 0) (4, 1) = (84307369 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK8_10 : candidateK (4, 0) (5, 0) = (-3279077 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK8_11 : candidateK (4, 0) (5, 1) = (-484647429 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK8_12 : candidateK (4, 0) (6, 0) = (-3741497 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK8_13 : candidateK (4, 0) (6, 1) = (145376833 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK9_0 : candidateK (4, 1) (0, 0) = (-40007831 / 5000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK9_1 : candidateK (4, 1) (0, 1) = (-25052413 / 2000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK9_2 : candidateK (4, 1) (1, 0) = (74194281 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK9_3 : candidateK (4, 1) (1, 1) = (104584473 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK9_4 : candidateK (4, 1) (2, 0) = (544818151 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK9_5 : candidateK (4, 1) (2, 1) = (17536891 / 4000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK9_6 : candidateK (4, 1) (3, 0) = (-649318693 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK9_7 : candidateK (4, 1) (3, 1) = (-126609999 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK9_8 : candidateK (4, 1) (4, 0) = (84307369 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK9_9 : candidateK (4, 1) (4, 1) = (271777233 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK9_10 : candidateK (4, 1) (5, 0) = (-20086091 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK9_11 : candidateK (4, 1) (5, 1) = (-137313009 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK9_12 : candidateK (4, 1) (6, 0) = (-140727 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK9_13 : candidateK (4, 1) (6, 1) = (14943071 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK10_0 : candidateK (5, 0) (0, 0) = (-7223 / 781250) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK10_1 : candidateK (5, 0) (0, 1) = (-228119 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK10_2 : candidateK (5, 0) (1, 0) = (779933 / 40000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK10_3 : candidateK (5, 0) (1, 1) = (7770109 / 1250000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK10_4 : candidateK (5, 0) (2, 0) = (467793 / 100000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK10_5 : candidateK (5, 0) (2, 1) = (35478847 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK10_6 : candidateK (5, 0) (3, 0) = (-3684703 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK10_7 : candidateK (5, 0) (3, 1) = (-71958067 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK10_8 : candidateK (5, 0) (4, 0) = (-3279077 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK10_9 : candidateK (5, 0) (4, 1) = (-20086091 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK10_10 : candidateK (5, 0) (5, 0) = (869557 / 50000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK10_11 : candidateK (5, 0) (5, 1) = (44681771 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK10_12 : candidateK (5, 0) (6, 0) = (78669 / 40000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK10_13 : candidateK (5, 0) (6, 1) = (-7367613 / 1250000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK11_0 : candidateK (5, 1) (0, 0) = (84624261 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK11_1 : candidateK (5, 1) (0, 1) = (18945469 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK11_2 : candidateK (5, 1) (1, 0) = (-245642327 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK11_3 : candidateK (5, 1) (1, 1) = (-85166561 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK11_4 : candidateK (5, 1) (2, 0) = (216903 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK11_5 : candidateK (5, 1) (2, 1) = (36570579 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK11_6 : candidateK (5, 1) (3, 0) = (116036571 / 4000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK11_7 : candidateK (5, 1) (3, 1) = (2556079 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK11_8 : candidateK (5, 1) (4, 0) = (-484647429 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK11_9 : candidateK (5, 1) (4, 1) = (-137313009 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK11_10 : candidateK (5, 1) (5, 0) = (44681771 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK11_11 : candidateK (5, 1) (5, 1) = (15135269 / 1250000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK11_12 : candidateK (5, 1) (6, 0) = (-11863 / 12500000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK11_13 : candidateK (5, 1) (6, 1) = (-102922113 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupK12_0 : candidateK (6, 0) (0, 0) = (-57079 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupK12_1 : candidateK (6, 0) (0, 1) = (-159727 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupK12_2 : candidateK (6, 0) (1, 0) = (-371733 / 50000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupK12_3 : candidateK (6, 0) (1, 1) = (-891513 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupK12_4 : candidateK (6, 0) (2, 0) = (2046503 / 100000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupK12_5 : candidateK (6, 0) (2, 1) = (724377 / 100000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupK12_6 : candidateK (6, 0) (3, 0) = (-34769 / 6250000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupK12_7 : candidateK (6, 0) (3, 1) = (7677 / 25000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupK12_8 : candidateK (6, 0) (4, 0) = (-3741497 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupK12_9 : candidateK (6, 0) (4, 1) = (-140727 / 200000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupK12_10 : candidateK (6, 0) (5, 0) = (78669 / 40000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupK12_11 : candidateK (6, 0) (5, 1) = (-11863 / 12500000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupK12_12 : candidateK (6, 0) (6, 0) = (921947 / 100000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupK12_13 : candidateK (6, 0) (6, 1) = (-25679 / 40000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupK13_0 : candidateK (6, 1) (0, 0) = (9868089 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupK13_1 : candidateK (6, 1) (0, 1) = (-114097633 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupK13_2 : candidateK (6, 1) (1, 0) = (10257887 / 5000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupK13_3 : candidateK (6, 1) (1, 1) = (1100947 / 400000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupK13_4 : candidateK (6, 1) (2, 0) = (-24410129 / 4000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupK13_5 : candidateK (6, 1) (2, 1) = (8573429 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupK13_6 : candidateK (6, 1) (3, 0) = (-19942123 / 4000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupK13_7 : candidateK (6, 1) (3, 1) = (4483891 / 4000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupK13_8 : candidateK (6, 1) (4, 0) = (145376833 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupK13_9 : candidateK (6, 1) (4, 1) = (14943071 / 10000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupK13_10 : candidateK (6, 1) (5, 0) = (-7367613 / 1250000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupK13_11 : candidateK (6, 1) (5, 1) = (-102922113 / 20000000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupK13_12 : candidateK (6, 1) (6, 0) = (-25679 / 40000000) := rfl

/-- Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupK13_13 : candidateK (6, 1) (6, 1) = (80980211 / 20000000000) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL0_0 : candidateL (0, 0) (0, 0) = 1 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL0_1 : candidateL (0, 0) (0, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL0_2 : candidateL (0, 0) (1, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL0_3 : candidateL (0, 0) (1, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL0_4 : candidateL (0, 0) (2, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL0_5 : candidateL (0, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL0_6 : candidateL (0, 0) (3, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL0_7 : candidateL (0, 0) (3, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL0_8 : candidateL (0, 0) (4, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL0_9 : candidateL (0, 0) (4, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL0_10 : candidateL (0, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL0_11 : candidateL (0, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL0_12 : candidateL (0, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL0_13 : candidateL (0, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL1_0 : candidateL (0, 1) (0, 0) = (-2714573 / 5780005) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL1_1 : candidateL (0, 1) (0, 1) = 1 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL1_2 : candidateL (0, 1) (1, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL1_3 : candidateL (0, 1) (1, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL1_4 : candidateL (0, 1) (2, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL1_5 : candidateL (0, 1) (2, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL1_6 : candidateL (0, 1) (3, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL1_7 : candidateL (0, 1) (3, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL1_8 : candidateL (0, 1) (4, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL1_9 : candidateL (0, 1) (4, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL1_10 : candidateL (0, 1) (5, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL1_11 : candidateL (0, 1) (5, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL1_12 : candidateL (0, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL1_13 : candidateL (0, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL2_0 : candidateL (1, 0) (0, 0) = (-7092441 / 11560010) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL2_1 : candidateL (1, 0) (0, 1) = (-443857694148832 / 1659802173122915) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL2_2 : candidateL (1, 0) (1, 0) = 1 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL2_3 : candidateL (1, 0) (1, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL2_4 : candidateL (1, 0) (2, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL2_5 : candidateL (1, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL2_6 : candidateL (1, 0) (3, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL2_7 : candidateL (1, 0) (3, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL2_8 : candidateL (1, 0) (4, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL2_9 : candidateL (1, 0) (4, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL2_10 : candidateL (1, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL2_11 : candidateL (1, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL2_12 : candidateL (1, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL2_13 : candidateL (1, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL3_0 : candidateL (1, 1) (0, 0) = (-136732151 / 1156001000) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL3_1 : candidateL (1, 1) (0, 1) = (-4935282271399629 / 16598021731229150) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL3_2 : candidateL (1, 1) (1, 0) = (-808758072271073889421951 / 39118014008731972077721020) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL3_3 : candidateL (1, 1) (1, 1) = 1 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL3_4 : candidateL (1, 1) (2, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL3_5 : candidateL (1, 1) (2, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL3_6 : candidateL (1, 1) (3, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL3_7 : candidateL (1, 1) (3, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL3_8 : candidateL (1, 1) (4, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL3_9 : candidateL (1, 1) (4, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL3_10 : candidateL (1, 1) (5, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL3_11 : candidateL (1, 1) (5, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL3_12 : candidateL (1, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL3_13 : candidateL (1, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL4_0 : candidateL (2, 0) (0, 0) = (-9590926 / 17340015) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL4_1 : candidateL (2, 0) (0, 1) = (-55176756861752 / 331960434624583) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL4_2 : candidateL (2, 0) (1, 0) = (-1689544838694870771475220 / 1955900700436598603886051) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL4_3 : candidateL (2, 0) (1, 1) = (-169786524931261086492978695909611300 / 222588474164134409935885286650317923) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL4_4 : candidateL (2, 0) (2, 0) = 1 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL4_5 : candidateL (2, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL4_6 : candidateL (2, 0) (3, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL4_7 : candidateL (2, 0) (3, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL4_8 : candidateL (2, 0) (4, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL4_9 : candidateL (2, 0) (4, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL4_10 : candidateL (2, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL4_11 : candidateL (2, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL4_12 : candidateL (2, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL4_13 : candidateL (2, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL5_0 : candidateL (2, 1) (0, 0) = (1854676231 / 3468003000) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL5_1 : candidateL (2, 1) (0, 1) = (-8149833355521667 / 16598021731229150) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL5_2 : candidateL (2, 1) (1, 0) = (-5561800248451735914231523 / 39118014008731972077721020) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL5_3 : candidateL (2, 1) (1, 1) = (-76654091392072354284051773317430221 / 222588474164134409935885286650317923) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL5_4 : candidateL (2, 1) (2, 0) = (20430217068248627402133255523479386126366201 / 122573364563155500634768856386908170534062400) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL5_5 : candidateL (2, 1) (2, 1) = 1 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL5_6 : candidateL (2, 1) (3, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL5_7 : candidateL (2, 1) (3, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL5_8 : candidateL (2, 1) (4, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL5_9 : candidateL (2, 1) (4, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL5_10 : candidateL (2, 1) (5, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL5_11 : candidateL (2, 1) (5, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL5_12 : candidateL (2, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL5_13 : candidateL (2, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL6_0 : candidateL (3, 0) (0, 0) = (1579901 / 6936006) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL6_1 : candidateL (3, 0) (0, 1) = (681052537861242 / 1659802173122915) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL6_2 : candidateL (3, 0) (1, 0) = (-880369509049143782263781 / 1955900700436598603886051) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL6_3 : candidateL (3, 0) (1, 1) = (-64179000678395882008254665735079700 / 222588474164134409935885286650317923) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL6_4 : candidateL (3, 0) (2, 0) = (-2020005208090644056070366784683460517480767 / 2145033879855221261108454986770892984346092) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL6_5 : candidateL (3, 0) (2, 1) = (-777195373247772934099528684922874284268574267146000 / 1731477204071972477731078473271745316478085438324869) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL6_6 : candidateL (3, 0) (3, 0) = 1 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL6_7 : candidateL (3, 0) (3, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL6_8 : candidateL (3, 0) (4, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL6_9 : candidateL (3, 0) (4, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL6_10 : candidateL (3, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL6_11 : candidateL (3, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL6_12 : candidateL (3, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL6_13 : candidateL (3, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL7_0 : candidateL (3, 1) (0, 0) = (105827483 / 3468003000) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL7_1 : candidateL (3, 1) (0, 1) = (623590608258729 / 16598021731229150) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL7_2 : candidateL (3, 1) (1, 0) = (10192170441730245643859351 / 39118014008731972077721020) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL7_3 : candidateL (3, 1) (1, 1) = (-183644777077876008378692171643026831 / 445176948328268819871770573300635846) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL7_4 : candidateL (3, 1) (2, 0) = (-679730942959568454565661681323361082997327 / 3338574132070383285771914376297109703262400) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL7_5 : candidateL (3, 1) (2, 1) = (-5656273546400598070782767148685404076783293240719169 / 22509203652935642210504020152532689114215110698223297) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL7_6 : candidateL (3, 1) (3, 0) = (932381207066643372391137556422935054229953352458212814288477 / 8401187108772843295363579757663641839379878352052398652660400) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL7_7 : candidateL (3, 1) (3, 1) = 1 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL7_8 : candidateL (3, 1) (4, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL7_9 : candidateL (3, 1) (4, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL7_10 : candidateL (3, 1) (5, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL7_11 : candidateL (3, 1) (5, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL7_12 : candidateL (3, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL7_13 : candidateL (3, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL8_0 : candidateL (4, 0) (0, 0) = (586521 / 11560010) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL8_1 : candidateL (4, 0) (0, 1) = (16493750947368 / 331960434624583) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL8_2 : candidateL (4, 0) (1, 0) = (653281079980730250874105 / 1955900700436598603886051) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL8_3 : candidateL (4, 0) (1, 1) = (231622462065218533353940237048538450 / 222588474164134409935885286650317923) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL8_4 : candidateL (4, 0) (2, 0) = (-2729443388470831380243822725530914764883837 / 8580135519420885044433819947083571937384368) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL8_5 : candidateL (4, 0) (2, 1) = (-12813220228790195430867824181381037711336455314549100 / 22509203652935642210504020152532689114215110698223297) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL8_6 : candidateL (4, 0) (3, 0) = (-29755533314355250162745148152347375964049871918894824780587 / 28003957029242810984545265858878806131266261173507995508868) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL8_7 : candidateL (4, 0) (3, 1) = (-4043648787008789549374708625514666926564615164826897655005168037104700 / 7941291183549049204631488701677055392987671131955609972015432886063531) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL8_8 : candidateL (4, 0) (4, 0) = 1 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL8_9 : candidateL (4, 0) (4, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL8_10 : candidateL (4, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL8_11 : candidateL (4, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL8_12 : candidateL (4, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL8_13 : candidateL (4, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL9_0 : candidateL (4, 1) (0, 0) = (-40007831 / 867000750) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL9_1 : candidateL (4, 1) (0, 1) = (-941223717652651 / 8299010865614575) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL9_2 : candidateL (4, 1) (1, 0) = (-153069477340763762944022 / 9779503502182993019430255) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL9_3 : candidateL (4, 1) (1, 1) = (-5841175134094607202821246482979441 / 222588474164134409935885286650317923) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL9_4 : candidateL (4, 1) (2, 0) = (48238428411689182702039214436764527586369641 / 171602710388417700888676398941671438747687360) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL9_5 : candidateL (4, 1) (2, 1) = (-6889470109520846488360067286558243820670723439967645 / 22509203652935642210504020152532689114215110698223297) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL9_6 : candidateL (4, 1) (3, 0) = (-1117309214302916979770368345600163344231321259669894015546591 / 4200593554386421647681789878831820919689939176026199326330200) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL9_7 : candidateL (4, 1) (3, 1) = (-2722850266972018393151143615860476169344579790151347139781358802761346 / 7941291183549049204631488701677055392987671131955609972015432886063531) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL9_8 : candidateL (4, 1) (4, 0) = (73040988665551384155990661532546295041768671441608400286835627053395219464637 / 302808557456631755484043447292324773428001820728604773838263334652746280777880) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL9_9 : candidateL (4, 1) (4, 1) = 1 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL9_10 : candidateL (4, 1) (5, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL9_11 : candidateL (4, 1) (5, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL9_12 : candidateL (4, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL9_13 : candidateL (4, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL10_0 : candidateL (5, 0) (0, 0) = (-924544 / 17340015) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL10_1 : candidateL (5, 0) (0, 1) = (-12676026640038 / 331960434624583) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL10_2 : candidateL (5, 0) (1, 0) = (205147969948769679774070 / 1955900700436598603886051) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL10_3 : candidateL (5, 0) (1, 1) = (36651952138712591207466302026848050 / 222588474164134409935885286650317923) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL10_4 : candidateL (5, 0) (2, 0) = (1627782945220210973148690125439985071292307 / 8580135519420885044433819947083571937384368) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL10_5 : candidateL (5, 0) (2, 1) = (727186197317019392421111447069840940834646209046100 / 1324070803113861306500236479560746418483241805777841) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL10_6 : candidateL (5, 0) (3, 0) = (3828417991707137239650903403509375052811920181501978216095 / 21002967771932108238408949394159104598449695880130996631651) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL10_7 : candidateL (5, 0) (3, 1) = (-3792982985225324531286822058147572319215841338560028274375142433188600 / 7941291183549049204631488701677055392987671131955609972015432886063531) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL10_8 : candidateL (5, 0) (4, 0) = (-17639168504517579730379404171168301442288855874952562107762158708420731135105 / 30280855745663175548404344729232477342800182072860477383826333465274628077788) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL10_9 : candidateL (5, 0) (4, 1) = (72775014534878788421611019920762877089701256120813717843640088269630381945919647862 / 849501325497037188605003593015870125393966085161896683158280694730817168934476506053) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL10_10 : candidateL (5, 0) (5, 0) = 1 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL10_11 : candidateL (5, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL10_12 : candidateL (5, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL10_13 : candidateL (5, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL11_0 : candidateL (5, 1) (0, 0) = (28208087 / 1156001000) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL11_1 : candidateL (5, 1) (0, 1) = (448728545150243 / 16598021731229150) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL11_2 : candidateL (5, 1) (1, 0) = (-2870824627919320798972283 / 39118014008731972077721020) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL11_3 : candidateL (5, 1) (1, 1) = (-54422085211868015822017487168122627 / 445176948328268819871770573300635846) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL11_4 : candidateL (5, 1) (2, 0) = (-22024330880474569174496358177313399829970243 / 214503387985522126110845498677089298434609200) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL11_5 : candidateL (5, 1) (2, 1) = (939763993495178747049654032320162609913383311717388 / 22509203652935642210504020152532689114215110698223297) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL11_6 : candidateL (5, 1) (3, 0) = (3810117570271965645825389115980267915288721970780960117885501 / 8401187108772843295363579757663641839379878352052398652660400) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL11_7 : candidateL (5, 1) (3, 1) = (-4161133744171791098303557016045131360337212345054543130974365928328597 / 7941291183549049204631488701677055392987671131955609972015432886063531) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL11_8 : candidateL (5, 1) (4, 0) = (-31798512323532347555192514318857176605638609359445229899288660526248906091747 / 121123422982652702193617378916929909371200728291441909535305333861098512311152) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL11_9 : candidateL (5, 1) (4, 1) = (324618026719924858050243687535237787547603182603042541883746516458688455774700943505 / 1699002650994074377210007186031740250787932170323793366316561389461634337868953012106) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL11_10 : candidateL (5, 1) (5, 0) = (4541421762624892873911176990861236522832853723115725788628603179204895653092849757953308381 / 10473171174012103848034248789233745497919527249869502274348957291835059569698200344611885681) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL11_11 : candidateL (5, 1) (5, 1) = 1 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL11_12 : candidateL (5, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL11_13 : candidateL (5, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookupL12_0 : candidateL (6, 0) (0, 0) = (-5189 / 3152730) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookupL12_1 : candidateL (6, 0) (0, 1) = (-2156335941804 / 331960434624583) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookupL12_2 : candidateL (6, 0) (1, 0) = (-43482225414943575372355 / 651966900145532867962017) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookupL12_3 : candidateL (6, 0) (1, 1) = (-48224005936424713247298644423493600 / 222588474164134409935885286650317923) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookupL12_4 : candidateL (6, 0) (2, 0) = (641179689454578169589014069906460273802035 / 4290067759710442522216909973541785968692184) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookupL12_5 : candidateL (6, 0) (2, 1) = (6183706458318422499103192515294406482611665263737000 / 22509203652935642210504020152532689114215110698223297) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookupL12_6 : candidateL (6, 0) (3, 0) = (20163477014969373938663575976225992302034302915841499083 / 7000989257310702746136316464719701532816565293376998877217) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookupL12_7 : candidateL (6, 0) (3, 1) = (6426347730962283944332900808831078956421798146445094879389581808128800 / 7941291183549049204631488701677055392987671131955609972015432886063531) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookupL12_8 : candidateL (6, 0) (4, 0) = (-1904284025321519410531100733822622226856203937681733984650224510157701202913 / 7570213936415793887101086182308119335700045518215119345956583366318657019447) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookupL12_9 : candidateL (6, 0) (4, 1) = (-490520469157386200832590693687247425596240829877823360200539126151131094200068249560 / 849501325497037188605003593015870125393966085161896683158280694730817168934476506053) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookupL12_10 : candidateL (6, 0) (5, 0) = (-8427758534838208816658440708119457937965794961271902561760873895185453794630542196874218480 / 10473171174012103848034248789233745497919527249869502274348957291835059569698200344611885681) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookupL12_11 : candidateL (6, 0) (5, 1) = (-16492599597568194856660654837322227964668506610814064463342584534287632147579613689563410909893566 / 21292580630064116608989661419119008421431283524981957757942162091699086198440180634363723666542619) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookupL12_12 : candidateL (6, 0) (6, 0) = 1 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookupL12_13 : candidateL (6, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookupL13_0 : candidateL (6, 1) (0, 0) = (42719 / 7506500) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookupL13_1 : candidateL (6, 1) (0, 1) = (-605909593306171 / 16598021731229150) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookupL13_2 : candidateL (6, 1) (1, 0) = (69455796990208197024221 / 6519669001455328679620170) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookupL13_3 : candidateL (6, 1) (1, 1) = (13070772575486827506508787241507327 / 222588474164134409935885286650317923) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookupL13_4 : candidateL (6, 1) (2, 0) = (-57748491373782610505568884104392468031765647 / 858013551942088504443381994708357193738436800) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookupL13_5 : candidateL (6, 1) (2, 1) = (-247635411818914540409738517435816178937871025049349 / 1731477204071972477731078473271745316478085438324869) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookupL13_6 : candidateL (6, 1) (3, 0) = (-102577991082096348494627963870810578090418032584981028813727 / 525074194298302705960223734853977614961242397003274915791275) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookupL13_7 : candidateL (6, 1) (3, 1) = (2300322857196890701316237004223250320130042590522824197066880500501404 / 7941291183549049204631488701677055392987671131955609972015432886063531) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookupL13_8 : candidateL (6, 1) (4, 0) = (66024126906076780796532200372122050405611583171541730494960574057479672500451 / 302808557456631755484043447292324773428001820728604773838263334652746280777880) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookupL13_9 : candidateL (6, 1) (4, 1) = (-380851545547299431521713269681403104164897326729509520768384223974782399237839062565 / 849501325497037188605003593015870125393966085161896683158280694730817168934476506053) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookupL13_10 : candidateL (6, 1) (5, 0) = (-5430588225559941135428787160312521730319477349606535378233575080515098145301123449702889713 / 10473171174012103848034248789233745497919527249869502274348957291835059569698200344611885681) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookupL13_11 : candidateL (6, 1) (5, 1) = (-10675722046998615641937876371171923867955822412447361556775219606181851712648171617627218871408128 / 106462903150320583044948307095595042107156417624909788789710810458495430992200903171818618332713095) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookupL13_12 : candidateL (6, 1) (6, 0) = (66412390467485753272095366785296432001403543553934225446234709111570780468339258744465299220730030376 / 11851835216021610149446359777023985613800199255343812674658207496682863118980632113401756423334992387835) := rfl

/-- Exact entry of the rational candidate unit lower triangular LDL factor at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookupL13_13 : candidateL (6, 1) (6, 1) = 1 := rfl

/-- Exact rational candidate LDL diagonal pivot at coordinate `(0, 0)`. -/
@[simp] theorem lookupD0 : candidateD (0, 0) = (3468003 / 20000000) := rfl

/-- Exact rational candidate LDL diagonal pivot at coordinate `(0, 1)`. -/
@[simp] theorem lookupD1 : candidateD (0, 1) = (331960434624583 / 2312002000000000) := rfl

/-- Exact rational candidate LDL diagonal pivot at coordinate `(1, 0)`. -/
@[simp] theorem lookupD2 : candidateD (1, 0) = (1955900700436598603886051 / 16598021731229150000000000) := rfl

/-- Exact rational candidate LDL diagonal pivot at coordinate `(1, 1)`. -/
@[simp] theorem lookupD3 : candidateD (1, 1) = (222588474164134409935885286650317923 / 9779503502182993019430255000000000000) := rfl

/-- Exact rational candidate LDL diagonal pivot at coordinate `(2, 0)`. -/
@[simp] theorem lookupD4 : candidateD (2, 0) = (536258469963805315277113746692723246086523 / 8347067781155040372595698249386922112500000) := rfl

/-- Exact rational candidate LDL diagonal pivot at coordinate `(2, 1)`. -/
@[simp] theorem lookupD5 : candidateD (2, 1) = (22509203652935642210504020152532689114215110698223297 / 2451467291263110012695377127738163410681248000000000000) := rfl

/-- Exact rational candidate LDL diagonal pivot at coordinate `(3, 0)`. -/
@[simp] theorem lookupD6 : candidateD (3, 0) = (21002967771932108238408949394159104598449695880130996631651 / 606017021425190367205877465645110860767329903413704150000000) := rfl

/-- Exact rational candidate LDL diagonal pivot at coordinate `(3, 1)`. -/
@[simp] theorem lookupD7 : candidateD (3, 1) = (7941291183549049204631488701677055392987671131955609972015432886063531 / 2184308648280939256794530736992546878238768371533623649691704000000000000) := rfl

/-- Exact rational candidate LDL diagonal pivot at coordinate `(4, 0)`. -/
@[simp] theorem lookupD8 : candidateD (4, 0) = (7570213936415793887101086182308119335700045518215119345956583366318657019447 / 397064559177452460231574435083852769649383556597780498600771644303176550000000) := rfl

/-- Exact rational candidate LDL diagonal pivot at coordinate `(4, 1)`. -/
@[simp] theorem lookupD9 : candidateD (4, 1) = (849501325497037188605003593015870125393966085161896683158280694730817168934476506053 / 605617114913263510968086894584649546856003641457209547676526669305492561555760000000000) := rfl

/-- Exact rational candidate LDL diagonal pivot at coordinate `(5, 0)`. -/
@[simp] theorem lookupD10 : candidateD (5, 0) = (10473171174012103848034248789233745497919527249869502274348957291835059569698200344611885681 / 8495013254970371886050035930158701253939660851618966831582806947308171689344765060530000000000) := rfl

/-- Exact rational candidate LDL diagonal pivot at coordinate `(5, 1)`. -/
@[simp] theorem lookupD11 : candidateD (5, 1) = (21292580630064116608989661419119008421431283524981957757942162091699086198440180634363723666542619 / 41892684696048415392136995156934981991678108999478009097395829167340238278792801378447542724000000000) := rfl

/-- Exact rational candidate LDL diagonal pivot at coordinate `(6, 0)`. -/
@[simp] theorem lookupD12 : candidateD (6, 0) = (7111101129612966089667815866214391368280119553206287604794924498009717871388379268041053854000995432701 / 21292580630064116608989661419119008421431283524981957757942162091699086198440180634363723666542619000000000) := rfl

/-- Exact rational candidate LDL diagonal pivot at coordinate `(6, 1)`. -/
@[simp] theorem lookupD13 : candidateD (6, 1) = (81337606175344745216026997098305939331940433151333543329469860156349162623796351944285033031084006912273277 / 632097878187819207970472521441279232736010626951670009315104399823086033012300379381427009244532927351200000000) := rfl

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.Lower
