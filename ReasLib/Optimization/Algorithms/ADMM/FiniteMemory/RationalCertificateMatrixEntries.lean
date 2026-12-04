/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrices

/-! Exact rational entries of the finite-memory ADMM certificate matrices and
ordered interpolation weights. -/

@[expose] public section

set_option linter.style.longLine false
set_option maxRecDepth 4096

namespace ADMM.FiniteMemory.Reconstruction.Pilot

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_0_0 : literalQ (0, 0) (0, 0) = (-266215167 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_0_1 : literalQ (0, 0) (0, 1) = (-116410751 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_0_2 : literalQ (0, 0) (1, 0) = (332768993 / 5000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_0_3 : literalQ (0, 0) (1, 1) = (-117411951633 / 1000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_0_4 : literalQ (0, 0) (2, 0) = (1114859943 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_0_5 : literalQ (0, 0) (2, 1) = (-98891513829 / 1000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_0_6 : literalQ (0, 0) (3, 0) = (-461088037 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_0_7 : literalQ (0, 0) (3, 1) = (-5256325141 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_0_8 : literalQ (0, 0) (4, 0) = (9014803 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_0_9 : literalQ (0, 0) (4, 1) = (62584933837 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_0_10 : literalQ (0, 0) (5, 0) = (-352429 / 2500000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_0_11 : literalQ (0, 0) (5, 1) = (-904272163 / 200000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_0_12 : literalQ (0, 0) (6, 0) = (-1546471 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_0_13 : literalQ (0, 0) (6, 1) = (4557903321 / 2000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_0_14 : literalQ (0, 0) (7, 0) = (1966819 / 4000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_0_15 : literalQ (0, 0) (7, 1) = (-185866377 / 62500000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_0_16 : literalQ (0, 0) (8, 0) = (1487287 / 1250000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_0_17 : literalQ (0, 0) (8, 1) = (54552127 / 1000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_0_18 : literalQ (0, 0) (9, 0) = (-1887537 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_0_19 : literalQ (0, 0) (9, 1) = (191574533 / 2000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_1_0 : literalQ (0, 1) (0, 0) = (-116410751 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_1_1 : literalQ (0, 1) (0, 1) = (-266175167 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_1_2 : literalQ (0, 1) (1, 0) = (1331062803 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_1_3 : literalQ (0, 1) (1, 1) = (6106954321 / 800000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_1_4 : literalQ (0, 1) (2, 0) = (-77583183 / 5000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_1_5 : literalQ (0, 1) (2, 1) = (55743000649 / 500000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_1_6 : literalQ (0, 1) (3, 0) = (-461088211 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_1_7 : literalQ (0, 1) (3, 1) = (-525583599 / 400000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_1_8 : literalQ (0, 1) (4, 0) = (9014579 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_1_9 : literalQ (0, 1) (4, 1) = (62585387409 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_1_10 : literalQ (0, 1) (5, 0) = (-2819563 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_1_11 : literalQ (0, 1) (5, 1) = (-9041516289 / 2000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_1_12 : literalQ (0, 1) (6, 0) = (-618609 / 4000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_1_13 : literalQ (0, 1) (6, 1) = (9118247699 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_1_14 : literalQ (0, 1) (7, 0) = (1966801 / 4000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_1_15 : literalQ (0, 1) (7, 1) = (-2561428097 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_1_16 : literalQ (0, 1) (8, 0) = (1487281 / 1250000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_1_17 : literalQ (0, 1) (8, 1) = (423943027 / 200000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_1_18 : literalQ (0, 1) (9, 0) = (-1887537 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_1_19 : literalQ (0, 1) (9, 1) = (38345209 / 400000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_2_0 : literalQ (1, 0) (0, 0) = (332768993 / 5000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_2_1 : literalQ (1, 0) (0, 1) = (1331062803 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_2_2 : literalQ (1, 0) (1, 0) = (-137 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_2_3 : literalQ (1, 0) (1, 1) = (85580145543 / 500000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_2_4 : literalQ (1, 0) (2, 0) = (-286579289 / 5000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_2_5 : literalQ (1, 0) (2, 1) = (153061631979 / 1000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_2_6 : literalQ (1, 0) (3, 0) = (-39 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_2_7 : literalQ (1, 0) (3, 1) = (1146317213 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_2_8 : literalQ (1, 0) (4, 0) = (-70797367 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_2_9 : literalQ (1, 0) (4, 1) = (-28318939 / 4000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_2_10 : literalQ (1, 0) (5, 0) = (-67 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_2_11 : literalQ (1, 0) (5, 1) = (141594667 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_2_12 : literalQ (1, 0) (6, 0) = (-11351003 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_2_13 : literalQ (1, 0) (6, 1) = (-22701939 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_2_14 : literalQ (1, 0) (7, 0) = (-57 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_2_15 : literalQ (1, 0) (7, 1) = (5675473 / 5000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_2_16 : literalQ (1, 0) (8, 0) = (-7393721 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_2_17 : literalQ (1, 0) (8, 1) = (-57763 / 78125000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_2_18 : literalQ (1, 0) (9, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_2_19 : literalQ (1, 0) (9, 1) = (7393721 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_3_0 : literalQ (1, 1) (0, 0) = (-117411951633 / 1000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_3_1 : literalQ (1, 1) (0, 1) = (6106954321 / 800000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_3_2 : literalQ (1, 1) (1, 0) = (85580145543 / 500000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_3_3 : literalQ (1, 1) (1, 1) = (58910097913 / 500000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_3_4 : literalQ (1, 1) (2, 0) = (-231685833691 / 2000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_3_5 : literalQ (1, 1) (2, 1) = (-13782414437 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_3_6 : literalQ (1, 1) (3, 0) = (184435167907 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_3_7 : literalQ (1, 1) (3, 1) = (-426905753311 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_3_8 : literalQ (1, 1) (4, 0) = (5157821447 / 400000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_3_9 : literalQ (1, 1) (4, 1) = (-4602093697 / 2000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_3_10 : literalQ (1, 1) (5, 0) = (70486059 / 500000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_3_11 : literalQ (1, 1) (5, 1) = (-35298156881 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_3_12 : literalQ (1, 1) (6, 0) = (9177226431 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_3_13 : literalQ (1, 1) (6, 1) = (-69952087 / 500000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_3_14 : literalQ (1, 1) (7, 0) = (-122924497 / 250000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_3_15 : literalQ (1, 1) (7, 1) = (-5997185187 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_3_16 : literalQ (1, 1) (8, 0) = (407765121 / 2000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_3_17 : literalQ (1, 1) (8, 1) = (-726009471 / 1000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_3_18 : literalQ (1, 1) (9, 0) = (1887537 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_3_19 : literalQ (1, 1) (9, 1) = (-1489579431 / 1000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_4_0 : literalQ (2, 0) (0, 0) = (1114859943 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_4_1 : literalQ (2, 0) (0, 1) = (-77583183 / 5000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_4_2 : literalQ (2, 0) (1, 0) = (-286579289 / 5000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_4_3 : literalQ (2, 0) (1, 1) = (-231685833691 / 2000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_4_4 : literalQ (2, 0) (2, 0) = (-108340273 / 1000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_4_5 : literalQ (2, 0) (2, 1) = (-2166805093 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_4_6 : literalQ (2, 0) (3, 0) = (108340273 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_4_7 : literalQ (2, 0) (3, 1) = (24918344741 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_4_8 : literalQ (2, 0) (4, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_4_9 : literalQ (2, 0) (4, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_4_10 : literalQ (2, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_4_11 : literalQ (2, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_4_12 : literalQ (2, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_4_13 : literalQ (2, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_4_14 : literalQ (2, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_4_15 : literalQ (2, 0) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_4_16 : literalQ (2, 0) (8, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_4_17 : literalQ (2, 0) (8, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_4_18 : literalQ (2, 0) (9, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_4_19 : literalQ (2, 0) (9, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_5_0 : literalQ (2, 1) (0, 0) = (-98891513829 / 1000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_5_1 : literalQ (2, 1) (0, 1) = (55743000649 / 500000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_5_2 : literalQ (2, 1) (1, 0) = (153061631979 / 1000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_5_3 : literalQ (2, 1) (1, 1) = (-13782414437 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_5_4 : literalQ (2, 1) (2, 0) = (-2166805093 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_5_5 : literalQ (2, 1) (2, 1) = (-13542533063 / 125000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_5_6 : literalQ (2, 1) (3, 0) = (108340273 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_5_7 : literalQ (2, 1) (3, 1) = (2491826279 / 400000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_5_8 : literalQ (2, 1) (4, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_5_9 : literalQ (2, 1) (4, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_5_10 : literalQ (2, 1) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_5_11 : literalQ (2, 1) (5, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_5_12 : literalQ (2, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_5_13 : literalQ (2, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_5_14 : literalQ (2, 1) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_5_15 : literalQ (2, 1) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_5_16 : literalQ (2, 1) (8, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_5_17 : literalQ (2, 1) (8, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_5_18 : literalQ (2, 1) (9, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_5_19 : literalQ (2, 1) (9, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_6_0 : literalQ (3, 0) (0, 0) = (-461088037 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_6_1 : literalQ (3, 0) (0, 1) = (-461088211 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_6_2 : literalQ (3, 0) (1, 0) = (-39 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_6_3 : literalQ (3, 0) (1, 1) = (184435167907 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_6_4 : literalQ (3, 0) (2, 0) = (108340273 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_6_5 : literalQ (3, 0) (2, 1) = (108340273 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_6_6 : literalQ (3, 0) (3, 0) = (-161226617 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_6_7 : literalQ (3, 0) (3, 1) = (-175731741 / 2500000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_6_8 : literalQ (3, 0) (4, 0) = (161226617 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_6_9 : literalQ (3, 0) (4, 1) = (3708572563 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_6_10 : literalQ (3, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_6_11 : literalQ (3, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_6_12 : literalQ (3, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_6_13 : literalQ (3, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_6_14 : literalQ (3, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_6_15 : literalQ (3, 0) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_6_16 : literalQ (3, 0) (8, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_6_17 : literalQ (3, 0) (8, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_6_18 : literalQ (3, 0) (9, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_6_19 : literalQ (3, 0) (9, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_7_0 : literalQ (3, 1) (0, 0) = (-5256325141 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_7_1 : literalQ (3, 1) (0, 1) = (-525583599 / 400000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_7_2 : literalQ (3, 1) (1, 0) = (1146317213 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_7_3 : literalQ (3, 1) (1, 1) = (-426905753311 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_7_4 : literalQ (3, 1) (2, 0) = (24918344741 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_7_5 : literalQ (3, 1) (2, 1) = (2491826279 / 400000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_7_6 : literalQ (3, 1) (3, 0) = (-175731741 / 2500000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_7_7 : literalQ (3, 1) (3, 1) = (15951695981 / 200000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_7_8 : literalQ (3, 1) (4, 0) = (161226617 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_7_9 : literalQ (3, 1) (4, 1) = (3708212191 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_7_10 : literalQ (3, 1) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_7_11 : literalQ (3, 1) (5, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_7_12 : literalQ (3, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_7_13 : literalQ (3, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_7_14 : literalQ (3, 1) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_7_15 : literalQ (3, 1) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_7_16 : literalQ (3, 1) (8, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_7_17 : literalQ (3, 1) (8, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_7_18 : literalQ (3, 1) (9, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_7_19 : literalQ (3, 1) (9, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_8_0 : literalQ (4, 0) (0, 0) = (9014803 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_8_1 : literalQ (4, 0) (0, 1) = (9014579 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_8_2 : literalQ (4, 0) (1, 0) = (-70797367 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_8_3 : literalQ (4, 0) (1, 1) = (5157821447 / 400000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_8_4 : literalQ (4, 0) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_8_5 : literalQ (4, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_8_6 : literalQ (4, 0) (3, 0) = (161226617 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_8_7 : literalQ (4, 0) (3, 1) = (161226617 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_8_8 : literalQ (4, 0) (4, 0) = (-14323343 / 5000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_8_9 : literalQ (4, 0) (4, 1) = (-218519523 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_8_10 : literalQ (4, 0) (5, 0) = (14323343 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_8_11 : literalQ (4, 0) (5, 1) = (32947813 / 200000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_8_12 : literalQ (4, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_8_13 : literalQ (4, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_8_14 : literalQ (4, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_8_15 : literalQ (4, 0) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_8_16 : literalQ (4, 0) (8, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_8_17 : literalQ (4, 0) (8, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_8_18 : literalQ (4, 0) (9, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_8_19 : literalQ (4, 0) (9, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_9_0 : literalQ (4, 1) (0, 0) = (62584933837 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_9_1 : literalQ (4, 1) (0, 1) = (62585387409 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_9_2 : literalQ (4, 1) (1, 0) = (-28318939 / 4000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_9_3 : literalQ (4, 1) (1, 1) = (-4602093697 / 2000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_9_4 : literalQ (4, 1) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_9_5 : literalQ (4, 1) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_9_6 : literalQ (4, 1) (3, 0) = (3708572563 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_9_7 : literalQ (4, 1) (3, 1) = (3708212191 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_9_8 : literalQ (4, 1) (4, 0) = (-218519523 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_9_9 : literalQ (4, 1) (4, 1) = (22807774009 / 2000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_9_10 : literalQ (4, 1) (5, 0) = (14323343 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_9_11 : literalQ (4, 1) (5, 1) = (329436889 / 2000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_9_12 : literalQ (4, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_9_13 : literalQ (4, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_9_14 : literalQ (4, 1) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_9_15 : literalQ (4, 1) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_9_16 : literalQ (4, 1) (8, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_9_17 : literalQ (4, 1) (8, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_9_18 : literalQ (4, 1) (9, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_9_19 : literalQ (4, 1) (9, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_10_0 : literalQ (5, 0) (0, 0) = (-352429 / 2500000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_10_1 : literalQ (5, 0) (0, 1) = (-2819563 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_10_2 : literalQ (5, 0) (1, 0) = (-67 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_10_3 : literalQ (5, 0) (1, 1) = (70486059 / 500000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_10_4 : literalQ (5, 0) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_10_5 : literalQ (5, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_10_6 : literalQ (5, 0) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_10_7 : literalQ (5, 0) (3, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_10_8 : literalQ (5, 0) (4, 0) = (14323343 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_10_9 : literalQ (5, 0) (4, 1) = (14323343 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_10_10 : literalQ (5, 0) (5, 0) = (-25827187 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_10_11 : literalQ (5, 0) (5, 1) = (-80289419 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_10_12 : literalQ (5, 0) (6, 0) = (25827187 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_10_13 : literalQ (5, 0) (6, 1) = (298042879 / 2000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_10_14 : literalQ (5, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_10_15 : literalQ (5, 0) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_10_16 : literalQ (5, 0) (8, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_10_17 : literalQ (5, 0) (8, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_10_18 : literalQ (5, 0) (9, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_10_19 : literalQ (5, 0) (9, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_11_0 : literalQ (5, 1) (0, 0) = (-904272163 / 200000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_11_1 : literalQ (5, 1) (0, 1) = (-9041516289 / 2000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_11_2 : literalQ (5, 1) (1, 0) = (141594667 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_11_3 : literalQ (5, 1) (1, 1) = (-35298156881 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_11_4 : literalQ (5, 1) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_11_5 : literalQ (5, 1) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_11_6 : literalQ (5, 1) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_11_7 : literalQ (5, 1) (3, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_11_8 : literalQ (5, 1) (4, 0) = (32947813 / 200000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_11_9 : literalQ (5, 1) (4, 1) = (329436889 / 2000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_11_10 : literalQ (5, 1) (5, 0) = (-80289419 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_11_11 : literalQ (5, 1) (5, 1) = (-47486989 / 1000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_11_12 : literalQ (5, 1) (6, 0) = (25827187 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_11_13 : literalQ (5, 1) (6, 1) = (594025301 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_11_14 : literalQ (5, 1) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_11_15 : literalQ (5, 1) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_11_16 : literalQ (5, 1) (8, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_11_17 : literalQ (5, 1) (8, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_11_18 : literalQ (5, 1) (9, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_11_19 : literalQ (5, 1) (9, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_12_0 : literalQ (6, 0) (0, 0) = (-1546471 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_12_1 : literalQ (6, 0) (0, 1) = (-618609 / 4000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_12_2 : literalQ (6, 0) (1, 0) = (-11351003 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_12_3 : literalQ (6, 0) (1, 1) = (9177226431 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_12_4 : literalQ (6, 0) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_12_5 : literalQ (6, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_12_6 : literalQ (6, 0) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_12_7 : literalQ (6, 0) (3, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_12_8 : literalQ (6, 0) (4, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_12_9 : literalQ (6, 0) (4, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_12_10 : literalQ (6, 0) (5, 0) = (25827187 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_12_11 : literalQ (6, 0) (5, 1) = (25827187 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_12_12 : literalQ (6, 0) (6, 0) = (-32239 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_12_13 : literalQ (6, 0) (6, 1) = (-12944881 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_12_14 : literalQ (6, 0) (7, 0) = (32239 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_12_15 : literalQ (6, 0) (7, 1) = (134791 / 500000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_12_16 : literalQ (6, 0) (8, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_12_17 : literalQ (6, 0) (8, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_12_18 : literalQ (6, 0) (9, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_12_19 : literalQ (6, 0) (9, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_13_0 : literalQ (6, 1) (0, 0) = (4557903321 / 2000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_13_1 : literalQ (6, 1) (0, 1) = (9118247699 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_13_2 : literalQ (6, 1) (1, 0) = (-22701939 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_13_3 : literalQ (6, 1) (1, 1) = (-69952087 / 500000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_13_4 : literalQ (6, 1) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_13_5 : literalQ (6, 1) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_13_6 : literalQ (6, 1) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_13_7 : literalQ (6, 1) (3, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_13_8 : literalQ (6, 1) (4, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_13_9 : literalQ (6, 1) (4, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_13_10 : literalQ (6, 1) (5, 0) = (298042879 / 2000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_13_11 : literalQ (6, 1) (5, 1) = (594025301 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_13_12 : literalQ (6, 1) (6, 0) = (-12944881 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_13_13 : literalQ (6, 1) (6, 1) = (4564964299 / 2000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_13_14 : literalQ (6, 1) (7, 0) = (32239 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_13_15 : literalQ (6, 1) (7, 1) = (741497 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_13_16 : literalQ (6, 1) (8, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_13_17 : literalQ (6, 1) (8, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_13_18 : literalQ (6, 1) (9, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_13_19 : literalQ (6, 1) (9, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_14_0 : literalQ (7, 0) (0, 0) = (1966819 / 4000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_14_1 : literalQ (7, 0) (0, 1) = (1966801 / 4000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_14_2 : literalQ (7, 0) (1, 0) = (-57 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_14_3 : literalQ (7, 0) (1, 1) = (-122924497 / 250000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_14_4 : literalQ (7, 0) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_14_5 : literalQ (7, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_14_6 : literalQ (7, 0) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_14_7 : literalQ (7, 0) (3, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_14_8 : literalQ (7, 0) (4, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_14_9 : literalQ (7, 0) (4, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_14_10 : literalQ (7, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_14_11 : literalQ (7, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_14_12 : literalQ (7, 0) (6, 0) = (32239 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_14_13 : literalQ (7, 0) (6, 1) = (32239 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_14_14 : literalQ (7, 0) (7, 0) = (-493311 / 500000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_14_15 : literalQ (7, 0) (7, 1) = (26903737 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_14_16 : literalQ (7, 0) (8, 0) = (493311 / 1000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_14_17 : literalQ (7, 0) (8, 1) = (2121808173 / 1000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_14_18 : literalQ (7, 0) (9, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_14_19 : literalQ (7, 0) (9, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_15_0 : literalQ (7, 1) (0, 0) = (-185866377 / 62500000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_15_1 : literalQ (7, 1) (0, 1) = (-2561428097 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_15_2 : literalQ (7, 1) (1, 0) = (5675473 / 5000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_15_3 : literalQ (7, 1) (1, 1) = (-5997185187 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_15_4 : literalQ (7, 1) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_15_5 : literalQ (7, 1) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_15_6 : literalQ (7, 1) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_15_7 : literalQ (7, 1) (3, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_15_8 : literalQ (7, 1) (4, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_15_9 : literalQ (7, 1) (4, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_15_10 : literalQ (7, 1) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_15_11 : literalQ (7, 1) (5, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_15_12 : literalQ (7, 1) (6, 0) = (134791 / 500000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_15_13 : literalQ (7, 1) (6, 1) = (741497 / 4000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_15_14 : literalQ (7, 1) (7, 0) = (26903737 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_15_15 : literalQ (7, 1) (7, 1) = (-1967537697 / 2000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_15_16 : literalQ (7, 1) (8, 0) = (493311 / 1000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_15_17 : literalQ (7, 1) (8, 1) = (11346153 / 200000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_15_18 : literalQ (7, 1) (9, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_15_19 : literalQ (7, 1) (9, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(8, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_16_0 : literalQ (8, 0) (0, 0) = (1487287 / 1250000000) := rfl

/-- Exact entry of the rational supply matrix at row `(8, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_16_1 : literalQ (8, 0) (0, 1) = (1487281 / 1250000000) := rfl

/-- Exact entry of the rational supply matrix at row `(8, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_16_2 : literalQ (8, 0) (1, 0) = (-7393721 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(8, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_16_3 : literalQ (8, 0) (1, 1) = (407765121 / 2000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(8, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_16_4 : literalQ (8, 0) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(8, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_16_5 : literalQ (8, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(8, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_16_6 : literalQ (8, 0) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(8, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_16_7 : literalQ (8, 0) (3, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(8, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_16_8 : literalQ (8, 0) (4, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(8, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_16_9 : literalQ (8, 0) (4, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(8, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_16_10 : literalQ (8, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(8, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_16_11 : literalQ (8, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(8, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_16_12 : literalQ (8, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(8, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_16_13 : literalQ (8, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(8, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_16_14 : literalQ (8, 0) (7, 0) = (493311 / 1000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(8, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_16_15 : literalQ (8, 0) (7, 1) = (493311 / 1000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(8, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_16_16 : literalQ (8, 0) (8, 0) = (-1887537 / 1000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(8, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_16_17 : literalQ (8, 0) (8, 1) = (-2975953 / 1250000000) := rfl

/-- Exact entry of the rational supply matrix at row `(8, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_16_18 : literalQ (8, 0) (9, 0) = (1887537 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(8, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_16_19 : literalQ (8, 0) (9, 1) = (217218267 / 2000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(8, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_17_0 : literalQ (8, 1) (0, 0) = (54552127 / 1000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(8, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_17_1 : literalQ (8, 1) (0, 1) = (423943027 / 200000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(8, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_17_2 : literalQ (8, 1) (1, 0) = (-57763 / 78125000) := rfl

/-- Exact entry of the rational supply matrix at row `(8, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_17_3 : literalQ (8, 1) (1, 1) = (-726009471 / 1000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(8, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_17_4 : literalQ (8, 1) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(8, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_17_5 : literalQ (8, 1) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(8, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_17_6 : literalQ (8, 1) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(8, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_17_7 : literalQ (8, 1) (3, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(8, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_17_8 : literalQ (8, 1) (4, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(8, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_17_9 : literalQ (8, 1) (4, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(8, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_17_10 : literalQ (8, 1) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(8, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_17_11 : literalQ (8, 1) (5, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(8, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_17_12 : literalQ (8, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(8, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_17_13 : literalQ (8, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(8, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_17_14 : literalQ (8, 1) (7, 0) = (2121808173 / 1000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(8, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_17_15 : literalQ (8, 1) (7, 1) = (11346153 / 200000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(8, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_17_16 : literalQ (8, 1) (8, 0) = (-2975953 / 1250000000) := rfl

/-- Exact entry of the rational supply matrix at row `(8, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_17_17 : literalQ (8, 1) (8, 1) = (-101437653 / 100000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(8, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_17_18 : literalQ (8, 1) (9, 0) = (1887537 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(8, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_17_19 : literalQ (8, 1) (9, 1) = (43413351 / 400000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(9, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_18_0 : literalQ (9, 0) (0, 0) = (-1887537 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(9, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_18_1 : literalQ (9, 0) (0, 1) = (-1887537 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(9, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_18_2 : literalQ (9, 0) (1, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_18_3 : literalQ (9, 0) (1, 1) = (1887537 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(9, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_18_4 : literalQ (9, 0) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_18_5 : literalQ (9, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_18_6 : literalQ (9, 0) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_18_7 : literalQ (9, 0) (3, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_18_8 : literalQ (9, 0) (4, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_18_9 : literalQ (9, 0) (4, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_18_10 : literalQ (9, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_18_11 : literalQ (9, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_18_12 : literalQ (9, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_18_13 : literalQ (9, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_18_14 : literalQ (9, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_18_15 : literalQ (9, 0) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_18_16 : literalQ (9, 0) (8, 0) = (1887537 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(9, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_18_17 : literalQ (9, 0) (8, 1) = (1887537 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(9, 0)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_18_18 : literalQ (9, 0) (9, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 0)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_18_19 : literalQ (9, 0) (9, 1) = (-1887537 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(9, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_19_0 : literalQ (9, 1) (0, 0) = (191574533 / 2000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(9, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_19_1 : literalQ (9, 1) (0, 1) = (38345209 / 400000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(9, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_19_2 : literalQ (9, 1) (1, 0) = (7393721 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(9, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_19_3 : literalQ (9, 1) (1, 1) = (-1489579431 / 1000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(9, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_19_4 : literalQ (9, 1) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_19_5 : literalQ (9, 1) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_19_6 : literalQ (9, 1) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_19_7 : literalQ (9, 1) (3, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_19_8 : literalQ (9, 1) (4, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_19_9 : literalQ (9, 1) (4, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_19_10 : literalQ (9, 1) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_19_11 : literalQ (9, 1) (5, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_19_12 : literalQ (9, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_19_13 : literalQ (9, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_19_14 : literalQ (9, 1) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_19_15 : literalQ (9, 1) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(9, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalQ_19_16 : literalQ (9, 1) (8, 0) = (217218267 / 2000000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(9, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalQ_19_17 : literalQ (9, 1) (8, 1) = (43413351 / 400000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(9, 1)` and column `(9, 0)`. -/
@[simp] theorem lookup_literalQ_19_18 : literalQ (9, 1) (9, 0) = (-1887537 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(9, 1)` and column `(9, 1)`. -/
@[simp] theorem lookup_literalQ_19_19 : literalQ (9, 1) (9, 1) = (334094049 / 200000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(0, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_0_0 : literalAction (0, 0) 0 = (-283707 / 1000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(0, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_0_1 : literalAction (0, 0) 1 = (-212857782631 / 1000000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(0, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_1_0 : literalAction (0, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(0, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_1_1 : literalAction (0, 1) 1 = (-120590613 / 400000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(1, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_2_0 : literalAction (1, 0) 0 = (283707 / 1000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(1, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_2_1 : literalAction (1, 0) 1 = (89618185163 / 200000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(1, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_3_0 : literalAction (1, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(1, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_3_1 : literalAction (1, 1) 1 = (241177079 / 800000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(2, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_4_0 : literalAction (2, 0) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(2, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_4_1 : literalAction (2, 0) 1 = (-933880887641 / 4000000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(2, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_5_0 : literalAction (2, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(2, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_5_1 : literalAction (2, 1) 1 = (23718795529 / 4000000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(3, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_6_0 : literalAction (3, 0) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(3, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_6_1 : literalAction (3, 0) 1 = (-6078178353 / 400000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(3, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_7_0 : literalAction (3, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(3, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_7_1 : literalAction (3, 1) 1 = (-845011947 / 40000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(4, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_8_0 : literalAction (4, 0) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(4, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_8_1 : literalAction (4, 0) 1 = (4258150533 / 400000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(4, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_9_0 : literalAction (4, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(4, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_9_1 : literalAction (4, 1) 1 = (51681917001 / 2000000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(5, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_10_0 : literalAction (5, 0) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(5, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_10_1 : literalAction (5, 0) 1 = (-973248497 / 400000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(5, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_11_0 : literalAction (5, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(5, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_11_1 : literalAction (5, 1) 1 = (-408736237 / 31250000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(6, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_12_0 : literalAction (6, 0) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(6, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_12_1 : literalAction (6, 0) 1 = (8547180759 / 4000000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(6, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_13_0 : literalAction (6, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(6, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_13_1 : literalAction (6, 1) 1 = (18283326399 / 4000000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(7, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_14_0 : literalAction (7, 0) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(7, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_14_1 : literalAction (7, 0) 1 = (693721847 / 200000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(7, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_15_0 : literalAction (7, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(7, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_15_1 : literalAction (7, 1) 1 = (-12266024121 / 4000000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(8, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_16_0 : literalAction (8, 0) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(8, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_16_1 : literalAction (8, 0) 1 = (-192567453 / 500000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(8, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_17_0 : literalAction (8, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(8, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_17_1 : literalAction (8, 1) 1 = (1089186553 / 2000000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(9, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_18_0 : literalAction (9, 0) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(9, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_18_1 : literalAction (9, 0) 1 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(9, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_19_0 : literalAction (9, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(9, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_19_1 : literalAction (9, 1) 1 = (192643607 / 500000000000) := rfl

/-- Exact entry of the signed prefix matrix at row `(0, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_0_0 : literalPrefix (0, 0) 0 = (283707 / 1000000000) := rfl

/-- Exact entry of the signed prefix matrix at row `(0, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_0_1 : literalPrefix (0, 0) 1 = (212857782631 / 1000000000000) := rfl

/-- Exact entry of the signed prefix matrix at row `(0, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_1_0 : literalPrefix (0, 1) 0 = 0 := rfl

/-- Exact entry of the signed prefix matrix at row `(0, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_1_1 : literalPrefix (0, 1) 1 = (120590613 / 400000000000) := rfl

/-- Exact entry of the signed prefix matrix at row `(1, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_2_0 : literalPrefix (1, 0) 0 = 0 := rfl

/-- Exact entry of the signed prefix matrix at row `(1, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_2_1 : literalPrefix (1, 0) 1 = (-14702071449 / 62500000000) := rfl

/-- Exact entry of the signed prefix matrix at row `(1, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_3_0 : literalPrefix (1, 1) 0 = 0 := rfl

/-- Exact entry of the signed prefix matrix at row `(1, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_3_1 : literalPrefix (1, 1) 1 = (4147 / 800000000000) := rfl

/-- Exact entry of the signed prefix matrix at row `(2, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_4_0 : literalPrefix (2, 0) 0 = 0 := rfl

/-- Exact entry of the signed prefix matrix at row `(2, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_4_1 : literalPrefix (2, 0) 1 = (-1410337019 / 800000000000) := rfl

/-- Exact entry of the signed prefix matrix at row `(2, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_5_0 : literalPrefix (2, 1) 0 = 0 := rfl

/-- Exact entry of the signed prefix matrix at row `(2, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_5_1 : literalPrefix (2, 1) 1 = (-11859387397 / 2000000000000) := rfl

/-- Exact entry of the signed prefix matrix at row `(3, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_6_0 : literalPrefix (3, 0) 0 = 0 := rfl

/-- Exact entry of the signed prefix matrix at row `(3, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_6_1 : literalPrefix (3, 0) 1 = (10746019687 / 800000000000) := rfl

/-- Exact entry of the signed prefix matrix at row `(3, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_7_0 : literalPrefix (3, 1) 0 = 0 := rfl

/-- Exact entry of the signed prefix matrix at row `(3, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_7_1 : literalPrefix (3, 1) 1 = (30391209953 / 2000000000000) := rfl

/-- Exact entry of the signed prefix matrix at row `(4, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_8_0 : literalPrefix (4, 0) 0 = 0 := rfl

/-- Exact entry of the signed prefix matrix at row `(4, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_8_1 : literalPrefix (4, 0) 1 = (2229718621 / 800000000000) := rfl

/-- Exact entry of the signed prefix matrix at row `(4, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_9_0 : literalPrefix (4, 1) 0 = 0 := rfl

/-- Exact entry of the signed prefix matrix at row `(4, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_9_1 : literalPrefix (4, 1) 1 = (-2661338381 / 250000000000) := rfl

/-- Exact entry of the signed prefix matrix at row `(5, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_10_0 : literalPrefix (5, 0) 0 = 0 := rfl

/-- Exact entry of the signed prefix matrix at row `(5, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_10_1 : literalPrefix (5, 0) 1 = (835243123 / 160000000000) := rfl

/-- Exact entry of the signed prefix matrix at row `(5, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_11_0 : literalPrefix (5, 1) 0 = 0 := rfl

/-- Exact entry of the signed prefix matrix at row `(5, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_11_1 : literalPrefix (5, 1) 1 = (121710303 / 50000000000) := rfl

/-- Exact entry of the signed prefix matrix at row `(6, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_12_0 : literalPrefix (6, 0) 0 = 0 := rfl

/-- Exact entry of the signed prefix matrix at row `(6, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_12_1 : literalPrefix (6, 0) 1 = (3083474329 / 1000000000000) := rfl

/-- Exact entry of the signed prefix matrix at row `(6, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_13_0 : literalPrefix (6, 1) 0 = 0 := rfl

/-- Exact entry of the signed prefix matrix at row `(6, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_13_1 : literalPrefix (6, 1) 1 = (-8546502159 / 4000000000000) := rfl

/-- Exact entry of the signed prefix matrix at row `(7, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_14_0 : literalPrefix (7, 0) 0 = 0 := rfl

/-- Exact entry of the signed prefix matrix at row `(7, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_14_1 : literalPrefix (7, 0) 1 = (-192567453 / 500000000000) := rfl

/-- Exact entry of the signed prefix matrix at row `(7, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_15_0 : literalPrefix (7, 1) 0 = 0 := rfl

/-- Exact entry of the signed prefix matrix at row `(7, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_15_1 : literalPrefix (7, 1) 1 = (1859760981 / 2000000000000) := rfl

/-- Exact entry of the signed prefix matrix at row `(8, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_16_0 : literalPrefix (8, 0) 0 = 0 := rfl

/-- Exact entry of the signed prefix matrix at row `(8, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_16_1 : literalPrefix (8, 0) 1 = 0 := rfl

/-- Exact entry of the signed prefix matrix at row `(8, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_17_0 : literalPrefix (8, 1) 0 = 0 := rfl

/-- Exact entry of the signed prefix matrix at row `(8, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_17_1 : literalPrefix (8, 1) 1 = (192643607 / 500000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_0_0 : literalA (0, 0) (0, 0) = (655630989 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_0_1 : literalA (0, 0) (0, 1) = (1627883 / 312500000) := rfl

/-- Exact entry of the leading storage block at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_0_2 : literalA (0, 0) (1, 0) = (-628391041 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_0_3 : literalA (0, 0) (1, 1) = (29649742669 / 250000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_0_4 : literalA (0, 0) (2, 0) = (-552360071 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_0_5 : literalA (0, 0) (2, 1) = (19671739871 / 200000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_0_6 : literalA (0, 0) (3, 0) = (202901393 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_0_7 : literalA (0, 0) (3, 1) = (12012619 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_0_8 : literalA (0, 0) (4, 0) = (3747053 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_0_9 : literalA (0, 0) (4, 1) = (-71263753 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_0_10 : literalA (0, 0) (5, 0) = (-1486621 / 2000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_0_11 : literalA (0, 0) (5, 1) = (27842473 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_0_12 : literalA (0, 0) (6, 0) = (22248179 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_0_13 : literalA (0, 0) (6, 1) = (-4226673 / 2000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_0_14 : literalA (0, 0) (7, 0) = (1705631 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_0_15 : literalA (0, 0) (7, 1) = (3385001 / 1250000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_1_0 : literalA (0, 1) (0, 0) = (1627883 / 312500000) := rfl

/-- Exact entry of the leading storage block at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_1_1 : literalA (0, 1) (0, 1) = (52938274213 / 400000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_1_2 : literalA (0, 1) (1, 0) = (-51599758407 / 800000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_1_3 : literalA (0, 1) (1, 1) = (-34613123 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_1_4 : literalA (0, 1) (2, 0) = (40860889 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_1_5 : literalA (0, 1) (2, 1) = (-1111576001 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_1_6 : literalA (0, 1) (3, 0) = (33465772407 / 800000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_1_7 : literalA (0, 1) (3, 1) = (1895001 / 2000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_1_8 : literalA (0, 1) (4, 0) = (6446739 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_1_9 : literalA (0, 1) (4, 1) = (-72651833 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_1_10 : literalA (0, 1) (5, 0) = (-1774559 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_1_11 : literalA (0, 1) (5, 1) = (17781659 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_1_12 : literalA (0, 1) (6, 0) = (1107293 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_1_13 : literalA (0, 1) (6, 1) = (-6111159 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_1_14 : literalA (0, 1) (7, 0) = (9579093 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(0, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_1_15 : literalA (0, 1) (7, 1) = (745663 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_2_0 : literalA (1, 0) (0, 0) = (-628391041 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_2_1 : literalA (1, 0) (0, 1) = (-51599758407 / 800000000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_2_2 : literalA (1, 0) (1, 0) = (1202424063 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_2_3 : literalA (1, 0) (1, 1) = (-677042653809 / 4000000000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_2_4 : literalA (1, 0) (2, 0) = (-20134549 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_2_5 : literalA (1, 0) (2, 1) = (-330919747 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_2_6 : literalA (1, 0) (3, 0) = (-948225799 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_2_7 : literalA (1, 0) (3, 1) = (41121351277 / 1000000000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_2_8 : literalA (1, 0) (4, 0) = (74397693 / 2000000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_2_9 : literalA (1, 0) (4, 1) = (11732253 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_2_10 : literalA (1, 0) (5, 0) = (10332043 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_2_11 : literalA (1, 0) (5, 1) = (-168428939 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_2_12 : literalA (1, 0) (6, 0) = (-300759 / 125000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_2_13 : literalA (1, 0) (6, 1) = (27980893 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_2_14 : literalA (1, 0) (7, 0) = (13866017 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_2_15 : literalA (1, 0) (7, 1) = (-16020851 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_3_0 : literalA (1, 1) (0, 0) = (29649742669 / 250000000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_3_1 : literalA (1, 1) (0, 1) = (-34613123 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_3_2 : literalA (1, 1) (1, 0) = (-677042653809 / 4000000000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_3_3 : literalA (1, 1) (1, 1) = (10387417667 / 800000000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_3_4 : literalA (1, 1) (2, 0) = (32779869 / 625000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_3_5 : literalA (1, 1) (2, 1) = (-30138373 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_3_6 : literalA (1, 1) (3, 0) = (-48354603 / 2000000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_3_7 : literalA (1, 1) (3, 1) = (-38898883 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_3_8 : literalA (1, 1) (4, 0) = (18919260781 / 800000000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_3_9 : literalA (1, 1) (4, 1) = (18789953 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_3_10 : literalA (1, 1) (5, 0) = (190231 / 78125000) := rfl

/-- Exact entry of the leading storage block at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_3_11 : literalA (1, 1) (5, 1) = (-9594713 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_3_12 : literalA (1, 1) (6, 0) = (-1841481 / 500000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_3_13 : literalA (1, 1) (6, 1) = (34141273 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_3_14 : literalA (1, 1) (7, 0) = (156171 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(1, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_3_15 : literalA (1, 1) (7, 1) = (-2978719 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_4_0 : literalA (2, 0) (0, 0) = (-552360071 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_4_1 : literalA (2, 0) (0, 1) = (40860889 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_4_2 : literalA (2, 0) (1, 0) = (-20134549 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_4_3 : literalA (2, 0) (1, 1) = (32779869 / 625000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_4_4 : literalA (2, 0) (2, 0) = (2154843063 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_4_5 : literalA (2, 0) (2, 1) = (-51362571259 / 800000000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_4_6 : literalA (2, 0) (3, 0) = (-102597199 / 2000000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_4_7 : literalA (2, 0) (3, 1) = (-93233353 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_4_8 : literalA (2, 0) (4, 0) = (-102543993 / 1250000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_4_9 : literalA (2, 0) (4, 1) = (9796951 / 250000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_4_10 : literalA (2, 0) (5, 0) = (14450971 / 500000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_4_11 : literalA (2, 0) (5, 1) = (15992849 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_4_12 : literalA (2, 0) (6, 0) = (13703573 / 2000000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_4_13 : literalA (2, 0) (6, 1) = (-25599987 / 2000000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_4_14 : literalA (2, 0) (7, 0) = (-20883431 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_4_15 : literalA (2, 0) (7, 1) = (7231509 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_5_0 : literalA (2, 1) (0, 0) = (19671739871 / 200000000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_5_1 : literalA (2, 1) (0, 1) = (-1111576001 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_5_2 : literalA (2, 1) (1, 0) = (-330919747 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_5_3 : literalA (2, 1) (1, 1) = (-30138373 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_5_4 : literalA (2, 1) (2, 0) = (-51362571259 / 800000000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_5_5 : literalA (2, 1) (2, 1) = (238983692003 / 2000000000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_5_6 : literalA (2, 1) (3, 0) = (541539 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_5_7 : literalA (2, 1) (3, 1) = (-85377977 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_5_8 : literalA (2, 1) (4, 0) = (-195045633 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_5_9 : literalA (2, 1) (4, 1) = (-8397249 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_5_10 : literalA (2, 1) (5, 0) = (2996751411 / 160000000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_5_11 : literalA (2, 1) (5, 1) = (1414543 / 1250000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_5_12 : literalA (2, 1) (6, 0) = (26381303 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_5_13 : literalA (2, 1) (6, 1) = (-25604807 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_5_14 : literalA (2, 1) (7, 0) = (-8202753 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(2, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_5_15 : literalA (2, 1) (7, 1) = (12964363 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_6_0 : literalA (3, 0) (0, 0) = (202901393 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_6_1 : literalA (3, 0) (0, 1) = (33465772407 / 800000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_6_2 : literalA (3, 0) (1, 0) = (-948225799 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_6_3 : literalA (3, 0) (1, 1) = (-48354603 / 2000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_6_4 : literalA (3, 0) (2, 0) = (-102597199 / 2000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_6_5 : literalA (3, 0) (2, 1) = (541539 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_6_6 : literalA (3, 0) (3, 0) = (382082687 / 2000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_6_7 : literalA (3, 0) (3, 1) = (6174493 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_6_8 : literalA (3, 0) (4, 0) = (-221055757 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_6_9 : literalA (3, 0) (4, 1) = (-59582163 / 2000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_6_10 : literalA (3, 0) (5, 0) = (-676278039 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_6_11 : literalA (3, 0) (5, 1) = (158323341 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_6_12 : literalA (3, 0) (6, 0) = (210934073 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_6_13 : literalA (3, 0) (6, 1) = (-2203431 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_6_14 : literalA (3, 0) (7, 0) = (98234413 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_6_15 : literalA (3, 0) (7, 1) = (-95903187 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_7_0 : literalA (3, 1) (0, 0) = (12012619 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_7_1 : literalA (3, 1) (0, 1) = (1895001 / 2000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_7_2 : literalA (3, 1) (1, 0) = (41121351277 / 1000000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_7_3 : literalA (3, 1) (1, 1) = (-38898883 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_7_4 : literalA (3, 1) (2, 0) = (-93233353 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_7_5 : literalA (3, 1) (2, 1) = (-85377977 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_7_6 : literalA (3, 1) (3, 0) = (6174493 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_7_7 : literalA (3, 1) (3, 1) = (74915844753 / 2000000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_7_8 : literalA (3, 1) (4, 0) = (-45503541 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_7_9 : literalA (3, 1) (4, 1) = (-80004919 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_7_10 : literalA (3, 1) (5, 0) = (-161504991 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_7_11 : literalA (3, 1) (5, 1) = (-2886061 / 1000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_7_12 : literalA (3, 1) (6, 0) = (12209874729 / 1000000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_7_13 : literalA (3, 1) (6, 1) = (424399 / 1000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_7_14 : literalA (3, 1) (7, 0) = (2378702147 / 500000000000) := rfl

/-- Exact entry of the leading storage block at row `(3, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_7_15 : literalA (3, 1) (7, 1) = (-16278621 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_8_0 : literalA (4, 0) (0, 0) = (3747053 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_8_1 : literalA (4, 0) (0, 1) = (6446739 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_8_2 : literalA (4, 0) (1, 0) = (74397693 / 2000000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_8_3 : literalA (4, 0) (1, 1) = (18919260781 / 800000000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_8_4 : literalA (4, 0) (2, 0) = (-102543993 / 1250000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_8_5 : literalA (4, 0) (2, 1) = (-195045633 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_8_6 : literalA (4, 0) (3, 0) = (-221055757 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_8_7 : literalA (4, 0) (3, 1) = (-45503541 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_8_8 : literalA (4, 0) (4, 0) = (46078259 / 312500000) := rfl

/-- Exact entry of the leading storage block at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_8_9 : literalA (4, 0) (4, 1) = (712423 / 250000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_8_10 : literalA (4, 0) (5, 0) = (-232618639 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_8_11 : literalA (4, 0) (5, 1) = (-218224957 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_8_12 : literalA (4, 0) (6, 0) = (-429906273 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_8_13 : literalA (4, 0) (6, 1) = (65389217 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_8_14 : literalA (4, 0) (7, 0) = (1178591 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_8_15 : literalA (4, 0) (7, 1) = (-4551949 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_9_0 : literalA (4, 1) (0, 0) = (-71263753 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_9_1 : literalA (4, 1) (0, 1) = (-72651833 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_9_2 : literalA (4, 1) (1, 0) = (11732253 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_9_3 : literalA (4, 1) (1, 1) = (18789953 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_9_4 : literalA (4, 1) (2, 0) = (9796951 / 250000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_9_5 : literalA (4, 1) (2, 1) = (-8397249 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_9_6 : literalA (4, 1) (3, 0) = (-59582163 / 2000000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_9_7 : literalA (4, 1) (3, 1) = (-80004919 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_9_8 : literalA (4, 1) (4, 0) = (712423 / 250000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_9_9 : literalA (4, 1) (4, 1) = (2633069497 / 125000000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_9_10 : literalA (4, 1) (5, 0) = (428701 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_9_11 : literalA (4, 1) (5, 1) = (-54941221 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_9_12 : literalA (4, 1) (6, 0) = (-82287029 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_9_13 : literalA (4, 1) (6, 1) = (-22009653 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_9_14 : literalA (4, 1) (7, 0) = (741347 / 500000000) := rfl

/-- Exact entry of the leading storage block at row `(4, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_9_15 : literalA (4, 1) (7, 1) = (-131607 / 1000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_10_0 : literalA (5, 0) (0, 0) = (-1486621 / 2000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_10_1 : literalA (5, 0) (0, 1) = (-1774559 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_10_2 : literalA (5, 0) (1, 0) = (10332043 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_10_3 : literalA (5, 0) (1, 1) = (190231 / 78125000) := rfl

/-- Exact entry of the leading storage block at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_10_4 : literalA (5, 0) (2, 0) = (14450971 / 500000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_10_5 : literalA (5, 0) (2, 1) = (2996751411 / 160000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_10_6 : literalA (5, 0) (3, 0) = (-676278039 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_10_7 : literalA (5, 0) (3, 1) = (-161504991 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_10_8 : literalA (5, 0) (4, 0) = (-232618639 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_10_9 : literalA (5, 0) (4, 1) = (428701 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_10_10 : literalA (5, 0) (5, 0) = (972938617 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_10_11 : literalA (5, 0) (5, 1) = (2628739 / 2000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_10_12 : literalA (5, 0) (6, 0) = (-268567769 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_10_13 : literalA (5, 0) (6, 1) = (-73523157 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_10_14 : literalA (5, 0) (7, 0) = (-94127187 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_10_15 : literalA (5, 0) (7, 1) = (48651053 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_11_0 : literalA (5, 1) (0, 0) = (27842473 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_11_1 : literalA (5, 1) (0, 1) = (17781659 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_11_2 : literalA (5, 1) (1, 0) = (-168428939 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_11_3 : literalA (5, 1) (1, 1) = (-9594713 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_11_4 : literalA (5, 1) (2, 0) = (15992849 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_11_5 : literalA (5, 1) (2, 1) = (1414543 / 1250000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_11_6 : literalA (5, 1) (3, 0) = (158323341 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_11_7 : literalA (5, 1) (3, 1) = (-2886061 / 1000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_11_8 : literalA (5, 1) (4, 0) = (-218224957 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_11_9 : literalA (5, 1) (4, 1) = (-54941221 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_11_10 : literalA (5, 1) (5, 0) = (2628739 / 2000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_11_11 : literalA (5, 1) (5, 1) = (401676349 / 25000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_11_12 : literalA (5, 1) (6, 0) = (-543153 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_11_13 : literalA (5, 1) (6, 1) = (-3470413 / 625000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_11_14 : literalA (5, 1) (7, 0) = (-6780597 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(5, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_11_15 : literalA (5, 1) (7, 1) = (-3253961 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_12_0 : literalA (6, 0) (0, 0) = (22248179 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_12_1 : literalA (6, 0) (0, 1) = (1107293 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_12_2 : literalA (6, 0) (1, 0) = (-300759 / 125000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_12_3 : literalA (6, 0) (1, 1) = (-1841481 / 500000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_12_4 : literalA (6, 0) (2, 0) = (13703573 / 2000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_12_5 : literalA (6, 0) (2, 1) = (26381303 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_12_6 : literalA (6, 0) (3, 0) = (210934073 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_12_7 : literalA (6, 0) (3, 1) = (12209874729 / 1000000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_12_8 : literalA (6, 0) (4, 0) = (-429906273 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_12_9 : literalA (6, 0) (4, 1) = (-82287029 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_12_10 : literalA (6, 0) (5, 0) = (-268567769 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_12_11 : literalA (6, 0) (5, 1) = (-543153 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_12_12 : literalA (6, 0) (6, 0) = (134958387 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_12_13 : literalA (6, 0) (6, 1) = (28587251 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_12_14 : literalA (6, 0) (7, 0) = (-18431779 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_12_15 : literalA (6, 0) (7, 1) = (-47815269 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_13_0 : literalA (6, 1) (0, 0) = (-4226673 / 2000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_13_1 : literalA (6, 1) (0, 1) = (-6111159 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_13_2 : literalA (6, 1) (1, 0) = (27980893 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_13_3 : literalA (6, 1) (1, 1) = (34141273 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_13_4 : literalA (6, 1) (2, 0) = (-25599987 / 2000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_13_5 : literalA (6, 1) (2, 1) = (-25604807 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_13_6 : literalA (6, 1) (3, 0) = (-2203431 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_13_7 : literalA (6, 1) (3, 1) = (424399 / 1000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_13_8 : literalA (6, 1) (4, 0) = (65389217 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_13_9 : literalA (6, 1) (4, 1) = (-22009653 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_13_10 : literalA (6, 1) (5, 0) = (-73523157 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_13_11 : literalA (6, 1) (5, 1) = (-3470413 / 625000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_13_12 : literalA (6, 1) (6, 0) = (28587251 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_13_13 : literalA (6, 1) (6, 1) = (42401832641 / 4000000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_13_14 : literalA (6, 1) (7, 0) = (-10809193 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(6, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_13_15 : literalA (6, 1) (7, 1) = (-7553901 / 2000000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_14_0 : literalA (7, 0) (0, 0) = (1705631 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_14_1 : literalA (7, 0) (0, 1) = (9579093 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_14_2 : literalA (7, 0) (1, 0) = (13866017 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_14_3 : literalA (7, 0) (1, 1) = (156171 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_14_4 : literalA (7, 0) (2, 0) = (-20883431 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_14_5 : literalA (7, 0) (2, 1) = (-8202753 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_14_6 : literalA (7, 0) (3, 0) = (98234413 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_14_7 : literalA (7, 0) (3, 1) = (2378702147 / 500000000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_14_8 : literalA (7, 0) (4, 0) = (1178591 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_14_9 : literalA (7, 0) (4, 1) = (741347 / 500000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_14_10 : literalA (7, 0) (5, 0) = (-94127187 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_14_11 : literalA (7, 0) (5, 1) = (-6780597 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_14_12 : literalA (7, 0) (6, 0) = (-18431779 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_14_13 : literalA (7, 0) (6, 1) = (-10809193 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_14_14 : literalA (7, 0) (7, 0) = (4442683 / 625000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_14_15 : literalA (7, 0) (7, 1) = (-2370357 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_15_0 : literalA (7, 1) (0, 0) = (3385001 / 1250000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_15_1 : literalA (7, 1) (0, 1) = (745663 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_15_2 : literalA (7, 1) (1, 0) = (-16020851 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_15_3 : literalA (7, 1) (1, 1) = (-2978719 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_15_4 : literalA (7, 1) (2, 0) = (7231509 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_15_5 : literalA (7, 1) (2, 1) = (12964363 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_15_6 : literalA (7, 1) (3, 0) = (-95903187 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_15_7 : literalA (7, 1) (3, 1) = (-16278621 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_15_8 : literalA (7, 1) (4, 0) = (-4551949 / 10000000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_15_9 : literalA (7, 1) (4, 1) = (-131607 / 1000000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_15_10 : literalA (7, 1) (5, 0) = (48651053 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_15_11 : literalA (7, 1) (5, 1) = (-3253961 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalA_15_12 : literalA (7, 1) (6, 0) = (-47815269 / 5000000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalA_15_13 : literalA (7, 1) (6, 1) = (-7553901 / 2000000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalA_15_14 : literalA (7, 1) (7, 0) = (-2370357 / 2500000000) := rfl

/-- Exact entry of the leading storage block at row `(7, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalA_15_15 : literalA (7, 1) (7, 1) = (16276218981 / 2000000000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(0, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_0_0 : literalT (0, 0) 0 = (-17742321 / 10000000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(0, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_0_1 : literalT (0, 0) 1 = (3634641 / 10000000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(0, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_1_0 : literalT (0, 1) 0 = (-1612477 / 2500000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(0, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_1_1 : literalT (0, 1) 1 = (-4478129 / 2500000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(1, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_2_0 : literalT (1, 0) 0 = (-631519 / 2500000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(1, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_2_1 : literalT (1, 0) 1 = (7259151 / 5000000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(1, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_3_0 : literalT (1, 1) 0 = (-723353 / 10000000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(1, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_3_1 : literalT (1, 1) 1 = (-174103 / 10000000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(2, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_4_0 : literalT (2, 0) 0 = (9896111 / 2000000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(2, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_4_1 : literalT (2, 0) 1 = (394973 / 625000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(2, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_5_0 : literalT (2, 1) 0 = (1377117 / 10000000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(2, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_5_1 : literalT (2, 1) 1 = (-5174313 / 10000000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(3, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_6_0 : literalT (3, 0) 0 = (-143073 / 31250000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(3, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_6_1 : literalT (3, 0) 1 = (12417573 / 5000000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(3, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_7_0 : literalT (3, 1) 0 = (-6326491 / 2500000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(3, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_7_1 : literalT (3, 1) 1 = (13078841 / 10000000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(4, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_8_0 : literalT (4, 0) 0 = (61150223 / 10000000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(4, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_8_1 : literalT (4, 0) 1 = (-48240463 / 10000000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(4, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_9_0 : literalT (4, 1) 0 = (40165737 / 10000000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(4, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_9_1 : literalT (4, 1) 1 = (1275477 / 10000000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(5, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_10_0 : literalT (5, 0) 0 = (-2426147 / 1000000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(5, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_10_1 : literalT (5, 0) 1 = (-51970903 / 10000000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(5, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_11_0 : literalT (5, 1) 0 = (365089 / 312500000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(5, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_11_1 : literalT (5, 1) 1 = (3757497 / 5000000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(6, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_12_0 : literalT (6, 0) 0 = (-16427069 / 2000000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(6, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_12_1 : literalT (6, 0) 1 = (67386349 / 10000000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(6, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_13_0 : literalT (6, 1) 0 = (-6729343 / 10000000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(6, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_13_1 : literalT (6, 1) 1 = (-400891 / 10000000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(7, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_14_0 : literalT (7, 0) 0 = (2073847 / 2500000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(7, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_14_1 : literalT (7, 0) 1 = (-4896641 / 5000000000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(7, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_15_0 : literalT (7, 1) 0 = (-228993 / 312500000) := rfl

/-- Exact entry of the off-diagonal storage block at row `(7, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_15_1 : literalT (7, 1) 1 = (-2665619 / 1000000000) := rfl

/-- Exact entry of the terminal storage block at row `0` and column `0`. -/
@[simp] theorem lookup_literalW_0_0 : literalW 0 0 = (26761203 / 5000000000) := rfl

/-- Exact entry of the terminal storage block at row `0` and column `1`. -/
@[simp] theorem lookup_literalW_0_1 : literalW 0 1 = (-3344679 / 5000000000) := rfl

/-- Exact entry of the terminal storage block at row `1` and column `0`. -/
@[simp] theorem lookup_literalW_1_0 : literalW 1 0 = (-3344679 / 5000000000) := rfl

/-- Exact entry of the terminal storage block at row `1` and column `1`. -/
@[simp] theorem lookup_literalW_1_1 : literalW 1 1 = (1615078657 / 500000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_0_0 : literalP (0, 0) (0, 0) = (655630989 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_0_1 : literalP (0, 0) (0, 1) = (1627883 / 312500000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_0_2 : literalP (0, 0) (1, 0) = (-628391041 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_0_3 : literalP (0, 0) (1, 1) = (29649742669 / 250000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_0_4 : literalP (0, 0) (2, 0) = (-552360071 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_0_5 : literalP (0, 0) (2, 1) = (19671739871 / 200000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_0_6 : literalP (0, 0) (3, 0) = (202901393 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_0_7 : literalP (0, 0) (3, 1) = (12012619 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_0_8 : literalP (0, 0) (4, 0) = (3747053 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_0_9 : literalP (0, 0) (4, 1) = (-71263753 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_0_10 : literalP (0, 0) (5, 0) = (-1486621 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_0_11 : literalP (0, 0) (5, 1) = (27842473 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_0_12 : literalP (0, 0) (6, 0) = (22248179 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_0_13 : literalP (0, 0) (6, 1) = (-4226673 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_0_14 : literalP (0, 0) (7, 0) = (1705631 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_0_15 : literalP (0, 0) (7, 1) = (3385001 / 1250000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_0_16 : literalP (0, 0) (8, 0) = (-17742321 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_0_17 : literalP (0, 0) (8, 1) = (3634641 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_1_0 : literalP (0, 1) (0, 0) = (1627883 / 312500000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_1_1 : literalP (0, 1) (0, 1) = (52938274213 / 400000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_1_2 : literalP (0, 1) (1, 0) = (-51599758407 / 800000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_1_3 : literalP (0, 1) (1, 1) = (-34613123 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_1_4 : literalP (0, 1) (2, 0) = (40860889 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_1_5 : literalP (0, 1) (2, 1) = (-1111576001 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_1_6 : literalP (0, 1) (3, 0) = (33465772407 / 800000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_1_7 : literalP (0, 1) (3, 1) = (1895001 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_1_8 : literalP (0, 1) (4, 0) = (6446739 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_1_9 : literalP (0, 1) (4, 1) = (-72651833 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_1_10 : literalP (0, 1) (5, 0) = (-1774559 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_1_11 : literalP (0, 1) (5, 1) = (17781659 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_1_12 : literalP (0, 1) (6, 0) = (1107293 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_1_13 : literalP (0, 1) (6, 1) = (-6111159 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_1_14 : literalP (0, 1) (7, 0) = (9579093 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_1_15 : literalP (0, 1) (7, 1) = (745663 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_1_16 : literalP (0, 1) (8, 0) = (-1612477 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_1_17 : literalP (0, 1) (8, 1) = (-4478129 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_2_0 : literalP (1, 0) (0, 0) = (-628391041 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_2_1 : literalP (1, 0) (0, 1) = (-51599758407 / 800000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_2_2 : literalP (1, 0) (1, 0) = (1202424063 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_2_3 : literalP (1, 0) (1, 1) = (-677042653809 / 4000000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_2_4 : literalP (1, 0) (2, 0) = (-20134549 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_2_5 : literalP (1, 0) (2, 1) = (-330919747 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_2_6 : literalP (1, 0) (3, 0) = (-948225799 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_2_7 : literalP (1, 0) (3, 1) = (41121351277 / 1000000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_2_8 : literalP (1, 0) (4, 0) = (74397693 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_2_9 : literalP (1, 0) (4, 1) = (11732253 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_2_10 : literalP (1, 0) (5, 0) = (10332043 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_2_11 : literalP (1, 0) (5, 1) = (-168428939 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_2_12 : literalP (1, 0) (6, 0) = (-300759 / 125000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_2_13 : literalP (1, 0) (6, 1) = (27980893 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_2_14 : literalP (1, 0) (7, 0) = (13866017 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_2_15 : literalP (1, 0) (7, 1) = (-16020851 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_2_16 : literalP (1, 0) (8, 0) = (-631519 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_2_17 : literalP (1, 0) (8, 1) = (7259151 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_3_0 : literalP (1, 1) (0, 0) = (29649742669 / 250000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_3_1 : literalP (1, 1) (0, 1) = (-34613123 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_3_2 : literalP (1, 1) (1, 0) = (-677042653809 / 4000000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_3_3 : literalP (1, 1) (1, 1) = (10387417667 / 800000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_3_4 : literalP (1, 1) (2, 0) = (32779869 / 625000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_3_5 : literalP (1, 1) (2, 1) = (-30138373 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_3_6 : literalP (1, 1) (3, 0) = (-48354603 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_3_7 : literalP (1, 1) (3, 1) = (-38898883 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_3_8 : literalP (1, 1) (4, 0) = (18919260781 / 800000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_3_9 : literalP (1, 1) (4, 1) = (18789953 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_3_10 : literalP (1, 1) (5, 0) = (190231 / 78125000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_3_11 : literalP (1, 1) (5, 1) = (-9594713 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_3_12 : literalP (1, 1) (6, 0) = (-1841481 / 500000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_3_13 : literalP (1, 1) (6, 1) = (34141273 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_3_14 : literalP (1, 1) (7, 0) = (156171 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_3_15 : literalP (1, 1) (7, 1) = (-2978719 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_3_16 : literalP (1, 1) (8, 0) = (-723353 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_3_17 : literalP (1, 1) (8, 1) = (-174103 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_4_0 : literalP (2, 0) (0, 0) = (-552360071 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_4_1 : literalP (2, 0) (0, 1) = (40860889 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_4_2 : literalP (2, 0) (1, 0) = (-20134549 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_4_3 : literalP (2, 0) (1, 1) = (32779869 / 625000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_4_4 : literalP (2, 0) (2, 0) = (2154843063 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_4_5 : literalP (2, 0) (2, 1) = (-51362571259 / 800000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_4_6 : literalP (2, 0) (3, 0) = (-102597199 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_4_7 : literalP (2, 0) (3, 1) = (-93233353 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_4_8 : literalP (2, 0) (4, 0) = (-102543993 / 1250000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_4_9 : literalP (2, 0) (4, 1) = (9796951 / 250000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_4_10 : literalP (2, 0) (5, 0) = (14450971 / 500000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_4_11 : literalP (2, 0) (5, 1) = (15992849 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_4_12 : literalP (2, 0) (6, 0) = (13703573 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_4_13 : literalP (2, 0) (6, 1) = (-25599987 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_4_14 : literalP (2, 0) (7, 0) = (-20883431 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_4_15 : literalP (2, 0) (7, 1) = (7231509 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_4_16 : literalP (2, 0) (8, 0) = (9896111 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_4_17 : literalP (2, 0) (8, 1) = (394973 / 625000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_5_0 : literalP (2, 1) (0, 0) = (19671739871 / 200000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_5_1 : literalP (2, 1) (0, 1) = (-1111576001 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_5_2 : literalP (2, 1) (1, 0) = (-330919747 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_5_3 : literalP (2, 1) (1, 1) = (-30138373 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_5_4 : literalP (2, 1) (2, 0) = (-51362571259 / 800000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_5_5 : literalP (2, 1) (2, 1) = (238983692003 / 2000000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_5_6 : literalP (2, 1) (3, 0) = (541539 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_5_7 : literalP (2, 1) (3, 1) = (-85377977 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_5_8 : literalP (2, 1) (4, 0) = (-195045633 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_5_9 : literalP (2, 1) (4, 1) = (-8397249 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_5_10 : literalP (2, 1) (5, 0) = (2996751411 / 160000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_5_11 : literalP (2, 1) (5, 1) = (1414543 / 1250000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_5_12 : literalP (2, 1) (6, 0) = (26381303 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_5_13 : literalP (2, 1) (6, 1) = (-25604807 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_5_14 : literalP (2, 1) (7, 0) = (-8202753 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_5_15 : literalP (2, 1) (7, 1) = (12964363 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_5_16 : literalP (2, 1) (8, 0) = (1377117 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_5_17 : literalP (2, 1) (8, 1) = (-5174313 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_6_0 : literalP (3, 0) (0, 0) = (202901393 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_6_1 : literalP (3, 0) (0, 1) = (33465772407 / 800000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_6_2 : literalP (3, 0) (1, 0) = (-948225799 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_6_3 : literalP (3, 0) (1, 1) = (-48354603 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_6_4 : literalP (3, 0) (2, 0) = (-102597199 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_6_5 : literalP (3, 0) (2, 1) = (541539 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_6_6 : literalP (3, 0) (3, 0) = (382082687 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_6_7 : literalP (3, 0) (3, 1) = (6174493 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_6_8 : literalP (3, 0) (4, 0) = (-221055757 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_6_9 : literalP (3, 0) (4, 1) = (-59582163 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_6_10 : literalP (3, 0) (5, 0) = (-676278039 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_6_11 : literalP (3, 0) (5, 1) = (158323341 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_6_12 : literalP (3, 0) (6, 0) = (210934073 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_6_13 : literalP (3, 0) (6, 1) = (-2203431 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_6_14 : literalP (3, 0) (7, 0) = (98234413 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_6_15 : literalP (3, 0) (7, 1) = (-95903187 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_6_16 : literalP (3, 0) (8, 0) = (-143073 / 31250000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_6_17 : literalP (3, 0) (8, 1) = (12417573 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_7_0 : literalP (3, 1) (0, 0) = (12012619 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_7_1 : literalP (3, 1) (0, 1) = (1895001 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_7_2 : literalP (3, 1) (1, 0) = (41121351277 / 1000000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_7_3 : literalP (3, 1) (1, 1) = (-38898883 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_7_4 : literalP (3, 1) (2, 0) = (-93233353 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_7_5 : literalP (3, 1) (2, 1) = (-85377977 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_7_6 : literalP (3, 1) (3, 0) = (6174493 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_7_7 : literalP (3, 1) (3, 1) = (74915844753 / 2000000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_7_8 : literalP (3, 1) (4, 0) = (-45503541 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_7_9 : literalP (3, 1) (4, 1) = (-80004919 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_7_10 : literalP (3, 1) (5, 0) = (-161504991 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_7_11 : literalP (3, 1) (5, 1) = (-2886061 / 1000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_7_12 : literalP (3, 1) (6, 0) = (12209874729 / 1000000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_7_13 : literalP (3, 1) (6, 1) = (424399 / 1000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_7_14 : literalP (3, 1) (7, 0) = (2378702147 / 500000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_7_15 : literalP (3, 1) (7, 1) = (-16278621 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_7_16 : literalP (3, 1) (8, 0) = (-6326491 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_7_17 : literalP (3, 1) (8, 1) = (13078841 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_8_0 : literalP (4, 0) (0, 0) = (3747053 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_8_1 : literalP (4, 0) (0, 1) = (6446739 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_8_2 : literalP (4, 0) (1, 0) = (74397693 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_8_3 : literalP (4, 0) (1, 1) = (18919260781 / 800000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_8_4 : literalP (4, 0) (2, 0) = (-102543993 / 1250000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_8_5 : literalP (4, 0) (2, 1) = (-195045633 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_8_6 : literalP (4, 0) (3, 0) = (-221055757 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_8_7 : literalP (4, 0) (3, 1) = (-45503541 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_8_8 : literalP (4, 0) (4, 0) = (46078259 / 312500000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_8_9 : literalP (4, 0) (4, 1) = (712423 / 250000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_8_10 : literalP (4, 0) (5, 0) = (-232618639 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_8_11 : literalP (4, 0) (5, 1) = (-218224957 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_8_12 : literalP (4, 0) (6, 0) = (-429906273 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_8_13 : literalP (4, 0) (6, 1) = (65389217 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_8_14 : literalP (4, 0) (7, 0) = (1178591 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_8_15 : literalP (4, 0) (7, 1) = (-4551949 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_8_16 : literalP (4, 0) (8, 0) = (61150223 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_8_17 : literalP (4, 0) (8, 1) = (-48240463 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_9_0 : literalP (4, 1) (0, 0) = (-71263753 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_9_1 : literalP (4, 1) (0, 1) = (-72651833 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_9_2 : literalP (4, 1) (1, 0) = (11732253 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_9_3 : literalP (4, 1) (1, 1) = (18789953 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_9_4 : literalP (4, 1) (2, 0) = (9796951 / 250000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_9_5 : literalP (4, 1) (2, 1) = (-8397249 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_9_6 : literalP (4, 1) (3, 0) = (-59582163 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_9_7 : literalP (4, 1) (3, 1) = (-80004919 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_9_8 : literalP (4, 1) (4, 0) = (712423 / 250000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_9_9 : literalP (4, 1) (4, 1) = (2633069497 / 125000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_9_10 : literalP (4, 1) (5, 0) = (428701 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_9_11 : literalP (4, 1) (5, 1) = (-54941221 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_9_12 : literalP (4, 1) (6, 0) = (-82287029 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_9_13 : literalP (4, 1) (6, 1) = (-22009653 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_9_14 : literalP (4, 1) (7, 0) = (741347 / 500000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_9_15 : literalP (4, 1) (7, 1) = (-131607 / 1000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_9_16 : literalP (4, 1) (8, 0) = (40165737 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_9_17 : literalP (4, 1) (8, 1) = (1275477 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_10_0 : literalP (5, 0) (0, 0) = (-1486621 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_10_1 : literalP (5, 0) (0, 1) = (-1774559 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_10_2 : literalP (5, 0) (1, 0) = (10332043 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_10_3 : literalP (5, 0) (1, 1) = (190231 / 78125000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_10_4 : literalP (5, 0) (2, 0) = (14450971 / 500000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_10_5 : literalP (5, 0) (2, 1) = (2996751411 / 160000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_10_6 : literalP (5, 0) (3, 0) = (-676278039 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_10_7 : literalP (5, 0) (3, 1) = (-161504991 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_10_8 : literalP (5, 0) (4, 0) = (-232618639 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_10_9 : literalP (5, 0) (4, 1) = (428701 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_10_10 : literalP (5, 0) (5, 0) = (972938617 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_10_11 : literalP (5, 0) (5, 1) = (2628739 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_10_12 : literalP (5, 0) (6, 0) = (-268567769 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_10_13 : literalP (5, 0) (6, 1) = (-73523157 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_10_14 : literalP (5, 0) (7, 0) = (-94127187 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_10_15 : literalP (5, 0) (7, 1) = (48651053 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_10_16 : literalP (5, 0) (8, 0) = (-2426147 / 1000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_10_17 : literalP (5, 0) (8, 1) = (-51970903 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_11_0 : literalP (5, 1) (0, 0) = (27842473 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_11_1 : literalP (5, 1) (0, 1) = (17781659 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_11_2 : literalP (5, 1) (1, 0) = (-168428939 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_11_3 : literalP (5, 1) (1, 1) = (-9594713 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_11_4 : literalP (5, 1) (2, 0) = (15992849 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_11_5 : literalP (5, 1) (2, 1) = (1414543 / 1250000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_11_6 : literalP (5, 1) (3, 0) = (158323341 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_11_7 : literalP (5, 1) (3, 1) = (-2886061 / 1000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_11_8 : literalP (5, 1) (4, 0) = (-218224957 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_11_9 : literalP (5, 1) (4, 1) = (-54941221 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_11_10 : literalP (5, 1) (5, 0) = (2628739 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_11_11 : literalP (5, 1) (5, 1) = (401676349 / 25000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_11_12 : literalP (5, 1) (6, 0) = (-543153 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_11_13 : literalP (5, 1) (6, 1) = (-3470413 / 625000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_11_14 : literalP (5, 1) (7, 0) = (-6780597 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_11_15 : literalP (5, 1) (7, 1) = (-3253961 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_11_16 : literalP (5, 1) (8, 0) = (365089 / 312500000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_11_17 : literalP (5, 1) (8, 1) = (3757497 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_12_0 : literalP (6, 0) (0, 0) = (22248179 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_12_1 : literalP (6, 0) (0, 1) = (1107293 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_12_2 : literalP (6, 0) (1, 0) = (-300759 / 125000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_12_3 : literalP (6, 0) (1, 1) = (-1841481 / 500000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_12_4 : literalP (6, 0) (2, 0) = (13703573 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_12_5 : literalP (6, 0) (2, 1) = (26381303 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_12_6 : literalP (6, 0) (3, 0) = (210934073 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_12_7 : literalP (6, 0) (3, 1) = (12209874729 / 1000000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_12_8 : literalP (6, 0) (4, 0) = (-429906273 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_12_9 : literalP (6, 0) (4, 1) = (-82287029 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_12_10 : literalP (6, 0) (5, 0) = (-268567769 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_12_11 : literalP (6, 0) (5, 1) = (-543153 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_12_12 : literalP (6, 0) (6, 0) = (134958387 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_12_13 : literalP (6, 0) (6, 1) = (28587251 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_12_14 : literalP (6, 0) (7, 0) = (-18431779 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_12_15 : literalP (6, 0) (7, 1) = (-47815269 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_12_16 : literalP (6, 0) (8, 0) = (-16427069 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_12_17 : literalP (6, 0) (8, 1) = (67386349 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_13_0 : literalP (6, 1) (0, 0) = (-4226673 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_13_1 : literalP (6, 1) (0, 1) = (-6111159 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_13_2 : literalP (6, 1) (1, 0) = (27980893 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_13_3 : literalP (6, 1) (1, 1) = (34141273 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_13_4 : literalP (6, 1) (2, 0) = (-25599987 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_13_5 : literalP (6, 1) (2, 1) = (-25604807 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_13_6 : literalP (6, 1) (3, 0) = (-2203431 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_13_7 : literalP (6, 1) (3, 1) = (424399 / 1000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_13_8 : literalP (6, 1) (4, 0) = (65389217 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_13_9 : literalP (6, 1) (4, 1) = (-22009653 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_13_10 : literalP (6, 1) (5, 0) = (-73523157 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_13_11 : literalP (6, 1) (5, 1) = (-3470413 / 625000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_13_12 : literalP (6, 1) (6, 0) = (28587251 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_13_13 : literalP (6, 1) (6, 1) = (42401832641 / 4000000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_13_14 : literalP (6, 1) (7, 0) = (-10809193 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_13_15 : literalP (6, 1) (7, 1) = (-7553901 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_13_16 : literalP (6, 1) (8, 0) = (-6729343 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_13_17 : literalP (6, 1) (8, 1) = (-400891 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_14_0 : literalP (7, 0) (0, 0) = (1705631 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_14_1 : literalP (7, 0) (0, 1) = (9579093 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_14_2 : literalP (7, 0) (1, 0) = (13866017 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_14_3 : literalP (7, 0) (1, 1) = (156171 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_14_4 : literalP (7, 0) (2, 0) = (-20883431 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_14_5 : literalP (7, 0) (2, 1) = (-8202753 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_14_6 : literalP (7, 0) (3, 0) = (98234413 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_14_7 : literalP (7, 0) (3, 1) = (2378702147 / 500000000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_14_8 : literalP (7, 0) (4, 0) = (1178591 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_14_9 : literalP (7, 0) (4, 1) = (741347 / 500000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_14_10 : literalP (7, 0) (5, 0) = (-94127187 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_14_11 : literalP (7, 0) (5, 1) = (-6780597 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_14_12 : literalP (7, 0) (6, 0) = (-18431779 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_14_13 : literalP (7, 0) (6, 1) = (-10809193 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_14_14 : literalP (7, 0) (7, 0) = (4442683 / 625000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_14_15 : literalP (7, 0) (7, 1) = (-2370357 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_14_16 : literalP (7, 0) (8, 0) = (2073847 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_14_17 : literalP (7, 0) (8, 1) = (-4896641 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_15_0 : literalP (7, 1) (0, 0) = (3385001 / 1250000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_15_1 : literalP (7, 1) (0, 1) = (745663 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_15_2 : literalP (7, 1) (1, 0) = (-16020851 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_15_3 : literalP (7, 1) (1, 1) = (-2978719 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_15_4 : literalP (7, 1) (2, 0) = (7231509 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_15_5 : literalP (7, 1) (2, 1) = (12964363 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_15_6 : literalP (7, 1) (3, 0) = (-95903187 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_15_7 : literalP (7, 1) (3, 1) = (-16278621 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_15_8 : literalP (7, 1) (4, 0) = (-4551949 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_15_9 : literalP (7, 1) (4, 1) = (-131607 / 1000000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_15_10 : literalP (7, 1) (5, 0) = (48651053 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_15_11 : literalP (7, 1) (5, 1) = (-3253961 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_15_12 : literalP (7, 1) (6, 0) = (-47815269 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_15_13 : literalP (7, 1) (6, 1) = (-7553901 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_15_14 : literalP (7, 1) (7, 0) = (-2370357 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_15_15 : literalP (7, 1) (7, 1) = (16276218981 / 2000000000000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_15_16 : literalP (7, 1) (8, 0) = (-228993 / 312500000) := rfl

/-- Exact entry of the full storage matrix at row `(7, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_15_17 : literalP (7, 1) (8, 1) = (-2665619 / 1000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_16_0 : literalP (8, 0) (0, 0) = (-17742321 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_16_1 : literalP (8, 0) (0, 1) = (-1612477 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_16_2 : literalP (8, 0) (1, 0) = (-631519 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_16_3 : literalP (8, 0) (1, 1) = (-723353 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_16_4 : literalP (8, 0) (2, 0) = (9896111 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_16_5 : literalP (8, 0) (2, 1) = (1377117 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_16_6 : literalP (8, 0) (3, 0) = (-143073 / 31250000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_16_7 : literalP (8, 0) (3, 1) = (-6326491 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_16_8 : literalP (8, 0) (4, 0) = (61150223 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_16_9 : literalP (8, 0) (4, 1) = (40165737 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_16_10 : literalP (8, 0) (5, 0) = (-2426147 / 1000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_16_11 : literalP (8, 0) (5, 1) = (365089 / 312500000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_16_12 : literalP (8, 0) (6, 0) = (-16427069 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_16_13 : literalP (8, 0) (6, 1) = (-6729343 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_16_14 : literalP (8, 0) (7, 0) = (2073847 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_16_15 : literalP (8, 0) (7, 1) = (-228993 / 312500000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 0)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_16_16 : literalP (8, 0) (8, 0) = (26761203 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 0)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_16_17 : literalP (8, 0) (8, 1) = (-3344679 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_17_0 : literalP (8, 1) (0, 0) = (3634641 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_17_1 : literalP (8, 1) (0, 1) = (-4478129 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_17_2 : literalP (8, 1) (1, 0) = (7259151 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_17_3 : literalP (8, 1) (1, 1) = (-174103 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_17_4 : literalP (8, 1) (2, 0) = (394973 / 625000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_17_5 : literalP (8, 1) (2, 1) = (-5174313 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_17_6 : literalP (8, 1) (3, 0) = (12417573 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_17_7 : literalP (8, 1) (3, 1) = (13078841 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_17_8 : literalP (8, 1) (4, 0) = (-48240463 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_17_9 : literalP (8, 1) (4, 1) = (1275477 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_17_10 : literalP (8, 1) (5, 0) = (-51970903 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_17_11 : literalP (8, 1) (5, 1) = (3757497 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_17_12 : literalP (8, 1) (6, 0) = (67386349 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_17_13 : literalP (8, 1) (6, 1) = (-400891 / 10000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalP_17_14 : literalP (8, 1) (7, 0) = (-4896641 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalP_17_15 : literalP (8, 1) (7, 1) = (-2665619 / 1000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 1)` and column `(8, 0)`. -/
@[simp] theorem lookup_literalP_17_16 : literalP (8, 1) (8, 0) = (-3344679 / 5000000000) := rfl

/-- Exact entry of the full storage matrix at row `(8, 1)` and column `(8, 1)`. -/
@[simp] theorem lookup_literalP_17_17 : literalP (8, 1) (8, 1) = (1615078657 / 500000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(none, none)`. -/
@[simp] theorem lookup_literalMuF_0_0 : literalMu .F none none = 0 := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(none, some 0)`. -/
@[simp] theorem lookup_literalMuF_0_1 : literalMu .F none (some 0) = (5887181 / 2000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(none, some 1)`. -/
@[simp] theorem lookup_literalMuF_0_2 : literalMu .F none (some 1) = (41790871 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(none, some 2)`. -/
@[simp] theorem lookup_literalMuF_0_3 : literalMu .F none (some 2) = (19345827 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(none, some 3)`. -/
@[simp] theorem lookup_literalMuF_0_4 : literalMu .F none (some 3) = (6158333 / 5000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(none, some 4)`. -/
@[simp] theorem lookup_literalMuF_0_5 : literalMu .F none (some 4) = (1432661 / 2000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(none, some 5)`. -/
@[simp] theorem lookup_literalMuF_0_6 : literalMu .F none (some 5) = (1632471 / 5000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(none, some 6)`. -/
@[simp] theorem lookup_literalMuF_0_7 : literalMu .F none (some 6) = (54661 / 200000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(none, some 7)`. -/
@[simp] theorem lookup_literalMuF_0_8 : literalMu .F none (some 7) = (289553 / 1250000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 0, none)`. -/
@[simp] theorem lookup_literalMuF_1_0 : literalMu .F (some 0) none = (9518041 / 2000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 0, some 0)`. -/
@[simp] theorem lookup_literalMuF_1_1 : literalMu .F (some 0) (some 0) = 0 := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 0, some 1)`. -/
@[simp] theorem lookup_literalMuF_1_2 : literalMu .F (some 0) (some 1) = (129253159 / 5000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 0, some 2)`. -/
@[simp] theorem lookup_literalMuF_1_3 : literalMu .F (some 0) (some 2) = (2828467 / 1000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 0, some 3)`. -/
@[simp] theorem lookup_literalMuF_1_4 : literalMu .F (some 0) (some 3) = (4141407 / 5000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 0, some 4)`. -/
@[simp] theorem lookup_literalMuF_1_5 : literalMu .F (some 0) (some 4) = (7346803 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 0, some 5)`. -/
@[simp] theorem lookup_literalMuF_1_6 : literalMu .F (some 0) (some 5) = (1115573 / 5000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 0, some 6)`. -/
@[simp] theorem lookup_literalMuF_1_7 : literalMu .F (some 0) (some 6) = (2316783 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 0, some 7)`. -/
@[simp] theorem lookup_literalMuF_1_8 : literalMu .F (some 0) (some 7) = (131929 / 1000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 1, none)`. -/
@[simp] theorem lookup_literalMuF_2_0 : literalMu .F (some 1) none = (39249907 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 1, some 0)`. -/
@[simp] theorem lookup_literalMuF_2_1 : literalMu .F (some 1) (some 0) = (91679689 / 5000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 1, some 1)`. -/
@[simp] theorem lookup_literalMuF_2_2 : literalMu .F (some 1) (some 1) = 0 := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 1, some 2)`. -/
@[simp] theorem lookup_literalMuF_2_3 : literalMu .F (some 1) (some 2) = (18585797 / 1000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 1, some 3)`. -/
@[simp] theorem lookup_literalMuF_2_4 : literalMu .F (some 1) (some 3) = (20740597 / 5000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 1, some 4)`. -/
@[simp] theorem lookup_literalMuF_2_5 : literalMu .F (some 1) (some 4) = (8741093 / 5000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 1, some 5)`. -/
@[simp] theorem lookup_literalMuF_2_6 : literalMu .F (some 1) (some 5) = (3474509 / 5000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 1, some 6)`. -/
@[simp] theorem lookup_literalMuF_2_7 : literalMu .F (some 1) (some 6) = (3054029 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 1, some 7)`. -/
@[simp] theorem lookup_literalMuF_2_8 : literalMu .F (some 1) (some 7) = (2567171 / 5000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 2, none)`. -/
@[simp] theorem lookup_literalMuF_3_0 : literalMu .F (some 2) none = (5764587 / 5000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 2, some 0)`. -/
@[simp] theorem lookup_literalMuF_3_1 : literalMu .F (some 2) (some 0) = (12434501 / 1250000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 2, some 1)`. -/
@[simp] theorem lookup_literalMuF_3_2 : literalMu .F (some 2) (some 1) = (10856753 / 5000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 2, some 2)`. -/
@[simp] theorem lookup_literalMuF_3_3 : literalMu .F (some 2) (some 2) = 0 := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 2, some 3)`. -/
@[simp] theorem lookup_literalMuF_3_4 : literalMu .F (some 2) (some 3) = (5433509 / 2500000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 2, some 4)`. -/
@[simp] theorem lookup_literalMuF_3_5 : literalMu .F (some 2) (some 4) = (13425579 / 5000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 2, some 5)`. -/
@[simp] theorem lookup_literalMuF_3_6 : literalMu .F (some 2) (some 5) = (2204451 / 5000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 2, some 6)`. -/
@[simp] theorem lookup_literalMuF_3_7 : literalMu .F (some 2) (some 6) = (1296571 / 5000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 2, some 7)`. -/
@[simp] theorem lookup_literalMuF_3_8 : literalMu .F (some 2) (some 7) = (854577 / 5000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 3, none)`. -/
@[simp] theorem lookup_literalMuF_4_0 : literalMu .F (some 3) none = (560599 / 625000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 3, some 0)`. -/
@[simp] theorem lookup_literalMuF_4_1 : literalMu .F (some 3) (some 0) = (19957831 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 3, some 1)`. -/
@[simp] theorem lookup_literalMuF_4_2 : literalMu .F (some 3) (some 1) = (135010903 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 3, some 2)`. -/
@[simp] theorem lookup_literalMuF_4_3 : literalMu .F (some 3) (some 2) = (13477 / 39062500) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 3, some 3)`. -/
@[simp] theorem lookup_literalMuF_4_4 : literalMu .F (some 3) (some 3) = 0 := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 3, some 4)`. -/
@[simp] theorem lookup_literalMuF_4_5 : literalMu .F (some 3) (some 4) = (3702403 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 3, some 5)`. -/
@[simp] theorem lookup_literalMuF_4_6 : literalMu .F (some 3) (some 5) = (13508803 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 3, some 6)`. -/
@[simp] theorem lookup_literalMuF_4_7 : literalMu .F (some 3) (some 6) = (3649259 / 5000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 3, some 7)`. -/
@[simp] theorem lookup_literalMuF_4_8 : literalMu .F (some 3) (some 7) = (144847 / 625000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 4, none)`. -/
@[simp] theorem lookup_literalMuF_5_0 : literalMu .F (some 4) none = (1656601 / 5000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 4, some 0)`. -/
@[simp] theorem lookup_literalMuF_5_1 : literalMu .F (some 4) (some 0) = (11886793 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 4, some 1)`. -/
@[simp] theorem lookup_literalMuF_5_2 : literalMu .F (some 4) (some 1) = (610291 / 1000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 4, some 2)`. -/
@[simp] theorem lookup_literalMuF_5_3 : literalMu .F (some 4) (some 2) = (1307481 / 1000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 4, some 3)`. -/
@[simp] theorem lookup_literalMuF_5_4 : literalMu .F (some 4) (some 3) = (1600753 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 4, some 4)`. -/
@[simp] theorem lookup_literalMuF_5_5 : literalMu .F (some 4) (some 4) = 0 := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 4, some 5)`. -/
@[simp] theorem lookup_literalMuF_5_6 : literalMu .F (some 4) (some 5) = (1555613 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 4, some 6)`. -/
@[simp] theorem lookup_literalMuF_5_7 : literalMu .F (some 4) (some 6) = (10993327 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 4, some 7)`. -/
@[simp] theorem lookup_literalMuF_5_8 : literalMu .F (some 4) (some 7) = (264467 / 1250000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 5, none)`. -/
@[simp] theorem lookup_literalMuF_6_0 : literalMu .F (some 5) none = (2806457 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 5, some 0)`. -/
@[simp] theorem lookup_literalMuF_6_1 : literalMu .F (some 5) (some 0) = (2241679 / 2500000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 5, some 1)`. -/
@[simp] theorem lookup_literalMuF_6_2 : literalMu .F (some 5) (some 1) = (3324497 / 2000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 5, some 2)`. -/
@[simp] theorem lookup_literalMuF_6_3 : literalMu .F (some 5) (some 2) = (737859 / 5000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 5, some 3)`. -/
@[simp] theorem lookup_literalMuF_6_4 : literalMu .F (some 5) (some 3) = (315297 / 312500000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 5, some 4)`. -/
@[simp] theorem lookup_literalMuF_6_5 : literalMu .F (some 5) (some 4) = (709911 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 5, some 5)`. -/
@[simp] theorem lookup_literalMuF_6_6 : literalMu .F (some 5) (some 5) = 0 := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 5, some 6)`. -/
@[simp] theorem lookup_literalMuF_6_7 : literalMu .F (some 5) (some 6) = (182893 / 2000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 5, some 7)`. -/
@[simp] theorem lookup_literalMuF_6_8 : literalMu .F (some 5) (some 7) = (3012491 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 6, none)`. -/
@[simp] theorem lookup_literalMuF_7_0 : literalMu .F (some 6) none = (462421 / 2000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 6, some 0)`. -/
@[simp] theorem lookup_literalMuF_7_1 : literalMu .F (some 6) (some 0) = (1347541 / 5000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 6, some 1)`. -/
@[simp] theorem lookup_literalMuF_7_2 : literalMu .F (some 6) (some 1) = (59487 / 200000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 6, some 2)`. -/
@[simp] theorem lookup_literalMuF_7_3 : literalMu .F (some 6) (some 2) = (2636849 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 6, some 3)`. -/
@[simp] theorem lookup_literalMuF_7_4 : literalMu .F (some 6) (some 3) = (73127 / 1000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 6, some 4)`. -/
@[simp] theorem lookup_literalMuF_7_5 : literalMu .F (some 6) (some 4) = (814919 / 2000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 6, some 5)`. -/
@[simp] theorem lookup_literalMuF_7_6 : literalMu .F (some 6) (some 5) = (393903 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 6, some 6)`. -/
@[simp] theorem lookup_literalMuF_7_7 : literalMu .F (some 6) (some 6) = 0 := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 6, some 7)`. -/
@[simp] theorem lookup_literalMuF_7_8 : literalMu .F (some 6) (some 7) = (426857 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 7, none)`. -/
@[simp] theorem lookup_literalMuF_8_0 : literalMu .F (some 7) none = (1654639 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 7, some 0)`. -/
@[simp] theorem lookup_literalMuF_8_1 : literalMu .F (some 7) (some 0) = (1287883 / 5000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 7, some 1)`. -/
@[simp] theorem lookup_literalMuF_8_2 : literalMu .F (some 7) (some 1) = (580519 / 2500000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 7, some 2)`. -/
@[simp] theorem lookup_literalMuF_8_3 : literalMu .F (some 7) (some 2) = (1279041 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 7, some 3)`. -/
@[simp] theorem lookup_literalMuF_8_4 : literalMu .F (some 7) (some 3) = (267851 / 1250000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 7, some 4)`. -/
@[simp] theorem lookup_literalMuF_8_5 : literalMu .F (some 7) (some 4) = (42417 / 1000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 7, some 5)`. -/
@[simp] theorem lookup_literalMuF_8_6 : literalMu .F (some 7) (some 5) = (3569687 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 7, some 6)`. -/
@[simp] theorem lookup_literalMuF_8_7 : literalMu .F (some 7) (some 6) = (295731 / 10000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 7, some 7)`. -/
@[simp] theorem lookup_literalMuF_8_8 : literalMu .F (some 7) (some 7) = 0 := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(none, none)`. -/
@[simp] theorem lookup_literalMuJ_0_0 : literalMu .J none none = 0 := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(none, some 0)`. -/
@[simp] theorem lookup_literalMuJ_0_1 : literalMu .J none (some 0) = (72755567 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(none, some 1)`. -/
@[simp] theorem lookup_literalMuJ_0_2 : literalMu .J none (some 1) = (17197383 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(none, some 2)`. -/
@[simp] theorem lookup_literalMuJ_0_3 : literalMu .J none (some 2) = (2398513 / 2500000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(none, some 3)`. -/
@[simp] theorem lookup_literalMuJ_0_4 : literalMu .J none (some 3) = (3447331 / 5000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(none, some 4)`. -/
@[simp] theorem lookup_literalMuJ_0_5 : literalMu .J none (some 4) = (330361 / 625000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(none, some 5)`. -/
@[simp] theorem lookup_literalMuJ_0_6 : literalMu .J none (some 5) = (1064477 / 2500000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(none, some 6)`. -/
@[simp] theorem lookup_literalMuJ_0_7 : literalMu .J none (some 6) = (4753 / 16000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(none, some 7)`. -/
@[simp] theorem lookup_literalMuJ_0_8 : literalMu .J none (some 7) = (12227 / 156250000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 0, none)`. -/
@[simp] theorem lookup_literalMuJ_1_0 : literalMu .J (some 0) none = (4326947 / 625000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 0, some 0)`. -/
@[simp] theorem lookup_literalMuJ_1_1 : literalMu .J (some 0) (some 0) = 0 := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 0, some 1)`. -/
@[simp] theorem lookup_literalMuJ_1_2 : literalMu .J (some 0) (some 1) = (11719417 / 1250000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 0, some 2)`. -/
@[simp] theorem lookup_literalMuJ_1_3 : literalMu .J (some 0) (some 2) = (1097327 / 250000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 0, some 3)`. -/
@[simp] theorem lookup_literalMuJ_1_4 : literalMu .J (some 0) (some 3) = (18645401 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 0, some 4)`. -/
@[simp] theorem lookup_literalMuJ_1_5 : literalMu .J (some 0) (some 4) = (9381941 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 0, some 5)`. -/
@[simp] theorem lookup_literalMuJ_1_6 : literalMu .J (some 0) (some 5) = (6851531 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 0, some 6)`. -/
@[simp] theorem lookup_literalMuJ_1_7 : literalMu .J (some 0) (some 6) = (2135293 / 5000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 0, some 7)`. -/
@[simp] theorem lookup_literalMuJ_1_8 : literalMu .J (some 0) (some 7) = (889883 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 1, none)`. -/
@[simp] theorem lookup_literalMuJ_2_0 : literalMu .J (some 1) none = (37033231 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 1, some 0)`. -/
@[simp] theorem lookup_literalMuJ_2_1 : literalMu .J (some 1) (some 0) = (240986331 / 1000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 1, some 1)`. -/
@[simp] theorem lookup_literalMuJ_2_2 : literalMu .J (some 1) (some 1) = 0 := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 1, some 2)`. -/
@[simp] theorem lookup_literalMuJ_2_3 : literalMu .J (some 1) (some 2) = (123753901 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 1, some 3)`. -/
@[simp] theorem lookup_literalMuJ_2_4 : literalMu .J (some 1) (some 3) = (35015491 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 1, some 4)`. -/
@[simp] theorem lookup_literalMuJ_2_5 : literalMu .J (some 1) (some 4) = (13526587 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 1, some 5)`. -/
@[simp] theorem lookup_literalMuJ_2_6 : literalMu .J (some 1) (some 5) = (7809059 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 1, some 6)`. -/
@[simp] theorem lookup_literalMuJ_2_7 : literalMu .J (some 1) (some 6) = (1450597 / 2500000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 1, some 7)`. -/
@[simp] theorem lookup_literalMuJ_2_8 : literalMu .J (some 1) (some 7) = (60037 / 625000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 2, none)`. -/
@[simp] theorem lookup_literalMuJ_3_0 : literalMu .J (some 2) none = (5839469 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 2, some 0)`. -/
@[simp] theorem lookup_literalMuJ_3_1 : literalMu .J (some 2) (some 0) = (14117083 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 2, some 1)`. -/
@[simp] theorem lookup_literalMuJ_3_2 : literalMu .J (some 2) (some 1) = (268571 / 156250000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 2, some 2)`. -/
@[simp] theorem lookup_literalMuJ_3_3 : literalMu .J (some 2) (some 2) = 0 := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 2, some 3)`. -/
@[simp] theorem lookup_literalMuJ_3_4 : literalMu .J (some 2) (some 3) = (61237089 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 2, some 4)`. -/
@[simp] theorem lookup_literalMuJ_3_5 : literalMu .J (some 2) (some 4) = (16323723 / 5000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 2, some 5)`. -/
@[simp] theorem lookup_literalMuJ_3_6 : literalMu .J (some 2) (some 5) = (13344619 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 2, some 6)`. -/
@[simp] theorem lookup_literalMuJ_3_7 : literalMu .J (some 2) (some 6) = (6040881 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 2, some 7)`. -/
@[simp] theorem lookup_literalMuJ_3_8 : literalMu .J (some 2) (some 7) = (68801 / 625000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 3, none)`. -/
@[simp] theorem lookup_literalMuJ_4_0 : literalMu .J (some 3) none = (3399561 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 3, some 0)`. -/
@[simp] theorem lookup_literalMuJ_4_1 : literalMu .J (some 3) (some 0) = (6259387 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 3, some 1)`. -/
@[simp] theorem lookup_literalMuJ_4_2 : literalMu .J (some 3) (some 1) = (1422527 / 2000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 3, some 2)`. -/
@[simp] theorem lookup_literalMuJ_4_3 : literalMu .J (some 3) (some 2) = (636761 / 500000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 3, some 3)`. -/
@[simp] theorem lookup_literalMuJ_4_4 : literalMu .J (some 3) (some 3) = 0 := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 3, some 4)`. -/
@[simp] theorem lookup_literalMuJ_4_5 : literalMu .J (some 3) (some 4) = (27963709 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 3, some 5)`. -/
@[simp] theorem lookup_literalMuJ_4_6 : literalMu .J (some 3) (some 5) = (9205431 / 5000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 3, some 6)`. -/
@[simp] theorem lookup_literalMuJ_4_7 : literalMu .J (some 3) (some 6) = (9999797 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 3, some 7)`. -/
@[simp] theorem lookup_literalMuJ_4_8 : literalMu .J (some 3) (some 7) = (1151709 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 4, none)`. -/
@[simp] theorem lookup_literalMuJ_5_0 : literalMu .J (some 4) none = (759519 / 5000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 4, some 0)`. -/
@[simp] theorem lookup_literalMuJ_5_1 : literalMu .J (some 4) (some 0) = (1157311 / 5000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 4, some 1)`. -/
@[simp] theorem lookup_literalMuJ_5_2 : literalMu .J (some 4) (some 1) = (1275887 / 5000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 4, some 2)`. -/
@[simp] theorem lookup_literalMuJ_5_3 : literalMu .J (some 4) (some 2) = (492869 / 1000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 4, some 3)`. -/
@[simp] theorem lookup_literalMuJ_5_4 : literalMu .J (some 4) (some 3) = (3331729 / 5000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 4, some 4)`. -/
@[simp] theorem lookup_literalMuJ_5_5 : literalMu .J (some 4) (some 4) = 0 := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 4, some 5)`. -/
@[simp] theorem lookup_literalMuJ_5_6 : literalMu .J (some 4) (some 5) = (2320319 / 1250000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 4, some 6)`. -/
@[simp] theorem lookup_literalMuJ_5_7 : literalMu .J (some 4) (some 6) = (6096983 / 5000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 4, some 7)`. -/
@[simp] theorem lookup_literalMuJ_5_8 : literalMu .J (some 4) (some 7) = (1612829 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 5, none)`. -/
@[simp] theorem lookup_literalMuJ_6_0 : literalMu .J (some 5) none = (872253 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 5, some 0)`. -/
@[simp] theorem lookup_literalMuJ_6_1 : literalMu .J (some 5) (some 0) = (317133 / 2500000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 5, some 1)`. -/
@[simp] theorem lookup_literalMuJ_6_2 : literalMu .J (some 5) (some 1) = (326769 / 2500000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 5, some 2)`. -/
@[simp] theorem lookup_literalMuJ_6_3 : literalMu .J (some 5) (some 2) = (69169 / 400000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 5, some 3)`. -/
@[simp] theorem lookup_literalMuJ_6_4 : literalMu .J (some 5) (some 3) = (652497 / 2000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 5, some 4)`. -/
@[simp] theorem lookup_literalMuJ_6_5 : literalMu .J (some 5) (some 4) = (2111977 / 5000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 5, some 5)`. -/
@[simp] theorem lookup_literalMuJ_6_6 : literalMu .J (some 5) (some 5) = 0 := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 5, some 6)`. -/
@[simp] theorem lookup_literalMuJ_6_7 : literalMu .J (some 5) (some 6) = (14604877 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 5, some 7)`. -/
@[simp] theorem lookup_literalMuJ_6_8 : literalMu .J (some 5) (some 7) = (875977 / 5000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 6, none)`. -/
@[simp] theorem lookup_literalMuJ_7_0 : literalMu .J (some 6) none = (587473 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 6, some 0)`. -/
@[simp] theorem lookup_literalMuJ_7_1 : literalMu .J (some 6) (some 0) = (161689 / 2000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 6, some 1)`. -/
@[simp] theorem lookup_literalMuJ_7_2 : literalMu .J (some 6) (some 1) = (835887 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 6, some 2)`. -/
@[simp] theorem lookup_literalMuJ_7_3 : literalMu .J (some 6) (some 2) = (104469 / 1000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 6, some 3)`. -/
@[simp] theorem lookup_literalMuJ_7_4 : literalMu .J (some 6) (some 3) = (668081 / 5000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 6, some 4)`. -/
@[simp] theorem lookup_literalMuJ_7_5 : literalMu .J (some 6) (some 4) = (1556717 / 5000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 6, some 5)`. -/
@[simp] theorem lookup_literalMuJ_7_6 : literalMu .J (some 6) (some 5) = (1902119 / 5000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 6, some 6)`. -/
@[simp] theorem lookup_literalMuJ_7_7 : literalMu .J (some 6) (some 6) = 0 := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 6, some 7)`. -/
@[simp] theorem lookup_literalMuJ_7_8 : literalMu .J (some 6) (some 7) = (1127949 / 5000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 7, none)`. -/
@[simp] theorem lookup_literalMuJ_8_0 : literalMu .J (some 7) none = (314607 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 7, some 0)`. -/
@[simp] theorem lookup_literalMuJ_8_1 : literalMu .J (some 7) (some 0) = (222713 / 5000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 7, some 1)`. -/
@[simp] theorem lookup_literalMuJ_8_2 : literalMu .J (some 7) (some 1) = (448951 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 7, some 2)`. -/
@[simp] theorem lookup_literalMuJ_8_3 : literalMu .J (some 7) (some 2) = (522271 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 7, some 3)`. -/
@[simp] theorem lookup_literalMuJ_8_4 : literalMu .J (some 7) (some 3) = (330813 / 5000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 7, some 4)`. -/
@[simp] theorem lookup_literalMuJ_8_5 : literalMu .J (some 7) (some 4) = (443667 / 5000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 7, some 5)`. -/
@[simp] theorem lookup_literalMuJ_8_6 : literalMu .J (some 7) (some 5) = (2651329 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 7, some 6)`. -/
@[simp] theorem lookup_literalMuJ_8_7 : literalMu .J (some 7) (some 6) = (4573049 / 10000000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 7, some 7)`. -/
@[simp] theorem lookup_literalMuJ_8_8 : literalMu .J (some 7) (some 7) = 0 := rfl

end ADMM.FiniteMemory.Reconstruction.Pilot

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_0_0 : literalQ (0, 0) (0, 0) = (-13693331 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_0_1 : literalQ (0, 0) (0, 1) = (-43259 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_0_2 : literalQ (0, 0) (1, 0) = (13693331 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_0_3 : literalQ (0, 0) (1, 1) = (-57549969 / 500000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_0_4 : literalQ (0, 0) (2, 0) = (21505073 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_0_5 : literalQ (0, 0) (2, 1) = (-108827863 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_0_6 : literalQ (0, 0) (3, 0) = (-1806891 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_0_7 : literalQ (0, 0) (3, 1) = (-24982541 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_0_8 : literalQ (0, 0) (4, 0) = (-85743 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_0_9 : literalQ (0, 0) (4, 1) = (21255567 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_0_10 : literalQ (0, 0) (5, 0) = (146951 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_0_11 : literalQ (0, 0) (5, 1) = (-1514481 / 400000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_0_12 : literalQ (0, 0) (6, 0) = (433859 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_0_13 : literalQ (0, 0) (6, 1) = (7399869 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_0_14 : literalQ (0, 0) (7, 0) = (-113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_0_15 : literalQ (0, 0) (7, 1) = (-1306329 / 400000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_1_0 : literalQ (0, 1) (0, 0) = (-43259 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_1_1 : literalQ (0, 1) (0, 1) = (-13683331 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_1_2 : literalQ (0, 1) (1, 0) = (2217919 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_1_3 : literalQ (0, 1) (1, 1) = (40879993 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_1_4 : literalQ (0, 1) (2, 0) = (-2407533 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_1_5 : literalQ (0, 1) (2, 1) = (21505073 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_1_6 : literalQ (0, 1) (3, 0) = (-1129307 / 25000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_1_7 : literalQ (0, 1) (3, 1) = (-12491257 / 1000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_1_8 : literalQ (0, 1) (4, 0) = (-85743 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_1_9 : literalQ (0, 1) (4, 1) = (21255591 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_1_10 : literalQ (0, 1) (5, 0) = (146951 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_1_11 : literalQ (0, 1) (5, 1) = (-739871 / 250000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_1_12 : literalQ (0, 1) (6, 0) = (433859 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_1_13 : literalQ (0, 1) (6, 1) = (89571 / 12500000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_1_14 : literalQ (0, 1) (7, 0) = (-113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_1_15 : literalQ (0, 1) (7, 1) = (-1244891 / 1000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_2_0 : literalQ (1, 0) (0, 0) = (13693331 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_2_1 : literalQ (1, 0) (0, 1) = (2217919 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_2_2 : literalQ (1, 0) (1, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_2_3 : literalQ (1, 0) (1, 1) = (76881057 / 500000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_2_4 : literalQ (1, 0) (2, 0) = (-2223883 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_2_5 : literalQ (1, 0) (2, 1) = (212684433 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_2_6 : literalQ (1, 0) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_2_7 : literalQ (1, 0) (3, 1) = (2223883 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_2_8 : literalQ (1, 0) (4, 0) = (-1179711 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_2_9 : literalQ (1, 0) (4, 1) = (-1179711 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_2_10 : literalQ (1, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_2_11 : literalQ (1, 0) (5, 1) = (1179711 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_2_12 : literalQ (1, 0) (6, 0) = (-113429 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_2_13 : literalQ (1, 0) (6, 1) = (-113429 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_2_14 : literalQ (1, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_2_15 : literalQ (1, 0) (7, 1) = (113429 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_3_0 : literalQ (1, 1) (0, 0) = (-57549969 / 500000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_3_1 : literalQ (1, 1) (0, 1) = (40879993 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_3_2 : literalQ (1, 1) (1, 0) = (76881057 / 500000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_3_3 : literalQ (1, 1) (1, 1) = (95953317 / 1000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_3_4 : literalQ (1, 1) (2, 0) = (-193408917 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_3_5 : literalQ (1, 1) (2, 1) = (-1040827 / 80000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_3_6 : literalQ (1, 1) (3, 0) = (90344543 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_3_7 : literalQ (1, 1) (3, 1) = (-164047541 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_3_8 : literalQ (1, 1) (4, 0) = (21769947 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_3_9 : literalQ (1, 1) (4, 1) = (-150063 / 250000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_3_10 : literalQ (1, 1) (5, 0) = (-146951 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_3_11 : literalQ (1, 1) (5, 1) = (-14136119 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_3_12 : literalQ (1, 1) (6, 0) = (42423 / 16000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_3_13 : literalQ (1, 1) (6, 1) = (-937979 / 400000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_3_14 : literalQ (1, 1) (7, 0) = (113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_3_15 : literalQ (1, 1) (7, 1) = (-7151683 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_4_0 : literalQ (2, 0) (0, 0) = (21505073 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_4_1 : literalQ (2, 0) (0, 1) = (-2407533 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_4_2 : literalQ (2, 0) (1, 0) = (-2223883 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_4_3 : literalQ (2, 0) (1, 1) = (-193408917 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_4_4 : literalQ (2, 0) (2, 0) = (-5192829 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_4_5 : literalQ (2, 0) (2, 1) = (-4154263 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_4_6 : literalQ (2, 0) (3, 0) = (5192829 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_4_7 : literalQ (2, 0) (3, 1) = (31156981 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_4_8 : literalQ (2, 0) (4, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_4_9 : literalQ (2, 0) (4, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_4_10 : literalQ (2, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_4_11 : literalQ (2, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_4_12 : literalQ (2, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_4_13 : literalQ (2, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_4_14 : literalQ (2, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_4_15 : literalQ (2, 0) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_5_0 : literalQ (2, 1) (0, 0) = (-108827863 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_5_1 : literalQ (2, 1) (0, 1) = (21505073 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_5_2 : literalQ (2, 1) (1, 0) = (212684433 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_5_3 : literalQ (2, 1) (1, 1) = (-1040827 / 80000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_5_4 : literalQ (2, 1) (2, 0) = (-4154263 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_5_5 : literalQ (2, 1) (2, 1) = (-5192829 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_5_6 : literalQ (2, 1) (3, 0) = (5192829 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_5_7 : literalQ (2, 1) (3, 1) = (15578487 / 1000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_5_8 : literalQ (2, 1) (4, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_5_9 : literalQ (2, 1) (4, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_5_10 : literalQ (2, 1) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_5_11 : literalQ (2, 1) (5, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_5_12 : literalQ (2, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_5_13 : literalQ (2, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_5_14 : literalQ (2, 1) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_5_15 : literalQ (2, 1) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_6_0 : literalQ (3, 0) (0, 0) = (-1806891 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_6_1 : literalQ (3, 0) (0, 1) = (-1129307 / 25000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_6_2 : literalQ (3, 0) (1, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_6_3 : literalQ (3, 0) (1, 1) = (90344543 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_6_4 : literalQ (3, 0) (2, 0) = (5192829 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_6_5 : literalQ (3, 0) (2, 1) = (5192829 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_6_6 : literalQ (3, 0) (3, 0) = (-1351203 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_6_7 : literalQ (3, 0) (3, 1) = (-6544031 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_6_8 : literalQ (3, 0) (4, 0) = (1351203 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_6_9 : literalQ (3, 0) (4, 1) = (4053623 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_6_10 : literalQ (3, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_6_11 : literalQ (3, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_6_12 : literalQ (3, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_6_13 : literalQ (3, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_6_14 : literalQ (3, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_6_15 : literalQ (3, 0) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_7_0 : literalQ (3, 1) (0, 0) = (-24982541 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_7_1 : literalQ (3, 1) (0, 1) = (-12491257 / 1000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_7_2 : literalQ (3, 1) (1, 0) = (2223883 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_7_3 : literalQ (3, 1) (1, 1) = (-164047541 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_7_4 : literalQ (3, 1) (2, 0) = (31156981 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_7_5 : literalQ (3, 1) (2, 1) = (15578487 / 1000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_7_6 : literalQ (3, 1) (3, 0) = (-6544031 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_7_7 : literalQ (3, 1) (3, 1) = (7398447 / 125000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_7_8 : literalQ (3, 1) (4, 0) = (1351203 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_7_9 : literalQ (3, 1) (4, 1) = (4053609 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_7_10 : literalQ (3, 1) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_7_11 : literalQ (3, 1) (5, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_7_12 : literalQ (3, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_7_13 : literalQ (3, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_7_14 : literalQ (3, 1) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_7_15 : literalQ (3, 1) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_8_0 : literalQ (4, 0) (0, 0) = (-85743 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_8_1 : literalQ (4, 0) (0, 1) = (-85743 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_8_2 : literalQ (4, 0) (1, 0) = (-1179711 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_8_3 : literalQ (4, 0) (1, 1) = (21769947 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_8_4 : literalQ (4, 0) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_8_5 : literalQ (4, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_8_6 : literalQ (4, 0) (3, 0) = (1351203 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_8_7 : literalQ (4, 0) (3, 1) = (1351203 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_8_8 : literalQ (4, 0) (4, 0) = (-3 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_8_9 : literalQ (4, 0) (4, 1) = (-675607 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_8_10 : literalQ (4, 0) (5, 0) = (3 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_8_11 : literalQ (4, 0) (5, 1) = (1 / 80000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_8_12 : literalQ (4, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_8_13 : literalQ (4, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_8_14 : literalQ (4, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_8_15 : literalQ (4, 0) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_9_0 : literalQ (4, 1) (0, 0) = (21255567 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_9_1 : literalQ (4, 1) (0, 1) = (21255591 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_9_2 : literalQ (4, 1) (1, 0) = (-1179711 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_9_3 : literalQ (4, 1) (1, 1) = (-150063 / 250000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_9_4 : literalQ (4, 1) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_9_5 : literalQ (4, 1) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_9_6 : literalQ (4, 1) (3, 0) = (4053623 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_9_7 : literalQ (4, 1) (3, 1) = (4053609 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_9_8 : literalQ (4, 1) (4, 0) = (-675607 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_9_9 : literalQ (4, 1) (4, 1) = (9458361 / 1000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_9_10 : literalQ (4, 1) (5, 0) = (3 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_9_11 : literalQ (4, 1) (5, 1) = (9 / 1000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_9_12 : literalQ (4, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_9_13 : literalQ (4, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_9_14 : literalQ (4, 1) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_9_15 : literalQ (4, 1) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_10_0 : literalQ (5, 0) (0, 0) = (146951 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_10_1 : literalQ (5, 0) (0, 1) = (146951 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_10_2 : literalQ (5, 0) (1, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_10_3 : literalQ (5, 0) (1, 1) = (-146951 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_10_4 : literalQ (5, 0) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_10_5 : literalQ (5, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_10_6 : literalQ (5, 0) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_10_7 : literalQ (5, 0) (3, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_10_8 : literalQ (5, 0) (4, 0) = (3 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_10_9 : literalQ (5, 0) (4, 1) = (3 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_10_10 : literalQ (5, 0) (5, 0) = (-58781 / 10000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_10_11 : literalQ (5, 0) (5, 1) = (-1010283 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_10_12 : literalQ (5, 0) (6, 0) = (58781 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_10_13 : literalQ (5, 0) (6, 1) = (2920831 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_10_14 : literalQ (5, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_10_15 : literalQ (5, 0) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_11_0 : literalQ (5, 1) (0, 0) = (-1514481 / 400000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_11_1 : literalQ (5, 1) (0, 1) = (-739871 / 250000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_11_2 : literalQ (5, 1) (1, 0) = (1179711 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_11_3 : literalQ (5, 1) (1, 1) = (-14136119 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_11_4 : literalQ (5, 1) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_11_5 : literalQ (5, 1) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_11_6 : literalQ (5, 1) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_11_7 : literalQ (5, 1) (3, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_11_8 : literalQ (5, 1) (4, 0) = (1 / 80000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_11_9 : literalQ (5, 1) (4, 1) = (9 / 1000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_11_10 : literalQ (5, 1) (5, 0) = (-1010283 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_11_11 : literalQ (5, 1) (5, 1) = (-2939029 / 500000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_11_12 : literalQ (5, 1) (6, 0) = (58781 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_11_13 : literalQ (5, 1) (6, 1) = (176343 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_11_14 : literalQ (5, 1) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_11_15 : literalQ (5, 1) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_12_0 : literalQ (6, 0) (0, 0) = (433859 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_12_1 : literalQ (6, 0) (0, 1) = (433859 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_12_2 : literalQ (6, 0) (1, 0) = (-113429 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_12_3 : literalQ (6, 0) (1, 1) = (42423 / 16000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_12_4 : literalQ (6, 0) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_12_5 : literalQ (6, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_12_6 : literalQ (6, 0) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_12_7 : literalQ (6, 0) (3, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_12_8 : literalQ (6, 0) (4, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_12_9 : literalQ (6, 0) (4, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_12_10 : literalQ (6, 0) (5, 0) = (58781 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_12_11 : literalQ (6, 0) (5, 1) = (58781 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_12_12 : literalQ (6, 0) (6, 0) = (-113631 / 25000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_12_13 : literalQ (6, 0) (6, 1) = (-919449 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_12_14 : literalQ (6, 0) (7, 0) = (113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_12_15 : literalQ (6, 0) (7, 1) = (1081087 / 400000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_13_0 : literalQ (6, 1) (0, 0) = (7399869 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_13_1 : literalQ (6, 1) (0, 1) = (89571 / 12500000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_13_2 : literalQ (6, 1) (1, 0) = (-113429 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_13_3 : literalQ (6, 1) (1, 1) = (-937979 / 400000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_13_4 : literalQ (6, 1) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_13_5 : literalQ (6, 1) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_13_6 : literalQ (6, 1) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_13_7 : literalQ (6, 1) (3, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_13_8 : literalQ (6, 1) (4, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_13_9 : literalQ (6, 1) (4, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_13_10 : literalQ (6, 1) (5, 0) = (2920831 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_13_11 : literalQ (6, 1) (5, 1) = (176343 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_13_12 : literalQ (6, 1) (6, 0) = (-919449 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_13_13 : literalQ (6, 1) (6, 1) = (-43057 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_13_14 : literalQ (6, 1) (7, 0) = (113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_13_15 : literalQ (6, 1) (7, 1) = (340893 / 500000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_14_0 : literalQ (7, 0) (0, 0) = (-113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_14_1 : literalQ (7, 0) (0, 1) = (-113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_14_2 : literalQ (7, 0) (1, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_14_3 : literalQ (7, 0) (1, 1) = (113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_14_4 : literalQ (7, 0) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_14_5 : literalQ (7, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_14_6 : literalQ (7, 0) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_14_7 : literalQ (7, 0) (3, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_14_8 : literalQ (7, 0) (4, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_14_9 : literalQ (7, 0) (4, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_14_10 : literalQ (7, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_14_11 : literalQ (7, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_14_12 : literalQ (7, 0) (6, 0) = (113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_14_13 : literalQ (7, 0) (6, 1) = (113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_14_14 : literalQ (7, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_14_15 : literalQ (7, 0) (7, 1) = (-113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_15_0 : literalQ (7, 1) (0, 0) = (-1306329 / 400000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_15_1 : literalQ (7, 1) (0, 1) = (-1244891 / 1000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_15_2 : literalQ (7, 1) (1, 0) = (113429 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_15_3 : literalQ (7, 1) (1, 1) = (-7151683 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_15_4 : literalQ (7, 1) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_15_5 : literalQ (7, 1) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_15_6 : literalQ (7, 1) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_15_7 : literalQ (7, 1) (3, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_15_8 : literalQ (7, 1) (4, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_15_9 : literalQ (7, 1) (4, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_15_10 : literalQ (7, 1) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_15_11 : literalQ (7, 1) (5, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_15_12 : literalQ (7, 1) (6, 0) = (1081087 / 400000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_15_13 : literalQ (7, 1) (6, 1) = (340893 / 500000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_15_14 : literalQ (7, 1) (7, 0) = (-113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_15_15 : literalQ (7, 1) (7, 1) = (795417 / 250000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(0, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_0_0 : literalAction (0, 0) 0 = (-41353 / 10000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(0, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_0_1 : literalAction (0, 0) 1 = (-87472871 / 500000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(0, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_1_0 : literalAction (0, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(0, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_1_1 : literalAction (0, 1) 1 = (-1554021 / 200000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(1, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_2_0 : literalAction (1, 0) 0 = (41353 / 10000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(1, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_2_1 : literalAction (1, 0) 1 = (742298761 / 2000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(1, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_3_0 : literalAction (1, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(1, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_3_1 : literalAction (1, 1) 1 = (1554021 / 200000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(2, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_4_0 : literalAction (2, 0) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(2, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_4_1 : literalAction (2, 0) 1 = (-12313763 / 62500000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(2, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_5_0 : literalAction (2, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(2, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_5_1 : literalAction (2, 1) 1 = (12473869 / 2000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(3, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_6_0 : literalAction (3, 0) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(3, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_6_1 : literalAction (3, 0) 1 = (-11485217 / 1000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(3, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_7_0 : literalAction (3, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(3, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_7_1 : literalAction (3, 1) 1 = (-221527 / 12500000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(4, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_8_0 : literalAction (4, 0) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(4, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_8_1 : literalAction (4, 0) 1 = (10027501 / 1000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(4, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_9_0 : literalAction (4, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(4, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_9_1 : literalAction (4, 1) 1 = (10756359 / 500000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(5, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_10_0 : literalAction (5, 0) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(5, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_10_1 : literalAction (5, 0) 1 = (-7181939 / 2000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(5, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_11_0 : literalAction (5, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(5, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_11_1 : literalAction (5, 1) 1 = (-6009551 / 400000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(6, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_12_0 : literalAction (6, 0) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(6, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_12_1 : literalAction (6, 0) 1 = (1173051 / 200000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(6, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_13_0 : literalAction (6, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(6, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_13_1 : literalAction (6, 1) 1 = (11907327 / 2000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(7, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_14_0 : literalAction (7, 0) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(7, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_14_1 : literalAction (7, 0) 1 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(7, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_15_0 : literalAction (7, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(7, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_15_1 : literalAction (7, 1) 1 = (-1914557 / 2000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(0, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_0_0 : literalPrefix (0, 0) 0 = (41353 / 10000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(0, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_0_1 : literalPrefix (0, 0) 1 = (87472871 / 500000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(0, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_1_0 : literalPrefix (0, 1) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(0, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_1_1 : literalPrefix (0, 1) 1 = (1554021 / 200000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(1, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_2_0 : literalPrefix (1, 0) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(1, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_2_1 : literalPrefix (1, 0) 1 = (-392407277 / 2000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(1, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_3_0 : literalPrefix (1, 1) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(1, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_3_1 : literalPrefix (1, 1) 1 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(2, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_4_0 : literalPrefix (2, 0) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(2, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_4_1 : literalPrefix (2, 0) 1 = (1633139 / 2000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(2, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_5_0 : literalPrefix (2, 1) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(2, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_5_1 : literalPrefix (2, 1) 1 = (-12473869 / 2000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(3, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_6_0 : literalPrefix (3, 0) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(3, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_6_1 : literalPrefix (3, 0) 1 = (24603573 / 2000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(3, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_7_0 : literalPrefix (3, 1) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(3, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_7_1 : literalPrefix (3, 1) 1 = (22970451 / 2000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(4, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_8_0 : literalPrefix (4, 0) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(4, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_8_1 : literalPrefix (4, 0) 1 = (4548571 / 2000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(4, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_9_0 : literalPrefix (4, 1) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(4, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_9_1 : literalPrefix (4, 1) 1 = (-4010997 / 400000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(5, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_10_0 : literalPrefix (5, 0) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(5, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_10_1 : literalPrefix (5, 0) 1 = (1173051 / 200000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(5, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_11_0 : literalPrefix (5, 1) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(5, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_11_1 : literalPrefix (5, 1) 1 = (999277 / 200000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(6, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_12_0 : literalPrefix (6, 0) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(6, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_12_1 : literalPrefix (6, 0) 1 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(6, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_13_0 : literalPrefix (6, 1) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(6, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_13_1 : literalPrefix (6, 1) 1 = (-1914557 / 2000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_0_0 : literalA (0, 0) (0, 0) = (12726347 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_0_1 : literalA (0, 0) (0, 1) = (-17733 / 20000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_0_2 : literalA (0, 0) (1, 0) = (-5782597 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_0_3 : literalA (0, 0) (1, 1) = (233347933 / 2000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_0_4 : literalA (0, 0) (2, 0) = (-5169047 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_0_5 : literalA (0, 0) (2, 1) = (106990111 / 2000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_0_6 : literalA (0, 0) (3, 0) = (250373 / 6250000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_0_7 : literalA (0, 0) (3, 1) = (559937 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_0_8 : literalA (0, 0) (4, 0) = (71489 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_0_9 : literalA (0, 0) (4, 1) = (-7529 / 781250) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_0_10 : literalA (0, 0) (5, 0) = (-169547 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_0_11 : literalA (0, 0) (5, 1) = (433341 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_1_0 : literalA (0, 1) (0, 0) = (-17733 / 20000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_1_1 : literalA (0, 1) (0, 1) = (5352311 / 40000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_1_2 : literalA (0, 1) (1, 0) = (-105587253 / 2000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_1_3 : literalA (0, 1) (1, 1) = (-854021 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_1_4 : literalA (0, 1) (2, 0) = (609523 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_1_5 : literalA (0, 1) (2, 1) = (-2119997 / 20000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_1_6 : literalA (0, 1) (3, 0) = (82849553 / 2000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_1_7 : literalA (0, 1) (3, 1) = (135991 / 12500000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_1_8 : literalA (0, 1) (4, 0) = (4291 / 12500000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_1_9 : literalA (0, 1) (4, 1) = (-1119817 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_1_10 : literalA (0, 1) (5, 0) = (-11031 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_1_11 : literalA (0, 1) (5, 1) = (34667 / 12500000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_2_0 : literalA (1, 0) (0, 0) = (-5782597 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_2_1 : literalA (1, 0) (0, 1) = (-105587253 / 2000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_2_2 : literalA (1, 0) (1, 0) = (2104609 / 20000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_2_3 : literalA (1, 0) (1, 1) = (-39649573 / 250000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_2_4 : literalA (1, 0) (2, 0) = (43701 / 12500000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_2_5 : literalA (1, 0) (2, 1) = (287709 / 25000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_2_6 : literalA (1, 0) (3, 0) = (-1809101 / 20000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_2_7 : literalA (1, 0) (3, 1) = (-33997 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_2_8 : literalA (1, 0) (4, 0) = (3861663 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_2_9 : literalA (1, 0) (4, 1) = (707927 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_2_10 : literalA (1, 0) (5, 0) = (93007 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_2_11 : literalA (1, 0) (5, 1) = (-1173043 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_3_0 : literalA (1, 1) (0, 0) = (233347933 / 2000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_3_1 : literalA (1, 1) (0, 1) = (-854021 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_3_2 : literalA (1, 1) (1, 0) = (-39649573 / 250000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_3_3 : literalA (1, 1) (1, 1) = (1558521 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_3_4 : literalA (1, 1) (2, 0) = (184761 / 4000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_3_5 : literalA (1, 1) (2, 1) = (-247407 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_3_6 : literalA (1, 1) (3, 0) = (-2849763 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_3_7 : literalA (1, 1) (3, 1) = (-103183 / 5000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_3_8 : literalA (1, 1) (4, 0) = (53053511 / 2000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_3_9 : literalA (1, 1) (4, 1) = (1034771 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_3_10 : literalA (1, 1) (5, 0) = (142429 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_3_11 : literalA (1, 1) (5, 1) = (-157979 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_4_0 : literalA (2, 0) (0, 0) = (-5169047 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_4_1 : literalA (2, 0) (0, 1) = (609523 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_4_2 : literalA (2, 0) (1, 0) = (43701 / 12500000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_4_3 : literalA (2, 0) (1, 1) = (184761 / 4000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_4_4 : literalA (2, 0) (2, 0) = (146999 / 800000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_4_5 : literalA (2, 0) (2, 1) = (-116658401 / 2000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_4_6 : literalA (2, 0) (3, 0) = (-491841 / 12500000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_4_7 : literalA (2, 0) (3, 1) = (-114797 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_4_8 : literalA (2, 0) (4, 0) = (-7541479 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_4_9 : literalA (2, 0) (4, 1) = (-33957 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_4_10 : literalA (2, 0) (5, 0) = (728037 / 25000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_4_11 : literalA (2, 0) (5, 1) = (228523 / 25000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_5_0 : literalA (2, 1) (0, 0) = (106990111 / 2000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_5_1 : literalA (2, 1) (0, 1) = (-2119997 / 20000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_5_2 : literalA (2, 1) (1, 0) = (287709 / 25000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_5_3 : literalA (2, 1) (1, 1) = (-247407 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_5_4 : literalA (2, 1) (2, 0) = (-116658401 / 2000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_5_5 : literalA (2, 1) (2, 1) = (253737411 / 2000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_5_6 : literalA (2, 1) (3, 0) = (-15333 / 12500000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_5_7 : literalA (2, 1) (3, 1) = (-773293 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_5_8 : literalA (2, 1) (4, 0) = (-1099567 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_5_9 : literalA (2, 1) (4, 1) = (-1642681 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_5_10 : literalA (2, 1) (5, 0) = (3538611 / 200000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_5_11 : literalA (2, 1) (5, 1) = (777133 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_6_0 : literalA (3, 0) (0, 0) = (250373 / 6250000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_6_1 : literalA (3, 0) (0, 1) = (82849553 / 2000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_6_2 : literalA (3, 0) (1, 0) = (-1809101 / 20000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_6_3 : literalA (3, 0) (1, 1) = (-2849763 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_6_4 : literalA (3, 0) (2, 0) = (-491841 / 12500000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_6_5 : literalA (3, 0) (2, 1) = (-15333 / 12500000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_6_6 : literalA (3, 0) (3, 0) = (15969019 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_6_7 : literalA (3, 0) (3, 1) = (12009 / 20000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_6_8 : literalA (3, 0) (4, 0) = (-73531 / 2000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_6_9 : literalA (3, 0) (4, 1) = (-109 / 250000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_6_10 : literalA (3, 0) (5, 0) = (-1339039 / 25000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_6_11 : literalA (3, 0) (5, 1) = (-31717 / 20000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_7_0 : literalA (3, 1) (0, 0) = (559937 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_7_1 : literalA (3, 1) (0, 1) = (135991 / 12500000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_7_2 : literalA (3, 1) (1, 0) = (-33997 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_7_3 : literalA (3, 1) (1, 1) = (-103183 / 5000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_7_4 : literalA (3, 1) (2, 0) = (-114797 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_7_5 : literalA (3, 1) (2, 1) = (-773293 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_7_6 : literalA (3, 1) (3, 0) = (12009 / 20000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_7_7 : literalA (3, 1) (3, 1) = (116489531 / 2000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_7_8 : literalA (3, 1) (4, 0) = (-200391 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_7_9 : literalA (3, 1) (4, 1) = (-352457 / 25000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_7_10 : literalA (3, 1) (5, 0) = (-789233 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_7_11 : literalA (3, 1) (5, 1) = (-601167 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_8_0 : literalA (4, 0) (0, 0) = (71489 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_8_1 : literalA (4, 0) (0, 1) = (4291 / 12500000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_8_2 : literalA (4, 0) (1, 0) = (3861663 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_8_3 : literalA (4, 0) (1, 1) = (53053511 / 2000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_8_4 : literalA (4, 0) (2, 0) = (-7541479 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_8_5 : literalA (4, 0) (2, 1) = (-1099567 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_8_6 : literalA (4, 0) (3, 0) = (-73531 / 2000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_8_7 : literalA (4, 0) (3, 1) = (-200391 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_8_8 : literalA (4, 0) (4, 0) = (2902601 / 25000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_8_9 : literalA (4, 0) (4, 1) = (-71663 / 25000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_8_10 : literalA (4, 0) (5, 0) = (-20759 / 1000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_8_11 : literalA (4, 0) (5, 1) = (72599 / 25000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_9_0 : literalA (4, 1) (0, 0) = (-7529 / 781250) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_9_1 : literalA (4, 1) (0, 1) = (-1119817 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_9_2 : literalA (4, 1) (1, 0) = (707927 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_9_3 : literalA (4, 1) (1, 1) = (1034771 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_9_4 : literalA (4, 1) (2, 0) = (-33957 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_9_5 : literalA (4, 1) (2, 1) = (-1642681 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_9_6 : literalA (4, 1) (3, 0) = (-109 / 250000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_9_7 : literalA (4, 1) (3, 1) = (-352457 / 25000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_9_8 : literalA (4, 1) (4, 0) = (-71663 / 25000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_9_9 : literalA (4, 1) (4, 1) = (14065111 / 400000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_9_10 : literalA (4, 1) (5, 0) = (239937 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_9_11 : literalA (4, 1) (5, 1) = (-490729 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_10_0 : literalA (5, 0) (0, 0) = (-169547 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_10_1 : literalA (5, 0) (0, 1) = (-11031 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_10_2 : literalA (5, 0) (1, 0) = (93007 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_10_3 : literalA (5, 0) (1, 1) = (142429 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_10_4 : literalA (5, 0) (2, 0) = (728037 / 25000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_10_5 : literalA (5, 0) (2, 1) = (3538611 / 200000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_10_6 : literalA (5, 0) (3, 0) = (-1339039 / 25000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_10_7 : literalA (5, 0) (3, 1) = (-789233 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_10_8 : literalA (5, 0) (4, 0) = (-20759 / 1000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_10_9 : literalA (5, 0) (4, 1) = (239937 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_10_10 : literalA (5, 0) (5, 0) = (7684479 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_10_11 : literalA (5, 0) (5, 1) = (-1003 / 1000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_11_0 : literalA (5, 1) (0, 0) = (433341 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_11_1 : literalA (5, 1) (0, 1) = (34667 / 12500000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_11_2 : literalA (5, 1) (1, 0) = (-1173043 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_11_3 : literalA (5, 1) (1, 1) = (-157979 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_11_4 : literalA (5, 1) (2, 0) = (228523 / 25000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_11_5 : literalA (5, 1) (2, 1) = (777133 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_11_6 : literalA (5, 1) (3, 0) = (-31717 / 20000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_11_7 : literalA (5, 1) (3, 1) = (-601167 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_11_8 : literalA (5, 1) (4, 0) = (72599 / 25000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_11_9 : literalA (5, 1) (4, 1) = (-490729 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_11_10 : literalA (5, 1) (5, 0) = (-1003 / 1000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_11_11 : literalA (5, 1) (5, 1) = (5993669 / 200000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(0, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_0_0 : literalT (0, 0) 0 = (-25009 / 25000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(0, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_0_1 : literalT (0, 0) 1 = (-11583 / 50000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(0, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_1_0 : literalT (0, 1) 0 = (-2881 / 50000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(0, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_1_1 : literalT (0, 1) 1 = (-541187 / 100000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(1, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_2_0 : literalT (1, 0) 0 = (779 / 100000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(1, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_2_1 : literalT (1, 0) 1 = (7727 / 4000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(1, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_3_0 : literalT (1, 1) 0 = (-185967 / 50000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(1, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_3_1 : literalT (1, 1) 1 = (91627 / 50000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(2, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_4_0 : literalT (2, 0) 0 = (17767 / 10000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(2, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_4_1 : literalT (2, 0) 1 = (-270039 / 50000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(2, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_5_0 : literalT (2, 1) 0 = (-114929 / 100000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(2, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_5_1 : literalT (2, 1) 1 = (-25519 / 50000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(3, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_6_0 : literalT (3, 0) 0 = (31843 / 1562500) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(3, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_6_1 : literalT (3, 0) 1 = (50567 / 25000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(3, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_7_0 : literalT (3, 1) 0 = (1096917 / 100000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(3, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_7_1 : literalT (3, 1) 1 = (229263 / 50000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(4, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_8_0 : literalT (4, 0) 0 = (-2249627 / 100000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(4, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_8_1 : literalT (4, 0) 1 = (136597 / 100000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(4, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_9_0 : literalT (4, 1) 0 = (-293913 / 100000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(4, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_9_1 : literalT (4, 1) 1 = (-200007 / 50000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(5, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_10_0 : literalT (5, 0) 0 = (-3088031 / 100000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(5, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_10_1 : literalT (5, 0) 1 = (67841 / 50000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(5, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_11_0 : literalT (5, 1) 0 = (-205901 / 100000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(5, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_11_1 : literalT (5, 1) 1 = (-210383 / 20000000) := rfl

/-- Exact entry of the terminal storage matrix block at row `0` and column `0`. -/
@[simp] theorem lookup_literalW_0_0 : literalW 0 0 = (3221293 / 100000000) := rfl

/-- Exact entry of the terminal storage matrix block at row `0` and column `1`. -/
@[simp] theorem lookup_literalW_0_1 : literalW 0 1 = (-52239 / 50000000) := rfl

/-- Exact entry of the terminal storage matrix block at row `1` and column `0`. -/
@[simp] theorem lookup_literalW_1_0 : literalW 1 0 = (-52239 / 50000000) := rfl

/-- Exact entry of the terminal storage matrix block at row `1` and column `1`. -/
@[simp] theorem lookup_literalW_1_1 : literalW 1 1 = (26132923 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_0_0 : literalP (0, 0) (0, 0) = (12726347 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_0_1 : literalP (0, 0) (0, 1) = (-17733 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_0_2 : literalP (0, 0) (1, 0) = (-5782597 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_0_3 : literalP (0, 0) (1, 1) = (233347933 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_0_4 : literalP (0, 0) (2, 0) = (-5169047 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_0_5 : literalP (0, 0) (2, 1) = (106990111 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_0_6 : literalP (0, 0) (3, 0) = (250373 / 6250000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_0_7 : literalP (0, 0) (3, 1) = (559937 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_0_8 : literalP (0, 0) (4, 0) = (71489 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_0_9 : literalP (0, 0) (4, 1) = (-7529 / 781250) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_0_10 : literalP (0, 0) (5, 0) = (-169547 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_0_11 : literalP (0, 0) (5, 1) = (433341 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_0_12 : literalP (0, 0) (6, 0) = (-25009 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_0_13 : literalP (0, 0) (6, 1) = (-11583 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_1_0 : literalP (0, 1) (0, 0) = (-17733 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_1_1 : literalP (0, 1) (0, 1) = (5352311 / 40000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_1_2 : literalP (0, 1) (1, 0) = (-105587253 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_1_3 : literalP (0, 1) (1, 1) = (-854021 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_1_4 : literalP (0, 1) (2, 0) = (609523 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_1_5 : literalP (0, 1) (2, 1) = (-2119997 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_1_6 : literalP (0, 1) (3, 0) = (82849553 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_1_7 : literalP (0, 1) (3, 1) = (135991 / 12500000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_1_8 : literalP (0, 1) (4, 0) = (4291 / 12500000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_1_9 : literalP (0, 1) (4, 1) = (-1119817 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_1_10 : literalP (0, 1) (5, 0) = (-11031 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_1_11 : literalP (0, 1) (5, 1) = (34667 / 12500000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_1_12 : literalP (0, 1) (6, 0) = (-2881 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_1_13 : literalP (0, 1) (6, 1) = (-541187 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_2_0 : literalP (1, 0) (0, 0) = (-5782597 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_2_1 : literalP (1, 0) (0, 1) = (-105587253 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_2_2 : literalP (1, 0) (1, 0) = (2104609 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_2_3 : literalP (1, 0) (1, 1) = (-39649573 / 250000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_2_4 : literalP (1, 0) (2, 0) = (43701 / 12500000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_2_5 : literalP (1, 0) (2, 1) = (287709 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_2_6 : literalP (1, 0) (3, 0) = (-1809101 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_2_7 : literalP (1, 0) (3, 1) = (-33997 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_2_8 : literalP (1, 0) (4, 0) = (3861663 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_2_9 : literalP (1, 0) (4, 1) = (707927 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_2_10 : literalP (1, 0) (5, 0) = (93007 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_2_11 : literalP (1, 0) (5, 1) = (-1173043 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_2_12 : literalP (1, 0) (6, 0) = (779 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_2_13 : literalP (1, 0) (6, 1) = (7727 / 4000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_3_0 : literalP (1, 1) (0, 0) = (233347933 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_3_1 : literalP (1, 1) (0, 1) = (-854021 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_3_2 : literalP (1, 1) (1, 0) = (-39649573 / 250000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_3_3 : literalP (1, 1) (1, 1) = (1558521 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_3_4 : literalP (1, 1) (2, 0) = (184761 / 4000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_3_5 : literalP (1, 1) (2, 1) = (-247407 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_3_6 : literalP (1, 1) (3, 0) = (-2849763 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_3_7 : literalP (1, 1) (3, 1) = (-103183 / 5000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_3_8 : literalP (1, 1) (4, 0) = (53053511 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_3_9 : literalP (1, 1) (4, 1) = (1034771 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_3_10 : literalP (1, 1) (5, 0) = (142429 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_3_11 : literalP (1, 1) (5, 1) = (-157979 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_3_12 : literalP (1, 1) (6, 0) = (-185967 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_3_13 : literalP (1, 1) (6, 1) = (91627 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_4_0 : literalP (2, 0) (0, 0) = (-5169047 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_4_1 : literalP (2, 0) (0, 1) = (609523 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_4_2 : literalP (2, 0) (1, 0) = (43701 / 12500000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_4_3 : literalP (2, 0) (1, 1) = (184761 / 4000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_4_4 : literalP (2, 0) (2, 0) = (146999 / 800000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_4_5 : literalP (2, 0) (2, 1) = (-116658401 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_4_6 : literalP (2, 0) (3, 0) = (-491841 / 12500000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_4_7 : literalP (2, 0) (3, 1) = (-114797 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_4_8 : literalP (2, 0) (4, 0) = (-7541479 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_4_9 : literalP (2, 0) (4, 1) = (-33957 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_4_10 : literalP (2, 0) (5, 0) = (728037 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_4_11 : literalP (2, 0) (5, 1) = (228523 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_4_12 : literalP (2, 0) (6, 0) = (17767 / 10000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_4_13 : literalP (2, 0) (6, 1) = (-270039 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_5_0 : literalP (2, 1) (0, 0) = (106990111 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_5_1 : literalP (2, 1) (0, 1) = (-2119997 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_5_2 : literalP (2, 1) (1, 0) = (287709 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_5_3 : literalP (2, 1) (1, 1) = (-247407 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_5_4 : literalP (2, 1) (2, 0) = (-116658401 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_5_5 : literalP (2, 1) (2, 1) = (253737411 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_5_6 : literalP (2, 1) (3, 0) = (-15333 / 12500000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_5_7 : literalP (2, 1) (3, 1) = (-773293 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_5_8 : literalP (2, 1) (4, 0) = (-1099567 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_5_9 : literalP (2, 1) (4, 1) = (-1642681 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_5_10 : literalP (2, 1) (5, 0) = (3538611 / 200000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_5_11 : literalP (2, 1) (5, 1) = (777133 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_5_12 : literalP (2, 1) (6, 0) = (-114929 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_5_13 : literalP (2, 1) (6, 1) = (-25519 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_6_0 : literalP (3, 0) (0, 0) = (250373 / 6250000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_6_1 : literalP (3, 0) (0, 1) = (82849553 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_6_2 : literalP (3, 0) (1, 0) = (-1809101 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_6_3 : literalP (3, 0) (1, 1) = (-2849763 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_6_4 : literalP (3, 0) (2, 0) = (-491841 / 12500000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_6_5 : literalP (3, 0) (2, 1) = (-15333 / 12500000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_6_6 : literalP (3, 0) (3, 0) = (15969019 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_6_7 : literalP (3, 0) (3, 1) = (12009 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_6_8 : literalP (3, 0) (4, 0) = (-73531 / 2000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_6_9 : literalP (3, 0) (4, 1) = (-109 / 250000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_6_10 : literalP (3, 0) (5, 0) = (-1339039 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_6_11 : literalP (3, 0) (5, 1) = (-31717 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_6_12 : literalP (3, 0) (6, 0) = (31843 / 1562500) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_6_13 : literalP (3, 0) (6, 1) = (50567 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_7_0 : literalP (3, 1) (0, 0) = (559937 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_7_1 : literalP (3, 1) (0, 1) = (135991 / 12500000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_7_2 : literalP (3, 1) (1, 0) = (-33997 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_7_3 : literalP (3, 1) (1, 1) = (-103183 / 5000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_7_4 : literalP (3, 1) (2, 0) = (-114797 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_7_5 : literalP (3, 1) (2, 1) = (-773293 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_7_6 : literalP (3, 1) (3, 0) = (12009 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_7_7 : literalP (3, 1) (3, 1) = (116489531 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_7_8 : literalP (3, 1) (4, 0) = (-200391 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_7_9 : literalP (3, 1) (4, 1) = (-352457 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_7_10 : literalP (3, 1) (5, 0) = (-789233 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_7_11 : literalP (3, 1) (5, 1) = (-601167 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_7_12 : literalP (3, 1) (6, 0) = (1096917 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_7_13 : literalP (3, 1) (6, 1) = (229263 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_8_0 : literalP (4, 0) (0, 0) = (71489 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_8_1 : literalP (4, 0) (0, 1) = (4291 / 12500000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_8_2 : literalP (4, 0) (1, 0) = (3861663 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_8_3 : literalP (4, 0) (1, 1) = (53053511 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_8_4 : literalP (4, 0) (2, 0) = (-7541479 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_8_5 : literalP (4, 0) (2, 1) = (-1099567 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_8_6 : literalP (4, 0) (3, 0) = (-73531 / 2000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_8_7 : literalP (4, 0) (3, 1) = (-200391 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_8_8 : literalP (4, 0) (4, 0) = (2902601 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_8_9 : literalP (4, 0) (4, 1) = (-71663 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_8_10 : literalP (4, 0) (5, 0) = (-20759 / 1000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_8_11 : literalP (4, 0) (5, 1) = (72599 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_8_12 : literalP (4, 0) (6, 0) = (-2249627 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_8_13 : literalP (4, 0) (6, 1) = (136597 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_9_0 : literalP (4, 1) (0, 0) = (-7529 / 781250) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_9_1 : literalP (4, 1) (0, 1) = (-1119817 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_9_2 : literalP (4, 1) (1, 0) = (707927 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_9_3 : literalP (4, 1) (1, 1) = (1034771 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_9_4 : literalP (4, 1) (2, 0) = (-33957 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_9_5 : literalP (4, 1) (2, 1) = (-1642681 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_9_6 : literalP (4, 1) (3, 0) = (-109 / 250000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_9_7 : literalP (4, 1) (3, 1) = (-352457 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_9_8 : literalP (4, 1) (4, 0) = (-71663 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_9_9 : literalP (4, 1) (4, 1) = (14065111 / 400000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_9_10 : literalP (4, 1) (5, 0) = (239937 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_9_11 : literalP (4, 1) (5, 1) = (-490729 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_9_12 : literalP (4, 1) (6, 0) = (-293913 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_9_13 : literalP (4, 1) (6, 1) = (-200007 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_10_0 : literalP (5, 0) (0, 0) = (-169547 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_10_1 : literalP (5, 0) (0, 1) = (-11031 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_10_2 : literalP (5, 0) (1, 0) = (93007 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_10_3 : literalP (5, 0) (1, 1) = (142429 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_10_4 : literalP (5, 0) (2, 0) = (728037 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_10_5 : literalP (5, 0) (2, 1) = (3538611 / 200000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_10_6 : literalP (5, 0) (3, 0) = (-1339039 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_10_7 : literalP (5, 0) (3, 1) = (-789233 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_10_8 : literalP (5, 0) (4, 0) = (-20759 / 1000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_10_9 : literalP (5, 0) (4, 1) = (239937 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_10_10 : literalP (5, 0) (5, 0) = (7684479 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_10_11 : literalP (5, 0) (5, 1) = (-1003 / 1000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_10_12 : literalP (5, 0) (6, 0) = (-3088031 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_10_13 : literalP (5, 0) (6, 1) = (67841 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_11_0 : literalP (5, 1) (0, 0) = (433341 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_11_1 : literalP (5, 1) (0, 1) = (34667 / 12500000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_11_2 : literalP (5, 1) (1, 0) = (-1173043 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_11_3 : literalP (5, 1) (1, 1) = (-157979 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_11_4 : literalP (5, 1) (2, 0) = (228523 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_11_5 : literalP (5, 1) (2, 1) = (777133 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_11_6 : literalP (5, 1) (3, 0) = (-31717 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_11_7 : literalP (5, 1) (3, 1) = (-601167 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_11_8 : literalP (5, 1) (4, 0) = (72599 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_11_9 : literalP (5, 1) (4, 1) = (-490729 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_11_10 : literalP (5, 1) (5, 0) = (-1003 / 1000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_11_11 : literalP (5, 1) (5, 1) = (5993669 / 200000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_11_12 : literalP (5, 1) (6, 0) = (-205901 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_11_13 : literalP (5, 1) (6, 1) = (-210383 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_12_0 : literalP (6, 0) (0, 0) = (-25009 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_12_1 : literalP (6, 0) (0, 1) = (-2881 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_12_2 : literalP (6, 0) (1, 0) = (779 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_12_3 : literalP (6, 0) (1, 1) = (-185967 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_12_4 : literalP (6, 0) (2, 0) = (17767 / 10000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_12_5 : literalP (6, 0) (2, 1) = (-114929 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_12_6 : literalP (6, 0) (3, 0) = (31843 / 1562500) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_12_7 : literalP (6, 0) (3, 1) = (1096917 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_12_8 : literalP (6, 0) (4, 0) = (-2249627 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_12_9 : literalP (6, 0) (4, 1) = (-293913 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_12_10 : literalP (6, 0) (5, 0) = (-3088031 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_12_11 : literalP (6, 0) (5, 1) = (-205901 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_12_12 : literalP (6, 0) (6, 0) = (3221293 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_12_13 : literalP (6, 0) (6, 1) = (-52239 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_13_0 : literalP (6, 1) (0, 0) = (-11583 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_13_1 : literalP (6, 1) (0, 1) = (-541187 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_13_2 : literalP (6, 1) (1, 0) = (7727 / 4000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_13_3 : literalP (6, 1) (1, 1) = (91627 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_13_4 : literalP (6, 1) (2, 0) = (-270039 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_13_5 : literalP (6, 1) (2, 1) = (-25519 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_13_6 : literalP (6, 1) (3, 0) = (50567 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_13_7 : literalP (6, 1) (3, 1) = (229263 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_13_8 : literalP (6, 1) (4, 0) = (136597 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_13_9 : literalP (6, 1) (4, 1) = (-200007 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_13_10 : literalP (6, 1) (5, 0) = (67841 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_13_11 : literalP (6, 1) (5, 1) = (-210383 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_13_12 : literalP (6, 1) (6, 0) = (-52239 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_13_13 : literalP (6, 1) (6, 1) = (26132923 / 2000000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(none, none)`. -/
@[simp] theorem lookup_literalMuF_0_0 : literalMu .F none none = 0 := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(none, some 0)`. -/
@[simp] theorem lookup_literalMuF_0_1 : literalMu .F none (some 0) = (145837 / 12500000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(none, some 1)`. -/
@[simp] theorem lookup_literalMuF_0_2 : literalMu .F none (some 1) = (734789 / 50000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(none, some 2)`. -/
@[simp] theorem lookup_literalMuF_0_3 : literalMu .F none (some 2) = (128897 / 25000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(none, some 3)`. -/
@[simp] theorem lookup_literalMuF_0_4 : literalMu .F none (some 3) = (263253 / 100000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(none, some 4)`. -/
@[simp] theorem lookup_literalMuF_0_5 : literalMu .F none (some 4) = (34783 / 20000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(none, some 5)`. -/
@[simp] theorem lookup_literalMuF_0_6 : literalMu .F none (some 5) = (67871 / 100000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 0, none)`. -/
@[simp] theorem lookup_literalMuF_1_0 : literalMu .F (some 0) none = (1460443 / 100000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 0, some 0)`. -/
@[simp] theorem lookup_literalMuF_1_1 : literalMu .F (some 0) (some 0) = 0 := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 0, some 1)`. -/
@[simp] theorem lookup_literalMuF_1_2 : literalMu .F (some 0) (some 1) = (1240119 / 50000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 0, some 2)`. -/
@[simp] theorem lookup_literalMuF_1_3 : literalMu .F (some 0) (some 2) = (231319 / 50000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 0, some 3)`. -/
@[simp] theorem lookup_literalMuF_1_4 : literalMu .F (some 0) (some 3) = (11499 / 10000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 0, some 4)`. -/
@[simp] theorem lookup_literalMuF_1_5 : literalMu .F (some 0) (some 4) = (79063 / 50000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 0, some 5)`. -/
@[simp] theorem lookup_literalMuF_1_6 : literalMu .F (some 0) (some 5) = (36459 / 100000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 1, none)`. -/
@[simp] theorem lookup_literalMuF_2_0 : literalMu .F (some 1) none = (668329 / 50000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 1, some 0)`. -/
@[simp] theorem lookup_literalMuF_2_1 : literalMu .F (some 1) (some 0) = (2051439 / 100000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 1, some 1)`. -/
@[simp] theorem lookup_literalMuF_2_2 : literalMu .F (some 1) (some 1) = 0 := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 1, some 2)`. -/
@[simp] theorem lookup_literalMuF_2_3 : literalMu .F (some 1) (some 2) = (697063 / 50000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 1, some 3)`. -/
@[simp] theorem lookup_literalMuF_2_4 : literalMu .F (some 1) (some 3) = (609677 / 100000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 1, some 4)`. -/
@[simp] theorem lookup_literalMuF_2_5 : literalMu .F (some 1) (some 4) = (356593 / 100000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 1, some 5)`. -/
@[simp] theorem lookup_literalMuF_2_6 : literalMu .F (some 1) (some 5) = (30407 / 25000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 2, none)`. -/
@[simp] theorem lookup_literalMuF_3_0 : literalMu .F (some 2) none = (257641 / 100000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 2, some 0)`. -/
@[simp] theorem lookup_literalMuF_3_1 : literalMu .F (some 2) (some 0) = (469719 / 50000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 2, some 1)`. -/
@[simp] theorem lookup_literalMuF_3_2 : literalMu .F (some 2) (some 1) = (238363 / 100000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 2, some 2)`. -/
@[simp] theorem lookup_literalMuF_3_3 : literalMu .F (some 2) (some 2) = 0 := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 2, some 3)`. -/
@[simp] theorem lookup_literalMuF_3_4 : literalMu .F (some 2) (some 3) = (40261 / 20000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 2, some 4)`. -/
@[simp] theorem lookup_literalMuF_3_5 : literalMu .F (some 2) (some 4) = (167921 / 50000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 2, some 5)`. -/
@[simp] theorem lookup_literalMuF_3_6 : literalMu .F (some 2) (some 5) = (7321 / 10000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 3, none)`. -/
@[simp] theorem lookup_literalMuF_4_0 : literalMu .F (some 3) none = (118427 / 50000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 3, some 0)`. -/
@[simp] theorem lookup_literalMuF_4_1 : literalMu .F (some 3) (some 0) = (214949 / 100000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 3, some 1)`. -/
@[simp] theorem lookup_literalMuF_4_2 : literalMu .F (some 3) (some 1) = (339277 / 25000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 3, some 2)`. -/
@[simp] theorem lookup_literalMuF_4_3 : literalMu .F (some 3) (some 2) = (9797 / 20000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 3, some 3)`. -/
@[simp] theorem lookup_literalMuF_4_4 : literalMu .F (some 3) (some 3) = 0 := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 3, some 4)`. -/
@[simp] theorem lookup_literalMuF_4_5 : literalMu .F (some 3) (some 4) = (69447 / 100000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 3, some 5)`. -/
@[simp] theorem lookup_literalMuF_4_6 : literalMu .F (some 3) (some 5) = (267 / 200000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 4, none)`. -/
@[simp] theorem lookup_literalMuF_5_0 : literalMu .F (some 4) none = (127149 / 100000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 4, some 0)`. -/
@[simp] theorem lookup_literalMuF_5_1 : literalMu .F (some 4) (some 0) = (146383 / 100000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 4, some 1)`. -/
@[simp] theorem lookup_literalMuF_5_2 : literalMu .F (some 4) (some 1) = (14523 / 20000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 4, some 2)`. -/
@[simp] theorem lookup_literalMuF_5_3 : literalMu .F (some 4) (some 2) = (124047 / 50000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 4, some 3)`. -/
@[simp] theorem lookup_literalMuF_5_4 : literalMu .F (some 4) (some 3) = (18991 / 100000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 4, some 4)`. -/
@[simp] theorem lookup_literalMuF_5_5 : literalMu .F (some 4) (some 4) = 0 := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 4, some 5)`. -/
@[simp] theorem lookup_literalMuF_5_6 : literalMu .F (some 4) (some 5) = (3289 / 20000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 5, none)`. -/
@[simp] theorem lookup_literalMuF_6_0 : literalMu .F (some 5) none = (107557 / 100000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 5, some 0)`. -/
@[simp] theorem lookup_literalMuF_6_1 : literalMu .F (some 5) (some 0) = (106919 / 100000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 5, some 1)`. -/
@[simp] theorem lookup_literalMuF_6_2 : literalMu .F (some 5) (some 1) = (165149 / 100000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 5, some 2)`. -/
@[simp] theorem lookup_literalMuF_6_3 : literalMu .F (some 5) (some 2) = (4611 / 20000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 5, some 3)`. -/
@[simp] theorem lookup_literalMuF_6_4 : literalMu .F (some 5) (some 3) = (148111 / 100000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 5, some 4)`. -/
@[simp] theorem lookup_literalMuF_6_5 : literalMu .F (some 5) (some 4) = (10943 / 100000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 5, some 5)`. -/
@[simp] theorem lookup_literalMuF_6_6 : literalMu .F (some 5) (some 5) = 0 := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(none, none)`. -/
@[simp] theorem lookup_literalMuJ_0_0 : literalMu .J none none = 0 := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(none, some 0)`. -/
@[simp] theorem lookup_literalMuJ_0_1 : literalMu .J none (some 0) = (654827 / 25000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(none, some 1)`. -/
@[simp] theorem lookup_literalMuJ_0_2 : literalMu .J none (some 1) = (595937 / 100000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(none, some 2)`. -/
@[simp] theorem lookup_literalMuJ_0_3 : literalMu .J none (some 2) = (245913 / 100000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(none, some 3)`. -/
@[simp] theorem lookup_literalMuJ_0_4 : literalMu .J none (some 3) = (33741 / 25000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(none, some 4)`. -/
@[simp] theorem lookup_literalMuJ_0_5 : literalMu .J none (some 4) = (16 / 15625) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(none, some 5)`. -/
@[simp] theorem lookup_literalMuJ_0_6 : literalMu .J none (some 5) = (78919 / 100000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 0, none)`. -/
@[simp] theorem lookup_literalMuJ_1_0 : literalMu .J (some 0) none = (435519 / 20000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 0, some 0)`. -/
@[simp] theorem lookup_literalMuJ_1_1 : literalMu .J (some 0) (some 0) = 0 := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 0, some 1)`. -/
@[simp] theorem lookup_literalMuJ_1_2 : literalMu .J (some 0) (some 1) = (686059 / 50000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 0, some 2)`. -/
@[simp] theorem lookup_literalMuJ_1_3 : literalMu .J (some 0) (some 2) = (668847 / 100000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 0, some 3)`. -/
@[simp] theorem lookup_literalMuJ_1_4 : literalMu .J (some 0) (some 3) = (123919 / 50000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 0, some 4)`. -/
@[simp] theorem lookup_literalMuJ_1_5 : literalMu .J (some 0) (some 4) = (147529 / 100000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 0, some 5)`. -/
@[simp] theorem lookup_literalMuJ_1_6 : literalMu .J (some 0) (some 5) = (112453 / 100000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 1, none)`. -/
@[simp] theorem lookup_literalMuJ_2_0 : literalMu .J (some 1) none = (586061 / 50000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 1, some 0)`. -/
@[simp] theorem lookup_literalMuJ_2_1 : literalMu .J (some 1) (some 0) = (5546507 / 25000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 1, some 1)`. -/
@[simp] theorem lookup_literalMuJ_2_2 : literalMu .J (some 1) (some 1) = 0 := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 1, some 2)`. -/
@[simp] theorem lookup_literalMuJ_2_3 : literalMu .J (some 1) (some 2) = (1435357 / 100000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 1, some 3)`. -/
@[simp] theorem lookup_literalMuJ_2_4 : literalMu .J (some 1) (some 3) = (464203 / 100000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 1, some 4)`. -/
@[simp] theorem lookup_literalMuJ_2_5 : literalMu .J (some 1) (some 4) = (14417 / 6250000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 1, some 5)`. -/
@[simp] theorem lookup_literalMuJ_2_6 : literalMu .J (some 1) (some 5) = (15829 / 12500000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 2, none)`. -/
@[simp] theorem lookup_literalMuJ_3_0 : literalMu .J (some 2) none = (33697 / 20000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 2, some 0)`. -/
@[simp] theorem lookup_literalMuJ_3_1 : literalMu .J (some 2) (some 0) = (31903 / 12500000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 2, some 1)`. -/
@[simp] theorem lookup_literalMuJ_3_2 : literalMu .J (some 2) (some 1) = (299843 / 100000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 2, some 2)`. -/
@[simp] theorem lookup_literalMuJ_3_3 : literalMu .J (some 2) (some 2) = 0 := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 2, some 3)`. -/
@[simp] theorem lookup_literalMuJ_3_4 : literalMu .J (some 2) (some 3) = (323939 / 50000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 2, some 4)`. -/
@[simp] theorem lookup_literalMuJ_3_5 : literalMu .J (some 2) (some 4) = (359011 / 100000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 2, some 5)`. -/
@[simp] theorem lookup_literalMuJ_3_6 : literalMu .J (some 2) (some 5) = (6607 / 4000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 3, none)`. -/
@[simp] theorem lookup_literalMuJ_4_0 : literalMu .J (some 3) none = (3479 / 5000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 3, some 0)`. -/
@[simp] theorem lookup_literalMuJ_4_1 : literalMu .J (some 3) (some 0) = (91667 / 100000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 3, some 1)`. -/
@[simp] theorem lookup_literalMuJ_4_2 : literalMu .J (some 3) (some 1) = (163 / 160000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 3, some 2)`. -/
@[simp] theorem lookup_literalMuJ_4_3 : literalMu .J (some 3) (some 2) = (153361 / 100000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 3, some 3)`. -/
@[simp] theorem lookup_literalMuJ_4_4 : literalMu .J (some 3) (some 3) = 0 := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 3, some 4)`. -/
@[simp] theorem lookup_literalMuJ_4_5 : literalMu .J (some 3) (some 4) = (2691 / 800000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 3, some 5)`. -/
@[simp] theorem lookup_literalMuJ_4_6 : literalMu .J (some 3) (some 5) = (44551 / 20000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 4, none)`. -/
@[simp] theorem lookup_literalMuJ_5_0 : literalMu .J (some 4) none = (2459 / 6250000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 4, some 0)`. -/
@[simp] theorem lookup_literalMuJ_5_1 : literalMu .J (some 4) (some 0) = (23017 / 50000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 4, some 1)`. -/
@[simp] theorem lookup_literalMuJ_5_2 : literalMu .J (some 4) (some 1) = (1289 / 2500000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 4, some 2)`. -/
@[simp] theorem lookup_literalMuJ_5_3 : literalMu .J (some 4) (some 2) = (51089 / 50000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 4, some 3)`. -/
@[simp] theorem lookup_literalMuJ_5_4 : literalMu .J (some 4) (some 3) = (27333 / 20000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 4, some 4)`. -/
@[simp] theorem lookup_literalMuJ_5_5 : literalMu .J (some 4) (some 4) = 0 := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 4, some 5)`. -/
@[simp] theorem lookup_literalMuJ_5_6 : literalMu .J (some 4) (some 5) = (134963 / 100000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 5, none)`. -/
@[simp] theorem lookup_literalMuJ_6_0 : literalMu .J (some 5) none = (4929 / 25000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 5, some 0)`. -/
@[simp] theorem lookup_literalMuJ_6_1 : literalMu .J (some 5) (some 0) = (22901 / 100000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 5, some 1)`. -/
@[simp] theorem lookup_literalMuJ_6_2 : literalMu .J (some 5) (some 1) = (2383 / 10000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 5, some 2)`. -/
@[simp] theorem lookup_literalMuJ_6_3 : literalMu .J (some 5) (some 2) = (16357 / 50000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 5, some 3)`. -/
@[simp] theorem lookup_literalMuJ_6_4 : literalMu .J (some 5) (some 3) = (43409 / 50000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 5, some 4)`. -/
@[simp] theorem lookup_literalMuJ_6_5 : literalMu .J (some 5) (some 4) = (77509 / 100000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 5, some 5)`. -/
@[simp] theorem lookup_literalMuJ_6_6 : literalMu .J (some 5) (some 5) = 0 := rfl

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.MatrixBridge

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_0_0 : literalQ (0, 0) (0, 0) = (-123333 / 1000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_0_1 : literalQ (0, 0) (0, 1) = (559 / 10000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_0_2 : literalQ (0, 0) (1, 0) = (37261 / 400000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_0_3 : literalQ (0, 0) (1, 1) = (-370559 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_0_4 : literalQ (0, 0) (2, 0) = (31909 / 500000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_0_5 : literalQ (0, 0) (2, 1) = (-184397 / 10000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_0_6 : literalQ (0, 0) (3, 0) = (-81293 / 2000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_0_7 : literalQ (0, 0) (3, 1) = (-524099 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_1_0 : literalQ (0, 1) (0, 0) = (559 / 10000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_1_1 : literalQ (0, 1) (0, 1) = (-122333 / 1000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_1_2 : literalQ (0, 1) (1, 0) = (-24313 / 400000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_1_3 : literalQ (0, 1) (1, 1) = (979719 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_1_4 : literalQ (0, 1) (2, 0) = (45529 / 1000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_1_5 : literalQ (0, 1) (2, 1) = (586721 / 5000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_1_6 : literalQ (0, 1) (3, 0) = (-81293 / 2000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_1_7 : literalQ (0, 1) (3, 1) = (-524099 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_2_0 : literalQ (1, 0) (0, 0) = (37261 / 400000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_2_1 : literalQ (1, 0) (0, 1) = (-24313 / 400000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_2_2 : literalQ (1, 0) (1, 0) = (-15743 / 250000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_2_3 : literalQ (1, 0) (1, 1) = (-34951 / 500000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_2_4 : literalQ (1, 0) (2, 0) = (-46343 / 2000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_2_5 : literalQ (1, 0) (2, 1) = (452861 / 5000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_2_6 : literalQ (1, 0) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_2_7 : literalQ (1, 0) (3, 1) = (21863 / 400000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_3_0 : literalQ (1, 1) (0, 0) = (-370559 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_3_1 : literalQ (1, 1) (0, 1) = (979719 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_3_2 : literalQ (1, 1) (1, 0) = (-34951 / 500000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_3_3 : literalQ (1, 1) (1, 1) = (-386109 / 10000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_3_4 : literalQ (1, 1) (2, 0) = (955669 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_3_5 : literalQ (1, 1) (2, 1) = (-299613 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_3_6 : literalQ (1, 1) (3, 0) = (81293 / 2000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_3_7 : literalQ (1, 1) (3, 1) = (-83391 / 1250000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_4_0 : literalQ (2, 0) (0, 0) = (31909 / 500000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_4_1 : literalQ (2, 0) (0, 1) = (45529 / 1000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_4_2 : literalQ (2, 0) (1, 0) = (-46343 / 2000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_4_3 : literalQ (2, 0) (1, 1) = (955669 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_4_4 : literalQ (2, 0) (2, 0) = (-81293 / 1000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_4_5 : literalQ (2, 0) (2, 1) = (-112779 / 1000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_4_6 : literalQ (2, 0) (3, 0) = (81293 / 2000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_4_7 : literalQ (2, 0) (3, 1) = (243879 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_5_0 : literalQ (2, 1) (0, 0) = (-184397 / 10000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_5_1 : literalQ (2, 1) (0, 1) = (586721 / 5000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_5_2 : literalQ (2, 1) (1, 0) = (452861 / 5000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_5_3 : literalQ (2, 1) (1, 1) = (-299613 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_5_4 : literalQ (2, 1) (2, 0) = (-112779 / 1000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_5_5 : literalQ (2, 1) (2, 1) = (-186063 / 5000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_5_6 : literalQ (2, 1) (3, 0) = (81293 / 2000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_5_7 : literalQ (2, 1) (3, 1) = (243879 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_6_0 : literalQ (3, 0) (0, 0) = (-81293 / 2000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_6_1 : literalQ (3, 0) (0, 1) = (-81293 / 2000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_6_2 : literalQ (3, 0) (1, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_6_3 : literalQ (3, 0) (1, 1) = (81293 / 2000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_6_4 : literalQ (3, 0) (2, 0) = (81293 / 2000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_6_5 : literalQ (3, 0) (2, 1) = (81293 / 2000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_6_6 : literalQ (3, 0) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_6_7 : literalQ (3, 0) (3, 1) = (-81293 / 2000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_7_0 : literalQ (3, 1) (0, 0) = (-524099 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_7_1 : literalQ (3, 1) (0, 1) = (-524099 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_7_2 : literalQ (3, 1) (1, 0) = (21863 / 400000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_7_3 : literalQ (3, 1) (1, 1) = (-83391 / 1250000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_7_4 : literalQ (3, 1) (2, 0) = (243879 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_7_5 : literalQ (3, 1) (2, 1) = (243879 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_7_6 : literalQ (3, 1) (3, 0) = (-81293 / 2000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_7_7 : literalQ (3, 1) (3, 1) = (569051 / 10000000) := rfl

/-- Exact entry of the rational supply action matrix at row `(0, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_0_0 : literalAction (0, 0) 0 = (-7009 / 1000000) := rfl

/-- Exact entry of the rational supply action matrix at row `(0, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_0_1 : literalAction (0, 0) 1 = (-36363 / 5000000) := rfl

/-- Exact entry of the rational supply action matrix at row `(0, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_1_0 : literalAction (0, 1) 0 = 0 := rfl

/-- Exact entry of the rational supply action matrix at row `(0, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_1_1 : literalAction (0, 1) 1 = (88961 / 5000000) := rfl

/-- Exact entry of the rational supply action matrix at row `(1, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_2_0 : literalAction (1, 0) 0 = (7009 / 1000000) := rfl

/-- Exact entry of the rational supply action matrix at row `(1, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_2_1 : literalAction (1, 0) 1 = (36363 / 2500000) := rfl

/-- Exact entry of the rational supply action matrix at row `(1, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_3_0 : literalAction (1, 1) 0 = 0 := rfl

/-- Exact entry of the rational supply action matrix at row `(1, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_3_1 : literalAction (1, 1) 1 = (-22287 / 312500) := rfl

/-- Exact entry of the rational supply action matrix at row `(2, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_4_0 : literalAction (2, 0) 0 = 0 := rfl

/-- Exact entry of the rational supply action matrix at row `(2, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_4_1 : literalAction (2, 0) 1 = (-36363 / 5000000) := rfl

/-- Exact entry of the rational supply action matrix at row `(2, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_5_0 : literalAction (2, 1) 0 = 0 := rfl

/-- Exact entry of the rational supply action matrix at row `(2, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_5_1 : literalAction (2, 1) 1 = (773449 / 10000000) := rfl

/-- Exact entry of the rational supply action matrix at row `(3, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_6_0 : literalAction (3, 0) 0 = 0 := rfl

/-- Exact entry of the rational supply action matrix at row `(3, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_6_1 : literalAction (3, 0) 1 = 0 := rfl

/-- Exact entry of the rational supply action matrix at row `(3, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_7_0 : literalAction (3, 1) 0 = 0 := rfl

/-- Exact entry of the rational supply action matrix at row `(3, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_7_1 : literalAction (3, 1) 1 = (-238187 / 10000000) := rfl

/-- Exact entry of the rational signed prefix matrix at row `(0, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_0_0 : literalPrefix (0, 0) 0 = (7009 / 1000000) := rfl

/-- Exact entry of the rational signed prefix matrix at row `(0, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_0_1 : literalPrefix (0, 0) 1 = (36363 / 5000000) := rfl

/-- Exact entry of the rational signed prefix matrix at row `(0, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_1_0 : literalPrefix (0, 1) 0 = 0 := rfl

/-- Exact entry of the rational signed prefix matrix at row `(0, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_1_1 : literalPrefix (0, 1) 1 = (-88961 / 5000000) := rfl

/-- Exact entry of the rational signed prefix matrix at row `(1, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_2_0 : literalPrefix (1, 0) 0 = 0 := rfl

/-- Exact entry of the rational signed prefix matrix at row `(1, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_2_1 : literalPrefix (1, 0) 1 = (-36363 / 5000000) := rfl

/-- Exact entry of the rational signed prefix matrix at row `(1, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_3_0 : literalPrefix (1, 1) 0 = 0 := rfl

/-- Exact entry of the rational signed prefix matrix at row `(1, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_3_1 : literalPrefix (1, 1) 1 = (267631 / 5000000) := rfl

/-- Exact entry of the rational signed prefix matrix at row `(2, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_4_0 : literalPrefix (2, 0) 0 = 0 := rfl

/-- Exact entry of the rational signed prefix matrix at row `(2, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_4_1 : literalPrefix (2, 0) 1 = 0 := rfl

/-- Exact entry of the rational signed prefix matrix at row `(2, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_5_0 : literalPrefix (2, 1) 0 = 0 := rfl

/-- Exact entry of the rational signed prefix matrix at row `(2, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_5_1 : literalPrefix (2, 1) 1 = (-238187 / 10000000) := rfl

/-- Exact entry of the leading block of the rational storage matrix at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_0_0 : literalA (0, 0) (0, 0) = (4596577 / 50000000) := rfl

/-- Exact entry of the leading block of the rational storage matrix at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_0_1 : literalA (0, 0) (0, 1) = (-41714243 / 500000000) := rfl

/-- Exact entry of the leading block of the rational storage matrix at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_0_2 : literalA (0, 0) (1, 0) = (-3543031 / 50000000) := rfl

/-- Exact entry of the leading block of the rational storage matrix at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_0_3 : literalA (0, 0) (1, 1) = (113917 / 2500000) := rfl

/-- Exact entry of the leading block of the rational storage matrix at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_1_0 : literalA (0, 1) (0, 0) = (-41714243 / 500000000) := rfl

/-- Exact entry of the leading block of the rational storage matrix at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_1_1 : literalA (0, 1) (0, 1) = (45980937 / 500000000) := rfl

/-- Exact entry of the leading block of the rational storage matrix at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_1_2 : literalA (0, 1) (1, 0) = (75378799 / 1000000000) := rfl

/-- Exact entry of the leading block of the rational storage matrix at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_1_3 : literalA (0, 1) (1, 1) = (-21647613 / 1000000000) := rfl

/-- Exact entry of the leading block of the rational storage matrix at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_2_0 : literalA (1, 0) (0, 0) = (-3543031 / 50000000) := rfl

/-- Exact entry of the leading block of the rational storage matrix at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_2_1 : literalA (1, 0) (0, 1) = (75378799 / 1000000000) := rfl

/-- Exact entry of the leading block of the rational storage matrix at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_2_2 : literalA (1, 0) (1, 0) = (12432659 / 100000000) := rfl

/-- Exact entry of the leading block of the rational storage matrix at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_2_3 : literalA (1, 0) (1, 1) = (-3513713 / 100000000) := rfl

/-- Exact entry of the leading block of the rational storage matrix at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_3_0 : literalA (1, 1) (0, 0) = (113917 / 2500000) := rfl

/-- Exact entry of the leading block of the rational storage matrix at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_3_1 : literalA (1, 1) (0, 1) = (-21647613 / 1000000000) := rfl

/-- Exact entry of the leading block of the rational storage matrix at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_3_2 : literalA (1, 1) (1, 0) = (-3513713 / 100000000) := rfl

/-- Exact entry of the leading block of the rational storage matrix at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_3_3 : literalA (1, 1) (1, 1) = (49850477 / 500000000) := rfl

/-- Exact entry of the off-diagonal block of the rational storage matrix at row `(0, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_0_0 : literalT (0, 0) 0 = (-87887 / 6250000) := rfl

/-- Exact entry of the off-diagonal block of the rational storage matrix at row `(0, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_0_1 : literalT (0, 0) 1 = (22567143 / 500000000) := rfl

/-- Exact entry of the off-diagonal block of the rational storage matrix at row `(0, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_1_0 : literalT (0, 1) 0 = (8049687 / 1000000000) := rfl

/-- Exact entry of the off-diagonal block of the rational storage matrix at row `(0, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_1_1 : literalT (0, 1) 1 = (-88106461 / 1000000000) := rfl

/-- Exact entry of the off-diagonal block of the rational storage matrix at row `(1, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_2_0 : literalT (1, 0) 0 = (-5346597 / 100000000) := rfl

/-- Exact entry of the off-diagonal block of the rational storage matrix at row `(1, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_2_1 : literalT (1, 0) 1 = (-47514269 / 1000000000) := rfl

/-- Exact entry of the off-diagonal block of the rational storage matrix at row `(1, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_3_0 : literalT (1, 1) 0 = (-1042967 / 100000000) := rfl

/-- Exact entry of the off-diagonal block of the rational storage matrix at row `(1, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_3_1 : literalT (1, 1) 1 = (-24527141 / 1000000000) := rfl

/-- Exact entry of the terminal block of the rational storage matrix at row `0` and column `0`. -/
@[simp] theorem lookup_literalW_0_0 : literalW 0 0 = (6752789 / 100000000) := rfl

/-- Exact entry of the terminal block of the rational storage matrix at row `0` and column `1`. -/
@[simp] theorem lookup_literalW_0_1 : literalW 0 1 = (2379983 / 1000000000) := rfl

/-- Exact entry of the terminal block of the rational storage matrix at row `1` and column `0`. -/
@[simp] theorem lookup_literalW_1_0 : literalW 1 0 = (2379983 / 1000000000) := rfl

/-- Exact entry of the terminal block of the rational storage matrix at row `1` and column `1`. -/
@[simp] theorem lookup_literalW_1_1 : literalW 1 1 = (44407451 / 500000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_0_0 : literalP (0, 0) (0, 0) = (4596577 / 50000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_0_1 : literalP (0, 0) (0, 1) = (-41714243 / 500000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_0_2 : literalP (0, 0) (1, 0) = (-3543031 / 50000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_0_3 : literalP (0, 0) (1, 1) = (113917 / 2500000) := rfl

/-- Exact entry of the full rational storage matrix at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_0_4 : literalP (0, 0) (2, 0) = (-87887 / 6250000) := rfl

/-- Exact entry of the full rational storage matrix at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_0_5 : literalP (0, 0) (2, 1) = (22567143 / 500000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_1_0 : literalP (0, 1) (0, 0) = (-41714243 / 500000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_1_1 : literalP (0, 1) (0, 1) = (45980937 / 500000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_1_2 : literalP (0, 1) (1, 0) = (75378799 / 1000000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_1_3 : literalP (0, 1) (1, 1) = (-21647613 / 1000000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_1_4 : literalP (0, 1) (2, 0) = (8049687 / 1000000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_1_5 : literalP (0, 1) (2, 1) = (-88106461 / 1000000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_2_0 : literalP (1, 0) (0, 0) = (-3543031 / 50000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_2_1 : literalP (1, 0) (0, 1) = (75378799 / 1000000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_2_2 : literalP (1, 0) (1, 0) = (12432659 / 100000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_2_3 : literalP (1, 0) (1, 1) = (-3513713 / 100000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_2_4 : literalP (1, 0) (2, 0) = (-5346597 / 100000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_2_5 : literalP (1, 0) (2, 1) = (-47514269 / 1000000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_3_0 : literalP (1, 1) (0, 0) = (113917 / 2500000) := rfl

/-- Exact entry of the full rational storage matrix at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_3_1 : literalP (1, 1) (0, 1) = (-21647613 / 1000000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_3_2 : literalP (1, 1) (1, 0) = (-3513713 / 100000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_3_3 : literalP (1, 1) (1, 1) = (49850477 / 500000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_3_4 : literalP (1, 1) (2, 0) = (-1042967 / 100000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_3_5 : literalP (1, 1) (2, 1) = (-24527141 / 1000000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_4_0 : literalP (2, 0) (0, 0) = (-87887 / 6250000) := rfl

/-- Exact entry of the full rational storage matrix at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_4_1 : literalP (2, 0) (0, 1) = (8049687 / 1000000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_4_2 : literalP (2, 0) (1, 0) = (-5346597 / 100000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_4_3 : literalP (2, 0) (1, 1) = (-1042967 / 100000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_4_4 : literalP (2, 0) (2, 0) = (6752789 / 100000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_4_5 : literalP (2, 0) (2, 1) = (2379983 / 1000000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_5_0 : literalP (2, 1) (0, 0) = (22567143 / 500000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_5_1 : literalP (2, 1) (0, 1) = (-88106461 / 1000000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_5_2 : literalP (2, 1) (1, 0) = (-47514269 / 1000000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_5_3 : literalP (2, 1) (1, 1) = (-24527141 / 1000000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_5_4 : literalP (2, 1) (2, 0) = (2379983 / 1000000000) := rfl

/-- Exact entry of the full rational storage matrix at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_5_5 : literalP (2, 1) (2, 1) = (44407451 / 500000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(none, none)`. -/
@[simp] theorem lookup_literalMuF_0_0 : literalMu .F none none = 0 := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(none, some 0)`. -/
@[simp] theorem lookup_literalMuF_0_1 : literalMu .F none (some 0) = (394093 / 100000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(none, some 1)`. -/
@[simp] theorem lookup_literalMuF_0_2 : literalMu .F none (some 1) = (60309 / 20000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 0, none)`. -/
@[simp] theorem lookup_literalMuF_1_0 : literalMu .F (some 0) none = (1717 / 100000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 0, some 0)`. -/
@[simp] theorem lookup_literalMuF_1_1 : literalMu .F (some 0) (some 0) = 0 := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 0, some 1)`. -/
@[simp] theorem lookup_literalMuF_1_2 : literalMu .F (some 0) (some 1) = (418251 / 20000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 1, none)`. -/
@[simp] theorem lookup_literalMuF_2_0 : literalMu .F (some 1) none = (1121 / 100000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 1, some 0)`. -/
@[simp] theorem lookup_literalMuF_2_1 : literalMu .F (some 1) (some 0) = (5193879 / 100000000) := rfl

/-- Exact rational `F` interpolation weight for the ordered pair `(some 1, some 1)`. -/
@[simp] theorem lookup_literalMuF_2_2 : literalMu .F (some 1) (some 1) = 0 := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(none, none)`. -/
@[simp] theorem lookup_literalMuJ_0_0 : literalMu .J none none = 0 := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(none, some 0)`. -/
@[simp] theorem lookup_literalMuJ_0_1 : literalMu .J none (some 0) = (93889 / 25000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(none, some 1)`. -/
@[simp] theorem lookup_literalMuJ_0_2 : literalMu .J none (some 1) = (9999 / 3125000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 0, none)`. -/
@[simp] theorem lookup_literalMuJ_1_0 : literalMu .J (some 0) none = (2033 / 100000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 0, some 0)`. -/
@[simp] theorem lookup_literalMuJ_1_1 : literalMu .J (some 0) (some 0) = 0 := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 0, some 1)`. -/
@[simp] theorem lookup_literalMuJ_1_2 : literalMu .J (some 0) (some 1) = (1371209 / 50000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 1, none)`. -/
@[simp] theorem lookup_literalMuJ_2_0 : literalMu .J (some 1) none = (691 / 100000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 1, some 0)`. -/
@[simp] theorem lookup_literalMuJ_2_1 : literalMu .J (some 1) (some 0) = (1343899 / 20000000) := rfl

/-- Exact rational `J` interpolation weight for the ordered pair `(some 1, some 1)`. -/
@[simp] theorem lookup_literalMuJ_2_2 : literalMu .J (some 1) (some 1) = 0 := rfl

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.MatrixBridge

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_0_0 : literalQ (0, 0) (0, 0) = (-13693331 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_0_1 : literalQ (0, 0) (0, 1) = (-43259 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_0_2 : literalQ (0, 0) (1, 0) = (13693331 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_0_3 : literalQ (0, 0) (1, 1) = (-129371721 / 1250000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_0_4 : literalQ (0, 0) (2, 0) = (21505073 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_0_5 : literalQ (0, 0) (2, 1) = (-1874840903 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_0_6 : literalQ (0, 0) (3, 0) = (-1806891 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_0_7 : literalQ (0, 0) (3, 1) = (-73269241 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_0_8 : literalQ (0, 0) (4, 0) = (-85743 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_0_9 : literalQ (0, 0) (4, 1) = (235526087 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_0_10 : literalQ (0, 0) (5, 0) = (146951 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_0_11 : literalQ (0, 0) (5, 1) = (-15144793 / 4000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_0_12 : literalQ (0, 0) (6, 0) = (433859 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_0_13 : literalQ (0, 0) (6, 1) = (81180629 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_0_14 : literalQ (0, 0) (7, 0) = (-113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_0_15 : literalQ (0, 0) (7, 1) = (-13481099 / 4000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_1_0 : literalQ (0, 1) (0, 0) = (-43259 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_1_1 : literalQ (0, 1) (0, 1) = (-13683331 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_1_2 : literalQ (0, 1) (1, 0) = (2217919 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_1_3 : literalQ (0, 1) (1, 1) = (176013303 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_1_4 : literalQ (0, 1) (2, 0) = (-2407533 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_1_5 : literalQ (0, 1) (2, 1) = (21505073 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_1_6 : literalQ (0, 1) (3, 0) = (-1129307 / 25000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_1_7 : literalQ (0, 1) (3, 1) = (-36634477 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_1_8 : literalQ (0, 1) (4, 0) = (-85743 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_1_9 : literalQ (0, 1) (4, 1) = (235526361 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_1_10 : literalQ (0, 1) (5, 0) = (146951 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_1_11 : literalQ (0, 1) (5, 1) = (-29594789 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_1_12 : literalQ (0, 1) (6, 0) = (433859 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_1_13 : literalQ (0, 1) (6, 1) = (15330637 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_1_14 : literalQ (0, 1) (7, 0) = (-113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(0, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_1_15 : literalQ (0, 1) (7, 1) = (-536591 / 625000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_2_0 : literalQ (1, 0) (0, 0) = (13693331 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_2_1 : literalQ (1, 0) (0, 1) = (2217919 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_2_2 : literalQ (1, 0) (1, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_2_3 : literalQ (1, 0) (1, 1) = (189436173 / 1250000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_2_4 : literalQ (1, 0) (2, 0) = (-2223883 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_2_5 : literalQ (1, 0) (2, 1) = (2913406603 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_2_6 : literalQ (1, 0) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_2_7 : literalQ (1, 0) (3, 1) = (2223883 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_2_8 : literalQ (1, 0) (4, 0) = (-1179711 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_2_9 : literalQ (1, 0) (4, 1) = (-1179711 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_2_10 : literalQ (1, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_2_11 : literalQ (1, 0) (5, 1) = (1179711 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_2_12 : literalQ (1, 0) (6, 0) = (-113429 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_2_13 : literalQ (1, 0) (6, 1) = (-113429 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_2_14 : literalQ (1, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(1, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_2_15 : literalQ (1, 0) (7, 1) = (113429 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_3_0 : literalQ (1, 1) (0, 0) = (-129371721 / 1250000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_3_1 : literalQ (1, 1) (0, 1) = (176013303 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_3_2 : literalQ (1, 1) (1, 0) = (189436173 / 1250000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_3_3 : literalQ (1, 1) (1, 1) = (1192319797 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_3_4 : literalQ (1, 1) (2, 0) = (-2151573417 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_3_5 : literalQ (1, 1) (2, 1) = (-14235339 / 4000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_3_6 : literalQ (1, 1) (3, 0) = (903445413 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_3_7 : literalQ (1, 1) (3, 1) = (-2006061651 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_3_8 : literalQ (1, 1) (4, 0) = (237754557 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_3_9 : literalQ (1, 1) (4, 1) = (-3730101 / 5000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_3_10 : literalQ (1, 1) (5, 0) = (-146951 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_3_11 : literalQ (1, 1) (5, 1) = (-161416379 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_3_12 : literalQ (1, 1) (6, 0) = (12534043 / 4000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_3_13 : literalQ (1, 1) (6, 1) = (-9450051 / 4000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_3_14 : literalQ (1, 1) (7, 0) = (113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(1, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_3_15 : literalQ (1, 1) (7, 1) = (-88885203 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_4_0 : literalQ (2, 0) (0, 0) = (21505073 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_4_1 : literalQ (2, 0) (0, 1) = (-2407533 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_4_2 : literalQ (2, 0) (1, 0) = (-2223883 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_4_3 : literalQ (2, 0) (1, 1) = (-2151573417 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_4_4 : literalQ (2, 0) (2, 0) = (-5192829 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_4_5 : literalQ (2, 0) (2, 1) = (-4154263 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_4_6 : literalQ (2, 0) (3, 0) = (5192829 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_4_7 : literalQ (2, 0) (3, 1) = (135013641 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_4_8 : literalQ (2, 0) (4, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_4_9 : literalQ (2, 0) (4, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_4_10 : literalQ (2, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_4_11 : literalQ (2, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_4_12 : literalQ (2, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_4_13 : literalQ (2, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_4_14 : literalQ (2, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_4_15 : literalQ (2, 0) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_5_0 : literalQ (2, 1) (0, 0) = (-1874840903 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_5_1 : literalQ (2, 1) (0, 1) = (21505073 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_5_2 : literalQ (2, 1) (1, 0) = (2913406603 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_5_3 : literalQ (2, 1) (1, 1) = (-14235339 / 4000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_5_4 : literalQ (2, 1) (2, 0) = (-4154263 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_5_5 : literalQ (2, 1) (2, 1) = (-5192829 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_5_6 : literalQ (2, 1) (3, 0) = (5192829 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_5_7 : literalQ (2, 1) (3, 1) = (67506777 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_5_8 : literalQ (2, 1) (4, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_5_9 : literalQ (2, 1) (4, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_5_10 : literalQ (2, 1) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_5_11 : literalQ (2, 1) (5, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_5_12 : literalQ (2, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_5_13 : literalQ (2, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_5_14 : literalQ (2, 1) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(2, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_5_15 : literalQ (2, 1) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_6_0 : literalQ (3, 0) (0, 0) = (-1806891 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_6_1 : literalQ (3, 0) (0, 1) = (-1129307 / 25000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_6_2 : literalQ (3, 0) (1, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_6_3 : literalQ (3, 0) (1, 1) = (903445413 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_6_4 : literalQ (3, 0) (2, 0) = (5192829 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_6_5 : literalQ (3, 0) (2, 1) = (5192829 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_6_6 : literalQ (3, 0) (3, 0) = (-1351203 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_6_7 : literalQ (3, 0) (3, 1) = (-6544031 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_6_8 : literalQ (3, 0) (4, 0) = (1351203 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_6_9 : literalQ (3, 0) (4, 1) = (17565813 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_6_10 : literalQ (3, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_6_11 : literalQ (3, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_6_12 : literalQ (3, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_6_13 : literalQ (3, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_6_14 : literalQ (3, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_6_15 : literalQ (3, 0) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_7_0 : literalQ (3, 1) (0, 0) = (-73269241 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_7_1 : literalQ (3, 1) (0, 1) = (-36634477 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_7_2 : literalQ (3, 1) (1, 0) = (2223883 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_7_3 : literalQ (3, 1) (1, 1) = (-2006061651 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_7_4 : literalQ (3, 1) (2, 0) = (135013641 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_7_5 : literalQ (3, 1) (2, 1) = (67506777 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_7_6 : literalQ (3, 1) (3, 0) = (-6544031 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_7_7 : literalQ (3, 1) (3, 1) = (384215973 / 5000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_7_8 : literalQ (3, 1) (4, 0) = (1351203 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_7_9 : literalQ (3, 1) (4, 1) = (17565639 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_7_10 : literalQ (3, 1) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_7_11 : literalQ (3, 1) (5, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_7_12 : literalQ (3, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_7_13 : literalQ (3, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_7_14 : literalQ (3, 1) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(3, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_7_15 : literalQ (3, 1) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_8_0 : literalQ (4, 0) (0, 0) = (-85743 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_8_1 : literalQ (4, 0) (0, 1) = (-85743 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_8_2 : literalQ (4, 0) (1, 0) = (-1179711 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_8_3 : literalQ (4, 0) (1, 1) = (237754557 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_8_4 : literalQ (4, 0) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_8_5 : literalQ (4, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_8_6 : literalQ (4, 0) (3, 0) = (1351203 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_8_7 : literalQ (4, 0) (3, 1) = (1351203 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_8_8 : literalQ (4, 0) (4, 0) = (-3 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_8_9 : literalQ (4, 0) (4, 1) = (-675607 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_8_10 : literalQ (4, 0) (5, 0) = (3 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_8_11 : literalQ (4, 0) (5, 1) = (33 / 4000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_8_12 : literalQ (4, 0) (6, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_8_13 : literalQ (4, 0) (6, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_8_14 : literalQ (4, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_8_15 : literalQ (4, 0) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_9_0 : literalQ (4, 1) (0, 0) = (235526087 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_9_1 : literalQ (4, 1) (0, 1) = (235526361 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_9_2 : literalQ (4, 1) (1, 0) = (-1179711 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_9_3 : literalQ (4, 1) (1, 1) = (-3730101 / 5000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_9_4 : literalQ (4, 1) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_9_5 : literalQ (4, 1) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_9_6 : literalQ (4, 1) (3, 0) = (17565813 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_9_7 : literalQ (4, 1) (3, 1) = (17565639 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_9_8 : literalQ (4, 1) (4, 0) = (-675607 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_9_9 : literalQ (4, 1) (4, 1) = (117554061 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_9_10 : literalQ (4, 1) (5, 0) = (3 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_9_11 : literalQ (4, 1) (5, 1) = (39 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_9_12 : literalQ (4, 1) (6, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_9_13 : literalQ (4, 1) (6, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_9_14 : literalQ (4, 1) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(4, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_9_15 : literalQ (4, 1) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_10_0 : literalQ (5, 0) (0, 0) = (146951 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_10_1 : literalQ (5, 0) (0, 1) = (146951 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_10_2 : literalQ (5, 0) (1, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_10_3 : literalQ (5, 0) (1, 1) = (-146951 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_10_4 : literalQ (5, 0) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_10_5 : literalQ (5, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_10_6 : literalQ (5, 0) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_10_7 : literalQ (5, 0) (3, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_10_8 : literalQ (5, 0) (4, 0) = (3 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_10_9 : literalQ (5, 0) (4, 1) = (3 / 100000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_10_10 : literalQ (5, 0) (5, 0) = (-58781 / 10000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_10_11 : literalQ (5, 0) (5, 1) = (-1010283 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_10_12 : literalQ (5, 0) (6, 0) = (58781 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_10_13 : literalQ (5, 0) (6, 1) = (22026371 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_10_14 : literalQ (5, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_10_15 : literalQ (5, 0) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_11_0 : literalQ (5, 1) (0, 0) = (-15144793 / 4000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_11_1 : literalQ (5, 1) (0, 1) = (-29594789 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_11_2 : literalQ (5, 1) (1, 0) = (1179711 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_11_3 : literalQ (5, 1) (1, 1) = (-161416379 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_11_4 : literalQ (5, 1) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_11_5 : literalQ (5, 1) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_11_6 : literalQ (5, 1) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_11_7 : literalQ (5, 1) (3, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_11_8 : literalQ (5, 1) (4, 0) = (33 / 4000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_11_9 : literalQ (5, 1) (4, 1) = (39 / 10000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_11_10 : literalQ (5, 1) (5, 0) = (-1010283 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_11_11 : literalQ (5, 1) (5, 1) = (-29390239 / 5000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_11_12 : literalQ (5, 1) (6, 0) = (58781 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_11_13 : literalQ (5, 1) (6, 1) = (764153 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_11_14 : literalQ (5, 1) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(5, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_11_15 : literalQ (5, 1) (7, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_12_0 : literalQ (6, 0) (0, 0) = (433859 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_12_1 : literalQ (6, 0) (0, 1) = (433859 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_12_2 : literalQ (6, 0) (1, 0) = (-113429 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_12_3 : literalQ (6, 0) (1, 1) = (12534043 / 4000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_12_4 : literalQ (6, 0) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_12_5 : literalQ (6, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_12_6 : literalQ (6, 0) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_12_7 : literalQ (6, 0) (3, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_12_8 : literalQ (6, 0) (4, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_12_9 : literalQ (6, 0) (4, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_12_10 : literalQ (6, 0) (5, 0) = (58781 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_12_11 : literalQ (6, 0) (5, 1) = (58781 / 20000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_12_12 : literalQ (6, 0) (6, 0) = (-113631 / 25000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_12_13 : literalQ (6, 0) (6, 1) = (-919449 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_12_14 : literalQ (6, 0) (7, 0) = (113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_12_15 : literalQ (6, 0) (7, 1) = (11228679 / 4000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_13_0 : literalQ (6, 1) (0, 0) = (81180629 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_13_1 : literalQ (6, 1) (0, 1) = (15330637 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_13_2 : literalQ (6, 1) (1, 0) = (-113429 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_13_3 : literalQ (6, 1) (1, 1) = (-9450051 / 4000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_13_4 : literalQ (6, 1) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_13_5 : literalQ (6, 1) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_13_6 : literalQ (6, 1) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_13_7 : literalQ (6, 1) (3, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_13_8 : literalQ (6, 1) (4, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_13_9 : literalQ (6, 1) (4, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_13_10 : literalQ (6, 1) (5, 0) = (22026371 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_13_11 : literalQ (6, 1) (5, 1) = (764153 / 2000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_13_12 : literalQ (6, 1) (6, 0) = (-919449 / 200000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_13_13 : literalQ (6, 1) (6, 1) = (568707 / 1000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_13_14 : literalQ (6, 1) (7, 0) = (113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(6, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_13_15 : literalQ (6, 1) (7, 1) = (1477203 / 5000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_14_0 : literalQ (7, 0) (0, 0) = (-113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_14_1 : literalQ (7, 0) (0, 1) = (-113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_14_2 : literalQ (7, 0) (1, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_14_3 : literalQ (7, 0) (1, 1) = (113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_14_4 : literalQ (7, 0) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_14_5 : literalQ (7, 0) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_14_6 : literalQ (7, 0) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_14_7 : literalQ (7, 0) (3, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_14_8 : literalQ (7, 0) (4, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_14_9 : literalQ (7, 0) (4, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_14_10 : literalQ (7, 0) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_14_11 : literalQ (7, 0) (5, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_14_12 : literalQ (7, 0) (6, 0) = (113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_14_13 : literalQ (7, 0) (6, 1) = (113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_14_14 : literalQ (7, 0) (7, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 0)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_14_15 : literalQ (7, 0) (7, 1) = (-113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_15_0 : literalQ (7, 1) (0, 0) = (-13481099 / 4000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_15_1 : literalQ (7, 1) (0, 1) = (-536591 / 625000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_15_2 : literalQ (7, 1) (1, 0) = (113429 / 40000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_15_3 : literalQ (7, 1) (1, 1) = (-88885203 / 20000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_15_4 : literalQ (7, 1) (2, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_15_5 : literalQ (7, 1) (2, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_15_6 : literalQ (7, 1) (3, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_15_7 : literalQ (7, 1) (3, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalQ_15_8 : literalQ (7, 1) (4, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalQ_15_9 : literalQ (7, 1) (4, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalQ_15_10 : literalQ (7, 1) (5, 0) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalQ_15_11 : literalQ (7, 1) (5, 1) = 0 := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalQ_15_12 : literalQ (7, 1) (6, 0) = (11228679 / 4000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalQ_15_13 : literalQ (7, 1) (6, 1) = (1477203 / 5000000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(7, 0)`. -/
@[simp] theorem lookup_literalQ_15_14 : literalQ (7, 1) (7, 0) = (-113631 / 50000000) := rfl

/-- Exact entry of the rational supply matrix at row `(7, 1)` and column `(7, 1)`. -/
@[simp] theorem lookup_literalQ_15_15 : literalQ (7, 1) (7, 1) = (9885897 / 2500000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(0, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_0_0 : literalAction (0, 0) 0 = (-41353 / 10000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(0, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_0_1 : literalAction (0, 0) 1 = (-962201581 / 5000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(0, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_1_0 : literalAction (0, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(0, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_1_1 : literalAction (0, 1) 1 = (-17094231 / 2000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(1, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_2_0 : literalAction (1, 0) 0 = (41353 / 10000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(1, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_2_1 : literalAction (1, 0) 1 = (8165286371 / 20000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(1, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_3_0 : literalAction (1, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(1, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_3_1 : literalAction (1, 1) 1 = (17094231 / 2000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(2, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_4_0 : literalAction (2, 0) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(2, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_4_1 : literalAction (2, 0) 1 = (-135451393 / 625000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(2, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_5_0 : literalAction (2, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(2, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_5_1 : literalAction (2, 1) 1 = (137212559 / 20000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(3, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_6_0 : literalAction (3, 0) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(3, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_6_1 : literalAction (3, 0) 1 = (-126337387 / 10000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(3, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_7_0 : literalAction (3, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(3, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_7_1 : literalAction (3, 1) 1 = (-2436797 / 125000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(4, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_8_0 : literalAction (4, 0) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(4, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_8_1 : literalAction (4, 0) 1 = (110302511 / 10000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(4, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_9_0 : literalAction (4, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(4, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_9_1 : literalAction (4, 1) 1 = (118319949 / 5000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(5, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_10_0 : literalAction (5, 0) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(5, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_10_1 : literalAction (5, 0) 1 = (-79001329 / 20000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(5, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_11_0 : literalAction (5, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(5, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_11_1 : literalAction (5, 1) 1 = (-66105061 / 4000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(6, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_12_0 : literalAction (6, 0) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(6, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_12_1 : literalAction (6, 0) 1 = (12903561 / 2000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(6, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_13_0 : literalAction (6, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(6, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_13_1 : literalAction (6, 1) 1 = (130980597 / 20000000000) := rfl

/-- Exact entry of the constant-mode action matrix at row `(7, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_14_0 : literalAction (7, 0) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(7, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_14_1 : literalAction (7, 0) 1 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(7, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_15_0 : literalAction (7, 1) 0 = 0 := rfl

/-- Exact entry of the constant-mode action matrix at row `(7, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_15_1 : literalAction (7, 1) 1 = (-21060127 / 20000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(0, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_0_0 : literalPrefix (0, 0) 0 = (41353 / 10000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(0, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_0_1 : literalPrefix (0, 0) 1 = (962201581 / 5000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(0, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_1_0 : literalPrefix (0, 1) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(0, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_1_1 : literalPrefix (0, 1) 1 = (17094231 / 2000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(1, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_2_0 : literalPrefix (1, 0) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(1, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_2_1 : literalPrefix (1, 0) 1 = (-4316480047 / 20000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(1, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_3_0 : literalPrefix (1, 1) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(1, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_3_1 : literalPrefix (1, 1) 1 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(2, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_4_0 : literalPrefix (2, 0) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(2, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_4_1 : literalPrefix (2, 0) 1 = (17964529 / 20000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(2, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_5_0 : literalPrefix (2, 1) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(2, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_5_1 : literalPrefix (2, 1) 1 = (-137212559 / 20000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(3, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_6_0 : literalPrefix (3, 0) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(3, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_6_1 : literalPrefix (3, 0) 1 = (270639303 / 20000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(3, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_7_0 : literalPrefix (3, 1) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(3, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_7_1 : literalPrefix (3, 1) 1 = (252674961 / 20000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(4, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_8_0 : literalPrefix (4, 0) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(4, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_8_1 : literalPrefix (4, 0) 1 = (50034281 / 20000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(4, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_9_0 : literalPrefix (4, 1) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(4, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_9_1 : literalPrefix (4, 1) 1 = (-44120967 / 4000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(5, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_10_0 : literalPrefix (5, 0) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(5, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_10_1 : literalPrefix (5, 0) 1 = (12903561 / 2000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(5, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_11_0 : literalPrefix (5, 1) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(5, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_11_1 : literalPrefix (5, 1) 1 = (10992047 / 2000000000) := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(6, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_12_0 : literalPrefix (6, 0) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(6, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_12_1 : literalPrefix (6, 0) 1 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(6, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_13_0 : literalPrefix (6, 1) 0 = 0 := rfl

/-- Exact entry of the signed cumulative prefix matrix at row `(6, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_13_1 : literalPrefix (6, 1) 1 = (-21060127 / 20000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_0_0 : literalA (0, 0) (0, 0) = (12724191 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_0_1 : literalA (0, 0) (0, 1) = (-79481 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_0_2 : literalA (0, 0) (1, 0) = (-6059911 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_0_3 : literalA (0, 0) (1, 1) = (2160136253 / 20000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_0_4 : literalA (0, 0) (2, 0) = (-10130007 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_0_5 : literalA (0, 0) (2, 1) = (1819261671 / 20000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_0_6 : literalA (0, 0) (3, 0) = (3883403 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_0_7 : literalA (0, 0) (3, 1) = (673 / 6250000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_0_8 : literalA (0, 0) (4, 0) = (974541 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_0_9 : literalA (0, 0) (4, 1) = (-88693 / 10000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_0_10 : literalA (0, 0) (5, 0) = (-465959 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_0_11 : literalA (0, 0) (5, 1) = (185001 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_1_0 : literalA (0, 1) (0, 0) = (-79481 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_1_1 : literalA (0, 1) (0, 1) = (271340051 / 2000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_1_2 : literalA (0, 1) (1, 0) = (-66967799 / 1250000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_1_3 : literalA (0, 1) (1, 1) = (-739513 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_1_4 : literalA (0, 1) (2, 0) = (1451139 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_1_5 : literalA (0, 1) (2, 1) = (-5325517 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_1_6 : literalA (0, 1) (3, 0) = (98106823 / 2500000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_1_7 : literalA (0, 1) (3, 1) = (187427 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_1_8 : literalA (0, 1) (4, 0) = (371951 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_1_9 : literalA (0, 1) (4, 1) = (-57891 / 5000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_1_10 : literalA (0, 1) (5, 0) = (-33221 / 25000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_1_11 : literalA (0, 1) (5, 1) = (256737 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_2_0 : literalA (1, 0) (0, 0) = (-6059911 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_2_1 : literalA (1, 0) (0, 1) = (-66967799 / 1250000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_2_2 : literalA (1, 0) (1, 0) = (5751691 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_2_3 : literalA (1, 0) (1, 1) = (-3148276263 / 20000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_2_4 : literalA (1, 0) (2, 0) = (-418601 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_2_5 : literalA (1, 0) (2, 1) = (-3385561 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_2_6 : literalA (1, 0) (3, 0) = (-4561989 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_2_7 : literalA (1, 0) (3, 1) = (1788909 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_2_8 : literalA (1, 0) (4, 0) = (3041923 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_2_9 : literalA (1, 0) (4, 1) = (260221 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_2_10 : literalA (1, 0) (5, 0) = (372293 / 20000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_2_11 : literalA (1, 0) (5, 1) = (-1109939 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_3_0 : literalA (1, 1) (0, 0) = (2160136253 / 20000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_3_1 : literalA (1, 1) (0, 1) = (-739513 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_3_2 : literalA (1, 1) (1, 0) = (-3148276263 / 20000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_3_3 : literalA (1, 1) (1, 1) = (1339061 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_3_4 : literalA (1, 1) (2, 0) = (2591311 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_3_5 : literalA (1, 1) (2, 1) = (-175789 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_3_6 : literalA (1, 1) (3, 0) = (-575677 / 25000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_3_7 : literalA (1, 1) (3, 1) = (-82157 / 25000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_3_8 : literalA (1, 1) (4, 0) = (11731 / 625000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_3_9 : literalA (1, 1) (4, 1) = (20659 / 12500000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_3_10 : literalA (1, 1) (5, 0) = (13443341 / 2000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_3_11 : literalA (1, 1) (5, 1) = (-53563 / 20000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_4_0 : literalA (2, 0) (0, 0) = (-10130007 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_4_1 : literalA (2, 0) (0, 1) = (1451139 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_4_2 : literalA (2, 0) (1, 0) = (-418601 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_4_3 : literalA (2, 0) (1, 1) = (2591311 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_4_4 : literalA (2, 0) (2, 0) = (965623 / 5000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_4_5 : literalA (2, 0) (2, 1) = (-1189840871 / 20000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_4_6 : literalA (2, 0) (3, 0) = (-3338767 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_4_7 : literalA (2, 0) (3, 1) = (-191363 / 6250000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_4_8 : literalA (2, 0) (4, 0) = (-7700413 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_4_9 : literalA (2, 0) (4, 1) = (203753 / 6250000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_4_10 : literalA (2, 0) (5, 0) = (26543 / 10000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_4_11 : literalA (2, 0) (5, 1) = (-213763 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_5_0 : literalA (2, 1) (0, 0) = (1819261671 / 20000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_5_1 : literalA (2, 1) (0, 1) = (-5325517 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_5_2 : literalA (2, 1) (1, 0) = (-3385561 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_5_3 : literalA (2, 1) (1, 1) = (-175789 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_5_4 : literalA (2, 1) (2, 0) = (-1189840871 / 20000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_5_5 : literalA (2, 1) (2, 1) = (2235571641 / 20000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_5_6 : literalA (2, 1) (3, 0) = (13901 / 1250000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_5_7 : literalA (2, 1) (3, 1) = (-334151 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_5_8 : literalA (2, 1) (4, 0) = (-921207 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_5_9 : literalA (2, 1) (4, 1) = (-41759 / 20000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_5_10 : literalA (2, 1) (5, 0) = (44041 / 20000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_5_11 : literalA (2, 1) (5, 1) = (1547 / 2000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_6_0 : literalA (3, 0) (0, 0) = (3883403 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_6_1 : literalA (3, 0) (0, 1) = (98106823 / 2500000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_6_2 : literalA (3, 0) (1, 0) = (-4561989 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_6_3 : literalA (3, 0) (1, 1) = (-575677 / 25000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_6_4 : literalA (3, 0) (2, 0) = (-3338767 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_6_5 : literalA (3, 0) (2, 1) = (13901 / 1250000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_6_6 : literalA (3, 0) (3, 0) = (864783 / 6250000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_6_7 : literalA (3, 0) (3, 1) = (-33229 / 3125000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_6_8 : literalA (3, 0) (4, 0) = (-577267 / 20000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_6_9 : literalA (3, 0) (4, 1) = (-1317233 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_6_10 : literalA (3, 0) (5, 0) = (-1747797 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_6_11 : literalA (3, 0) (5, 1) = (583450519 / 20000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_7_0 : literalA (3, 1) (0, 0) = (673 / 6250000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_7_1 : literalA (3, 1) (0, 1) = (187427 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_7_2 : literalA (3, 1) (1, 0) = (1788909 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_7_3 : literalA (3, 1) (1, 1) = (-82157 / 25000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_7_4 : literalA (3, 1) (2, 0) = (-191363 / 6250000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_7_5 : literalA (3, 1) (2, 1) = (-334151 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_7_6 : literalA (3, 1) (3, 0) = (-33229 / 3125000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_7_7 : literalA (3, 1) (3, 1) = (556338561 / 20000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_7_8 : literalA (3, 1) (4, 0) = (70599 / 10000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_7_9 : literalA (3, 1) (4, 1) = (-334773 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_7_10 : literalA (3, 1) (5, 0) = (-170003 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_7_11 : literalA (3, 1) (5, 1) = (-23377 / 25000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_8_0 : literalA (4, 0) (0, 0) = (974541 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_8_1 : literalA (4, 0) (0, 1) = (371951 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_8_2 : literalA (4, 0) (1, 0) = (3041923 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_8_3 : literalA (4, 0) (1, 1) = (11731 / 625000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_8_4 : literalA (4, 0) (2, 0) = (-7700413 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_8_5 : literalA (4, 0) (2, 1) = (-921207 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_8_6 : literalA (4, 0) (3, 0) = (-577267 / 20000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_8_7 : literalA (4, 0) (3, 1) = (70599 / 10000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_8_8 : literalA (4, 0) (4, 0) = (4798361 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_8_9 : literalA (4, 0) (4, 1) = (-81723 / 20000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_8_10 : literalA (4, 0) (5, 0) = (-1147467 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_8_11 : literalA (4, 0) (5, 1) = (-384899519 / 20000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_9_0 : literalA (4, 1) (0, 0) = (-88693 / 10000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_9_1 : literalA (4, 1) (0, 1) = (-57891 / 5000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_9_2 : literalA (4, 1) (1, 0) = (260221 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_9_3 : literalA (4, 1) (1, 1) = (20659 / 12500000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_9_4 : literalA (4, 1) (2, 0) = (203753 / 6250000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_9_5 : literalA (4, 1) (2, 1) = (-41759 / 20000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_9_6 : literalA (4, 1) (3, 0) = (-1317233 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_9_7 : literalA (4, 1) (3, 1) = (-334773 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_9_8 : literalA (4, 1) (4, 0) = (-81723 / 20000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_9_9 : literalA (4, 1) (4, 1) = (55243993 / 4000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_9_10 : literalA (4, 1) (5, 0) = (210789 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_9_11 : literalA (4, 1) (5, 1) = (-641847 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_10_0 : literalA (5, 0) (0, 0) = (-465959 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_10_1 : literalA (5, 0) (0, 1) = (-33221 / 25000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_10_2 : literalA (5, 0) (1, 0) = (372293 / 20000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_10_3 : literalA (5, 0) (1, 1) = (13443341 / 2000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_10_4 : literalA (5, 0) (2, 0) = (26543 / 10000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_10_5 : literalA (5, 0) (2, 1) = (44041 / 20000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_10_6 : literalA (5, 0) (3, 0) = (-1747797 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_10_7 : literalA (5, 0) (3, 1) = (-170003 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_10_8 : literalA (5, 0) (4, 0) = (-1147467 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_10_9 : literalA (5, 0) (4, 1) = (210789 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_10_10 : literalA (5, 0) (5, 0) = (639529 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_10_11 : literalA (5, 0) (5, 1) = (-17693 / 10000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_11_0 : literalA (5, 1) (0, 0) = (185001 / 50000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_11_1 : literalA (5, 1) (0, 1) = (256737 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_11_2 : literalA (5, 1) (1, 0) = (-1109939 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_11_3 : literalA (5, 1) (1, 1) = (-53563 / 20000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalA_11_4 : literalA (5, 1) (2, 0) = (-213763 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalA_11_5 : literalA (5, 1) (2, 1) = (1547 / 2000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalA_11_6 : literalA (5, 1) (3, 0) = (583450519 / 20000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalA_11_7 : literalA (5, 1) (3, 1) = (-23377 / 25000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalA_11_8 : literalA (5, 1) (4, 0) = (-384899519 / 20000000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalA_11_9 : literalA (5, 1) (4, 1) = (-641847 / 100000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalA_11_10 : literalA (5, 1) (5, 0) = (-17693 / 10000000) := rfl

/-- Exact entry of the leading storage matrix block at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalA_11_11 : literalA (5, 1) (5, 1) = (34320347 / 2000000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(0, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_0_0 : literalT (0, 0) 0 = (-46769 / 100000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(0, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_0_1 : literalT (0, 0) 1 = (3041 / 25000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(0, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_1_0 : literalT (0, 1) 0 = (-98093 / 100000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(0, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_1_1 : literalT (0, 1) 1 = (-76011 / 12500000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(1, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_2_0 : literalT (1, 0) 0 = (-20107 / 2500000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(1, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_2_1 : literalT (1, 0) 1 = (86933 / 50000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(1, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_3_0 : literalT (1, 1) 0 = (-488341 / 100000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(1, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_3_1 : literalT (1, 1) 1 = (183201 / 100000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(2, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_4_0 : literalT (2, 0) 0 = (1004949 / 50000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(2, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_4_1 : literalT (2, 0) 1 = (-579211 / 100000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(2, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_5_0 : literalT (2, 1) 0 = (374293 / 50000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(2, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_5_1 : literalT (2, 1) 1 = (-30781 / 50000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(3, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_6_0 : literalT (3, 0) 0 = (-311527 / 50000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(3, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_6_1 : literalT (3, 0) 1 = (-599907 / 100000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(3, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_7_0 : literalT (3, 1) 0 = (563 / 100000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(3, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_7_1 : literalT (3, 1) 1 = (54239 / 100000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(4, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_8_0 : literalT (4, 0) 0 = (-1878971 / 100000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(4, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_8_1 : literalT (4, 0) 1 = (1470797 / 100000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(4, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_9_0 : literalT (4, 1) 0 = (-2959 / 25000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(4, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_9_1 : literalT (4, 1) 1 = (7153 / 25000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(5, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_10_0 : literalT (5, 0) 0 = (421229 / 100000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(5, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_10_1 : literalT (5, 0) 1 = (-37791 / 20000000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(5, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_11_0 : literalT (5, 1) 0 = (1103 / 800000) := rfl

/-- Exact entry of the off-diagonal storage matrix block at row `(5, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_11_1 : literalT (5, 1) 1 = (-124333 / 25000000) := rfl

/-- Exact entry of the terminal storage matrix block at row `0` and column `0`. -/
@[simp] theorem lookup_literalW_0_0 : literalW 0 0 = (921947 / 100000000) := rfl

/-- Exact entry of the terminal storage matrix block at row `0` and column `1`. -/
@[simp] theorem lookup_literalW_0_1 : literalW 0 1 = (-144377 / 50000000) := rfl

/-- Exact entry of the terminal storage matrix block at row `1` and column `0`. -/
@[simp] theorem lookup_literalW_1_0 : literalW 1 0 = (-144377 / 50000000) := rfl

/-- Exact entry of the terminal storage matrix block at row `1` and column `1`. -/
@[simp] theorem lookup_literalW_1_1 : literalW 1 1 = (159125873 / 20000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_0_0 : literalP (0, 0) (0, 0) = (12724191 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_0_1 : literalP (0, 0) (0, 1) = (-79481 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_0_2 : literalP (0, 0) (1, 0) = (-6059911 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_0_3 : literalP (0, 0) (1, 1) = (2160136253 / 20000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_0_4 : literalP (0, 0) (2, 0) = (-10130007 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_0_5 : literalP (0, 0) (2, 1) = (1819261671 / 20000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_0_6 : literalP (0, 0) (3, 0) = (3883403 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_0_7 : literalP (0, 0) (3, 1) = (673 / 6250000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_0_8 : literalP (0, 0) (4, 0) = (974541 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_0_9 : literalP (0, 0) (4, 1) = (-88693 / 10000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_0_10 : literalP (0, 0) (5, 0) = (-465959 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_0_11 : literalP (0, 0) (5, 1) = (185001 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_0_12 : literalP (0, 0) (6, 0) = (-46769 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_0_13 : literalP (0, 0) (6, 1) = (3041 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_1_0 : literalP (0, 1) (0, 0) = (-79481 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_1_1 : literalP (0, 1) (0, 1) = (271340051 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_1_2 : literalP (0, 1) (1, 0) = (-66967799 / 1250000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_1_3 : literalP (0, 1) (1, 1) = (-739513 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_1_4 : literalP (0, 1) (2, 0) = (1451139 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_1_5 : literalP (0, 1) (2, 1) = (-5325517 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_1_6 : literalP (0, 1) (3, 0) = (98106823 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_1_7 : literalP (0, 1) (3, 1) = (187427 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_1_8 : literalP (0, 1) (4, 0) = (371951 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_1_9 : literalP (0, 1) (4, 1) = (-57891 / 5000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_1_10 : literalP (0, 1) (5, 0) = (-33221 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_1_11 : literalP (0, 1) (5, 1) = (256737 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_1_12 : literalP (0, 1) (6, 0) = (-98093 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(0, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_1_13 : literalP (0, 1) (6, 1) = (-76011 / 12500000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_2_0 : literalP (1, 0) (0, 0) = (-6059911 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_2_1 : literalP (1, 0) (0, 1) = (-66967799 / 1250000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_2_2 : literalP (1, 0) (1, 0) = (5751691 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_2_3 : literalP (1, 0) (1, 1) = (-3148276263 / 20000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_2_4 : literalP (1, 0) (2, 0) = (-418601 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_2_5 : literalP (1, 0) (2, 1) = (-3385561 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_2_6 : literalP (1, 0) (3, 0) = (-4561989 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_2_7 : literalP (1, 0) (3, 1) = (1788909 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_2_8 : literalP (1, 0) (4, 0) = (3041923 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_2_9 : literalP (1, 0) (4, 1) = (260221 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_2_10 : literalP (1, 0) (5, 0) = (372293 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_2_11 : literalP (1, 0) (5, 1) = (-1109939 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_2_12 : literalP (1, 0) (6, 0) = (-20107 / 2500000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_2_13 : literalP (1, 0) (6, 1) = (86933 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_3_0 : literalP (1, 1) (0, 0) = (2160136253 / 20000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_3_1 : literalP (1, 1) (0, 1) = (-739513 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_3_2 : literalP (1, 1) (1, 0) = (-3148276263 / 20000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_3_3 : literalP (1, 1) (1, 1) = (1339061 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_3_4 : literalP (1, 1) (2, 0) = (2591311 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_3_5 : literalP (1, 1) (2, 1) = (-175789 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_3_6 : literalP (1, 1) (3, 0) = (-575677 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_3_7 : literalP (1, 1) (3, 1) = (-82157 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_3_8 : literalP (1, 1) (4, 0) = (11731 / 625000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_3_9 : literalP (1, 1) (4, 1) = (20659 / 12500000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_3_10 : literalP (1, 1) (5, 0) = (13443341 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_3_11 : literalP (1, 1) (5, 1) = (-53563 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_3_12 : literalP (1, 1) (6, 0) = (-488341 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(1, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_3_13 : literalP (1, 1) (6, 1) = (183201 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_4_0 : literalP (2, 0) (0, 0) = (-10130007 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_4_1 : literalP (2, 0) (0, 1) = (1451139 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_4_2 : literalP (2, 0) (1, 0) = (-418601 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_4_3 : literalP (2, 0) (1, 1) = (2591311 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_4_4 : literalP (2, 0) (2, 0) = (965623 / 5000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_4_5 : literalP (2, 0) (2, 1) = (-1189840871 / 20000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_4_6 : literalP (2, 0) (3, 0) = (-3338767 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_4_7 : literalP (2, 0) (3, 1) = (-191363 / 6250000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_4_8 : literalP (2, 0) (4, 0) = (-7700413 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_4_9 : literalP (2, 0) (4, 1) = (203753 / 6250000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_4_10 : literalP (2, 0) (5, 0) = (26543 / 10000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_4_11 : literalP (2, 0) (5, 1) = (-213763 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_4_12 : literalP (2, 0) (6, 0) = (1004949 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_4_13 : literalP (2, 0) (6, 1) = (-579211 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_5_0 : literalP (2, 1) (0, 0) = (1819261671 / 20000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_5_1 : literalP (2, 1) (0, 1) = (-5325517 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_5_2 : literalP (2, 1) (1, 0) = (-3385561 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_5_3 : literalP (2, 1) (1, 1) = (-175789 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_5_4 : literalP (2, 1) (2, 0) = (-1189840871 / 20000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_5_5 : literalP (2, 1) (2, 1) = (2235571641 / 20000000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_5_6 : literalP (2, 1) (3, 0) = (13901 / 1250000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_5_7 : literalP (2, 1) (3, 1) = (-334151 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_5_8 : literalP (2, 1) (4, 0) = (-921207 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_5_9 : literalP (2, 1) (4, 1) = (-41759 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_5_10 : literalP (2, 1) (5, 0) = (44041 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_5_11 : literalP (2, 1) (5, 1) = (1547 / 2000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_5_12 : literalP (2, 1) (6, 0) = (374293 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(2, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_5_13 : literalP (2, 1) (6, 1) = (-30781 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_6_0 : literalP (3, 0) (0, 0) = (3883403 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_6_1 : literalP (3, 0) (0, 1) = (98106823 / 2500000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_6_2 : literalP (3, 0) (1, 0) = (-4561989 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_6_3 : literalP (3, 0) (1, 1) = (-575677 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_6_4 : literalP (3, 0) (2, 0) = (-3338767 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_6_5 : literalP (3, 0) (2, 1) = (13901 / 1250000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_6_6 : literalP (3, 0) (3, 0) = (864783 / 6250000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_6_7 : literalP (3, 0) (3, 1) = (-33229 / 3125000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_6_8 : literalP (3, 0) (4, 0) = (-577267 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_6_9 : literalP (3, 0) (4, 1) = (-1317233 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_6_10 : literalP (3, 0) (5, 0) = (-1747797 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_6_11 : literalP (3, 0) (5, 1) = (583450519 / 20000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_6_12 : literalP (3, 0) (6, 0) = (-311527 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_6_13 : literalP (3, 0) (6, 1) = (-599907 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_7_0 : literalP (3, 1) (0, 0) = (673 / 6250000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_7_1 : literalP (3, 1) (0, 1) = (187427 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_7_2 : literalP (3, 1) (1, 0) = (1788909 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_7_3 : literalP (3, 1) (1, 1) = (-82157 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_7_4 : literalP (3, 1) (2, 0) = (-191363 / 6250000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_7_5 : literalP (3, 1) (2, 1) = (-334151 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_7_6 : literalP (3, 1) (3, 0) = (-33229 / 3125000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_7_7 : literalP (3, 1) (3, 1) = (556338561 / 20000000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_7_8 : literalP (3, 1) (4, 0) = (70599 / 10000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_7_9 : literalP (3, 1) (4, 1) = (-334773 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_7_10 : literalP (3, 1) (5, 0) = (-170003 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_7_11 : literalP (3, 1) (5, 1) = (-23377 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_7_12 : literalP (3, 1) (6, 0) = (563 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(3, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_7_13 : literalP (3, 1) (6, 1) = (54239 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_8_0 : literalP (4, 0) (0, 0) = (974541 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_8_1 : literalP (4, 0) (0, 1) = (371951 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_8_2 : literalP (4, 0) (1, 0) = (3041923 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_8_3 : literalP (4, 0) (1, 1) = (11731 / 625000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_8_4 : literalP (4, 0) (2, 0) = (-7700413 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_8_5 : literalP (4, 0) (2, 1) = (-921207 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_8_6 : literalP (4, 0) (3, 0) = (-577267 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_8_7 : literalP (4, 0) (3, 1) = (70599 / 10000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_8_8 : literalP (4, 0) (4, 0) = (4798361 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_8_9 : literalP (4, 0) (4, 1) = (-81723 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_8_10 : literalP (4, 0) (5, 0) = (-1147467 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_8_11 : literalP (4, 0) (5, 1) = (-384899519 / 20000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_8_12 : literalP (4, 0) (6, 0) = (-1878971 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_8_13 : literalP (4, 0) (6, 1) = (1470797 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_9_0 : literalP (4, 1) (0, 0) = (-88693 / 10000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_9_1 : literalP (4, 1) (0, 1) = (-57891 / 5000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_9_2 : literalP (4, 1) (1, 0) = (260221 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_9_3 : literalP (4, 1) (1, 1) = (20659 / 12500000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_9_4 : literalP (4, 1) (2, 0) = (203753 / 6250000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_9_5 : literalP (4, 1) (2, 1) = (-41759 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_9_6 : literalP (4, 1) (3, 0) = (-1317233 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_9_7 : literalP (4, 1) (3, 1) = (-334773 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_9_8 : literalP (4, 1) (4, 0) = (-81723 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_9_9 : literalP (4, 1) (4, 1) = (55243993 / 4000000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_9_10 : literalP (4, 1) (5, 0) = (210789 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_9_11 : literalP (4, 1) (5, 1) = (-641847 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_9_12 : literalP (4, 1) (6, 0) = (-2959 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(4, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_9_13 : literalP (4, 1) (6, 1) = (7153 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_10_0 : literalP (5, 0) (0, 0) = (-465959 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_10_1 : literalP (5, 0) (0, 1) = (-33221 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_10_2 : literalP (5, 0) (1, 0) = (372293 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_10_3 : literalP (5, 0) (1, 1) = (13443341 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_10_4 : literalP (5, 0) (2, 0) = (26543 / 10000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_10_5 : literalP (5, 0) (2, 1) = (44041 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_10_6 : literalP (5, 0) (3, 0) = (-1747797 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_10_7 : literalP (5, 0) (3, 1) = (-170003 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_10_8 : literalP (5, 0) (4, 0) = (-1147467 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_10_9 : literalP (5, 0) (4, 1) = (210789 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_10_10 : literalP (5, 0) (5, 0) = (639529 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_10_11 : literalP (5, 0) (5, 1) = (-17693 / 10000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_10_12 : literalP (5, 0) (6, 0) = (421229 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_10_13 : literalP (5, 0) (6, 1) = (-37791 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_11_0 : literalP (5, 1) (0, 0) = (185001 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_11_1 : literalP (5, 1) (0, 1) = (256737 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_11_2 : literalP (5, 1) (1, 0) = (-1109939 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_11_3 : literalP (5, 1) (1, 1) = (-53563 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_11_4 : literalP (5, 1) (2, 0) = (-213763 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_11_5 : literalP (5, 1) (2, 1) = (1547 / 2000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_11_6 : literalP (5, 1) (3, 0) = (583450519 / 20000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_11_7 : literalP (5, 1) (3, 1) = (-23377 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_11_8 : literalP (5, 1) (4, 0) = (-384899519 / 20000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_11_9 : literalP (5, 1) (4, 1) = (-641847 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_11_10 : literalP (5, 1) (5, 0) = (-17693 / 10000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_11_11 : literalP (5, 1) (5, 1) = (34320347 / 2000000000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_11_12 : literalP (5, 1) (6, 0) = (1103 / 800000) := rfl

/-- Exact entry of the full storage matrix at row `(5, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_11_13 : literalP (5, 1) (6, 1) = (-124333 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_12_0 : literalP (6, 0) (0, 0) = (-46769 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_12_1 : literalP (6, 0) (0, 1) = (-98093 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_12_2 : literalP (6, 0) (1, 0) = (-20107 / 2500000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_12_3 : literalP (6, 0) (1, 1) = (-488341 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_12_4 : literalP (6, 0) (2, 0) = (1004949 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_12_5 : literalP (6, 0) (2, 1) = (374293 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_12_6 : literalP (6, 0) (3, 0) = (-311527 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_12_7 : literalP (6, 0) (3, 1) = (563 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_12_8 : literalP (6, 0) (4, 0) = (-1878971 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_12_9 : literalP (6, 0) (4, 1) = (-2959 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_12_10 : literalP (6, 0) (5, 0) = (421229 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_12_11 : literalP (6, 0) (5, 1) = (1103 / 800000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_12_12 : literalP (6, 0) (6, 0) = (921947 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 0)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_12_13 : literalP (6, 0) (6, 1) = (-144377 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_13_0 : literalP (6, 1) (0, 0) = (3041 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_13_1 : literalP (6, 1) (0, 1) = (-76011 / 12500000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_13_2 : literalP (6, 1) (1, 0) = (86933 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_13_3 : literalP (6, 1) (1, 1) = (183201 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_13_4 : literalP (6, 1) (2, 0) = (-579211 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_13_5 : literalP (6, 1) (2, 1) = (-30781 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalP_13_6 : literalP (6, 1) (3, 0) = (-599907 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalP_13_7 : literalP (6, 1) (3, 1) = (54239 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(4, 0)`. -/
@[simp] theorem lookup_literalP_13_8 : literalP (6, 1) (4, 0) = (1470797 / 100000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(4, 1)`. -/
@[simp] theorem lookup_literalP_13_9 : literalP (6, 1) (4, 1) = (7153 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(5, 0)`. -/
@[simp] theorem lookup_literalP_13_10 : literalP (6, 1) (5, 0) = (-37791 / 20000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(5, 1)`. -/
@[simp] theorem lookup_literalP_13_11 : literalP (6, 1) (5, 1) = (-124333 / 25000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(6, 0)`. -/
@[simp] theorem lookup_literalP_13_12 : literalP (6, 1) (6, 0) = (-144377 / 50000000) := rfl

/-- Exact entry of the full storage matrix at row `(6, 1)` and column `(6, 1)`. -/
@[simp] theorem lookup_literalP_13_13 : literalP (6, 1) (6, 1) = (159125873 / 20000000000) := rfl

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.MatrixBridge
