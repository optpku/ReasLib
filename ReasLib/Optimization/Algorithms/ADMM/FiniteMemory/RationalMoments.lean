/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Data.List.GetD
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalComputation
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrices
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Rational tables of interpolation moments

The tables give interpolation moments in the two function blocks at the
memory-six lower endpoint, the fourth certificate's upper endpoint, and the
third certificate's lower endpoint. Rows index interpolation sites with the
origin first, and columns index paired history coordinates in scalar order.
For the memory-six lower endpoint, the tabulated values are verified against
the weighted sums of position differences.
-/

@[expose] public section

set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
set_option linter.style.longLine false

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge

/-- Exact rational interpolation moments for block `.F`. Rows index the optional
coordinate with `none` first, and columns index the paired history coordinate `(i, a)`
at rank `2 * i + a`. -/
def literalMomentFData : List (List ℚ) := [
  [(1460443 / 100000000), (1460443 / 100000000), (668329 / 50000000), (-24757 / 20000000), (257641 / 100000000), (-1079017 / 100000000), (118427 / 50000000), (-20787 / 100000000), (127149 / 100000000), (-21941 / 20000000), (107557 / 100000000), (-2449 / 12500000), 0, (-107557 / 100000000)],
  [(-144557 / 3125000), (-144557 / 3125000), (2051439 / 100000000), (6677263 / 100000000), (469719 / 50000000), (-1112001 / 100000000), (214949 / 100000000), (-724489 / 100000000), (146383 / 100000000), (-34283 / 50000000), (106919 / 100000000), (-4933 / 12500000), 0, (-106919 / 100000000)],
  [(1240119 / 50000000), (1240119 / 50000000), (-5783051 / 100000000), (-8263289 / 100000000), (238363 / 100000000), (3010707 / 50000000), (339277 / 25000000), (223749 / 20000000), (14523 / 20000000), (-1284493 / 100000000), (165149 / 100000000), (46267 / 50000000), 0, (-165149 / 100000000)],
  [(231319 / 50000000), (231319 / 50000000), (697063 / 50000000), (29109 / 3125000), (-1346243 / 50000000), (-1021653 / 25000000), (9797 / 20000000), (2741471 / 100000000), (124047 / 50000000), (199109 / 100000000), (4611 / 20000000), (-225039 / 100000000), 0, (-4611 / 20000000)],
  [(11499 / 10000000), (11499 / 10000000), (609677 / 100000000), (494687 / 100000000), (40261 / 20000000), (-102093 / 25000000), (-1356327 / 100000000), (-12169 / 781250), (18991 / 100000000), (687659 / 50000000), (148111 / 100000000), (807 / 625000), 0, (-148111 / 100000000)],
  [(79063 / 50000000), (79063 / 50000000), (356593 / 100000000), (198467 / 100000000), (167921 / 50000000), (-20751 / 100000000), (69447 / 100000000), (-53279 / 20000000), (-552433 / 50000000), (-1174313 / 100000000), (10943 / 100000000), (1115809 / 100000000), 0, (-10943 / 100000000)],
  [(36459 / 100000000), (36459 / 100000000), (30407 / 25000000), (85169 / 100000000), (7321 / 10000000), (-24209 / 50000000), (267 / 200000), (6029 / 10000000), (3289 / 20000000), (-23411 / 20000000), (-449113 / 100000000), (-232779 / 50000000), 0, (449113 / 100000000)]
]

/-- Exact rational interpolation moments for block `.J`. Rows index the optional
coordinate with `none` first, and columns index the paired history coordinate `(i, a)`
at rank `2 * i + a`. -/
def literalMomentJData : List (List ℚ) := [
  [(435519 / 20000000), 0, (586061 / 50000000), 0, (33697 / 20000000), 0, (3479 / 5000000), 0, (2459 / 6250000), 0, (4929 / 25000000), 0, 0, 0],
  [(-12610581 / 50000000), 0, (5546507 / 25000000), 0, (31903 / 12500000), 0, (91667 / 100000000), 0, (23017 / 50000000), 0, (22901 / 100000000), 0, 0, 0],
  [(686059 / 50000000), 0, (-2445163 / 100000000), 0, (299843 / 100000000), 0, (163 / 160000), 0, (1289 / 2500000), 0, (2383 / 10000000), 0, 0, 0],
  [(668847 / 100000000), 0, (1435357 / 100000000), 0, (-263837 / 10000000), 0, (153361 / 100000000), 0, (51089 / 50000000), 0, (16357 / 50000000), 0, 0, 0],
  [(123919 / 50000000), 0, (464203 / 100000000), 0, (323939 / 50000000), 0, (-859183 / 50000000), 0, (27333 / 20000000), 0, (43409 / 50000000), 0, 0, 0],
  [(147529 / 100000000), 0, (14417 / 6250000), 0, (359011 / 100000000), 0, (2691 / 800000), 0, (-156687 / 12500000), 0, (77509 / 100000000), 0, 0, 0],
  [(112453 / 100000000), 0, (15829 / 12500000), 0, (6607 / 4000000), 0, (44551 / 20000000), 0, (134963 / 100000000), 0, (-840897 / 100000000), 0, 0, 0]
]

/-- Look up the exact rational interpolation moment for block `b`, optional coordinate `d`,
and paired history coordinate `i`. Rows start with `none` and continue in increasing
order of the present coordinates. A history pair `(j, a)` selects column `2 * j + a`.
An absent row is treated as empty, and an absent entry gives zero. -/
def literalMoment (b : Block) (d : Option (Fin 6)) (i : Fin 7 × Fin 2) : ℚ :=
  let data := match b with | .F => literalMomentFData | .J => literalMomentJData
  (data.getD (Computation.optionIndex d).val []).getD (coordinateRank i) 0
/-- The block `.F` interpolation moment at `none` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_0_0 : literalMoment .F none (0, 0) = (1460443 / 100000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_0_1 : literalMoment .F none (0, 1) = (1460443 / 100000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_0_2 : literalMoment .F none (1, 0) = (668329 / 50000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_0_3 : literalMoment .F none (1, 1) = (-24757 / 20000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_0_4 : literalMoment .F none (2, 0) = (257641 / 100000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_0_5 : literalMoment .F none (2, 1) = (-1079017 / 100000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_0_6 : literalMoment .F none (3, 0) = (118427 / 50000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_0_7 : literalMoment .F none (3, 1) = (-20787 / 100000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_0_8 : literalMoment .F none (4, 0) = (127149 / 100000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_0_9 : literalMoment .F none (4, 1) = (-21941 / 20000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_0_10 : literalMoment .F none (5, 0) = (107557 / 100000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_0_11 : literalMoment .F none (5, 1) = (-2449 / 12500000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_0_12 : literalMoment .F none (6, 0) = 0 := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_0_13 : literalMoment .F none (6, 1) = (-107557 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_1_0 : literalMoment .F (some 0) (0, 0) = (-144557 / 3125000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_1_1 : literalMoment .F (some 0) (0, 1) = (-144557 / 3125000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_1_2 : literalMoment .F (some 0) (1, 0) = (2051439 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_1_3 : literalMoment .F (some 0) (1, 1) = (6677263 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_1_4 : literalMoment .F (some 0) (2, 0) = (469719 / 50000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_1_5 : literalMoment .F (some 0) (2, 1) = (-1112001 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_1_6 : literalMoment .F (some 0) (3, 0) = (214949 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_1_7 : literalMoment .F (some 0) (3, 1) = (-724489 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_1_8 : literalMoment .F (some 0) (4, 0) = (146383 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_1_9 : literalMoment .F (some 0) (4, 1) = (-34283 / 50000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_1_10 : literalMoment .F (some 0) (5, 0) = (106919 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_1_11 : literalMoment .F (some 0) (5, 1) = (-4933 / 12500000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_1_12 : literalMoment .F (some 0) (6, 0) = 0 := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_1_13 : literalMoment .F (some 0) (6, 1) = (-106919 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_2_0 : literalMoment .F (some 1) (0, 0) = (1240119 / 50000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_2_1 : literalMoment .F (some 1) (0, 1) = (1240119 / 50000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_2_2 : literalMoment .F (some 1) (1, 0) = (-5783051 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_2_3 : literalMoment .F (some 1) (1, 1) = (-8263289 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_2_4 : literalMoment .F (some 1) (2, 0) = (238363 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_2_5 : literalMoment .F (some 1) (2, 1) = (3010707 / 50000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_2_6 : literalMoment .F (some 1) (3, 0) = (339277 / 25000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_2_7 : literalMoment .F (some 1) (3, 1) = (223749 / 20000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_2_8 : literalMoment .F (some 1) (4, 0) = (14523 / 20000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_2_9 : literalMoment .F (some 1) (4, 1) = (-1284493 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_2_10 : literalMoment .F (some 1) (5, 0) = (165149 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_2_11 : literalMoment .F (some 1) (5, 1) = (46267 / 50000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_2_12 : literalMoment .F (some 1) (6, 0) = 0 := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_2_13 : literalMoment .F (some 1) (6, 1) = (-165149 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_3_0 : literalMoment .F (some 2) (0, 0) = (231319 / 50000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_3_1 : literalMoment .F (some 2) (0, 1) = (231319 / 50000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_3_2 : literalMoment .F (some 2) (1, 0) = (697063 / 50000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_3_3 : literalMoment .F (some 2) (1, 1) = (29109 / 3125000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_3_4 : literalMoment .F (some 2) (2, 0) = (-1346243 / 50000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_3_5 : literalMoment .F (some 2) (2, 1) = (-1021653 / 25000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_3_6 : literalMoment .F (some 2) (3, 0) = (9797 / 20000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_3_7 : literalMoment .F (some 2) (3, 1) = (2741471 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_3_8 : literalMoment .F (some 2) (4, 0) = (124047 / 50000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_3_9 : literalMoment .F (some 2) (4, 1) = (199109 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_3_10 : literalMoment .F (some 2) (5, 0) = (4611 / 20000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_3_11 : literalMoment .F (some 2) (5, 1) = (-225039 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_3_12 : literalMoment .F (some 2) (6, 0) = 0 := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_3_13 : literalMoment .F (some 2) (6, 1) = (-4611 / 20000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_4_0 : literalMoment .F (some 3) (0, 0) = (11499 / 10000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_4_1 : literalMoment .F (some 3) (0, 1) = (11499 / 10000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_4_2 : literalMoment .F (some 3) (1, 0) = (609677 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_4_3 : literalMoment .F (some 3) (1, 1) = (494687 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_4_4 : literalMoment .F (some 3) (2, 0) = (40261 / 20000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_4_5 : literalMoment .F (some 3) (2, 1) = (-102093 / 25000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_4_6 : literalMoment .F (some 3) (3, 0) = (-1356327 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_4_7 : literalMoment .F (some 3) (3, 1) = (-12169 / 781250) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_4_8 : literalMoment .F (some 3) (4, 0) = (18991 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_4_9 : literalMoment .F (some 3) (4, 1) = (687659 / 50000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_4_10 : literalMoment .F (some 3) (5, 0) = (148111 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_4_11 : literalMoment .F (some 3) (5, 1) = (807 / 625000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_4_12 : literalMoment .F (some 3) (6, 0) = 0 := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_4_13 : literalMoment .F (some 3) (6, 1) = (-148111 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_5_0 : literalMoment .F (some 4) (0, 0) = (79063 / 50000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_5_1 : literalMoment .F (some 4) (0, 1) = (79063 / 50000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_5_2 : literalMoment .F (some 4) (1, 0) = (356593 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_5_3 : literalMoment .F (some 4) (1, 1) = (198467 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_5_4 : literalMoment .F (some 4) (2, 0) = (167921 / 50000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_5_5 : literalMoment .F (some 4) (2, 1) = (-20751 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_5_6 : literalMoment .F (some 4) (3, 0) = (69447 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_5_7 : literalMoment .F (some 4) (3, 1) = (-53279 / 20000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_5_8 : literalMoment .F (some 4) (4, 0) = (-552433 / 50000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_5_9 : literalMoment .F (some 4) (4, 1) = (-1174313 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_5_10 : literalMoment .F (some 4) (5, 0) = (10943 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_5_11 : literalMoment .F (some 4) (5, 1) = (1115809 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_5_12 : literalMoment .F (some 4) (6, 0) = 0 := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_5_13 : literalMoment .F (some 4) (6, 1) = (-10943 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_6_0 : literalMoment .F (some 5) (0, 0) = (36459 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_6_1 : literalMoment .F (some 5) (0, 1) = (36459 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_6_2 : literalMoment .F (some 5) (1, 0) = (30407 / 25000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_6_3 : literalMoment .F (some 5) (1, 1) = (85169 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_6_4 : literalMoment .F (some 5) (2, 0) = (7321 / 10000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_6_5 : literalMoment .F (some 5) (2, 1) = (-24209 / 50000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_6_6 : literalMoment .F (some 5) (3, 0) = (267 / 200000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_6_7 : literalMoment .F (some 5) (3, 1) = (6029 / 10000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_6_8 : literalMoment .F (some 5) (4, 0) = (3289 / 20000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_6_9 : literalMoment .F (some 5) (4, 1) = (-23411 / 20000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_6_10 : literalMoment .F (some 5) (5, 0) = (-449113 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_6_11 : literalMoment .F (some 5) (5, 1) = (-232779 / 50000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_6_12 : literalMoment .F (some 5) (6, 0) = 0 := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_6_13 : literalMoment .F (some 5) (6, 1) = (449113 / 100000000) := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_0_0 : literalMoment .J none (0, 0) = (435519 / 20000000) := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_0_1 : literalMoment .J none (0, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_0_2 : literalMoment .J none (1, 0) = (586061 / 50000000) := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_0_3 : literalMoment .J none (1, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_0_4 : literalMoment .J none (2, 0) = (33697 / 20000000) := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_0_5 : literalMoment .J none (2, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_0_6 : literalMoment .J none (3, 0) = (3479 / 5000000) := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_0_7 : literalMoment .J none (3, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_0_8 : literalMoment .J none (4, 0) = (2459 / 6250000) := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_0_9 : literalMoment .J none (4, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_0_10 : literalMoment .J none (5, 0) = (4929 / 25000000) := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_0_11 : literalMoment .J none (5, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_0_12 : literalMoment .J none (6, 0) = 0 := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_0_13 : literalMoment .J none (6, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_1_0 : literalMoment .J (some 0) (0, 0) = (-12610581 / 50000000) := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_1_1 : literalMoment .J (some 0) (0, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_1_2 : literalMoment .J (some 0) (1, 0) = (5546507 / 25000000) := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_1_3 : literalMoment .J (some 0) (1, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_1_4 : literalMoment .J (some 0) (2, 0) = (31903 / 12500000) := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_1_5 : literalMoment .J (some 0) (2, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_1_6 : literalMoment .J (some 0) (3, 0) = (91667 / 100000000) := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_1_7 : literalMoment .J (some 0) (3, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_1_8 : literalMoment .J (some 0) (4, 0) = (23017 / 50000000) := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_1_9 : literalMoment .J (some 0) (4, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_1_10 : literalMoment .J (some 0) (5, 0) = (22901 / 100000000) := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_1_11 : literalMoment .J (some 0) (5, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_1_12 : literalMoment .J (some 0) (6, 0) = 0 := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_1_13 : literalMoment .J (some 0) (6, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_2_0 : literalMoment .J (some 1) (0, 0) = (686059 / 50000000) := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_2_1 : literalMoment .J (some 1) (0, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_2_2 : literalMoment .J (some 1) (1, 0) = (-2445163 / 100000000) := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_2_3 : literalMoment .J (some 1) (1, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_2_4 : literalMoment .J (some 1) (2, 0) = (299843 / 100000000) := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_2_5 : literalMoment .J (some 1) (2, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_2_6 : literalMoment .J (some 1) (3, 0) = (163 / 160000) := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_2_7 : literalMoment .J (some 1) (3, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_2_8 : literalMoment .J (some 1) (4, 0) = (1289 / 2500000) := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_2_9 : literalMoment .J (some 1) (4, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_2_10 : literalMoment .J (some 1) (5, 0) = (2383 / 10000000) := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_2_11 : literalMoment .J (some 1) (5, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_2_12 : literalMoment .J (some 1) (6, 0) = 0 := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_2_13 : literalMoment .J (some 1) (6, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_3_0 : literalMoment .J (some 2) (0, 0) = (668847 / 100000000) := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_3_1 : literalMoment .J (some 2) (0, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_3_2 : literalMoment .J (some 2) (1, 0) = (1435357 / 100000000) := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_3_3 : literalMoment .J (some 2) (1, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_3_4 : literalMoment .J (some 2) (2, 0) = (-263837 / 10000000) := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_3_5 : literalMoment .J (some 2) (2, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_3_6 : literalMoment .J (some 2) (3, 0) = (153361 / 100000000) := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_3_7 : literalMoment .J (some 2) (3, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_3_8 : literalMoment .J (some 2) (4, 0) = (51089 / 50000000) := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_3_9 : literalMoment .J (some 2) (4, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_3_10 : literalMoment .J (some 2) (5, 0) = (16357 / 50000000) := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_3_11 : literalMoment .J (some 2) (5, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_3_12 : literalMoment .J (some 2) (6, 0) = 0 := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_3_13 : literalMoment .J (some 2) (6, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_4_0 : literalMoment .J (some 3) (0, 0) = (123919 / 50000000) := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_4_1 : literalMoment .J (some 3) (0, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_4_2 : literalMoment .J (some 3) (1, 0) = (464203 / 100000000) := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_4_3 : literalMoment .J (some 3) (1, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_4_4 : literalMoment .J (some 3) (2, 0) = (323939 / 50000000) := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_4_5 : literalMoment .J (some 3) (2, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_4_6 : literalMoment .J (some 3) (3, 0) = (-859183 / 50000000) := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_4_7 : literalMoment .J (some 3) (3, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_4_8 : literalMoment .J (some 3) (4, 0) = (27333 / 20000000) := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_4_9 : literalMoment .J (some 3) (4, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_4_10 : literalMoment .J (some 3) (5, 0) = (43409 / 50000000) := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_4_11 : literalMoment .J (some 3) (5, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_4_12 : literalMoment .J (some 3) (6, 0) = 0 := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_4_13 : literalMoment .J (some 3) (6, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_5_0 : literalMoment .J (some 4) (0, 0) = (147529 / 100000000) := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_5_1 : literalMoment .J (some 4) (0, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_5_2 : literalMoment .J (some 4) (1, 0) = (14417 / 6250000) := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_5_3 : literalMoment .J (some 4) (1, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_5_4 : literalMoment .J (some 4) (2, 0) = (359011 / 100000000) := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_5_5 : literalMoment .J (some 4) (2, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_5_6 : literalMoment .J (some 4) (3, 0) = (2691 / 800000) := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_5_7 : literalMoment .J (some 4) (3, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_5_8 : literalMoment .J (some 4) (4, 0) = (-156687 / 12500000) := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_5_9 : literalMoment .J (some 4) (4, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_5_10 : literalMoment .J (some 4) (5, 0) = (77509 / 100000000) := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_5_11 : literalMoment .J (some 4) (5, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_5_12 : literalMoment .J (some 4) (6, 0) = 0 := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_5_13 : literalMoment .J (some 4) (6, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_6_0 : literalMoment .J (some 5) (0, 0) = (112453 / 100000000) := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_6_1 : literalMoment .J (some 5) (0, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_6_2 : literalMoment .J (some 5) (1, 0) = (15829 / 12500000) := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_6_3 : literalMoment .J (some 5) (1, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_6_4 : literalMoment .J (some 5) (2, 0) = (6607 / 4000000) := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_6_5 : literalMoment .J (some 5) (2, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_6_6 : literalMoment .J (some 5) (3, 0) = (44551 / 20000000) := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_6_7 : literalMoment .J (some 5) (3, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_6_8 : literalMoment .J (some 5) (4, 0) = (134963 / 100000000) := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_6_9 : literalMoment .J (some 5) (4, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_6_10 : literalMoment .J (some 5) (5, 0) = (-840897 / 100000000) := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_6_11 : literalMoment .J (some 5) (5, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_6_12 : literalMoment .J (some 5) (6, 0) = 0 := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_6_13 : literalMoment .J (some 5) (6, 1) = 0 := rfl

/-- The rational moment table equals the sum of interpolation-position differences
weighted by the rational interpolation weights, for each block and coordinate. -/
theorem interpolationMoment_literalMu (b : Block) (d : Option (Fin 6))
    (i : Fin 7 × Fin 2) :
    MatrixAssembly.interpolationMoment literalMu b d i = literalMoment b d i := by
  rcases i with ⟨i, a⟩
  cases b <;> fin_cases d <;> fin_cases i <;> fin_cases a <;>
    simp only [MatrixAssembly.interpolationMoment, Fintype.sum_option, Fin.sum_univ_succ]
  all_goals
    norm_num [interpolationPosition, MatrixAssembly.unitVector, Prod.mk.injEq, Fin.ext_iff] <;>
    norm_num [literalMu, literalMuFData, literalMuJData, literalMoment, literalMomentFData,
      literalMomentJData, Computation.optionIndex, coordinateRank]

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Upper.MatrixBridge

/-- Exact rational rows of the F-block moment table. The nine rows are ordered as
`none`, then `some 0` through `some 7`; the eighteen columns have paired history
coordinate `(i, a)` at rank `2 * i + a`. -/
def literalMomentFData : List (List ℚ) := [
  [(9518041 / 2000000000), (9518041 / 2000000000), (39249907 / 10000000000), (-4170149 / 5000000000), (5764587 / 5000000000), (-27720733 / 10000000000), (560599 / 625000000), (-255959 / 1000000000), (1656601 / 5000000000), (-2828191 / 5000000000), (2806457 / 10000000000), (-101349 / 2000000000), (462421 / 2000000000), (-30897 / 625000000), (1654639 / 10000000000), (-328733 / 5000000000), 0, (-1654639 / 10000000000)],
  [(-358353479 / 10000000000), (-358353479 / 10000000000), (91679689 / 5000000000), (541712857 / 10000000000), (12434501 / 1250000000), (-8388337 / 1000000000), (19957831 / 10000000000), (-79518177 / 10000000000), (11886793 / 10000000000), (-4035519 / 5000000000), (2241679 / 2500000000), (-2920077 / 10000000000), (1347541 / 5000000000), (-3135817 / 5000000000), (1287883 / 5000000000), (-29829 / 2500000000), 0, (-1287883 / 5000000000)],
  [(129253159 / 5000000000), (129253159 / 5000000000), (-485043419 / 10000000000), (-743549737 / 10000000000), (10856753 / 5000000000), (20270277 / 400000000), (135010903 / 10000000000), (113297397 / 10000000000), (610291 / 1000000000), (-128907993 / 10000000000), (3324497 / 2000000000), (420783 / 400000000), (59487 / 200000000), (-2729627 / 2000000000), (580519 / 2500000000), (-326137 / 5000000000), 0, (-580519 / 2500000000)],
  [(2828467 / 1000000000), (2828467 / 1000000000), (18585797 / 1000000000), (1575733 / 100000000), (-255404997 / 10000000000), (-441262967 / 10000000000), (13477 / 39062500), (258855109 / 10000000000), (1307481 / 1000000000), (4812349 / 5000000000), (737859 / 5000000000), (-2899773 / 2500000000), (2636849 / 10000000000), (1161131 / 10000000000), (1279041 / 10000000000), (-84863 / 625000000), 0, (-1279041 / 10000000000)],
  [(4141407 / 5000000000), (4141407 / 5000000000), (20740597 / 5000000000), (1659919 / 500000000), (5433509 / 2500000000), (-9873579 / 5000000000), (-19675809 / 2000000000), (-120113081 / 10000000000), (1600753 / 10000000000), (49989899 / 5000000000), (315297 / 312500000), (8488751 / 10000000000), (73127 / 1000000000), (-4679117 / 5000000000), (267851 / 1250000000), (705769 / 5000000000), 0, (-267851 / 1250000000)],
  [(7346803 / 10000000000), (7346803 / 10000000000), (8741093 / 5000000000), (10135383 / 10000000000), (13425579 / 5000000000), (2342243 / 2500000000), (3702403 / 10000000000), (-4629751 / 2000000000), (-67754531 / 10000000000), (-35728467 / 5000000000), (709911 / 10000000000), (34232221 / 5000000000), (814919 / 2000000000), (841171 / 2500000000), (42417 / 1000000000), (-146017 / 400000000), 0, (-42417 / 1000000000)],
  [(1115573 / 5000000000), (1115573 / 5000000000), (3474509 / 5000000000), (294867 / 625000000), (2204451 / 5000000000), (-635029 / 2500000000), (13508803 / 10000000000), (9099901 / 10000000000), (1555613 / 10000000000), (-1195319 / 1000000000), (-17941007 / 5000000000), (-37437627 / 10000000000), (393903 / 10000000000), (36275917 / 10000000000), (3569687 / 10000000000), (396973 / 1250000000), 0, (-3569687 / 10000000000)],
  [(2316783 / 10000000000), (2316783 / 10000000000), (3054029 / 10000000000), (368623 / 5000000000), (1296571 / 5000000000), (-460887 / 10000000000), (3649259 / 5000000000), (147043 / 312500000), (10993327 / 10000000000), (3694809 / 10000000000), (182893 / 2000000000), (-5039431 / 5000000000), (-6039809 / 2000000000), (-3111351 / 1000000000), (295731 / 10000000000), (3811847 / 1250000000), 0, (-295731 / 10000000000)],
  [(131929 / 1000000000), (131929 / 1000000000), (2567171 / 5000000000), (953763 / 2500000000), (854577 / 5000000000), (-856297 / 2500000000), (144847 / 625000000), (304199 / 5000000000), (264467 / 1250000000), (-25227 / 1250000000), (3012491 / 10000000000), (179351 / 2000000000), (426857 / 10000000000), (-1292817 / 5000000000), (-9175923 / 5000000000), (-18778703 / 10000000000), 0, (9175923 / 5000000000)]
]

/-- Exact rational rows of the J-block moment table. The nine rows are ordered as
`none`, then `some 0` through `some 7`; the eighteen columns have paired history
coordinate `(i, a)` at rank `2 * i + a`. -/
def literalMomentJData : List (List ℚ) := [
  [(4326947 / 625000000), 0, (37033231 / 10000000000), 0, (5839469 / 10000000000), 0, (3399561 / 10000000000), 0, (759519 / 5000000000), 0, (872253 / 10000000000), 0, (587473 / 10000000000), 0, (314607 / 10000000000), 0, 0, 0],
  [(-626958093 / 2500000000), 0, (240986331 / 1000000000), 0, (14117083 / 10000000000), 0, (6259387 / 10000000000), 0, (1157311 / 5000000000), 0, (317133 / 2500000000), 0, (161689 / 2000000000), 0, (222713 / 5000000000), 0, 0, 0],
  [(11719417 / 1250000000), 0, (-70198793 / 5000000000), 0, (268571 / 156250000), 0, (1422527 / 2000000000), 0, (1275887 / 5000000000), 0, (326769 / 2500000000), 0, (835887 / 10000000000), 0, (448951 / 10000000000), 0, 0, 0],
  [(1097327 / 250000000), 0, (123753901 / 10000000000), 0, (-198201129 / 10000000000), 0, (636761 / 500000000), 0, (492869 / 1000000000), 0, (69169 / 400000000), 0, (104469 / 1000000000), 0, (522271 / 10000000000), 0, 0, 0],
  [(18645401 / 10000000000), 0, (35015491 / 10000000000), 0, (61237089 / 10000000000), 0, (-66858187 / 5000000000), 0, (3331729 / 5000000000), 0, (652497 / 2000000000), 0, (668081 / 5000000000), 0, (330813 / 5000000000), 0, 0, 0],
  [(9381941 / 10000000000), 0, (13526587 / 10000000000), 0, (16323723 / 5000000000), 0, (27963709 / 10000000000), 0, (-97030181 / 10000000000), 0, (2111977 / 5000000000), 0, (1556717 / 5000000000), 0, (443667 / 5000000000), 0, 0, 0],
  [(6851531 / 10000000000), 0, (7809059 / 10000000000), 0, (13344619 / 10000000000), 0, (9205431 / 5000000000), 0, (2320319 / 1250000000), 0, (-37846049 / 5000000000), 0, (1902119 / 5000000000), 0, (2651329 / 10000000000), 0, 0, 0],
  [(2135293 / 5000000000), 0, (1450597 / 2500000000), 0, (6040881 / 10000000000), 0, (9999797 / 10000000000), 0, (6096983 / 5000000000), 0, (14604877 / 10000000000), 0, (-60456169 / 10000000000), 0, (4573049 / 10000000000), 0, 0, 0],
  [(889883 / 10000000000), 0, (60037 / 625000000), 0, (68801 / 625000000), 0, (1151709 / 10000000000), 0, (1612829 / 10000000000), 0, (875977 / 5000000000), 0, (1127949 / 5000000000), 0, (-10506209 / 10000000000), 0, 0, 0]
]

/-- Reads the rational moment for block `b`, optional destination `d`, and paired history
coordinate `i`. Rows start with `none` followed by the destinations in order, and
column `2 * i.1 + i.2` represents `i`. Missing rows or entries give zero. -/
def literalMoment (b : Block) (d : Option (Fin 8)) (i : Fin 9 × Fin 2) : ℚ :=
  let data := match b with | .F => literalMomentFData | .J => literalMomentJData
  (data.getD (Computation.optionIndex d).val []).getD (coordinateRank i) 0

/-- Exact F-block moment with no destination at coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_0_0 :
    literalMoment .F none (0, 0) = (9518041 / 2000000000) := rfl

/-- Exact F-block moment with no destination at coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_0_1 :
    literalMoment .F none (0, 1) = (9518041 / 2000000000) := rfl

/-- Exact F-block moment with no destination at coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_0_2 :
    literalMoment .F none (1, 0) = (39249907 / 10000000000) := rfl

/-- Exact F-block moment with no destination at coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_0_3 :
    literalMoment .F none (1, 1) = (-4170149 / 5000000000) := rfl

/-- Exact F-block moment with no destination at coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_0_4 :
    literalMoment .F none (2, 0) = (5764587 / 5000000000) := rfl

/-- Exact F-block moment with no destination at coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_0_5 :
    literalMoment .F none (2, 1) = (-27720733 / 10000000000) := rfl

/-- Exact F-block moment with no destination at coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_0_6 :
    literalMoment .F none (3, 0) = (560599 / 625000000) := rfl

/-- Exact F-block moment with no destination at coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_0_7 :
    literalMoment .F none (3, 1) = (-255959 / 1000000000) := rfl

/-- Exact F-block moment with no destination at coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_0_8 :
    literalMoment .F none (4, 0) = (1656601 / 5000000000) := rfl

/-- Exact F-block moment with no destination at coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_0_9 :
    literalMoment .F none (4, 1) = (-2828191 / 5000000000) := rfl

/-- Exact F-block moment with no destination at coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_0_10 :
    literalMoment .F none (5, 0) = (2806457 / 10000000000) := rfl

/-- Exact F-block moment with no destination at coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_0_11 :
    literalMoment .F none (5, 1) = (-101349 / 2000000000) := rfl

/-- Exact F-block moment with no destination at coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_0_12 :
    literalMoment .F none (6, 0) = (462421 / 2000000000) := rfl

/-- Exact F-block moment with no destination at coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_0_13 :
    literalMoment .F none (6, 1) = (-30897 / 625000000) := rfl

/-- Exact F-block moment with no destination at coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_F_0_14 :
    literalMoment .F none (7, 0) = (1654639 / 10000000000) := rfl

/-- Exact F-block moment with no destination at coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_F_0_15 :
    literalMoment .F none (7, 1) = (-328733 / 5000000000) := rfl

/-- Exact F-block moment with no destination at coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_F_0_16 :
    literalMoment .F none (8, 0) = 0 := rfl

/-- Exact F-block moment with no destination at coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_F_0_17 :
    literalMoment .F none (8, 1) = (-1654639 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 0` at coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_1_0 :
    literalMoment .F (some 0) (0, 0) = (-358353479 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 0` at coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_1_1 :
    literalMoment .F (some 0) (0, 1) = (-358353479 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 0` at coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_1_2 :
    literalMoment .F (some 0) (1, 0) = (91679689 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 0` at coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_1_3 :
    literalMoment .F (some 0) (1, 1) = (541712857 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 0` at coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_1_4 :
    literalMoment .F (some 0) (2, 0) = (12434501 / 1250000000) := rfl

/-- Exact F-block moment with destination `some 0` at coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_1_5 :
    literalMoment .F (some 0) (2, 1) = (-8388337 / 1000000000) := rfl

/-- Exact F-block moment with destination `some 0` at coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_1_6 :
    literalMoment .F (some 0) (3, 0) = (19957831 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 0` at coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_1_7 :
    literalMoment .F (some 0) (3, 1) = (-79518177 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 0` at coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_1_8 :
    literalMoment .F (some 0) (4, 0) = (11886793 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 0` at coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_1_9 :
    literalMoment .F (some 0) (4, 1) = (-4035519 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 0` at coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_1_10 :
    literalMoment .F (some 0) (5, 0) = (2241679 / 2500000000) := rfl

/-- Exact F-block moment with destination `some 0` at coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_1_11 :
    literalMoment .F (some 0) (5, 1) = (-2920077 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 0` at coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_1_12 :
    literalMoment .F (some 0) (6, 0) = (1347541 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 0` at coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_1_13 :
    literalMoment .F (some 0) (6, 1) = (-3135817 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 0` at coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_F_1_14 :
    literalMoment .F (some 0) (7, 0) = (1287883 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 0` at coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_F_1_15 :
    literalMoment .F (some 0) (7, 1) = (-29829 / 2500000000) := rfl

/-- Exact F-block moment with destination `some 0` at coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_F_1_16 :
    literalMoment .F (some 0) (8, 0) = 0 := rfl

/-- Exact F-block moment with destination `some 0` at coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_F_1_17 :
    literalMoment .F (some 0) (8, 1) = (-1287883 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 1` at coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_2_0 :
    literalMoment .F (some 1) (0, 0) = (129253159 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 1` at coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_2_1 :
    literalMoment .F (some 1) (0, 1) = (129253159 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 1` at coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_2_2 :
    literalMoment .F (some 1) (1, 0) = (-485043419 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 1` at coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_2_3 :
    literalMoment .F (some 1) (1, 1) = (-743549737 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 1` at coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_2_4 :
    literalMoment .F (some 1) (2, 0) = (10856753 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 1` at coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_2_5 :
    literalMoment .F (some 1) (2, 1) = (20270277 / 400000000) := rfl

/-- Exact F-block moment with destination `some 1` at coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_2_6 :
    literalMoment .F (some 1) (3, 0) = (135010903 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 1` at coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_2_7 :
    literalMoment .F (some 1) (3, 1) = (113297397 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 1` at coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_2_8 :
    literalMoment .F (some 1) (4, 0) = (610291 / 1000000000) := rfl

/-- Exact F-block moment with destination `some 1` at coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_2_9 :
    literalMoment .F (some 1) (4, 1) = (-128907993 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 1` at coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_2_10 :
    literalMoment .F (some 1) (5, 0) = (3324497 / 2000000000) := rfl

/-- Exact F-block moment with destination `some 1` at coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_2_11 :
    literalMoment .F (some 1) (5, 1) = (420783 / 400000000) := rfl

/-- Exact F-block moment with destination `some 1` at coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_2_12 :
    literalMoment .F (some 1) (6, 0) = (59487 / 200000000) := rfl

/-- Exact F-block moment with destination `some 1` at coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_2_13 :
    literalMoment .F (some 1) (6, 1) = (-2729627 / 2000000000) := rfl

/-- Exact F-block moment with destination `some 1` at coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_F_2_14 :
    literalMoment .F (some 1) (7, 0) = (580519 / 2500000000) := rfl

/-- Exact F-block moment with destination `some 1` at coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_F_2_15 :
    literalMoment .F (some 1) (7, 1) = (-326137 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 1` at coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_F_2_16 :
    literalMoment .F (some 1) (8, 0) = 0 := rfl

/-- Exact F-block moment with destination `some 1` at coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_F_2_17 :
    literalMoment .F (some 1) (8, 1) = (-580519 / 2500000000) := rfl

/-- Exact F-block moment with destination `some 2` at coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_3_0 :
    literalMoment .F (some 2) (0, 0) = (2828467 / 1000000000) := rfl

/-- Exact F-block moment with destination `some 2` at coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_3_1 :
    literalMoment .F (some 2) (0, 1) = (2828467 / 1000000000) := rfl

/-- Exact F-block moment with destination `some 2` at coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_3_2 :
    literalMoment .F (some 2) (1, 0) = (18585797 / 1000000000) := rfl

/-- Exact F-block moment with destination `some 2` at coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_3_3 :
    literalMoment .F (some 2) (1, 1) = (1575733 / 100000000) := rfl

/-- Exact F-block moment with destination `some 2` at coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_3_4 :
    literalMoment .F (some 2) (2, 0) = (-255404997 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 2` at coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_3_5 :
    literalMoment .F (some 2) (2, 1) = (-441262967 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 2` at coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_3_6 :
    literalMoment .F (some 2) (3, 0) = (13477 / 39062500) := rfl

/-- Exact F-block moment with destination `some 2` at coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_3_7 :
    literalMoment .F (some 2) (3, 1) = (258855109 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 2` at coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_3_8 :
    literalMoment .F (some 2) (4, 0) = (1307481 / 1000000000) := rfl

/-- Exact F-block moment with destination `some 2` at coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_3_9 :
    literalMoment .F (some 2) (4, 1) = (4812349 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 2` at coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_3_10 :
    literalMoment .F (some 2) (5, 0) = (737859 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 2` at coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_3_11 :
    literalMoment .F (some 2) (5, 1) = (-2899773 / 2500000000) := rfl

/-- Exact F-block moment with destination `some 2` at coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_3_12 :
    literalMoment .F (some 2) (6, 0) = (2636849 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 2` at coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_3_13 :
    literalMoment .F (some 2) (6, 1) = (1161131 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 2` at coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_F_3_14 :
    literalMoment .F (some 2) (7, 0) = (1279041 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 2` at coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_F_3_15 :
    literalMoment .F (some 2) (7, 1) = (-84863 / 625000000) := rfl

/-- Exact F-block moment with destination `some 2` at coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_F_3_16 :
    literalMoment .F (some 2) (8, 0) = 0 := rfl

/-- Exact F-block moment with destination `some 2` at coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_F_3_17 :
    literalMoment .F (some 2) (8, 1) = (-1279041 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 3` at coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_4_0 :
    literalMoment .F (some 3) (0, 0) = (4141407 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 3` at coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_4_1 :
    literalMoment .F (some 3) (0, 1) = (4141407 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 3` at coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_4_2 :
    literalMoment .F (some 3) (1, 0) = (20740597 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 3` at coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_4_3 :
    literalMoment .F (some 3) (1, 1) = (1659919 / 500000000) := rfl

/-- Exact F-block moment with destination `some 3` at coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_4_4 :
    literalMoment .F (some 3) (2, 0) = (5433509 / 2500000000) := rfl

/-- Exact F-block moment with destination `some 3` at coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_4_5 :
    literalMoment .F (some 3) (2, 1) = (-9873579 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 3` at coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_4_6 :
    literalMoment .F (some 3) (3, 0) = (-19675809 / 2000000000) := rfl

/-- Exact F-block moment with destination `some 3` at coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_4_7 :
    literalMoment .F (some 3) (3, 1) = (-120113081 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 3` at coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_4_8 :
    literalMoment .F (some 3) (4, 0) = (1600753 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 3` at coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_4_9 :
    literalMoment .F (some 3) (4, 1) = (49989899 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 3` at coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_4_10 :
    literalMoment .F (some 3) (5, 0) = (315297 / 312500000) := rfl

/-- Exact F-block moment with destination `some 3` at coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_4_11 :
    literalMoment .F (some 3) (5, 1) = (8488751 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 3` at coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_4_12 :
    literalMoment .F (some 3) (6, 0) = (73127 / 1000000000) := rfl

/-- Exact F-block moment with destination `some 3` at coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_4_13 :
    literalMoment .F (some 3) (6, 1) = (-4679117 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 3` at coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_F_4_14 :
    literalMoment .F (some 3) (7, 0) = (267851 / 1250000000) := rfl

/-- Exact F-block moment with destination `some 3` at coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_F_4_15 :
    literalMoment .F (some 3) (7, 1) = (705769 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 3` at coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_F_4_16 :
    literalMoment .F (some 3) (8, 0) = 0 := rfl

/-- Exact F-block moment with destination `some 3` at coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_F_4_17 :
    literalMoment .F (some 3) (8, 1) = (-267851 / 1250000000) := rfl

/-- Exact F-block moment with destination `some 4` at coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_5_0 :
    literalMoment .F (some 4) (0, 0) = (7346803 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 4` at coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_5_1 :
    literalMoment .F (some 4) (0, 1) = (7346803 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 4` at coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_5_2 :
    literalMoment .F (some 4) (1, 0) = (8741093 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 4` at coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_5_3 :
    literalMoment .F (some 4) (1, 1) = (10135383 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 4` at coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_5_4 :
    literalMoment .F (some 4) (2, 0) = (13425579 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 4` at coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_5_5 :
    literalMoment .F (some 4) (2, 1) = (2342243 / 2500000000) := rfl

/-- Exact F-block moment with destination `some 4` at coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_5_6 :
    literalMoment .F (some 4) (3, 0) = (3702403 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 4` at coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_5_7 :
    literalMoment .F (some 4) (3, 1) = (-4629751 / 2000000000) := rfl

/-- Exact F-block moment with destination `some 4` at coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_5_8 :
    literalMoment .F (some 4) (4, 0) = (-67754531 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 4` at coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_5_9 :
    literalMoment .F (some 4) (4, 1) = (-35728467 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 4` at coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_5_10 :
    literalMoment .F (some 4) (5, 0) = (709911 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 4` at coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_5_11 :
    literalMoment .F (some 4) (5, 1) = (34232221 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 4` at coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_5_12 :
    literalMoment .F (some 4) (6, 0) = (814919 / 2000000000) := rfl

/-- Exact F-block moment with destination `some 4` at coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_5_13 :
    literalMoment .F (some 4) (6, 1) = (841171 / 2500000000) := rfl

/-- Exact F-block moment with destination `some 4` at coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_F_5_14 :
    literalMoment .F (some 4) (7, 0) = (42417 / 1000000000) := rfl

/-- Exact F-block moment with destination `some 4` at coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_F_5_15 :
    literalMoment .F (some 4) (7, 1) = (-146017 / 400000000) := rfl

/-- Exact F-block moment with destination `some 4` at coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_F_5_16 :
    literalMoment .F (some 4) (8, 0) = 0 := rfl

/-- Exact F-block moment with destination `some 4` at coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_F_5_17 :
    literalMoment .F (some 4) (8, 1) = (-42417 / 1000000000) := rfl

/-- Exact F-block moment with destination `some 5` at coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_6_0 :
    literalMoment .F (some 5) (0, 0) = (1115573 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 5` at coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_6_1 :
    literalMoment .F (some 5) (0, 1) = (1115573 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 5` at coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_6_2 :
    literalMoment .F (some 5) (1, 0) = (3474509 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 5` at coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_6_3 :
    literalMoment .F (some 5) (1, 1) = (294867 / 625000000) := rfl

/-- Exact F-block moment with destination `some 5` at coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_6_4 :
    literalMoment .F (some 5) (2, 0) = (2204451 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 5` at coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_6_5 :
    literalMoment .F (some 5) (2, 1) = (-635029 / 2500000000) := rfl

/-- Exact F-block moment with destination `some 5` at coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_6_6 :
    literalMoment .F (some 5) (3, 0) = (13508803 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 5` at coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_6_7 :
    literalMoment .F (some 5) (3, 1) = (9099901 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 5` at coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_6_8 :
    literalMoment .F (some 5) (4, 0) = (1555613 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 5` at coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_6_9 :
    literalMoment .F (some 5) (4, 1) = (-1195319 / 1000000000) := rfl

/-- Exact F-block moment with destination `some 5` at coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_6_10 :
    literalMoment .F (some 5) (5, 0) = (-17941007 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 5` at coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_6_11 :
    literalMoment .F (some 5) (5, 1) = (-37437627 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 5` at coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_6_12 :
    literalMoment .F (some 5) (6, 0) = (393903 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 5` at coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_6_13 :
    literalMoment .F (some 5) (6, 1) = (36275917 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 5` at coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_F_6_14 :
    literalMoment .F (some 5) (7, 0) = (3569687 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 5` at coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_F_6_15 :
    literalMoment .F (some 5) (7, 1) = (396973 / 1250000000) := rfl

/-- Exact F-block moment with destination `some 5` at coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_F_6_16 :
    literalMoment .F (some 5) (8, 0) = 0 := rfl

/-- Exact F-block moment with destination `some 5` at coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_F_6_17 :
    literalMoment .F (some 5) (8, 1) = (-3569687 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 6` at coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_7_0 :
    literalMoment .F (some 6) (0, 0) = (2316783 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 6` at coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_7_1 :
    literalMoment .F (some 6) (0, 1) = (2316783 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 6` at coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_7_2 :
    literalMoment .F (some 6) (1, 0) = (3054029 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 6` at coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_7_3 :
    literalMoment .F (some 6) (1, 1) = (368623 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 6` at coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_7_4 :
    literalMoment .F (some 6) (2, 0) = (1296571 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 6` at coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_7_5 :
    literalMoment .F (some 6) (2, 1) = (-460887 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 6` at coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_7_6 :
    literalMoment .F (some 6) (3, 0) = (3649259 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 6` at coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_7_7 :
    literalMoment .F (some 6) (3, 1) = (147043 / 312500000) := rfl

/-- Exact F-block moment with destination `some 6` at coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_7_8 :
    literalMoment .F (some 6) (4, 0) = (10993327 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 6` at coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_7_9 :
    literalMoment .F (some 6) (4, 1) = (3694809 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 6` at coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_7_10 :
    literalMoment .F (some 6) (5, 0) = (182893 / 2000000000) := rfl

/-- Exact F-block moment with destination `some 6` at coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_7_11 :
    literalMoment .F (some 6) (5, 1) = (-5039431 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 6` at coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_7_12 :
    literalMoment .F (some 6) (6, 0) = (-6039809 / 2000000000) := rfl

/-- Exact F-block moment with destination `some 6` at coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_7_13 :
    literalMoment .F (some 6) (6, 1) = (-3111351 / 1000000000) := rfl

/-- Exact F-block moment with destination `some 6` at coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_F_7_14 :
    literalMoment .F (some 6) (7, 0) = (295731 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 6` at coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_F_7_15 :
    literalMoment .F (some 6) (7, 1) = (3811847 / 1250000000) := rfl

/-- Exact F-block moment with destination `some 6` at coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_F_7_16 :
    literalMoment .F (some 6) (8, 0) = 0 := rfl

/-- Exact F-block moment with destination `some 6` at coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_F_7_17 :
    literalMoment .F (some 6) (8, 1) = (-295731 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 7` at coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_8_0 :
    literalMoment .F (some 7) (0, 0) = (131929 / 1000000000) := rfl

/-- Exact F-block moment with destination `some 7` at coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_8_1 :
    literalMoment .F (some 7) (0, 1) = (131929 / 1000000000) := rfl

/-- Exact F-block moment with destination `some 7` at coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_8_2 :
    literalMoment .F (some 7) (1, 0) = (2567171 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 7` at coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_8_3 :
    literalMoment .F (some 7) (1, 1) = (953763 / 2500000000) := rfl

/-- Exact F-block moment with destination `some 7` at coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_8_4 :
    literalMoment .F (some 7) (2, 0) = (854577 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 7` at coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_8_5 :
    literalMoment .F (some 7) (2, 1) = (-856297 / 2500000000) := rfl

/-- Exact F-block moment with destination `some 7` at coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_8_6 :
    literalMoment .F (some 7) (3, 0) = (144847 / 625000000) := rfl

/-- Exact F-block moment with destination `some 7` at coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_8_7 :
    literalMoment .F (some 7) (3, 1) = (304199 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 7` at coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_8_8 :
    literalMoment .F (some 7) (4, 0) = (264467 / 1250000000) := rfl

/-- Exact F-block moment with destination `some 7` at coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_8_9 :
    literalMoment .F (some 7) (4, 1) = (-25227 / 1250000000) := rfl

/-- Exact F-block moment with destination `some 7` at coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_8_10 :
    literalMoment .F (some 7) (5, 0) = (3012491 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 7` at coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_8_11 :
    literalMoment .F (some 7) (5, 1) = (179351 / 2000000000) := rfl

/-- Exact F-block moment with destination `some 7` at coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_8_12 :
    literalMoment .F (some 7) (6, 0) = (426857 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 7` at coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_8_13 :
    literalMoment .F (some 7) (6, 1) = (-1292817 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 7` at coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_F_8_14 :
    literalMoment .F (some 7) (7, 0) = (-9175923 / 5000000000) := rfl

/-- Exact F-block moment with destination `some 7` at coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_F_8_15 :
    literalMoment .F (some 7) (7, 1) = (-18778703 / 10000000000) := rfl

/-- Exact F-block moment with destination `some 7` at coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_F_8_16 :
    literalMoment .F (some 7) (8, 0) = 0 := rfl

/-- Exact F-block moment with destination `some 7` at coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_F_8_17 :
    literalMoment .F (some 7) (8, 1) = (9175923 / 5000000000) := rfl

/-- Exact J-block moment with no destination at coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_0_0 :
    literalMoment .J none (0, 0) = (4326947 / 625000000) := rfl

/-- Exact J-block moment with no destination at coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_0_1 :
    literalMoment .J none (0, 1) = 0 := rfl

/-- Exact J-block moment with no destination at coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_0_2 :
    literalMoment .J none (1, 0) = (37033231 / 10000000000) := rfl

/-- Exact J-block moment with no destination at coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_0_3 :
    literalMoment .J none (1, 1) = 0 := rfl

/-- Exact J-block moment with no destination at coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_0_4 :
    literalMoment .J none (2, 0) = (5839469 / 10000000000) := rfl

/-- Exact J-block moment with no destination at coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_0_5 :
    literalMoment .J none (2, 1) = 0 := rfl

/-- Exact J-block moment with no destination at coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_0_6 :
    literalMoment .J none (3, 0) = (3399561 / 10000000000) := rfl

/-- Exact J-block moment with no destination at coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_0_7 :
    literalMoment .J none (3, 1) = 0 := rfl

/-- Exact J-block moment with no destination at coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_0_8 :
    literalMoment .J none (4, 0) = (759519 / 5000000000) := rfl

/-- Exact J-block moment with no destination at coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_0_9 :
    literalMoment .J none (4, 1) = 0 := rfl

/-- Exact J-block moment with no destination at coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_0_10 :
    literalMoment .J none (5, 0) = (872253 / 10000000000) := rfl

/-- Exact J-block moment with no destination at coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_0_11 :
    literalMoment .J none (5, 1) = 0 := rfl

/-- Exact J-block moment with no destination at coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_0_12 :
    literalMoment .J none (6, 0) = (587473 / 10000000000) := rfl

/-- Exact J-block moment with no destination at coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_0_13 :
    literalMoment .J none (6, 1) = 0 := rfl

/-- Exact J-block moment with no destination at coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_J_0_14 :
    literalMoment .J none (7, 0) = (314607 / 10000000000) := rfl

/-- Exact J-block moment with no destination at coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_J_0_15 :
    literalMoment .J none (7, 1) = 0 := rfl

/-- Exact J-block moment with no destination at coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_J_0_16 :
    literalMoment .J none (8, 0) = 0 := rfl

/-- Exact J-block moment with no destination at coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_J_0_17 :
    literalMoment .J none (8, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 0` at coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_1_0 :
    literalMoment .J (some 0) (0, 0) = (-626958093 / 2500000000) := rfl

/-- Exact J-block moment with destination `some 0` at coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_1_1 :
    literalMoment .J (some 0) (0, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 0` at coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_1_2 :
    literalMoment .J (some 0) (1, 0) = (240986331 / 1000000000) := rfl

/-- Exact J-block moment with destination `some 0` at coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_1_3 :
    literalMoment .J (some 0) (1, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 0` at coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_1_4 :
    literalMoment .J (some 0) (2, 0) = (14117083 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 0` at coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_1_5 :
    literalMoment .J (some 0) (2, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 0` at coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_1_6 :
    literalMoment .J (some 0) (3, 0) = (6259387 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 0` at coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_1_7 :
    literalMoment .J (some 0) (3, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 0` at coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_1_8 :
    literalMoment .J (some 0) (4, 0) = (1157311 / 5000000000) := rfl

/-- Exact J-block moment with destination `some 0` at coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_1_9 :
    literalMoment .J (some 0) (4, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 0` at coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_1_10 :
    literalMoment .J (some 0) (5, 0) = (317133 / 2500000000) := rfl

/-- Exact J-block moment with destination `some 0` at coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_1_11 :
    literalMoment .J (some 0) (5, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 0` at coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_1_12 :
    literalMoment .J (some 0) (6, 0) = (161689 / 2000000000) := rfl

/-- Exact J-block moment with destination `some 0` at coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_1_13 :
    literalMoment .J (some 0) (6, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 0` at coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_J_1_14 :
    literalMoment .J (some 0) (7, 0) = (222713 / 5000000000) := rfl

/-- Exact J-block moment with destination `some 0` at coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_J_1_15 :
    literalMoment .J (some 0) (7, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 0` at coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_J_1_16 :
    literalMoment .J (some 0) (8, 0) = 0 := rfl

/-- Exact J-block moment with destination `some 0` at coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_J_1_17 :
    literalMoment .J (some 0) (8, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 1` at coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_2_0 :
    literalMoment .J (some 1) (0, 0) = (11719417 / 1250000000) := rfl

/-- Exact J-block moment with destination `some 1` at coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_2_1 :
    literalMoment .J (some 1) (0, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 1` at coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_2_2 :
    literalMoment .J (some 1) (1, 0) = (-70198793 / 5000000000) := rfl

/-- Exact J-block moment with destination `some 1` at coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_2_3 :
    literalMoment .J (some 1) (1, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 1` at coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_2_4 :
    literalMoment .J (some 1) (2, 0) = (268571 / 156250000) := rfl

/-- Exact J-block moment with destination `some 1` at coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_2_5 :
    literalMoment .J (some 1) (2, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 1` at coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_2_6 :
    literalMoment .J (some 1) (3, 0) = (1422527 / 2000000000) := rfl

/-- Exact J-block moment with destination `some 1` at coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_2_7 :
    literalMoment .J (some 1) (3, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 1` at coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_2_8 :
    literalMoment .J (some 1) (4, 0) = (1275887 / 5000000000) := rfl

/-- Exact J-block moment with destination `some 1` at coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_2_9 :
    literalMoment .J (some 1) (4, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 1` at coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_2_10 :
    literalMoment .J (some 1) (5, 0) = (326769 / 2500000000) := rfl

/-- Exact J-block moment with destination `some 1` at coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_2_11 :
    literalMoment .J (some 1) (5, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 1` at coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_2_12 :
    literalMoment .J (some 1) (6, 0) = (835887 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 1` at coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_2_13 :
    literalMoment .J (some 1) (6, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 1` at coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_J_2_14 :
    literalMoment .J (some 1) (7, 0) = (448951 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 1` at coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_J_2_15 :
    literalMoment .J (some 1) (7, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 1` at coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_J_2_16 :
    literalMoment .J (some 1) (8, 0) = 0 := rfl

/-- Exact J-block moment with destination `some 1` at coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_J_2_17 :
    literalMoment .J (some 1) (8, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 2` at coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_3_0 :
    literalMoment .J (some 2) (0, 0) = (1097327 / 250000000) := rfl

/-- Exact J-block moment with destination `some 2` at coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_3_1 :
    literalMoment .J (some 2) (0, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 2` at coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_3_2 :
    literalMoment .J (some 2) (1, 0) = (123753901 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 2` at coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_3_3 :
    literalMoment .J (some 2) (1, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 2` at coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_3_4 :
    literalMoment .J (some 2) (2, 0) = (-198201129 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 2` at coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_3_5 :
    literalMoment .J (some 2) (2, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 2` at coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_3_6 :
    literalMoment .J (some 2) (3, 0) = (636761 / 500000000) := rfl

/-- Exact J-block moment with destination `some 2` at coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_3_7 :
    literalMoment .J (some 2) (3, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 2` at coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_3_8 :
    literalMoment .J (some 2) (4, 0) = (492869 / 1000000000) := rfl

/-- Exact J-block moment with destination `some 2` at coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_3_9 :
    literalMoment .J (some 2) (4, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 2` at coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_3_10 :
    literalMoment .J (some 2) (5, 0) = (69169 / 400000000) := rfl

/-- Exact J-block moment with destination `some 2` at coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_3_11 :
    literalMoment .J (some 2) (5, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 2` at coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_3_12 :
    literalMoment .J (some 2) (6, 0) = (104469 / 1000000000) := rfl

/-- Exact J-block moment with destination `some 2` at coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_3_13 :
    literalMoment .J (some 2) (6, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 2` at coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_J_3_14 :
    literalMoment .J (some 2) (7, 0) = (522271 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 2` at coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_J_3_15 :
    literalMoment .J (some 2) (7, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 2` at coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_J_3_16 :
    literalMoment .J (some 2) (8, 0) = 0 := rfl

/-- Exact J-block moment with destination `some 2` at coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_J_3_17 :
    literalMoment .J (some 2) (8, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 3` at coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_4_0 :
    literalMoment .J (some 3) (0, 0) = (18645401 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 3` at coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_4_1 :
    literalMoment .J (some 3) (0, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 3` at coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_4_2 :
    literalMoment .J (some 3) (1, 0) = (35015491 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 3` at coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_4_3 :
    literalMoment .J (some 3) (1, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 3` at coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_4_4 :
    literalMoment .J (some 3) (2, 0) = (61237089 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 3` at coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_4_5 :
    literalMoment .J (some 3) (2, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 3` at coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_4_6 :
    literalMoment .J (some 3) (3, 0) = (-66858187 / 5000000000) := rfl

/-- Exact J-block moment with destination `some 3` at coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_4_7 :
    literalMoment .J (some 3) (3, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 3` at coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_4_8 :
    literalMoment .J (some 3) (4, 0) = (3331729 / 5000000000) := rfl

/-- Exact J-block moment with destination `some 3` at coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_4_9 :
    literalMoment .J (some 3) (4, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 3` at coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_4_10 :
    literalMoment .J (some 3) (5, 0) = (652497 / 2000000000) := rfl

/-- Exact J-block moment with destination `some 3` at coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_4_11 :
    literalMoment .J (some 3) (5, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 3` at coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_4_12 :
    literalMoment .J (some 3) (6, 0) = (668081 / 5000000000) := rfl

/-- Exact J-block moment with destination `some 3` at coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_4_13 :
    literalMoment .J (some 3) (6, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 3` at coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_J_4_14 :
    literalMoment .J (some 3) (7, 0) = (330813 / 5000000000) := rfl

/-- Exact J-block moment with destination `some 3` at coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_J_4_15 :
    literalMoment .J (some 3) (7, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 3` at coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_J_4_16 :
    literalMoment .J (some 3) (8, 0) = 0 := rfl

/-- Exact J-block moment with destination `some 3` at coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_J_4_17 :
    literalMoment .J (some 3) (8, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 4` at coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_5_0 :
    literalMoment .J (some 4) (0, 0) = (9381941 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 4` at coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_5_1 :
    literalMoment .J (some 4) (0, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 4` at coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_5_2 :
    literalMoment .J (some 4) (1, 0) = (13526587 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 4` at coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_5_3 :
    literalMoment .J (some 4) (1, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 4` at coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_5_4 :
    literalMoment .J (some 4) (2, 0) = (16323723 / 5000000000) := rfl

/-- Exact J-block moment with destination `some 4` at coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_5_5 :
    literalMoment .J (some 4) (2, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 4` at coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_5_6 :
    literalMoment .J (some 4) (3, 0) = (27963709 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 4` at coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_5_7 :
    literalMoment .J (some 4) (3, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 4` at coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_5_8 :
    literalMoment .J (some 4) (4, 0) = (-97030181 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 4` at coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_5_9 :
    literalMoment .J (some 4) (4, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 4` at coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_5_10 :
    literalMoment .J (some 4) (5, 0) = (2111977 / 5000000000) := rfl

/-- Exact J-block moment with destination `some 4` at coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_5_11 :
    literalMoment .J (some 4) (5, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 4` at coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_5_12 :
    literalMoment .J (some 4) (6, 0) = (1556717 / 5000000000) := rfl

/-- Exact J-block moment with destination `some 4` at coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_5_13 :
    literalMoment .J (some 4) (6, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 4` at coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_J_5_14 :
    literalMoment .J (some 4) (7, 0) = (443667 / 5000000000) := rfl

/-- Exact J-block moment with destination `some 4` at coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_J_5_15 :
    literalMoment .J (some 4) (7, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 4` at coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_J_5_16 :
    literalMoment .J (some 4) (8, 0) = 0 := rfl

/-- Exact J-block moment with destination `some 4` at coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_J_5_17 :
    literalMoment .J (some 4) (8, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 5` at coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_6_0 :
    literalMoment .J (some 5) (0, 0) = (6851531 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 5` at coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_6_1 :
    literalMoment .J (some 5) (0, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 5` at coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_6_2 :
    literalMoment .J (some 5) (1, 0) = (7809059 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 5` at coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_6_3 :
    literalMoment .J (some 5) (1, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 5` at coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_6_4 :
    literalMoment .J (some 5) (2, 0) = (13344619 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 5` at coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_6_5 :
    literalMoment .J (some 5) (2, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 5` at coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_6_6 :
    literalMoment .J (some 5) (3, 0) = (9205431 / 5000000000) := rfl

/-- Exact J-block moment with destination `some 5` at coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_6_7 :
    literalMoment .J (some 5) (3, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 5` at coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_6_8 :
    literalMoment .J (some 5) (4, 0) = (2320319 / 1250000000) := rfl

/-- Exact J-block moment with destination `some 5` at coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_6_9 :
    literalMoment .J (some 5) (4, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 5` at coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_6_10 :
    literalMoment .J (some 5) (5, 0) = (-37846049 / 5000000000) := rfl

/-- Exact J-block moment with destination `some 5` at coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_6_11 :
    literalMoment .J (some 5) (5, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 5` at coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_6_12 :
    literalMoment .J (some 5) (6, 0) = (1902119 / 5000000000) := rfl

/-- Exact J-block moment with destination `some 5` at coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_6_13 :
    literalMoment .J (some 5) (6, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 5` at coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_J_6_14 :
    literalMoment .J (some 5) (7, 0) = (2651329 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 5` at coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_J_6_15 :
    literalMoment .J (some 5) (7, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 5` at coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_J_6_16 :
    literalMoment .J (some 5) (8, 0) = 0 := rfl

/-- Exact J-block moment with destination `some 5` at coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_J_6_17 :
    literalMoment .J (some 5) (8, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 6` at coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_7_0 :
    literalMoment .J (some 6) (0, 0) = (2135293 / 5000000000) := rfl

/-- Exact J-block moment with destination `some 6` at coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_7_1 :
    literalMoment .J (some 6) (0, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 6` at coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_7_2 :
    literalMoment .J (some 6) (1, 0) = (1450597 / 2500000000) := rfl

/-- Exact J-block moment with destination `some 6` at coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_7_3 :
    literalMoment .J (some 6) (1, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 6` at coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_7_4 :
    literalMoment .J (some 6) (2, 0) = (6040881 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 6` at coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_7_5 :
    literalMoment .J (some 6) (2, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 6` at coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_7_6 :
    literalMoment .J (some 6) (3, 0) = (9999797 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 6` at coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_7_7 :
    literalMoment .J (some 6) (3, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 6` at coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_7_8 :
    literalMoment .J (some 6) (4, 0) = (6096983 / 5000000000) := rfl

/-- Exact J-block moment with destination `some 6` at coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_7_9 :
    literalMoment .J (some 6) (4, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 6` at coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_7_10 :
    literalMoment .J (some 6) (5, 0) = (14604877 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 6` at coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_7_11 :
    literalMoment .J (some 6) (5, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 6` at coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_7_12 :
    literalMoment .J (some 6) (6, 0) = (-60456169 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 6` at coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_7_13 :
    literalMoment .J (some 6) (6, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 6` at coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_J_7_14 :
    literalMoment .J (some 6) (7, 0) = (4573049 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 6` at coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_J_7_15 :
    literalMoment .J (some 6) (7, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 6` at coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_J_7_16 :
    literalMoment .J (some 6) (8, 0) = 0 := rfl

/-- Exact J-block moment with destination `some 6` at coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_J_7_17 :
    literalMoment .J (some 6) (8, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 7` at coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_8_0 :
    literalMoment .J (some 7) (0, 0) = (889883 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 7` at coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_8_1 :
    literalMoment .J (some 7) (0, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 7` at coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_8_2 :
    literalMoment .J (some 7) (1, 0) = (60037 / 625000000) := rfl

/-- Exact J-block moment with destination `some 7` at coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_8_3 :
    literalMoment .J (some 7) (1, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 7` at coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_8_4 :
    literalMoment .J (some 7) (2, 0) = (68801 / 625000000) := rfl

/-- Exact J-block moment with destination `some 7` at coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_8_5 :
    literalMoment .J (some 7) (2, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 7` at coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_8_6 :
    literalMoment .J (some 7) (3, 0) = (1151709 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 7` at coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_8_7 :
    literalMoment .J (some 7) (3, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 7` at coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_8_8 :
    literalMoment .J (some 7) (4, 0) = (1612829 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 7` at coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_8_9 :
    literalMoment .J (some 7) (4, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 7` at coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_8_10 :
    literalMoment .J (some 7) (5, 0) = (875977 / 5000000000) := rfl

/-- Exact J-block moment with destination `some 7` at coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_8_11 :
    literalMoment .J (some 7) (5, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 7` at coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_8_12 :
    literalMoment .J (some 7) (6, 0) = (1127949 / 5000000000) := rfl

/-- Exact J-block moment with destination `some 7` at coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_8_13 :
    literalMoment .J (some 7) (6, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 7` at coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_J_8_14 :
    literalMoment .J (some 7) (7, 0) = (-10506209 / 10000000000) := rfl

/-- Exact J-block moment with destination `some 7` at coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_J_8_15 :
    literalMoment .J (some 7) (7, 1) = 0 := rfl

/-- Exact J-block moment with destination `some 7` at coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_J_8_16 :
    literalMoment .J (some 7) (8, 0) = 0 := rfl

/-- Exact J-block moment with destination `some 7` at coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_J_8_17 :
    literalMoment .J (some 7) (8, 1) = 0 := rfl

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Upper.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.MatrixBridge
/-- Exact rational interpolation moments for block `.F` in the memory-eight
lower-endpoint certificate. Rows are ordered by `none`, then `some 0` through
`some 7`. The history coordinate `(i, a)` is stored in column `2 * i + a`. -/
def literalMomentFData : List (List ℚ) := [
  [(105005401 / 10000000000), (105005401 / 10000000000), (5699909 / 625000000), (-13806857 / 10000000000), (22923001 / 10000000000), (-68275543 / 10000000000), (18999147 / 10000000000), (-1961927 / 5000000000), (6181801 / 10000000000), (-6408673 / 5000000000), (5709449 / 10000000000), (-14761 / 312500000), (379209 / 1250000000), (-2675777 / 10000000000), (2199651 / 10000000000), (-834021 / 10000000000), 0, (-2199651 / 10000000000)],
  [(-403529713 / 10000000000), (-403529713 / 10000000000), (32761939 / 2000000000), (35458713 / 625000000), (59793277 / 5000000000), (-44223141 / 10000000000), (23848857 / 10000000000), (-95737697 / 10000000000), (7793377 / 10000000000), (-401387 / 250000000), (7176697 / 10000000000), (-15417 / 250000000), (580553 / 2500000000), (-970897 / 2000000000), (555927 / 2500000000), (-12313 / 1250000000), 0, (-555927 / 2500000000)],
  [(23169389 / 1000000000), (23169389 / 1000000000), (-2094067 / 40000000), (-9440133 / 125000000), (5460939 / 2500000000), (272680253 / 5000000000), (18518129 / 1250000000), (31575319 / 2500000000), (503167 / 1000000000), (-71556681 / 5000000000), (9815001 / 10000000000), (4783331 / 10000000000), (2722623 / 10000000000), (-3546189 / 5000000000), (485617 / 2500000000), (-156031 / 2000000000), 0, (-485617 / 2500000000)],
  [(242211 / 62500000), (242211 / 62500000), (88466103 / 5000000000), (69089223 / 5000000000), (-17185253 / 625000000), (-225948127 / 5000000000), (433873 / 1250000000), (34804379 / 1250000000), (102953 / 100000000), (1706079 / 2500000000), (89 / 625000), (-88713 / 100000000), (311281 / 1250000000), (133281 / 1250000000), (584671 / 5000000000), (-660453 / 5000000000), 0, (-584671 / 5000000000)],
  [(9204501 / 10000000000), (9204501 / 10000000000), (54530779 / 10000000000), (22663139 / 5000000000), (5229403 / 2500000000), (-33613167 / 10000000000), (-15078531 / 1250000000), (-7077293 / 500000000), (312651 / 2000000000), (122191503 / 10000000000), (10805409 / 10000000000), (4621077 / 5000000000), (742051 / 10000000000), (-5031679 / 5000000000), (256983 / 1250000000), (1313813 / 10000000000), 0, (-256983 / 1250000000)],
  [(7413091 / 10000000000), (7413091 / 10000000000), (2106727 / 1250000000), (377629 / 400000000), (27388417 / 10000000000), (10534601 / 10000000000), (888253 / 2500000000), (-4767081 / 2000000000), (-71548197 / 10000000000), (-75101209 / 10000000000), (345639 / 5000000000), (2889579 / 400000000), (322171 / 625000000), (2231729 / 5000000000), (196413 / 5000000000), (-476191 / 1000000000), 0, (-196413 / 5000000000)],
  [(2159969 / 10000000000), (2159969 / 10000000000), (6502209 / 10000000000), (27139 / 62500000), (4115043 / 10000000000), (-1193583 / 5000000000), (13131617 / 10000000000), (4508287 / 5000000000), (1516317 / 10000000000), (-116153 / 100000000), (-36016513 / 10000000000), (-3753283 / 1000000000), (75843 / 2000000000), (2274733 / 625000000), (2147917 / 5000000000), (3916619 / 10000000000), 0, (-2147917 / 5000000000)],
  [(573931 / 2500000000), (573931 / 2500000000), (3150297 / 10000000000), (854573 / 10000000000), (698727 / 2500000000), (-355389 / 10000000000), (1474381 / 2000000000), (4576997 / 10000000000), (213407 / 200000000), (659689 / 2000000000), (101599 / 1250000000), (-4928779 / 5000000000), (-15189519 / 5000000000), (-3119183 / 1000000000), (261363 / 10000000000), (30640401 / 10000000000), 0, (-261363 / 10000000000)],
  [(1293719 / 10000000000), (1293719 / 10000000000), (4829589 / 10000000000), (353587 / 1000000000), (842743 / 5000000000), (-3144103 / 10000000000), (2487537 / 10000000000), (802051 / 10000000000), (468387 / 2500000000), (-613989 / 10000000000), (2957297 / 10000000000), (1083749 / 10000000000), (356899 / 10000000000), (-1300199 / 5000000000), (-18504381 / 10000000000), (-117883 / 62500000), 0, (18504381 / 10000000000)]
]

/-- Exact rational interpolation moments for block `.J` in the memory-eight
lower-endpoint certificate. Rows are ordered by `none`, then `some 0` through
`some 7`. The history coordinate `(i, a)` is stored in column `2 * i + a`. -/
def literalMomentJData : List (List ℚ) := [
  [(78495581 / 5000000000), 0, (41894129 / 5000000000), 0, (4970899 / 5000000000), 0, (1253821 / 2500000000), 0, (2049317 / 10000000000), 0, (587757 / 5000000000), 0, (74951 / 1000000000), 0, (84579 / 2000000000), 0, 0, 0],
  [(-1959398911 / 7500000000), 0, (7215811393 / 30000000000), 0, (3619507 / 2500000000), 0, (3327591 / 5000000000), 0, (2393681 / 10000000000), 0, (1347161 / 10000000000), 0, (83473 / 1000000000), 0, (58061 / 1250000000), 0, 0, 0],
  [(47102027 / 5000000000), 0, (-10315609 / 625000000), 0, (18206181 / 10000000000), 0, (7683879 / 10000000000), 0, (269183 / 1000000000), 0, (1400941 / 10000000000), 0, (87131 / 1000000000), 0, (470191 / 10000000000), 0, 0, 0],
  [(43384997 / 10000000000), 0, (57582303 / 5000000000), 0, (-99259629 / 5000000000), 0, (2873453 / 2000000000), 0, (1013963 / 2000000000), 0, (934813 / 5000000000), 0, (1095443 / 10000000000), 0, (549261 / 10000000000), 0, 0, 0],
  [(10289209 / 5000000000), 0, (35475149 / 10000000000), 0, (6585663 / 1250000000), 0, (-131676511 / 10000000000), 0, (697981 / 1000000000), 0, (421609 / 1250000000), 0, (701429 / 5000000000), 0, (174191 / 2500000000), 0, 0, 0],
  [(11032487 / 10000000000), 0, (15897243 / 10000000000), 0, (6268689 / 2000000000), 0, (11412823 / 5000000000), 0, (-48369957 / 5000000000), 0, (532317 / 1250000000), 0, (821387 / 2500000000), 0, (234883 / 2500000000), 0, 0, 0],
  [(8574799 / 10000000000), 0, (1182189 / 1250000000), 0, (7523557 / 5000000000), 0, (608621 / 400000000), 0, (15958847 / 10000000000), 0, (-19169423 / 2500000000), 0, (3794283 / 10000000000), 0, (3278167 / 10000000000), 0, 0, 0],
  [(5517779 / 10000000000), 0, (3890951 / 5000000000), 0, (1742899 / 2500000000), 0, (10055521 / 10000000000), 0, (5645671 / 5000000000), 0, (2547257 / 2000000000), 0, (-31320069 / 5000000000), 0, (4516119 / 10000000000), 0, 0, 0],
  [(130089 / 1250000000), 0, (1127977 / 10000000000), 0, (637551 / 5000000000), 0, (257699 / 2000000000), 0, (1735709 / 10000000000), 0, (975219 / 5000000000), 0, (2041181 / 10000000000), 0, (-11338327 / 10000000000), 0, 0, 0]
]

/-- Look up the exact rational interpolation moment in the table selected by block `b`.
The optional coordinate `d` selects the row (`none` first), and the rank of the paired
history coordinate `i` selects the column. A missing row defaults to the empty list,
and a missing entry defaults to zero. -/
def literalMoment (b : Block) (d : Option (Fin 8)) (i : Fin 9 × Fin 2) : ℚ :=
  let data := match b with | .F => literalMomentFData | .J => literalMomentJData
  (data.getD (Computation.optionIndex d).val []).getD (coordinateRank i) 0

/-- The block `.F` interpolation moment at `none` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_0_0 : literalMoment .F none (0, 0) = (105005401 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_0_1 : literalMoment .F none (0, 1) = (105005401 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_0_2 : literalMoment .F none (1, 0) = (5699909 / 625000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_0_3 : literalMoment .F none (1, 1) = (-13806857 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_0_4 : literalMoment .F none (2, 0) = (22923001 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_0_5 : literalMoment .F none (2, 1) = (-68275543 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_0_6 : literalMoment .F none (3, 0) = (18999147 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_0_7 : literalMoment .F none (3, 1) = (-1961927 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_0_8 : literalMoment .F none (4, 0) = (6181801 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_0_9 : literalMoment .F none (4, 1) = (-6408673 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_0_10 : literalMoment .F none (5, 0) = (5709449 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_0_11 : literalMoment .F none (5, 1) = (-14761 / 312500000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_0_12 : literalMoment .F none (6, 0) = (379209 / 1250000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_0_13 : literalMoment .F none (6, 1) = (-2675777 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_F_0_14 : literalMoment .F none (7, 0) = (2199651 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_F_0_15 : literalMoment .F none (7, 1) = (-834021 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_F_0_16 : literalMoment .F none (8, 0) = 0 := rfl

/-- The block `.F` interpolation moment at `none` and history coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_F_0_17 : literalMoment .F none (8, 1) = (-2199651 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_1_0 : literalMoment .F (some 0) (0, 0) = (-403529713 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_1_1 : literalMoment .F (some 0) (0, 1) = (-403529713 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_1_2 : literalMoment .F (some 0) (1, 0) = (32761939 / 2000000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_1_3 : literalMoment .F (some 0) (1, 1) = (35458713 / 625000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_1_4 : literalMoment .F (some 0) (2, 0) = (59793277 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_1_5 : literalMoment .F (some 0) (2, 1) = (-44223141 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_1_6 : literalMoment .F (some 0) (3, 0) = (23848857 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_1_7 : literalMoment .F (some 0) (3, 1) = (-95737697 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_1_8 : literalMoment .F (some 0) (4, 0) = (7793377 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_1_9 : literalMoment .F (some 0) (4, 1) = (-401387 / 250000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_1_10 : literalMoment .F (some 0) (5, 0) = (7176697 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_1_11 : literalMoment .F (some 0) (5, 1) = (-15417 / 250000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_1_12 : literalMoment .F (some 0) (6, 0) = (580553 / 2500000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_1_13 : literalMoment .F (some 0) (6, 1) = (-970897 / 2000000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_F_1_14 : literalMoment .F (some 0) (7, 0) = (555927 / 2500000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_F_1_15 : literalMoment .F (some 0) (7, 1) = (-12313 / 1250000000) := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_F_1_16 : literalMoment .F (some 0) (8, 0) = 0 := rfl

/-- The block `.F` interpolation moment at `some 0` and history coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_F_1_17 : literalMoment .F (some 0) (8, 1) = (-555927 / 2500000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_2_0 : literalMoment .F (some 1) (0, 0) = (23169389 / 1000000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_2_1 : literalMoment .F (some 1) (0, 1) = (23169389 / 1000000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_2_2 : literalMoment .F (some 1) (1, 0) = (-2094067 / 40000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_2_3 : literalMoment .F (some 1) (1, 1) = (-9440133 / 125000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_2_4 : literalMoment .F (some 1) (2, 0) = (5460939 / 2500000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_2_5 : literalMoment .F (some 1) (2, 1) = (272680253 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_2_6 : literalMoment .F (some 1) (3, 0) = (18518129 / 1250000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_2_7 : literalMoment .F (some 1) (3, 1) = (31575319 / 2500000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_2_8 : literalMoment .F (some 1) (4, 0) = (503167 / 1000000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_2_9 : literalMoment .F (some 1) (4, 1) = (-71556681 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_2_10 : literalMoment .F (some 1) (5, 0) = (9815001 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_2_11 : literalMoment .F (some 1) (5, 1) = (4783331 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_2_12 : literalMoment .F (some 1) (6, 0) = (2722623 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_2_13 : literalMoment .F (some 1) (6, 1) = (-3546189 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_F_2_14 : literalMoment .F (some 1) (7, 0) = (485617 / 2500000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_F_2_15 : literalMoment .F (some 1) (7, 1) = (-156031 / 2000000000) := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_F_2_16 : literalMoment .F (some 1) (8, 0) = 0 := rfl

/-- The block `.F` interpolation moment at `some 1` and history coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_F_2_17 : literalMoment .F (some 1) (8, 1) = (-485617 / 2500000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_3_0 : literalMoment .F (some 2) (0, 0) = (242211 / 62500000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_3_1 : literalMoment .F (some 2) (0, 1) = (242211 / 62500000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_3_2 : literalMoment .F (some 2) (1, 0) = (88466103 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_3_3 : literalMoment .F (some 2) (1, 1) = (69089223 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_3_4 : literalMoment .F (some 2) (2, 0) = (-17185253 / 625000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_3_5 : literalMoment .F (some 2) (2, 1) = (-225948127 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_3_6 : literalMoment .F (some 2) (3, 0) = (433873 / 1250000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_3_7 : literalMoment .F (some 2) (3, 1) = (34804379 / 1250000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_3_8 : literalMoment .F (some 2) (4, 0) = (102953 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_3_9 : literalMoment .F (some 2) (4, 1) = (1706079 / 2500000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_3_10 : literalMoment .F (some 2) (5, 0) = (89 / 625000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_3_11 : literalMoment .F (some 2) (5, 1) = (-88713 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_3_12 : literalMoment .F (some 2) (6, 0) = (311281 / 1250000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_3_13 : literalMoment .F (some 2) (6, 1) = (133281 / 1250000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_F_3_14 : literalMoment .F (some 2) (7, 0) = (584671 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_F_3_15 : literalMoment .F (some 2) (7, 1) = (-660453 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_F_3_16 : literalMoment .F (some 2) (8, 0) = 0 := rfl

/-- The block `.F` interpolation moment at `some 2` and history coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_F_3_17 : literalMoment .F (some 2) (8, 1) = (-584671 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_4_0 : literalMoment .F (some 3) (0, 0) = (9204501 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_4_1 : literalMoment .F (some 3) (0, 1) = (9204501 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_4_2 : literalMoment .F (some 3) (1, 0) = (54530779 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_4_3 : literalMoment .F (some 3) (1, 1) = (22663139 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_4_4 : literalMoment .F (some 3) (2, 0) = (5229403 / 2500000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_4_5 : literalMoment .F (some 3) (2, 1) = (-33613167 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_4_6 : literalMoment .F (some 3) (3, 0) = (-15078531 / 1250000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_4_7 : literalMoment .F (some 3) (3, 1) = (-7077293 / 500000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_4_8 : literalMoment .F (some 3) (4, 0) = (312651 / 2000000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_4_9 : literalMoment .F (some 3) (4, 1) = (122191503 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_4_10 : literalMoment .F (some 3) (5, 0) = (10805409 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_4_11 : literalMoment .F (some 3) (5, 1) = (4621077 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_4_12 : literalMoment .F (some 3) (6, 0) = (742051 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_4_13 : literalMoment .F (some 3) (6, 1) = (-5031679 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_F_4_14 : literalMoment .F (some 3) (7, 0) = (256983 / 1250000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_F_4_15 : literalMoment .F (some 3) (7, 1) = (1313813 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_F_4_16 : literalMoment .F (some 3) (8, 0) = 0 := rfl

/-- The block `.F` interpolation moment at `some 3` and history coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_F_4_17 : literalMoment .F (some 3) (8, 1) = (-256983 / 1250000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_5_0 : literalMoment .F (some 4) (0, 0) = (7413091 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_5_1 : literalMoment .F (some 4) (0, 1) = (7413091 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_5_2 : literalMoment .F (some 4) (1, 0) = (2106727 / 1250000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_5_3 : literalMoment .F (some 4) (1, 1) = (377629 / 400000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_5_4 : literalMoment .F (some 4) (2, 0) = (27388417 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_5_5 : literalMoment .F (some 4) (2, 1) = (10534601 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_5_6 : literalMoment .F (some 4) (3, 0) = (888253 / 2500000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_5_7 : literalMoment .F (some 4) (3, 1) = (-4767081 / 2000000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_5_8 : literalMoment .F (some 4) (4, 0) = (-71548197 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_5_9 : literalMoment .F (some 4) (4, 1) = (-75101209 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_5_10 : literalMoment .F (some 4) (5, 0) = (345639 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_5_11 : literalMoment .F (some 4) (5, 1) = (2889579 / 400000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_5_12 : literalMoment .F (some 4) (6, 0) = (322171 / 625000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_5_13 : literalMoment .F (some 4) (6, 1) = (2231729 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_F_5_14 : literalMoment .F (some 4) (7, 0) = (196413 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_F_5_15 : literalMoment .F (some 4) (7, 1) = (-476191 / 1000000000) := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_F_5_16 : literalMoment .F (some 4) (8, 0) = 0 := rfl

/-- The block `.F` interpolation moment at `some 4` and history coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_F_5_17 : literalMoment .F (some 4) (8, 1) = (-196413 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_6_0 : literalMoment .F (some 5) (0, 0) = (2159969 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_6_1 : literalMoment .F (some 5) (0, 1) = (2159969 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_6_2 : literalMoment .F (some 5) (1, 0) = (6502209 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_6_3 : literalMoment .F (some 5) (1, 1) = (27139 / 62500000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_6_4 : literalMoment .F (some 5) (2, 0) = (4115043 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_6_5 : literalMoment .F (some 5) (2, 1) = (-1193583 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_6_6 : literalMoment .F (some 5) (3, 0) = (13131617 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_6_7 : literalMoment .F (some 5) (3, 1) = (4508287 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_6_8 : literalMoment .F (some 5) (4, 0) = (1516317 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_6_9 : literalMoment .F (some 5) (4, 1) = (-116153 / 100000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_6_10 : literalMoment .F (some 5) (5, 0) = (-36016513 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_6_11 : literalMoment .F (some 5) (5, 1) = (-3753283 / 1000000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_6_12 : literalMoment .F (some 5) (6, 0) = (75843 / 2000000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_6_13 : literalMoment .F (some 5) (6, 1) = (2274733 / 625000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_F_6_14 : literalMoment .F (some 5) (7, 0) = (2147917 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_F_6_15 : literalMoment .F (some 5) (7, 1) = (3916619 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_F_6_16 : literalMoment .F (some 5) (8, 0) = 0 := rfl

/-- The block `.F` interpolation moment at `some 5` and history coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_F_6_17 : literalMoment .F (some 5) (8, 1) = (-2147917 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 6` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_7_0 : literalMoment .F (some 6) (0, 0) = (573931 / 2500000000) := rfl

/-- The block `.F` interpolation moment at `some 6` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_7_1 : literalMoment .F (some 6) (0, 1) = (573931 / 2500000000) := rfl

/-- The block `.F` interpolation moment at `some 6` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_7_2 : literalMoment .F (some 6) (1, 0) = (3150297 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 6` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_7_3 : literalMoment .F (some 6) (1, 1) = (854573 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 6` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_7_4 : literalMoment .F (some 6) (2, 0) = (698727 / 2500000000) := rfl

/-- The block `.F` interpolation moment at `some 6` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_7_5 : literalMoment .F (some 6) (2, 1) = (-355389 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 6` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_7_6 : literalMoment .F (some 6) (3, 0) = (1474381 / 2000000000) := rfl

/-- The block `.F` interpolation moment at `some 6` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_7_7 : literalMoment .F (some 6) (3, 1) = (4576997 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 6` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_7_8 : literalMoment .F (some 6) (4, 0) = (213407 / 200000000) := rfl

/-- The block `.F` interpolation moment at `some 6` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_7_9 : literalMoment .F (some 6) (4, 1) = (659689 / 2000000000) := rfl

/-- The block `.F` interpolation moment at `some 6` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_7_10 : literalMoment .F (some 6) (5, 0) = (101599 / 1250000000) := rfl

/-- The block `.F` interpolation moment at `some 6` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_7_11 : literalMoment .F (some 6) (5, 1) = (-4928779 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 6` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_7_12 : literalMoment .F (some 6) (6, 0) = (-15189519 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 6` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_7_13 : literalMoment .F (some 6) (6, 1) = (-3119183 / 1000000000) := rfl

/-- The block `.F` interpolation moment at `some 6` and history coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_F_7_14 : literalMoment .F (some 6) (7, 0) = (261363 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 6` and history coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_F_7_15 : literalMoment .F (some 6) (7, 1) = (30640401 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 6` and history coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_F_7_16 : literalMoment .F (some 6) (8, 0) = 0 := rfl

/-- The block `.F` interpolation moment at `some 6` and history coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_F_7_17 : literalMoment .F (some 6) (8, 1) = (-261363 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 7` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_F_8_0 : literalMoment .F (some 7) (0, 0) = (1293719 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 7` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_F_8_1 : literalMoment .F (some 7) (0, 1) = (1293719 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 7` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_F_8_2 : literalMoment .F (some 7) (1, 0) = (4829589 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 7` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_F_8_3 : literalMoment .F (some 7) (1, 1) = (353587 / 1000000000) := rfl

/-- The block `.F` interpolation moment at `some 7` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_F_8_4 : literalMoment .F (some 7) (2, 0) = (842743 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 7` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_F_8_5 : literalMoment .F (some 7) (2, 1) = (-3144103 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 7` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_F_8_6 : literalMoment .F (some 7) (3, 0) = (2487537 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 7` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_F_8_7 : literalMoment .F (some 7) (3, 1) = (802051 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 7` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_F_8_8 : literalMoment .F (some 7) (4, 0) = (468387 / 2500000000) := rfl

/-- The block `.F` interpolation moment at `some 7` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_F_8_9 : literalMoment .F (some 7) (4, 1) = (-613989 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 7` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_F_8_10 : literalMoment .F (some 7) (5, 0) = (2957297 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 7` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_F_8_11 : literalMoment .F (some 7) (5, 1) = (1083749 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 7` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_F_8_12 : literalMoment .F (some 7) (6, 0) = (356899 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 7` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_F_8_13 : literalMoment .F (some 7) (6, 1) = (-1300199 / 5000000000) := rfl

/-- The block `.F` interpolation moment at `some 7` and history coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_F_8_14 : literalMoment .F (some 7) (7, 0) = (-18504381 / 10000000000) := rfl

/-- The block `.F` interpolation moment at `some 7` and history coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_F_8_15 : literalMoment .F (some 7) (7, 1) = (-117883 / 62500000) := rfl

/-- The block `.F` interpolation moment at `some 7` and history coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_F_8_16 : literalMoment .F (some 7) (8, 0) = 0 := rfl

/-- The block `.F` interpolation moment at `some 7` and history coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_F_8_17 : literalMoment .F (some 7) (8, 1) = (18504381 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_0_0 : literalMoment .J none (0, 0) = (78495581 / 5000000000) := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_0_1 : literalMoment .J none (0, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_0_2 : literalMoment .J none (1, 0) = (41894129 / 5000000000) := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_0_3 : literalMoment .J none (1, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_0_4 : literalMoment .J none (2, 0) = (4970899 / 5000000000) := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_0_5 : literalMoment .J none (2, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_0_6 : literalMoment .J none (3, 0) = (1253821 / 2500000000) := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_0_7 : literalMoment .J none (3, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_0_8 : literalMoment .J none (4, 0) = (2049317 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_0_9 : literalMoment .J none (4, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_0_10 : literalMoment .J none (5, 0) = (587757 / 5000000000) := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_0_11 : literalMoment .J none (5, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_0_12 : literalMoment .J none (6, 0) = (74951 / 1000000000) := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_0_13 : literalMoment .J none (6, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_J_0_14 : literalMoment .J none (7, 0) = (84579 / 2000000000) := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_J_0_15 : literalMoment .J none (7, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_J_0_16 : literalMoment .J none (8, 0) = 0 := rfl

/-- The block `.J` interpolation moment at `none` and history coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_J_0_17 : literalMoment .J none (8, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_1_0 : literalMoment .J (some 0) (0, 0) = (-1959398911 / 7500000000) := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_1_1 : literalMoment .J (some 0) (0, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_1_2 : literalMoment .J (some 0) (1, 0) = (7215811393 / 30000000000) := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_1_3 : literalMoment .J (some 0) (1, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_1_4 : literalMoment .J (some 0) (2, 0) = (3619507 / 2500000000) := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_1_5 : literalMoment .J (some 0) (2, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_1_6 : literalMoment .J (some 0) (3, 0) = (3327591 / 5000000000) := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_1_7 : literalMoment .J (some 0) (3, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_1_8 : literalMoment .J (some 0) (4, 0) = (2393681 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_1_9 : literalMoment .J (some 0) (4, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_1_10 : literalMoment .J (some 0) (5, 0) = (1347161 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_1_11 : literalMoment .J (some 0) (5, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_1_12 : literalMoment .J (some 0) (6, 0) = (83473 / 1000000000) := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_1_13 : literalMoment .J (some 0) (6, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_J_1_14 : literalMoment .J (some 0) (7, 0) = (58061 / 1250000000) := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_J_1_15 : literalMoment .J (some 0) (7, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_J_1_16 : literalMoment .J (some 0) (8, 0) = 0 := rfl

/-- The block `.J` interpolation moment at `some 0` and history coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_J_1_17 : literalMoment .J (some 0) (8, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_2_0 : literalMoment .J (some 1) (0, 0) = (47102027 / 5000000000) := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_2_1 : literalMoment .J (some 1) (0, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_2_2 : literalMoment .J (some 1) (1, 0) = (-10315609 / 625000000) := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_2_3 : literalMoment .J (some 1) (1, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_2_4 : literalMoment .J (some 1) (2, 0) = (18206181 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_2_5 : literalMoment .J (some 1) (2, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_2_6 : literalMoment .J (some 1) (3, 0) = (7683879 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_2_7 : literalMoment .J (some 1) (3, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_2_8 : literalMoment .J (some 1) (4, 0) = (269183 / 1000000000) := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_2_9 : literalMoment .J (some 1) (4, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_2_10 : literalMoment .J (some 1) (5, 0) = (1400941 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_2_11 : literalMoment .J (some 1) (5, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_2_12 : literalMoment .J (some 1) (6, 0) = (87131 / 1000000000) := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_2_13 : literalMoment .J (some 1) (6, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_J_2_14 : literalMoment .J (some 1) (7, 0) = (470191 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_J_2_15 : literalMoment .J (some 1) (7, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_J_2_16 : literalMoment .J (some 1) (8, 0) = 0 := rfl

/-- The block `.J` interpolation moment at `some 1` and history coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_J_2_17 : literalMoment .J (some 1) (8, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_3_0 : literalMoment .J (some 2) (0, 0) = (43384997 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_3_1 : literalMoment .J (some 2) (0, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_3_2 : literalMoment .J (some 2) (1, 0) = (57582303 / 5000000000) := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_3_3 : literalMoment .J (some 2) (1, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_3_4 : literalMoment .J (some 2) (2, 0) = (-99259629 / 5000000000) := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_3_5 : literalMoment .J (some 2) (2, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_3_6 : literalMoment .J (some 2) (3, 0) = (2873453 / 2000000000) := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_3_7 : literalMoment .J (some 2) (3, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_3_8 : literalMoment .J (some 2) (4, 0) = (1013963 / 2000000000) := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_3_9 : literalMoment .J (some 2) (4, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_3_10 : literalMoment .J (some 2) (5, 0) = (934813 / 5000000000) := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_3_11 : literalMoment .J (some 2) (5, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_3_12 : literalMoment .J (some 2) (6, 0) = (1095443 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_3_13 : literalMoment .J (some 2) (6, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_J_3_14 : literalMoment .J (some 2) (7, 0) = (549261 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_J_3_15 : literalMoment .J (some 2) (7, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_J_3_16 : literalMoment .J (some 2) (8, 0) = 0 := rfl

/-- The block `.J` interpolation moment at `some 2` and history coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_J_3_17 : literalMoment .J (some 2) (8, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_4_0 : literalMoment .J (some 3) (0, 0) = (10289209 / 5000000000) := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_4_1 : literalMoment .J (some 3) (0, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_4_2 : literalMoment .J (some 3) (1, 0) = (35475149 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_4_3 : literalMoment .J (some 3) (1, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_4_4 : literalMoment .J (some 3) (2, 0) = (6585663 / 1250000000) := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_4_5 : literalMoment .J (some 3) (2, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_4_6 : literalMoment .J (some 3) (3, 0) = (-131676511 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_4_7 : literalMoment .J (some 3) (3, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_4_8 : literalMoment .J (some 3) (4, 0) = (697981 / 1000000000) := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_4_9 : literalMoment .J (some 3) (4, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_4_10 : literalMoment .J (some 3) (5, 0) = (421609 / 1250000000) := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_4_11 : literalMoment .J (some 3) (5, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_4_12 : literalMoment .J (some 3) (6, 0) = (701429 / 5000000000) := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_4_13 : literalMoment .J (some 3) (6, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_J_4_14 : literalMoment .J (some 3) (7, 0) = (174191 / 2500000000) := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_J_4_15 : literalMoment .J (some 3) (7, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_J_4_16 : literalMoment .J (some 3) (8, 0) = 0 := rfl

/-- The block `.J` interpolation moment at `some 3` and history coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_J_4_17 : literalMoment .J (some 3) (8, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_5_0 : literalMoment .J (some 4) (0, 0) = (11032487 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_5_1 : literalMoment .J (some 4) (0, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_5_2 : literalMoment .J (some 4) (1, 0) = (15897243 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_5_3 : literalMoment .J (some 4) (1, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_5_4 : literalMoment .J (some 4) (2, 0) = (6268689 / 2000000000) := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_5_5 : literalMoment .J (some 4) (2, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_5_6 : literalMoment .J (some 4) (3, 0) = (11412823 / 5000000000) := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_5_7 : literalMoment .J (some 4) (3, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_5_8 : literalMoment .J (some 4) (4, 0) = (-48369957 / 5000000000) := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_5_9 : literalMoment .J (some 4) (4, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_5_10 : literalMoment .J (some 4) (5, 0) = (532317 / 1250000000) := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_5_11 : literalMoment .J (some 4) (5, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_5_12 : literalMoment .J (some 4) (6, 0) = (821387 / 2500000000) := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_5_13 : literalMoment .J (some 4) (6, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_J_5_14 : literalMoment .J (some 4) (7, 0) = (234883 / 2500000000) := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_J_5_15 : literalMoment .J (some 4) (7, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_J_5_16 : literalMoment .J (some 4) (8, 0) = 0 := rfl

/-- The block `.J` interpolation moment at `some 4` and history coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_J_5_17 : literalMoment .J (some 4) (8, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_6_0 : literalMoment .J (some 5) (0, 0) = (8574799 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_6_1 : literalMoment .J (some 5) (0, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_6_2 : literalMoment .J (some 5) (1, 0) = (1182189 / 1250000000) := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_6_3 : literalMoment .J (some 5) (1, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_6_4 : literalMoment .J (some 5) (2, 0) = (7523557 / 5000000000) := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_6_5 : literalMoment .J (some 5) (2, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_6_6 : literalMoment .J (some 5) (3, 0) = (608621 / 400000000) := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_6_7 : literalMoment .J (some 5) (3, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_6_8 : literalMoment .J (some 5) (4, 0) = (15958847 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_6_9 : literalMoment .J (some 5) (4, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_6_10 : literalMoment .J (some 5) (5, 0) = (-19169423 / 2500000000) := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_6_11 : literalMoment .J (some 5) (5, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_6_12 : literalMoment .J (some 5) (6, 0) = (3794283 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_6_13 : literalMoment .J (some 5) (6, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_J_6_14 : literalMoment .J (some 5) (7, 0) = (3278167 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_J_6_15 : literalMoment .J (some 5) (7, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_J_6_16 : literalMoment .J (some 5) (8, 0) = 0 := rfl

/-- The block `.J` interpolation moment at `some 5` and history coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_J_6_17 : literalMoment .J (some 5) (8, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 6` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_7_0 : literalMoment .J (some 6) (0, 0) = (5517779 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 6` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_7_1 : literalMoment .J (some 6) (0, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 6` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_7_2 : literalMoment .J (some 6) (1, 0) = (3890951 / 5000000000) := rfl

/-- The block `.J` interpolation moment at `some 6` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_7_3 : literalMoment .J (some 6) (1, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 6` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_7_4 : literalMoment .J (some 6) (2, 0) = (1742899 / 2500000000) := rfl

/-- The block `.J` interpolation moment at `some 6` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_7_5 : literalMoment .J (some 6) (2, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 6` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_7_6 : literalMoment .J (some 6) (3, 0) = (10055521 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 6` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_7_7 : literalMoment .J (some 6) (3, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 6` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_7_8 : literalMoment .J (some 6) (4, 0) = (5645671 / 5000000000) := rfl

/-- The block `.J` interpolation moment at `some 6` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_7_9 : literalMoment .J (some 6) (4, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 6` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_7_10 : literalMoment .J (some 6) (5, 0) = (2547257 / 2000000000) := rfl

/-- The block `.J` interpolation moment at `some 6` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_7_11 : literalMoment .J (some 6) (5, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 6` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_7_12 : literalMoment .J (some 6) (6, 0) = (-31320069 / 5000000000) := rfl

/-- The block `.J` interpolation moment at `some 6` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_7_13 : literalMoment .J (some 6) (6, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 6` and history coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_J_7_14 : literalMoment .J (some 6) (7, 0) = (4516119 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 6` and history coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_J_7_15 : literalMoment .J (some 6) (7, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 6` and history coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_J_7_16 : literalMoment .J (some 6) (8, 0) = 0 := rfl

/-- The block `.J` interpolation moment at `some 6` and history coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_J_7_17 : literalMoment .J (some 6) (8, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 7` and history coordinate `(0, 0)`. -/
@[simp] theorem lookup_moment_J_8_0 : literalMoment .J (some 7) (0, 0) = (130089 / 1250000000) := rfl

/-- The block `.J` interpolation moment at `some 7` and history coordinate `(0, 1)`. -/
@[simp] theorem lookup_moment_J_8_1 : literalMoment .J (some 7) (0, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 7` and history coordinate `(1, 0)`. -/
@[simp] theorem lookup_moment_J_8_2 : literalMoment .J (some 7) (1, 0) = (1127977 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 7` and history coordinate `(1, 1)`. -/
@[simp] theorem lookup_moment_J_8_3 : literalMoment .J (some 7) (1, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 7` and history coordinate `(2, 0)`. -/
@[simp] theorem lookup_moment_J_8_4 : literalMoment .J (some 7) (2, 0) = (637551 / 5000000000) := rfl

/-- The block `.J` interpolation moment at `some 7` and history coordinate `(2, 1)`. -/
@[simp] theorem lookup_moment_J_8_5 : literalMoment .J (some 7) (2, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 7` and history coordinate `(3, 0)`. -/
@[simp] theorem lookup_moment_J_8_6 : literalMoment .J (some 7) (3, 0) = (257699 / 2000000000) := rfl

/-- The block `.J` interpolation moment at `some 7` and history coordinate `(3, 1)`. -/
@[simp] theorem lookup_moment_J_8_7 : literalMoment .J (some 7) (3, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 7` and history coordinate `(4, 0)`. -/
@[simp] theorem lookup_moment_J_8_8 : literalMoment .J (some 7) (4, 0) = (1735709 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 7` and history coordinate `(4, 1)`. -/
@[simp] theorem lookup_moment_J_8_9 : literalMoment .J (some 7) (4, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 7` and history coordinate `(5, 0)`. -/
@[simp] theorem lookup_moment_J_8_10 : literalMoment .J (some 7) (5, 0) = (975219 / 5000000000) := rfl

/-- The block `.J` interpolation moment at `some 7` and history coordinate `(5, 1)`. -/
@[simp] theorem lookup_moment_J_8_11 : literalMoment .J (some 7) (5, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 7` and history coordinate `(6, 0)`. -/
@[simp] theorem lookup_moment_J_8_12 : literalMoment .J (some 7) (6, 0) = (2041181 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 7` and history coordinate `(6, 1)`. -/
@[simp] theorem lookup_moment_J_8_13 : literalMoment .J (some 7) (6, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 7` and history coordinate `(7, 0)`. -/
@[simp] theorem lookup_moment_J_8_14 : literalMoment .J (some 7) (7, 0) = (-11338327 / 10000000000) := rfl

/-- The block `.J` interpolation moment at `some 7` and history coordinate `(7, 1)`. -/
@[simp] theorem lookup_moment_J_8_15 : literalMoment .J (some 7) (7, 1) = 0 := rfl

/-- The block `.J` interpolation moment at `some 7` and history coordinate `(8, 0)`. -/
@[simp] theorem lookup_moment_J_8_16 : literalMoment .J (some 7) (8, 0) = 0 := rfl

/-- The block `.J` interpolation moment at `some 7` and history coordinate `(8, 1)`. -/
@[simp] theorem lookup_moment_J_8_17 : literalMoment .J (some 7) (8, 1) = 0 := rfl

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.MatrixBridge
