/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalComputation

/-!
# Shared interpolation weights for the third rational ADMM certificate

The two endpoints of the interval `[187/100, 47/25]` use the same weights
for both blocks. The supply, storage, and descent matrices are defined in
their respective endpoint modules.
-/

@[expose] public section

set_option linter.style.longLine false
set_option maxRecDepth 4096

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.InterpolationWeights

/-- The 9-by-9 interpolation weight table for block F, with the origin first. -/
def literalMuFData : List (List ℚ) := [
  [0, (76768613 / 10000000000), (10232231 / 1000000000), (2526763 / 625000000), (20808777 / 10000000000), (10101021 / 10000000000), (3916309 / 10000000000), (3021699 / 10000000000), (1510153 / 5000000000)],
  [(105005401 / 10000000000), 0, (23169389 / 1000000000), (242211 / 62500000), (9204501 / 10000000000), (7413091 / 10000000000), (2159969 / 10000000000), (573931 / 2500000000), (1293719 / 10000000000)],
  [(5699909 / 625000000), (32761939 / 2000000000), 0, (88466103 / 5000000000), (54530779 / 10000000000), (2106727 / 1250000000), (6502209 / 10000000000), (3150297 / 10000000000), (4829589 / 10000000000)],
  [(22923001 / 10000000000), (59793277 / 5000000000), (5460939 / 2500000000), 0, (5229403 / 2500000000), (27388417 / 10000000000), (4115043 / 10000000000), (698727 / 2500000000), (842743 / 5000000000)],
  [(18999147 / 10000000000), (23848857 / 10000000000), (18518129 / 1250000000), (433873 / 1250000000), 0, (888253 / 2500000000), (13131617 / 10000000000), (1474381 / 2000000000), (2487537 / 10000000000)],
  [(6181801 / 10000000000), (7793377 / 10000000000), (503167 / 1000000000), (102953 / 100000000), (312651 / 2000000000), 0, (1516317 / 10000000000), (213407 / 200000000), (468387 / 2500000000)],
  [(5709449 / 10000000000), (7176697 / 10000000000), (9815001 / 10000000000), (89 / 625000), (10805409 / 10000000000), (345639 / 5000000000), 0, (101599 / 1250000000), (2957297 / 10000000000)],
  [(379209 / 1250000000), (580553 / 2500000000), (2722623 / 10000000000), (311281 / 1250000000), (742051 / 10000000000), (322171 / 625000000), (75843 / 2000000000), 0, (356899 / 10000000000)],
  [(2199651 / 10000000000), (555927 / 2500000000), (485617 / 2500000000), (584671 / 5000000000), (256983 / 1250000000), (196413 / 5000000000), (2147917 / 5000000000), (261363 / 10000000000), 0]
]

/-- The 9-by-9 interpolation weight table for block J, with the origin first. -/
def literalMuJData : List (List ℚ) := [
  [0, (181088147 / 10000000000), (19760679 / 5000000000), (3403649 / 2000000000), (1310667 / 1250000000), (7157477 / 10000000000), (1070289 / 2000000000), (1884797 / 5000000000), (878713 / 10000000000)],
  [(78495581 / 5000000000), 0, (47102027 / 5000000000), (43384997 / 10000000000), (10289209 / 5000000000), (11032487 / 10000000000), (8574799 / 10000000000), (5517779 / 10000000000), (130089 / 1250000000)],
  [(41894129 / 5000000000), (7215811393 / 30000000000), 0, (57582303 / 5000000000), (35475149 / 10000000000), (15897243 / 10000000000), (1182189 / 1250000000), (3890951 / 5000000000), (1127977 / 10000000000)],
  [(4970899 / 5000000000), (3619507 / 2500000000), (18206181 / 10000000000), 0, (6585663 / 1250000000), (6268689 / 2000000000), (7523557 / 5000000000), (1742899 / 2500000000), (637551 / 5000000000)],
  [(1253821 / 2500000000), (3327591 / 5000000000), (7683879 / 10000000000), (2873453 / 2000000000), 0, (11412823 / 5000000000), (608621 / 400000000), (10055521 / 10000000000), (257699 / 2000000000)],
  [(2049317 / 10000000000), (2393681 / 10000000000), (269183 / 1000000000), (1013963 / 2000000000), (697981 / 1000000000), 0, (15958847 / 10000000000), (5645671 / 5000000000), (1735709 / 10000000000)],
  [(587757 / 5000000000), (1347161 / 10000000000), (1400941 / 10000000000), (934813 / 5000000000), (421609 / 1250000000), (532317 / 1250000000), 0, (2547257 / 2000000000), (975219 / 5000000000)],
  [(74951 / 1000000000), (83473 / 1000000000), (87131 / 1000000000), (1095443 / 10000000000), (701429 / 5000000000), (821387 / 2500000000), (3794283 / 10000000000), 0, (2041181 / 10000000000)],
  [(84579 / 2000000000), (58061 / 1250000000), (470191 / 10000000000), (549261 / 10000000000), (174191 / 2500000000), (234883 / 2500000000), (3278167 / 10000000000), (4516119 / 10000000000), 0]
]

/-- The weight at the ordered pair `i`, `j` for the selected block, with the origin first. -/
def literalMu (b : Block) (i j : Option (Fin 8)) : ℚ :=
  Computation.blockEntryOfRows literalMuFData literalMuJData b
    (Computation.optionIndex i).val (Computation.optionIndex j).val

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

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.InterpolationWeights

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.MatrixBridge

/-- Exact rational weights for block F, with the origin indexed first. -/
def literalMuFData : List (List ℚ) :=
  CaseThree.InterpolationWeights.literalMuFData

/-- Exact rational weights for block J, with the origin indexed first. -/
def literalMuJData : List (List ℚ) :=
  CaseThree.InterpolationWeights.literalMuJData

/-- Exact rational interpolation weight for the selected block and ordered pair. -/
def literalMu (b : Block) (i j : Option (Fin 8)) : ℚ :=
  Computation.blockEntryOfRows literalMuFData literalMuJData b
    (Computation.optionIndex i).val (Computation.optionIndex j).val

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.MatrixBridge

/-- Exact rational weights for block F, with the origin indexed first. -/
def literalMuFData : List (List ℚ) :=
  CaseThree.InterpolationWeights.literalMuFData

/-- Exact rational weights for block J, with the origin indexed first. -/
def literalMuJData : List (List ℚ) :=
  CaseThree.InterpolationWeights.literalMuJData

/-- Exact rational interpolation weight for the selected block and ordered pair. -/
def literalMu (b : Block) (i j : Option (Fin 8)) : ℚ :=
  Computation.blockEntryOfRows literalMuFData literalMuJData b
    (Computation.optionIndex i).val (Computation.optionIndex j).val

@[simp] theorem lookup_literalMuF_0_0 : literalMu .F none none = 0 := rfl
@[simp] theorem lookup_literalMuF_0_1 : literalMu .F none (some 0) = (76768613 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_0_2 : literalMu .F none (some 1) = (10232231 / 1000000000) := rfl
@[simp] theorem lookup_literalMuF_0_3 : literalMu .F none (some 2) = (2526763 / 625000000) := rfl
@[simp] theorem lookup_literalMuF_0_4 : literalMu .F none (some 3) = (20808777 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_0_5 : literalMu .F none (some 4) = (10101021 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_0_6 : literalMu .F none (some 5) = (3916309 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_0_7 : literalMu .F none (some 6) = (3021699 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_0_8 : literalMu .F none (some 7) = (1510153 / 5000000000) := rfl
@[simp] theorem lookup_literalMuF_1_0 : literalMu .F (some 0) none = (105005401 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_1_1 : literalMu .F (some 0) (some 0) = 0 := rfl
@[simp] theorem lookup_literalMuF_1_2 : literalMu .F (some 0) (some 1) = (23169389 / 1000000000) := rfl
@[simp] theorem lookup_literalMuF_1_3 : literalMu .F (some 0) (some 2) = (242211 / 62500000) := rfl
@[simp] theorem lookup_literalMuF_1_4 : literalMu .F (some 0) (some 3) = (9204501 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_1_5 : literalMu .F (some 0) (some 4) = (7413091 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_1_6 : literalMu .F (some 0) (some 5) = (2159969 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_1_7 : literalMu .F (some 0) (some 6) = (573931 / 2500000000) := rfl
@[simp] theorem lookup_literalMuF_1_8 : literalMu .F (some 0) (some 7) = (1293719 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_2_0 : literalMu .F (some 1) none = (5699909 / 625000000) := rfl
@[simp] theorem lookup_literalMuF_2_1 : literalMu .F (some 1) (some 0) = (32761939 / 2000000000) := rfl
@[simp] theorem lookup_literalMuF_2_2 : literalMu .F (some 1) (some 1) = 0 := rfl
@[simp] theorem lookup_literalMuF_2_3 : literalMu .F (some 1) (some 2) = (88466103 / 5000000000) := rfl
@[simp] theorem lookup_literalMuF_2_4 : literalMu .F (some 1) (some 3) = (54530779 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_2_5 : literalMu .F (some 1) (some 4) = (2106727 / 1250000000) := rfl
@[simp] theorem lookup_literalMuF_2_6 : literalMu .F (some 1) (some 5) = (6502209 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_2_7 : literalMu .F (some 1) (some 6) = (3150297 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_2_8 : literalMu .F (some 1) (some 7) = (4829589 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_3_0 : literalMu .F (some 2) none = (22923001 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_3_1 : literalMu .F (some 2) (some 0) = (59793277 / 5000000000) := rfl
@[simp] theorem lookup_literalMuF_3_2 : literalMu .F (some 2) (some 1) = (5460939 / 2500000000) := rfl
@[simp] theorem lookup_literalMuF_3_3 : literalMu .F (some 2) (some 2) = 0 := rfl
@[simp] theorem lookup_literalMuF_3_4 : literalMu .F (some 2) (some 3) = (5229403 / 2500000000) := rfl
@[simp] theorem lookup_literalMuF_3_5 : literalMu .F (some 2) (some 4) = (27388417 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_3_6 : literalMu .F (some 2) (some 5) = (4115043 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_3_7 : literalMu .F (some 2) (some 6) = (698727 / 2500000000) := rfl
@[simp] theorem lookup_literalMuF_3_8 : literalMu .F (some 2) (some 7) = (842743 / 5000000000) := rfl
@[simp] theorem lookup_literalMuF_4_0 : literalMu .F (some 3) none = (18999147 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_4_1 : literalMu .F (some 3) (some 0) = (23848857 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_4_2 : literalMu .F (some 3) (some 1) = (18518129 / 1250000000) := rfl
@[simp] theorem lookup_literalMuF_4_3 : literalMu .F (some 3) (some 2) = (433873 / 1250000000) := rfl
@[simp] theorem lookup_literalMuF_4_4 : literalMu .F (some 3) (some 3) = 0 := rfl
@[simp] theorem lookup_literalMuF_4_5 : literalMu .F (some 3) (some 4) = (888253 / 2500000000) := rfl
@[simp] theorem lookup_literalMuF_4_6 : literalMu .F (some 3) (some 5) = (13131617 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_4_7 : literalMu .F (some 3) (some 6) = (1474381 / 2000000000) := rfl
@[simp] theorem lookup_literalMuF_4_8 : literalMu .F (some 3) (some 7) = (2487537 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_5_0 : literalMu .F (some 4) none = (6181801 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_5_1 : literalMu .F (some 4) (some 0) = (7793377 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_5_2 : literalMu .F (some 4) (some 1) = (503167 / 1000000000) := rfl
@[simp] theorem lookup_literalMuF_5_3 : literalMu .F (some 4) (some 2) = (102953 / 100000000) := rfl
@[simp] theorem lookup_literalMuF_5_4 : literalMu .F (some 4) (some 3) = (312651 / 2000000000) := rfl
@[simp] theorem lookup_literalMuF_5_5 : literalMu .F (some 4) (some 4) = 0 := rfl
@[simp] theorem lookup_literalMuF_5_6 : literalMu .F (some 4) (some 5) = (1516317 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_5_7 : literalMu .F (some 4) (some 6) = (213407 / 200000000) := rfl
@[simp] theorem lookup_literalMuF_5_8 : literalMu .F (some 4) (some 7) = (468387 / 2500000000) := rfl
@[simp] theorem lookup_literalMuF_6_0 : literalMu .F (some 5) none = (5709449 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_6_1 : literalMu .F (some 5) (some 0) = (7176697 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_6_2 : literalMu .F (some 5) (some 1) = (9815001 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_6_3 : literalMu .F (some 5) (some 2) = (89 / 625000) := rfl
@[simp] theorem lookup_literalMuF_6_4 : literalMu .F (some 5) (some 3) = (10805409 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_6_5 : literalMu .F (some 5) (some 4) = (345639 / 5000000000) := rfl
@[simp] theorem lookup_literalMuF_6_6 : literalMu .F (some 5) (some 5) = 0 := rfl
@[simp] theorem lookup_literalMuF_6_7 : literalMu .F (some 5) (some 6) = (101599 / 1250000000) := rfl
@[simp] theorem lookup_literalMuF_6_8 : literalMu .F (some 5) (some 7) = (2957297 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_7_0 : literalMu .F (some 6) none = (379209 / 1250000000) := rfl
@[simp] theorem lookup_literalMuF_7_1 : literalMu .F (some 6) (some 0) = (580553 / 2500000000) := rfl
@[simp] theorem lookup_literalMuF_7_2 : literalMu .F (some 6) (some 1) = (2722623 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_7_3 : literalMu .F (some 6) (some 2) = (311281 / 1250000000) := rfl
@[simp] theorem lookup_literalMuF_7_4 : literalMu .F (some 6) (some 3) = (742051 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_7_5 : literalMu .F (some 6) (some 4) = (322171 / 625000000) := rfl
@[simp] theorem lookup_literalMuF_7_6 : literalMu .F (some 6) (some 5) = (75843 / 2000000000) := rfl
@[simp] theorem lookup_literalMuF_7_7 : literalMu .F (some 6) (some 6) = 0 := rfl
@[simp] theorem lookup_literalMuF_7_8 : literalMu .F (some 6) (some 7) = (356899 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_8_0 : literalMu .F (some 7) none = (2199651 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_8_1 : literalMu .F (some 7) (some 0) = (555927 / 2500000000) := rfl
@[simp] theorem lookup_literalMuF_8_2 : literalMu .F (some 7) (some 1) = (485617 / 2500000000) := rfl
@[simp] theorem lookup_literalMuF_8_3 : literalMu .F (some 7) (some 2) = (584671 / 5000000000) := rfl
@[simp] theorem lookup_literalMuF_8_4 : literalMu .F (some 7) (some 3) = (256983 / 1250000000) := rfl
@[simp] theorem lookup_literalMuF_8_5 : literalMu .F (some 7) (some 4) = (196413 / 5000000000) := rfl
@[simp] theorem lookup_literalMuF_8_6 : literalMu .F (some 7) (some 5) = (2147917 / 5000000000) := rfl
@[simp] theorem lookup_literalMuF_8_7 : literalMu .F (some 7) (some 6) = (261363 / 10000000000) := rfl
@[simp] theorem lookup_literalMuF_8_8 : literalMu .F (some 7) (some 7) = 0 := rfl
@[simp] theorem lookup_literalMuJ_0_0 : literalMu .J none none = 0 := rfl
@[simp] theorem lookup_literalMuJ_0_1 : literalMu .J none (some 0) = (181088147 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_0_2 : literalMu .J none (some 1) = (19760679 / 5000000000) := rfl
@[simp] theorem lookup_literalMuJ_0_3 : literalMu .J none (some 2) = (3403649 / 2000000000) := rfl
@[simp] theorem lookup_literalMuJ_0_4 : literalMu .J none (some 3) = (1310667 / 1250000000) := rfl
@[simp] theorem lookup_literalMuJ_0_5 : literalMu .J none (some 4) = (7157477 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_0_6 : literalMu .J none (some 5) = (1070289 / 2000000000) := rfl
@[simp] theorem lookup_literalMuJ_0_7 : literalMu .J none (some 6) = (1884797 / 5000000000) := rfl
@[simp] theorem lookup_literalMuJ_0_8 : literalMu .J none (some 7) = (878713 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_1_0 : literalMu .J (some 0) none = (78495581 / 5000000000) := rfl
@[simp] theorem lookup_literalMuJ_1_1 : literalMu .J (some 0) (some 0) = 0 := rfl
@[simp] theorem lookup_literalMuJ_1_2 : literalMu .J (some 0) (some 1) = (47102027 / 5000000000) := rfl
@[simp] theorem lookup_literalMuJ_1_3 : literalMu .J (some 0) (some 2) = (43384997 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_1_4 : literalMu .J (some 0) (some 3) = (10289209 / 5000000000) := rfl
@[simp] theorem lookup_literalMuJ_1_5 : literalMu .J (some 0) (some 4) = (11032487 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_1_6 : literalMu .J (some 0) (some 5) = (8574799 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_1_7 : literalMu .J (some 0) (some 6) = (5517779 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_1_8 : literalMu .J (some 0) (some 7) = (130089 / 1250000000) := rfl
@[simp] theorem lookup_literalMuJ_2_0 : literalMu .J (some 1) none = (41894129 / 5000000000) := rfl
@[simp] theorem lookup_literalMuJ_2_1 : literalMu .J (some 1) (some 0) = (7215811393 / 30000000000) := rfl
@[simp] theorem lookup_literalMuJ_2_2 : literalMu .J (some 1) (some 1) = 0 := rfl
@[simp] theorem lookup_literalMuJ_2_3 : literalMu .J (some 1) (some 2) = (57582303 / 5000000000) := rfl
@[simp] theorem lookup_literalMuJ_2_4 : literalMu .J (some 1) (some 3) = (35475149 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_2_5 : literalMu .J (some 1) (some 4) = (15897243 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_2_6 : literalMu .J (some 1) (some 5) = (1182189 / 1250000000) := rfl
@[simp] theorem lookup_literalMuJ_2_7 : literalMu .J (some 1) (some 6) = (3890951 / 5000000000) := rfl
@[simp] theorem lookup_literalMuJ_2_8 : literalMu .J (some 1) (some 7) = (1127977 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_3_0 : literalMu .J (some 2) none = (4970899 / 5000000000) := rfl
@[simp] theorem lookup_literalMuJ_3_1 : literalMu .J (some 2) (some 0) = (3619507 / 2500000000) := rfl
@[simp] theorem lookup_literalMuJ_3_2 : literalMu .J (some 2) (some 1) = (18206181 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_3_3 : literalMu .J (some 2) (some 2) = 0 := rfl
@[simp] theorem lookup_literalMuJ_3_4 : literalMu .J (some 2) (some 3) = (6585663 / 1250000000) := rfl
@[simp] theorem lookup_literalMuJ_3_5 : literalMu .J (some 2) (some 4) = (6268689 / 2000000000) := rfl
@[simp] theorem lookup_literalMuJ_3_6 : literalMu .J (some 2) (some 5) = (7523557 / 5000000000) := rfl
@[simp] theorem lookup_literalMuJ_3_7 : literalMu .J (some 2) (some 6) = (1742899 / 2500000000) := rfl
@[simp] theorem lookup_literalMuJ_3_8 : literalMu .J (some 2) (some 7) = (637551 / 5000000000) := rfl
@[simp] theorem lookup_literalMuJ_4_0 : literalMu .J (some 3) none = (1253821 / 2500000000) := rfl
@[simp] theorem lookup_literalMuJ_4_1 : literalMu .J (some 3) (some 0) = (3327591 / 5000000000) := rfl
@[simp] theorem lookup_literalMuJ_4_2 : literalMu .J (some 3) (some 1) = (7683879 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_4_3 : literalMu .J (some 3) (some 2) = (2873453 / 2000000000) := rfl
@[simp] theorem lookup_literalMuJ_4_4 : literalMu .J (some 3) (some 3) = 0 := rfl
@[simp] theorem lookup_literalMuJ_4_5 : literalMu .J (some 3) (some 4) = (11412823 / 5000000000) := rfl
@[simp] theorem lookup_literalMuJ_4_6 : literalMu .J (some 3) (some 5) = (608621 / 400000000) := rfl
@[simp] theorem lookup_literalMuJ_4_7 : literalMu .J (some 3) (some 6) = (10055521 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_4_8 : literalMu .J (some 3) (some 7) = (257699 / 2000000000) := rfl
@[simp] theorem lookup_literalMuJ_5_0 : literalMu .J (some 4) none = (2049317 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_5_1 : literalMu .J (some 4) (some 0) = (2393681 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_5_2 : literalMu .J (some 4) (some 1) = (269183 / 1000000000) := rfl
@[simp] theorem lookup_literalMuJ_5_3 : literalMu .J (some 4) (some 2) = (1013963 / 2000000000) := rfl
@[simp] theorem lookup_literalMuJ_5_4 : literalMu .J (some 4) (some 3) = (697981 / 1000000000) := rfl
@[simp] theorem lookup_literalMuJ_5_5 : literalMu .J (some 4) (some 4) = 0 := rfl
@[simp] theorem lookup_literalMuJ_5_6 : literalMu .J (some 4) (some 5) = (15958847 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_5_7 : literalMu .J (some 4) (some 6) = (5645671 / 5000000000) := rfl
@[simp] theorem lookup_literalMuJ_5_8 : literalMu .J (some 4) (some 7) = (1735709 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_6_0 : literalMu .J (some 5) none = (587757 / 5000000000) := rfl
@[simp] theorem lookup_literalMuJ_6_1 : literalMu .J (some 5) (some 0) = (1347161 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_6_2 : literalMu .J (some 5) (some 1) = (1400941 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_6_3 : literalMu .J (some 5) (some 2) = (934813 / 5000000000) := rfl
@[simp] theorem lookup_literalMuJ_6_4 : literalMu .J (some 5) (some 3) = (421609 / 1250000000) := rfl
@[simp] theorem lookup_literalMuJ_6_5 : literalMu .J (some 5) (some 4) = (532317 / 1250000000) := rfl
@[simp] theorem lookup_literalMuJ_6_6 : literalMu .J (some 5) (some 5) = 0 := rfl
@[simp] theorem lookup_literalMuJ_6_7 : literalMu .J (some 5) (some 6) = (2547257 / 2000000000) := rfl
@[simp] theorem lookup_literalMuJ_6_8 : literalMu .J (some 5) (some 7) = (975219 / 5000000000) := rfl
@[simp] theorem lookup_literalMuJ_7_0 : literalMu .J (some 6) none = (74951 / 1000000000) := rfl
@[simp] theorem lookup_literalMuJ_7_1 : literalMu .J (some 6) (some 0) = (83473 / 1000000000) := rfl
@[simp] theorem lookup_literalMuJ_7_2 : literalMu .J (some 6) (some 1) = (87131 / 1000000000) := rfl
@[simp] theorem lookup_literalMuJ_7_3 : literalMu .J (some 6) (some 2) = (1095443 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_7_4 : literalMu .J (some 6) (some 3) = (701429 / 5000000000) := rfl
@[simp] theorem lookup_literalMuJ_7_5 : literalMu .J (some 6) (some 4) = (821387 / 2500000000) := rfl
@[simp] theorem lookup_literalMuJ_7_6 : literalMu .J (some 6) (some 5) = (3794283 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_7_7 : literalMu .J (some 6) (some 6) = 0 := rfl
@[simp] theorem lookup_literalMuJ_7_8 : literalMu .J (some 6) (some 7) = (2041181 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_8_0 : literalMu .J (some 7) none = (84579 / 2000000000) := rfl
@[simp] theorem lookup_literalMuJ_8_1 : literalMu .J (some 7) (some 0) = (58061 / 1250000000) := rfl
@[simp] theorem lookup_literalMuJ_8_2 : literalMu .J (some 7) (some 1) = (470191 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_8_3 : literalMu .J (some 7) (some 2) = (549261 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_8_4 : literalMu .J (some 7) (some 3) = (174191 / 2500000000) := rfl
@[simp] theorem lookup_literalMuJ_8_5 : literalMu .J (some 7) (some 4) = (234883 / 2500000000) := rfl
@[simp] theorem lookup_literalMuJ_8_6 : literalMu .J (some 7) (some 5) = (3278167 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_8_7 : literalMu .J (some 7) (some 6) = (4516119 / 10000000000) := rfl
@[simp] theorem lookup_literalMuJ_8_8 : literalMu .J (some 7) (some 7) = 0 := rfl

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.MatrixBridge
