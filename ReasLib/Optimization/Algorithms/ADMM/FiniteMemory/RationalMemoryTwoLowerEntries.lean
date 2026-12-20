/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerEndpointMatrixData
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMatrixAssembly

/-! Exact rational entries of the supply, storage, and descent candidates for the
memory-two ADMM certificate at the lower endpoint `3/2`, including the embeddings of
the storage matrix on the previous and current histories. -/

public section

set_option linter.style.longLine false
set_option maxRecDepth 4096

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.MatrixBridge

/-- Exact rational entry of the candidate supply matrix
at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_0_0 : literalQ (0, 0) (0, 0) = (-123333 / 1000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_0_1 : literalQ (0, 0) (0, 1) = (559 / 10000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_0_2 : literalQ (0, 0) (1, 0) = (37261 / 400000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_0_3 : literalQ (0, 0) (1, 1) = (-33633 / 800000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_0_4 : literalQ (0, 0) (2, 0) = (31909 / 500000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_0_5 : literalQ (0, 0) (2, 1) = (28117 / 2000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_0_6 : literalQ (0, 0) (3, 0) = (-81293 / 2000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_0_7 : literalQ (0, 0) (3, 1) = (-137337 / 4000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_1_0 : literalQ (0, 1) (0, 0) = (559 / 10000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_1_1 : literalQ (0, 1) (0, 1) = (-122333 / 1000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_1_2 : literalQ (0, 1) (1, 0) = (-24313 / 400000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_1_3 : literalQ (0, 1) (1, 1) = (245277 / 4000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_1_4 : literalQ (0, 1) (2, 0) = (45529 / 1000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_1_5 : literalQ (0, 1) (2, 1) = (111047 / 1000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_1_6 : literalQ (0, 1) (3, 0) = (-81293 / 2000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_1_7 : literalQ (0, 1) (3, 1) = (-137337 / 4000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_2_0 : literalQ (1, 0) (0, 0) = (37261 / 400000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_2_1 : literalQ (1, 0) (0, 1) = (-24313 / 400000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_2_2 : literalQ (1, 0) (1, 0) = (-15743 / 250000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_2_3 : literalQ (1, 0) (1, 1) = (-7823 / 200000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_2_4 : literalQ (1, 0) (2, 0) = (-46343 / 2000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_2_5 : literalQ (1, 0) (2, 1) = (29037 / 500000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_2_6 : literalQ (1, 0) (3, 0) = 0 := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_2_7 : literalQ (1, 0) (3, 1) = (21863 / 400000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_3_0 : literalQ (1, 1) (0, 0) = (-33633 / 800000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_3_1 : literalQ (1, 1) (0, 1) = (245277 / 4000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_3_2 : literalQ (1, 1) (1, 0) = (-7823 / 200000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_3_3 : literalQ (1, 1) (1, 1) = (-25311 / 400000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_3_4 : literalQ (1, 1) (2, 0) = (162039 / 4000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_3_5 : literalQ (1, 1) (2, 1) = (-53271 / 4000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_3_6 : literalQ (1, 1) (3, 0) = (81293 / 2000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_3_7 : literalQ (1, 1) (3, 1) = (-11913 / 250000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_4_0 : literalQ (2, 0) (0, 0) = (31909 / 500000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_4_1 : literalQ (2, 0) (0, 1) = (45529 / 1000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_4_2 : literalQ (2, 0) (1, 0) = (-46343 / 2000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_4_3 : literalQ (2, 0) (1, 1) = (162039 / 4000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_4_4 : literalQ (2, 0) (2, 0) = (-81293 / 1000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_4_5 : literalQ (2, 0) (2, 1) = (-112779 / 1000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_4_6 : literalQ (2, 0) (3, 0) = (81293 / 2000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_4_7 : literalQ (2, 0) (3, 1) = (81293 / 4000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_5_0 : literalQ (2, 1) (0, 0) = (28117 / 2000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_5_1 : literalQ (2, 1) (0, 1) = (111047 / 1000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_5_2 : literalQ (2, 1) (1, 0) = (29037 / 500000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_5_3 : literalQ (2, 1) (1, 1) = (-53271 / 4000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_5_4 : literalQ (2, 1) (2, 0) = (-112779 / 1000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_5_5 : literalQ (2, 1) (2, 1) = (-49807 / 1000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_5_6 : literalQ (2, 1) (3, 0) = (81293 / 2000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_5_7 : literalQ (2, 1) (3, 1) = (81293 / 4000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_6_0 : literalQ (3, 0) (0, 0) = (-81293 / 2000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_6_1 : literalQ (3, 0) (0, 1) = (-81293 / 2000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_6_2 : literalQ (3, 0) (1, 0) = 0 := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_6_3 : literalQ (3, 0) (1, 1) = (81293 / 2000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_6_4 : literalQ (3, 0) (2, 0) = (81293 / 2000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_6_5 : literalQ (3, 0) (2, 1) = (81293 / 2000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_6_6 : literalQ (3, 0) (3, 0) = 0 := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_6_7 : literalQ (3, 0) (3, 1) = (-81293 / 2000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalQ_7_0 : literalQ (3, 1) (0, 0) = (-137337 / 4000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalQ_7_1 : literalQ (3, 1) (0, 1) = (-137337 / 4000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalQ_7_2 : literalQ (3, 1) (1, 0) = (21863 / 400000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalQ_7_3 : literalQ (3, 1) (1, 1) = (-11913 / 250000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalQ_7_4 : literalQ (3, 1) (2, 0) = (81293 / 4000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalQ_7_5 : literalQ (3, 1) (2, 1) = (81293 / 4000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_literalQ_7_6 : literalQ (3, 1) (3, 0) = (-81293 / 2000000) := rfl

/-- Exact rational entry of the candidate supply matrix
at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_literalQ_7_7 : literalQ (3, 1) (3, 1) = (81293 / 2000000) := rfl

/-- Exact rational entry of the candidate supply-action matrix
at row `(0, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_0_0 : literalAction (0, 0) 0 = (-7009 / 1000000) := rfl

/-- Exact rational entry of the candidate supply-action matrix
at row `(0, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_0_1 : literalAction (0, 0) 1 = (-6417 / 1000000) := rfl

/-- Exact rational entry of the candidate supply-action matrix
at row `(0, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_1_0 : literalAction (0, 1) 0 = 0 := rfl

/-- Exact rational entry of the candidate supply-action matrix
at row `(0, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_1_1 : literalAction (0, 1) 1 = (15699 / 1000000) := rfl

/-- Exact rational entry of the candidate supply-action matrix
at row `(1, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_2_0 : literalAction (1, 0) 0 = (7009 / 1000000) := rfl

/-- Exact rational entry of the candidate supply-action matrix
at row `(1, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_2_1 : literalAction (1, 0) 1 = (6417 / 500000) := rfl

/-- Exact rational entry of the candidate supply-action matrix
at row `(1, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_3_0 : literalAction (1, 1) 0 = 0 := rfl

/-- Exact rational entry of the candidate supply-action matrix
at row `(1, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_3_1 : literalAction (1, 1) 1 = (-3933 / 62500) := rfl

/-- Exact rational entry of the candidate supply-action matrix
at row `(2, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_4_0 : literalAction (2, 0) 0 = 0 := rfl

/-- Exact rational entry of the candidate supply-action matrix
at row `(2, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_4_1 : literalAction (2, 0) 1 = (-6417 / 1000000) := rfl

/-- Exact rational entry of the candidate supply-action matrix
at row `(2, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_5_0 : literalAction (2, 1) 0 = 0 := rfl

/-- Exact rational entry of the candidate supply-action matrix
at row `(2, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_5_1 : literalAction (2, 1) 1 = (136491 / 2000000) := rfl

/-- Exact rational entry of the candidate supply-action matrix
at row `(3, 0)` and column `0`. -/
@[simp] theorem lookup_literalAction_6_0 : literalAction (3, 0) 0 = 0 := rfl

/-- Exact rational entry of the candidate supply-action matrix
at row `(3, 0)` and column `1`. -/
@[simp] theorem lookup_literalAction_6_1 : literalAction (3, 0) 1 = 0 := rfl

/-- Exact rational entry of the candidate supply-action matrix
at row `(3, 1)` and column `0`. -/
@[simp] theorem lookup_literalAction_7_0 : literalAction (3, 1) 0 = 0 := rfl

/-- Exact rational entry of the candidate supply-action matrix
at row `(3, 1)` and column `1`. -/
@[simp] theorem lookup_literalAction_7_1 : literalAction (3, 1) 1 = (-42033 / 2000000) := rfl

/-- Exact rational entry of the candidate signed supply-action prefix matrix
at row `(0, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_0_0 : literalPrefix (0, 0) 0 = (7009 / 1000000) := rfl

/-- Exact rational entry of the candidate signed supply-action prefix matrix
at row `(0, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_0_1 : literalPrefix (0, 0) 1 = (6417 / 1000000) := rfl

/-- Exact rational entry of the candidate signed supply-action prefix matrix
at row `(0, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_1_0 : literalPrefix (0, 1) 0 = 0 := rfl

/-- Exact rational entry of the candidate signed supply-action prefix matrix
at row `(0, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_1_1 : literalPrefix (0, 1) 1 = (-15699 / 1000000) := rfl

/-- Exact rational entry of the candidate signed supply-action prefix matrix
at row `(1, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_2_0 : literalPrefix (1, 0) 0 = 0 := rfl

/-- Exact rational entry of the candidate signed supply-action prefix matrix
at row `(1, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_2_1 : literalPrefix (1, 0) 1 = (-6417 / 1000000) := rfl

/-- Exact rational entry of the candidate signed supply-action prefix matrix
at row `(1, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_3_0 : literalPrefix (1, 1) 0 = 0 := rfl

/-- Exact rational entry of the candidate signed supply-action prefix matrix
at row `(1, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_3_1 : literalPrefix (1, 1) 1 = (47229 / 1000000) := rfl

/-- Exact rational entry of the candidate signed supply-action prefix matrix
at row `(2, 0)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_4_0 : literalPrefix (2, 0) 0 = 0 := rfl

/-- Exact rational entry of the candidate signed supply-action prefix matrix
at row `(2, 0)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_4_1 : literalPrefix (2, 0) 1 = 0 := rfl

/-- Exact rational entry of the candidate signed supply-action prefix matrix
at row `(2, 1)` and column `0`. -/
@[simp] theorem lookup_literalPrefix_5_0 : literalPrefix (2, 1) 0 = 0 := rfl

/-- Exact rational entry of the candidate signed supply-action prefix matrix
at row `(2, 1)` and column `1`. -/
@[simp] theorem lookup_literalPrefix_5_1 : literalPrefix (2, 1) 1 = (-42033 / 2000000) := rfl

/-- Exact rational entry of the candidate leading storage block
at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_0_0 : literalA (0, 0) (0, 0) = (8350767 / 100000000) := rfl

/-- Exact rational entry of the candidate leading storage block
at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_0_1 : literalA (0, 0) (0, 1) = (-8831839 / 100000000) := rfl

/-- Exact rational entry of the candidate leading storage block
at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_0_2 : literalA (0, 0) (1, 0) = (-678671 / 12500000) := rfl

/-- Exact rational entry of the candidate leading storage block
at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_0_3 : literalA (0, 0) (1, 1) = (7013879 / 100000000) := rfl

/-- Exact rational entry of the candidate leading storage block
at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_1_0 : literalA (0, 1) (0, 0) = (-8831839 / 100000000) := rfl

/-- Exact rational entry of the candidate leading storage block
at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_1_1 : literalA (0, 1) (0, 1) = (8422643 / 100000000) := rfl

/-- Exact rational entry of the candidate leading storage block
at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_1_2 : literalA (0, 1) (1, 0) = (8469609 / 100000000) := rfl

/-- Exact rational entry of the candidate leading storage block
at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_1_3 : literalA (0, 1) (1, 1) = (-2429443 / 100000000) := rfl

/-- Exact rational entry of the candidate leading storage block
at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_2_0 : literalA (1, 0) (0, 0) = (-678671 / 12500000) := rfl

/-- Exact rational entry of the candidate leading storage block
at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_2_1 : literalA (1, 0) (0, 1) = (8469609 / 100000000) := rfl

/-- Exact rational entry of the candidate leading storage block
at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_2_2 : literalA (1, 0) (1, 0) = (2272261 / 25000000) := rfl

/-- Exact rational entry of the candidate leading storage block
at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_2_3 : literalA (1, 0) (1, 1) = (-852583 / 12500000) := rfl

/-- Exact rational entry of the candidate leading storage block
at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalA_3_0 : literalA (1, 1) (0, 0) = (7013879 / 100000000) := rfl

/-- Exact rational entry of the candidate leading storage block
at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalA_3_1 : literalA (1, 1) (0, 1) = (-2429443 / 100000000) := rfl

/-- Exact rational entry of the candidate leading storage block
at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalA_3_2 : literalA (1, 1) (1, 0) = (-852583 / 12500000) := rfl

/-- Exact rational entry of the candidate leading storage block
at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalA_3_3 : literalA (1, 1) (1, 1) = (10436193 / 100000000) := rfl

/-- Exact rational entry of the candidate off-diagonal storage block
at row `(0, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_0_0 : literalT (0, 0) 0 = (-2220499 / 100000000) := rfl

/-- Exact rational entry of the candidate off-diagonal storage block
at row `(0, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_0_1 : literalT (0, 0) 1 = (122983 / 5000000) := rfl

/-- Exact rational entry of the candidate off-diagonal storage block
at row `(0, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_1_0 : literalT (0, 1) 0 = (36223 / 10000000) := rfl

/-- Exact rational entry of the candidate off-diagonal storage block
at row `(0, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_1_1 : literalT (0, 1) 1 = (-75631 / 1000000) := rfl

/-- Exact rational entry of the candidate off-diagonal storage block
at row `(1, 0)` and column `0`. -/
@[simp] theorem lookup_literalT_2_0 : literalT (1, 0) 0 = (-914919 / 25000000) := rfl

/-- Exact rational entry of the candidate off-diagonal storage block
at row `(1, 0)` and column `1`. -/
@[simp] theorem lookup_literalT_2_1 : literalT (1, 0) 1 = (-458129 / 20000000) := rfl

/-- Exact rational entry of the candidate off-diagonal storage block
at row `(1, 1)` and column `0`. -/
@[simp] theorem lookup_literalT_3_0 : literalT (1, 1) 0 = (-38643 / 20000000) := rfl

/-- Exact rational entry of the candidate off-diagonal storage block
at row `(1, 1)` and column `1`. -/
@[simp] theorem lookup_literalT_3_1 : literalT (1, 1) 1 = (-65677 / 2000000) := rfl

/-- Exact rational entry of the candidate terminal storage block
at row `0` and column `0`. -/
@[simp] theorem lookup_literalW_0_0 : literalW 0 0 = (235207 / 4000000) := rfl

/-- Exact rational entry of the candidate terminal storage block
at row `0` and column `1`. -/
@[simp] theorem lookup_literalW_0_1 : literalW 0 1 = (-33803 / 20000000) := rfl

/-- Exact rational entry of the candidate terminal storage block
at row `1` and column `0`. -/
@[simp] theorem lookup_literalW_1_0 : literalW 1 0 = (-33803 / 20000000) := rfl

/-- Exact rational entry of the candidate terminal storage block
at row `1` and column `1`. -/
@[simp] theorem lookup_literalW_1_1 : literalW 1 1 = (87453 / 1000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_0_0 : literalP (0, 0) (0, 0) = (8350767 / 100000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_0_1 : literalP (0, 0) (0, 1) = (-8831839 / 100000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_0_2 : literalP (0, 0) (1, 0) = (-678671 / 12500000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_0_3 : literalP (0, 0) (1, 1) = (7013879 / 100000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_0_4 : literalP (0, 0) (2, 0) = (-2220499 / 100000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_0_5 : literalP (0, 0) (2, 1) = (122983 / 5000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_1_0 : literalP (0, 1) (0, 0) = (-8831839 / 100000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_1_1 : literalP (0, 1) (0, 1) = (8422643 / 100000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_1_2 : literalP (0, 1) (1, 0) = (8469609 / 100000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_1_3 : literalP (0, 1) (1, 1) = (-2429443 / 100000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_1_4 : literalP (0, 1) (2, 0) = (36223 / 10000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_1_5 : literalP (0, 1) (2, 1) = (-75631 / 1000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_2_0 : literalP (1, 0) (0, 0) = (-678671 / 12500000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_2_1 : literalP (1, 0) (0, 1) = (8469609 / 100000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_2_2 : literalP (1, 0) (1, 0) = (2272261 / 25000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_2_3 : literalP (1, 0) (1, 1) = (-852583 / 12500000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_2_4 : literalP (1, 0) (2, 0) = (-914919 / 25000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_2_5 : literalP (1, 0) (2, 1) = (-458129 / 20000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_3_0 : literalP (1, 1) (0, 0) = (7013879 / 100000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_3_1 : literalP (1, 1) (0, 1) = (-2429443 / 100000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_3_2 : literalP (1, 1) (1, 0) = (-852583 / 12500000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_3_3 : literalP (1, 1) (1, 1) = (10436193 / 100000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_3_4 : literalP (1, 1) (2, 0) = (-38643 / 20000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_3_5 : literalP (1, 1) (2, 1) = (-65677 / 2000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_4_0 : literalP (2, 0) (0, 0) = (-2220499 / 100000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_4_1 : literalP (2, 0) (0, 1) = (36223 / 10000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_4_2 : literalP (2, 0) (1, 0) = (-914919 / 25000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_4_3 : literalP (2, 0) (1, 1) = (-38643 / 20000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_4_4 : literalP (2, 0) (2, 0) = (235207 / 4000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_4_5 : literalP (2, 0) (2, 1) = (-33803 / 20000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_literalP_5_0 : literalP (2, 1) (0, 0) = (122983 / 5000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_literalP_5_1 : literalP (2, 1) (0, 1) = (-75631 / 1000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_literalP_5_2 : literalP (2, 1) (1, 0) = (-458129 / 20000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_literalP_5_3 : literalP (2, 1) (1, 1) = (-65677 / 2000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_literalP_5_4 : literalP (2, 1) (2, 0) = (-33803 / 20000000) := rfl

/-- Exact rational entry of the candidate full storage matrix
at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_literalP_5_5 : literalP (2, 1) (2, 1) = (87453 / 1000000) := rfl

open MatrixAssembly

/-- Exact rational entry of the descent candidate
at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_0_0 :
    literalDescent (0, 0) (0, 0) = (3982533 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_0_0 :
    previousPadding literalP (0, 0) (0, 0) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(0, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_0_0 :
    currentPadding literalP (0, 0) (0, 0) = (8350767 / 100000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_0_1 :
    literalDescent (0, 0) (0, 1) = (3241839 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_0_1 :
    previousPadding literalP (0, 0) (0, 1) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(0, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_0_1 :
    currentPadding literalP (0, 0) (0, 1) = (-8831839 / 100000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_0_2 :
    literalDescent (0, 0) (1, 0) = (-1942941 / 50000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_0_2 :
    previousPadding literalP (0, 0) (1, 0) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(0, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_0_2 :
    currentPadding literalP (0, 0) (1, 0) = (-678671 / 12500000) := rfl

/-- Exact rational entry of the descent candidate
at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_0_3 :
    literalDescent (0, 0) (1, 1) = (-1404877 / 50000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_0_3 :
    previousPadding literalP (0, 0) (1, 1) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(0, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_0_3 :
    currentPadding literalP (0, 0) (1, 1) = (7013879 / 100000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_0_4 :
    literalDescent (0, 0) (2, 0) = (-4161301 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_0_4 :
    previousPadding literalP (0, 0) (2, 0) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(0, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_0_4 :
    currentPadding literalP (0, 0) (2, 0) = (-2220499 / 100000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_0_5 :
    literalDescent (0, 0) (2, 1) = (-386551 / 10000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_0_5 :
    previousPadding literalP (0, 0) (2, 1) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(0, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_0_5 :
    currentPadding literalP (0, 0) (2, 1) = (122983 / 5000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_0_6 :
    literalDescent (0, 0) (3, 0) = (81293 / 2000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_0_6 :
    previousPadding literalP (0, 0) (3, 0) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(0, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_0_6 :
    currentPadding literalP (0, 0) (3, 0) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_0_7 :
    literalDescent (0, 0) (3, 1) = (137337 / 4000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_0_7 :
    previousPadding literalP (0, 0) (3, 1) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(0, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_0_7 :
    currentPadding literalP (0, 0) (3, 1) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_1_0 :
    literalDescent (0, 1) (0, 0) = (3241839 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_1_0 :
    previousPadding literalP (0, 1) (0, 0) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(0, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_1_0 :
    currentPadding literalP (0, 1) (0, 0) = (-8831839 / 100000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_1_1 :
    literalDescent (0, 1) (0, 1) = (3810657 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_1_1 :
    previousPadding literalP (0, 1) (0, 1) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(0, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_1_1 :
    currentPadding literalP (0, 1) (0, 1) = (8422643 / 100000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_1_2 :
    literalDescent (0, 1) (1, 0) = (-2391359 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_1_2 :
    previousPadding literalP (0, 1) (1, 0) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(0, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_1_2 :
    currentPadding literalP (0, 1) (1, 0) = (8469609 / 100000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_1_3 :
    literalDescent (0, 1) (1, 1) = (-1851241 / 50000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_1_3 :
    previousPadding literalP (0, 1) (1, 1) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(0, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_1_3 :
    currentPadding literalP (0, 1) (1, 1) = (-2429443 / 100000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_1_4 :
    literalDescent (0, 1) (2, 0) = (-491513 / 10000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_1_4 :
    previousPadding literalP (0, 1) (2, 0) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(0, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_1_4 :
    currentPadding literalP (0, 1) (2, 0) = (36223 / 10000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_1_5 :
    literalDescent (0, 1) (2, 1) = (-4427 / 125000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_1_5 :
    previousPadding literalP (0, 1) (2, 1) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(0, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_1_5 :
    currentPadding literalP (0, 1) (2, 1) = (-75631 / 1000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_1_6 :
    literalDescent (0, 1) (3, 0) = (81293 / 2000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_1_6 :
    previousPadding literalP (0, 1) (3, 0) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(0, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_1_6 :
    currentPadding literalP (0, 1) (3, 0) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_1_7 :
    literalDescent (0, 1) (3, 1) = (137337 / 4000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_1_7 :
    previousPadding literalP (0, 1) (3, 1) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(0, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_1_7 :
    currentPadding literalP (0, 1) (3, 1) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_2_0 :
    literalDescent (1, 0) (0, 0) = (-1942941 / 50000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_2_0 :
    previousPadding literalP (1, 0) (0, 0) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(1, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_2_0 :
    currentPadding literalP (1, 0) (0, 0) = (-678671 / 12500000) := rfl

/-- Exact rational entry of the descent candidate
at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_2_1 :
    literalDescent (1, 0) (0, 1) = (-2391359 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_2_1 :
    previousPadding literalP (1, 0) (0, 1) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(1, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_2_1 :
    currentPadding literalP (1, 0) (0, 1) = (8469609 / 100000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_2_2 :
    literalDescent (1, 0) (1, 0) = (5558923 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_2_2 :
    previousPadding literalP (1, 0) (1, 0) = (8350767 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(1, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_2_2 :
    currentPadding literalP (1, 0) (1, 0) = (2272261 / 25000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_2_3 :
    literalDescent (1, 0) (1, 1) = (76013 / 4000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_2_3 :
    previousPadding literalP (1, 0) (1, 1) = (-8831839 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(1, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_2_3 :
    currentPadding literalP (1, 0) (1, 1) = (-852583 / 12500000) := rfl

/-- Exact rational entry of the descent candidate
at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_2_4 :
    literalDescent (1, 0) (2, 0) = (273729 / 50000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_2_4 :
    previousPadding literalP (1, 0) (2, 0) = (-678671 / 12500000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(1, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_2_4 :
    currentPadding literalP (1, 0) (2, 0) = (-914919 / 25000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_2_5 :
    literalDescent (1, 0) (2, 1) = (874281 / 25000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_2_5 :
    previousPadding literalP (1, 0) (2, 1) = (7013879 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(1, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_2_5 :
    currentPadding literalP (1, 0) (2, 1) = (-458129 / 20000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_2_6 :
    literalDescent (1, 0) (3, 0) = (-2220499 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_2_6 :
    previousPadding literalP (1, 0) (3, 0) = (-2220499 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(1, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_2_6 :
    currentPadding literalP (1, 0) (3, 0) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_2_7 :
    literalDescent (1, 0) (3, 1) = (-300609 / 10000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_2_7 :
    previousPadding literalP (1, 0) (3, 1) = (122983 / 5000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(1, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_2_7 :
    currentPadding literalP (1, 0) (3, 1) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_3_0 :
    literalDescent (1, 1) (0, 0) = (-1404877 / 50000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_3_0 :
    previousPadding literalP (1, 1) (0, 0) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(1, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_3_0 :
    currentPadding literalP (1, 1) (0, 0) = (7013879 / 100000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_3_1 :
    literalDescent (1, 1) (0, 1) = (-1851241 / 50000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_3_1 :
    previousPadding literalP (1, 1) (0, 1) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(1, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_3_1 :
    currentPadding literalP (1, 1) (0, 1) = (-2429443 / 100000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_3_2 :
    literalDescent (1, 1) (1, 0) = (76013 / 4000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_3_2 :
    previousPadding literalP (1, 1) (1, 0) = (-8831839 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(1, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_3_2 :
    currentPadding literalP (1, 1) (1, 0) = (-852583 / 12500000) := rfl

/-- Exact rational entry of the descent candidate
at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_3_3 :
    literalDescent (1, 1) (1, 1) = (21571 / 500000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_3_3 :
    previousPadding literalP (1, 1) (1, 1) = (8422643 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(1, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_3_3 :
    currentPadding literalP (1, 1) (1, 1) = (10436193 / 100000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_3_4 :
    literalDescent (1, 1) (2, 0) = (4611849 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_3_4 :
    previousPadding literalP (1, 1) (2, 0) = (8469609 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(1, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_3_4 :
    currentPadding literalP (1, 1) (2, 0) = (-38643 / 20000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_3_5 :
    literalDescent (1, 1) (2, 1) = (1093091 / 50000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_3_5 :
    previousPadding literalP (1, 1) (2, 1) = (-2429443 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(1, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_3_5 :
    currentPadding literalP (1, 1) (2, 1) = (-65677 / 2000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_3_6 :
    literalDescent (1, 1) (3, 0) = (-185121 / 5000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_3_6 :
    previousPadding literalP (1, 1) (3, 0) = (36223 / 10000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(1, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_3_6 :
    currentPadding literalP (1, 1) (3, 0) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_3_7 :
    literalDescent (1, 1) (3, 1) = (-27979 / 1000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_3_7 :
    previousPadding literalP (1, 1) (3, 1) = (-75631 / 1000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(1, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_3_7 :
    currentPadding literalP (1, 1) (3, 1) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_4_0 :
    literalDescent (2, 0) (0, 0) = (-4161301 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_4_0 :
    previousPadding literalP (2, 0) (0, 0) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(2, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_4_0 :
    currentPadding literalP (2, 0) (0, 0) = (-2220499 / 100000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_4_1 :
    literalDescent (2, 0) (0, 1) = (-491513 / 10000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_4_1 :
    previousPadding literalP (2, 0) (0, 1) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(2, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_4_1 :
    currentPadding literalP (2, 0) (0, 1) = (36223 / 10000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_4_2 :
    literalDescent (2, 0) (1, 0) = (273729 / 50000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_4_2 :
    previousPadding literalP (2, 0) (1, 0) = (-678671 / 12500000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(2, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_4_2 :
    currentPadding literalP (2, 0) (1, 0) = (-914919 / 25000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_4_3 :
    literalDescent (2, 0) (1, 1) = (4611849 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_4_3 :
    previousPadding literalP (2, 0) (1, 1) = (8469609 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(2, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_4_3 :
    currentPadding literalP (2, 0) (1, 1) = (-38643 / 20000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_4_4 :
    literalDescent (2, 0) (2, 0) = (11338169 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_4_4 :
    previousPadding literalP (2, 0) (2, 0) = (2272261 / 25000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(2, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_4_4 :
    currentPadding literalP (2, 0) (2, 0) = (235207 / 4000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_4_5 :
    literalDescent (2, 0) (2, 1) = (4626251 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_4_5 :
    previousPadding literalP (2, 0) (2, 1) = (-852583 / 12500000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(2, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_4_5 :
    currentPadding literalP (2, 0) (2, 1) = (-33803 / 20000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_4_6 :
    literalDescent (2, 0) (3, 0) = (-3862163 / 50000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_4_6 :
    previousPadding literalP (2, 0) (3, 0) = (-914919 / 25000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(2, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_4_6 :
    currentPadding literalP (2, 0) (3, 0) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_4_7 :
    literalDescent (2, 0) (3, 1) = (-432297 / 10000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_4_7 :
    previousPadding literalP (2, 0) (3, 1) = (-458129 / 20000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(2, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_4_7 :
    currentPadding literalP (2, 0) (3, 1) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_5_0 :
    literalDescent (2, 1) (0, 0) = (-386551 / 10000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_5_0 :
    previousPadding literalP (2, 1) (0, 0) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(2, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_5_0 :
    currentPadding literalP (2, 1) (0, 0) = (122983 / 5000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_5_1 :
    literalDescent (2, 1) (0, 1) = (-4427 / 125000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_5_1 :
    previousPadding literalP (2, 1) (0, 1) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(2, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_5_1 :
    currentPadding literalP (2, 1) (0, 1) = (-75631 / 1000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_5_2 :
    literalDescent (2, 1) (1, 0) = (874281 / 25000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_5_2 :
    previousPadding literalP (2, 1) (1, 0) = (7013879 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(2, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_5_2 :
    currentPadding literalP (2, 1) (1, 0) = (-458129 / 20000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_5_3 :
    literalDescent (2, 1) (1, 1) = (1093091 / 50000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_5_3 :
    previousPadding literalP (2, 1) (1, 1) = (-2429443 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(2, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_5_3 :
    currentPadding literalP (2, 1) (1, 1) = (-65677 / 2000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_5_4 :
    literalDescent (2, 1) (2, 0) = (4626251 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_5_4 :
    previousPadding literalP (2, 1) (2, 0) = (-852583 / 12500000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(2, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_5_4 :
    currentPadding literalP (2, 1) (2, 0) = (-33803 / 20000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_5_5 :
    literalDescent (2, 1) (2, 1) = (6671593 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_5_5 :
    previousPadding literalP (2, 1) (2, 1) = (10436193 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(2, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_5_5 :
    currentPadding literalP (2, 1) (2, 1) = (87453 / 1000000) := rfl

/-- Exact rational entry of the descent candidate
at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_5_6 :
    literalDescent (2, 1) (3, 0) = (-851573 / 20000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_5_6 :
    previousPadding literalP (2, 1) (3, 0) = (-38643 / 20000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(2, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_5_6 :
    currentPadding literalP (2, 1) (3, 0) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_5_7 :
    literalDescent (2, 1) (3, 1) = (-212647 / 4000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_5_7 :
    previousPadding literalP (2, 1) (3, 1) = (-65677 / 2000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(2, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_5_7 :
    currentPadding literalP (2, 1) (3, 1) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_6_0 :
    literalDescent (3, 0) (0, 0) = (81293 / 2000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_6_0 :
    previousPadding literalP (3, 0) (0, 0) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(3, 0)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_6_0 :
    currentPadding literalP (3, 0) (0, 0) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_6_1 :
    literalDescent (3, 0) (0, 1) = (81293 / 2000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_6_1 :
    previousPadding literalP (3, 0) (0, 1) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(3, 0)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_6_1 :
    currentPadding literalP (3, 0) (0, 1) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_6_2 :
    literalDescent (3, 0) (1, 0) = (-2220499 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_6_2 :
    previousPadding literalP (3, 0) (1, 0) = (-2220499 / 100000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(3, 0)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_6_2 :
    currentPadding literalP (3, 0) (1, 0) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_6_3 :
    literalDescent (3, 0) (1, 1) = (-185121 / 5000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_6_3 :
    previousPadding literalP (3, 0) (1, 1) = (36223 / 10000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(3, 0)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_6_3 :
    currentPadding literalP (3, 0) (1, 1) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_6_4 :
    literalDescent (3, 0) (2, 0) = (-3862163 / 50000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_6_4 :
    previousPadding literalP (3, 0) (2, 0) = (-914919 / 25000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(3, 0)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_6_4 :
    currentPadding literalP (3, 0) (2, 0) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_6_5 :
    literalDescent (3, 0) (2, 1) = (-851573 / 20000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_6_5 :
    previousPadding literalP (3, 0) (2, 1) = (-38643 / 20000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(3, 0)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_6_5 :
    currentPadding literalP (3, 0) (2, 1) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_6_6 :
    literalDescent (3, 0) (3, 0) = (235207 / 4000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_6_6 :
    previousPadding literalP (3, 0) (3, 0) = (235207 / 4000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(3, 0)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_6_6 :
    currentPadding literalP (3, 0) (3, 0) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_6_7 :
    literalDescent (3, 0) (3, 1) = (779127 / 20000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_6_7 :
    previousPadding literalP (3, 0) (3, 1) = (-33803 / 20000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(3, 0)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_6_7 :
    currentPadding literalP (3, 0) (3, 1) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_descent_7_0 :
    literalDescent (3, 1) (0, 0) = (137337 / 4000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_previous_7_0 :
    previousPadding literalP (3, 1) (0, 0) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(3, 1)` and column `(0, 0)`. -/
@[simp] theorem lookup_current_7_0 :
    currentPadding literalP (3, 1) (0, 0) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_descent_7_1 :
    literalDescent (3, 1) (0, 1) = (137337 / 4000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_previous_7_1 :
    previousPadding literalP (3, 1) (0, 1) = 0 := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(3, 1)` and column `(0, 1)`. -/
@[simp] theorem lookup_current_7_1 :
    currentPadding literalP (3, 1) (0, 1) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_descent_7_2 :
    literalDescent (3, 1) (1, 0) = (-300609 / 10000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_previous_7_2 :
    previousPadding literalP (3, 1) (1, 0) = (122983 / 5000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(3, 1)` and column `(1, 0)`. -/
@[simp] theorem lookup_current_7_2 :
    currentPadding literalP (3, 1) (1, 0) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_descent_7_3 :
    literalDescent (3, 1) (1, 1) = (-27979 / 1000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_previous_7_3 :
    previousPadding literalP (3, 1) (1, 1) = (-75631 / 1000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(3, 1)` and column `(1, 1)`. -/
@[simp] theorem lookup_current_7_3 :
    currentPadding literalP (3, 1) (1, 1) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_descent_7_4 :
    literalDescent (3, 1) (2, 0) = (-432297 / 10000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_previous_7_4 :
    previousPadding literalP (3, 1) (2, 0) = (-458129 / 20000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(3, 1)` and column `(2, 0)`. -/
@[simp] theorem lookup_current_7_4 :
    currentPadding literalP (3, 1) (2, 0) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_descent_7_5 :
    literalDescent (3, 1) (2, 1) = (-212647 / 4000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_previous_7_5 :
    previousPadding literalP (3, 1) (2, 1) = (-65677 / 2000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(3, 1)` and column `(2, 1)`. -/
@[simp] theorem lookup_current_7_5 :
    currentPadding literalP (3, 1) (2, 1) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_descent_7_6 :
    literalDescent (3, 1) (3, 0) = (779127 / 20000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_previous_7_6 :
    previousPadding literalP (3, 1) (3, 0) = (-33803 / 20000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(3, 1)` and column `(3, 0)`. -/
@[simp] theorem lookup_current_7_6 :
    currentPadding literalP (3, 1) (3, 0) = 0 := rfl

/-- Exact rational entry of the descent candidate
at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_descent_7_7 :
    literalDescent (3, 1) (3, 1) = (93613 / 2000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the previous history
at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_previous_7_7 :
    previousPadding literalP (3, 1) (3, 1) = (87453 / 1000000) := rfl

/-- Exact rational entry of the storage candidate embedded on the current history
at row `(3, 1)` and column `(3, 1)`. -/
@[simp] theorem lookup_current_7_7 :
    currentPadding literalP (3, 1) (3, 1) = 0 := rfl

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.MatrixBridge
