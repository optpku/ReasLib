/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Algebra.Epicenter.Matrix.Associated
import StacksCheckRecall

/-!
# Epicenters and associated matrix triples

@stack 04VZ
-/

@[expose] public section

@[stacks 04VZ "(1), epicenter"]
#check @Algebra.epicenter

@[stacks 04VZ "(1), membership"]
#check @Algebra.mem_epicenter

@[stacks 04VZ "(2)"]
#check @Algebra.Epicenter.MatrixExpr.IsAssociated

