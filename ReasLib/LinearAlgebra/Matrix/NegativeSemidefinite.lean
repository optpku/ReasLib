/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.Matrix.WeightedKernel
public import ReasLib.LinearAlgebra.Matrix.MulVecOrder

/-!
# Matrix kernels and matrix-vector inequalities

This module re-exports `Matrix.WeightedKernel` and `Matrix.MulVecOrder`, bringing
together real matrix linear maps and symmetry with componentwise matrix-vector
inequalities and their restriction to selected rows.
-/

@[expose] public section

open scoped BigOperators

namespace Matrix

end Matrix
