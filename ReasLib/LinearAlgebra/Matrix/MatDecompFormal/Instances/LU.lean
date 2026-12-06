/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.LU.Details
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.LU.Strategy
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.LU.Direct
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.LU.Existence
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.LU.NonrecursiveCriterion

/-!
# LU Factorization

These modules develop LU factorization with a unit lower triangular factor and
an upper triangular factor, including a nonrecursive existence criterion.
-/
