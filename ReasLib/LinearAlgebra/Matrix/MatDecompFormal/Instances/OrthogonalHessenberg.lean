/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.OrthogonalHessenberg.Details
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.OrthogonalHessenberg.Strategy
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.OrthogonalHessenberg.Direct
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.OrthogonalHessenberg.Existence
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.OrthogonalHessenberg.Concrete
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.OrthogonalHessenberg.Real
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.OrthogonalHessenberg.Givens
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.OrthogonalHessenberg.Householder

/-!
# Orthogonal and Unitary Hessenberg Reduction

These modules study upper Hessenberg form under orthogonal or unitary
similarity, with explicit Householder and Givens constructions.
-/
