/-
Copyright (c) 2026 Wanli Ma, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Wanli Ma, Zichen Wang
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Cholesky
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.LDL
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Bidiagonalization
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Gauss
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Hessenberg
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Jordan
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.LU
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.PLU.Existence
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.QR.Driver
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.QR.Householder
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.QR.Givens
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Normal
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.OrthogonalHessenberg
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.RationalCanonical
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.SVD
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Schur
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.UTV
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Smith
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Tridiagonalization

/-!
# Matrix Decomposition Theorems

These modules develop triangular factorizations, reductions by orthogonal or
unitary transformations, and canonical forms under similarity or equivalence.
-/
