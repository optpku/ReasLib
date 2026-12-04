/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.LinearAlgebra.Matrix.Diag
public import ReasLib.LinearAlgebra.Matrix.Dual
public import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup
public import ReasLib.LinearAlgebra.Matrix.Permutation
public import ReasLib.LinearAlgebra.Matrix.PosDef
public import ReasLib.LinearAlgebra.Matrix.QuadraticAffine
public import ReasLib.LinearAlgebra.Matrix.Representation
public import ReasLib.LinearAlgebra.Matrix.Symmetric
public import ReasLib.LinearAlgebra.Matrix.Trace

/-!
# Matrix linear algebra

This module collects interfaces for diagonal, permutation, symmetric, and positive
definite matrices, along with results on orthogonal groups and trace. It also
re-exports matrix representations of linear maps, matrix duality, and
quadratic-affine matrix expressions.
-/

@[expose] public section

