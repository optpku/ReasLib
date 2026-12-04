/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.Matrix.Fan
public import ReasLib.Analysis.Matrix.Frobenius
public import ReasLib.Analysis.Matrix.KyFan
public import ReasLib.Analysis.Matrix.OperatorNorm
public import ReasLib.Analysis.Matrix.PosDef
public import ReasLib.Analysis.Matrix.QuadraticAffine
public import ReasLib.Analysis.Matrix.Schatten
public import ReasLib.Analysis.Matrix.SingularValues
public import ReasLib.Analysis.Matrix.Spectrum
public import ReasLib.Analysis.Matrix.Symmetric
public import ReasLib.Analysis.Matrix.TraceRepresentation

/-!
# Matrix analysis

This module re-exports results on singular values, spectra, and matrix
norms, including the Frobenius, operator, Ky Fan, and Schatten norms.
It also re-exports results on symmetric and positive definite matrices,
quadratic-affine functions, and linear maps given by trace pairings.
-/

@[expose] public section

