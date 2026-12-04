/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ExceptionalCurve.ContractionPicard
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample

/-!
# Ampleness and contraction of exceptional curves

This module re-exports the Picard group and tensor-power tools used in the
study of contractions of exceptional curves of the first kind. It also
exports the ampleness API for invertible sheaves, which uses affine
neighbourhoods given by nonvanishing loci of sections.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.IsExceptionalCurveFirstKind

end AlgebraicGeometry.IsExceptionalCurveFirstKind
