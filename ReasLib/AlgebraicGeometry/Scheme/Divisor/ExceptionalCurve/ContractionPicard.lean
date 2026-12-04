/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.TensorPower
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ExceptionalCurve.Picard

/-!
# Picard groups and contraction of exceptional curves

This module re-exports the Picard-group tools for studying contractions of exceptional
curves of the first kind, including pullback of line bundles and degree on curves.
It also exports the tensor-power constructions used for line bundles.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.IsExceptionalCurveFirstKind

end AlgebraicGeometry.IsExceptionalCurveFirstKind
