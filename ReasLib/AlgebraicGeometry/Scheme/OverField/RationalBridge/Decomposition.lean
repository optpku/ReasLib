/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.IrreducibleComponents
public import ReasLib.AlgebraicGeometry.Scheme.OverField.RationalBridge

/-!
# Base change and components of rational bridges

This module re-exports field-extension base change for schemes in the over
category and the associated comparison of irreducible components. It also
exports the rational bridge API, including the scheme-theoretic intersection
of a component with the closure of its complement.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.SchemeOverField CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

namespace RationalBridge

namespace BaseChangeDecomposition

end BaseChangeDecomposition

end RationalBridge

end AlgebraicGeometry
