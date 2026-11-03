/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FunctionField.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.ReducedFiber.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.Regular

/-!
# Normalized reduced fibres over regular curves

This module provides a finite function-field extension after which a normalized base change is
smooth at every generic point of every fibre over a regular integral curve.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
