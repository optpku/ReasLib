/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Impurity.FinitePresentation
import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Relative.GenericPoints
import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.GenericFiber
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.ClosedSubscheme

/-!
# Quasi-finite morphisms and impurity

This module gathers imports for studying impurity using quasi-finite morphisms.
It re-exports the finite presentation context for impurity and the closed
subscheme module for quasi-finiteness at a point.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Impurity

end AlgebraicGeometry.Scheme.Modules.Impurity
