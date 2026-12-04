/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Purity
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Imports for purity and geometrically integral fibers

This module re-exports the relative purity imports together with geometric
integrality and universal openness for scheme morphisms. Geometric
integrality of a fiber means that it stays integral after field extension,
and universal openness means that the morphism stays open after base change.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
