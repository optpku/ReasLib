/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Fiber

/-!
# Geometric fibre constructions

This module re-exports geometric fibres of scheme morphisms, including
the fibre product and its two projections. It also exports lifts of a
geometric point along a morphism with its source field fixed.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.GeometricPoint

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (zbar : GeometricPoint Z)

end AlgebraicGeometry.Scheme.GeometricPoint

end
