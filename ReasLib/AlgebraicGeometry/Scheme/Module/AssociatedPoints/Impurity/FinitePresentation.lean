/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Impurity
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.ClosedPoint
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType

/-!
# Finite presentation and impurity

This module collects quasi-coherent sheaves, locally finitely presented scheme
morphisms, and the impurity import context. It also re-exports finite type
morphisms and the criterion that a point over a locally finite type morphism
is closed in its fibre exactly when its residue field is finite over the base
residue field.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Impurity

end AlgebraicGeometry.Scheme.Modules.Impurity
