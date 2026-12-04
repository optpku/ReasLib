/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.DifferentialExterior
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Differentials
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed

/-!
# Differentials and invertible modules for ramification

This module re-exports exterior powers of differentials for smooth morphisms and pullback
of differentials on ringed spaces. It also exposes tensor-invertible modules on schemes and
the theory of invertible objects in closed monoidal categories.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom.Ramification

end AlgebraicGeometry.Scheme.Hom.Ramification
