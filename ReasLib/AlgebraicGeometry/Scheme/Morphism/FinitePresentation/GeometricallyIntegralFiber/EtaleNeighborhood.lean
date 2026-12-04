/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.GeometricallyConnectedFiber.EtaleNeighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Normal.FiberCriterion
public import ReasLib.AlgebraicGeometry.Scheme.Normal.Connected

/-!
# Geometrically integral fibers and étale neighborhoods

This module gathers geometric integrality and the setup for geometrically connected fibers
over étale neighborhoods. It also re-exports the fiber criterion for normal morphisms and
the relation between connectedness and integrality for normal schemes.
-/

@[expose] public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom.FinitePresentation

end AlgebraicGeometry.Scheme.Hom.FinitePresentation
