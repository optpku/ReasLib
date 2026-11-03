/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.AtPoint
public import ReasLib.AlgebraicGeometry.Scheme.OverField.CompleteIntersection

/-!
# Syntomic morphisms and fibers

This module gives a fiberwise criterion for a flat, locally finitely presented
scheme morphism to be syntomic.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Syntomic

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Syntomic
