/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.FiniteComponents
public import ReasLib.AlgebraicGeometry.Scheme.Reduced.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Normal.Smooth

/-!
# Normalization and smooth morphisms

This file compares the normalization of the source of a smooth morphism with the pullback of the
normalization of its target.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Normalization

end AlgebraicGeometry.Scheme.Normalization
