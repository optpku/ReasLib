/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.RatFunc.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Extension
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.FunctionField

/-!
# Projective morphisms and rational functions

This module re-exports projective presentations of scheme morphisms, in which a closed
immersion into a projective bundle lies over the target. Its other imports provide
projective-space and projective-line constructions, including charts and the scheme
function-field API, together with the field of rational functions in one variable.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
