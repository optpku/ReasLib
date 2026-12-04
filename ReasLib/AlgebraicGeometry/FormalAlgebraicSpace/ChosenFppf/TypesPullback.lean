/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.LocalTypes
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Reduction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf.FiniteType


/-!
# Local types and pullbacks on the chosen big fppf site

This module brings together the local type conditions for formal algebraic
spaces, their reductions, and the finite-type infrastructure for algebraic
spaces. It also re-exports the categorical infrastructure for pullbacks.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

namespace AlgebraicGeometry

end AlgebraicGeometry
end
