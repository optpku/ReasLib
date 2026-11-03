/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Finite separable extensions in the valuative criterion

The existence part of the valuative criterion for a morphism of algebraic spaces
is equivalent to requiring dominating extensions with finite separable
fraction-field extension.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace ValuativeCriterion.Existence

end ValuativeCriterion.Existence
end AlgebraicGeometry.AlgebraicSpace
