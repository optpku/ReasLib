/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.CompleteLocalAlgebra.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Category
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GlobalSections.Affine
public import Mathlib.CategoryTheory.FiberedCategory.Fibered

/-!
# Formal systems of families of curves

Formal systems over complete local algebras are effective when they arise
from a family of curves with compatible isomorphisms on all truncations.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Functor
open AlgebraicGeometry.AlgebraicSpace.Spaces

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces
namespace Curves

namespace FormalObject

end FormalObject

end Curves
end AlgebraicGeometry.AlgebraicSpace.Spaces
