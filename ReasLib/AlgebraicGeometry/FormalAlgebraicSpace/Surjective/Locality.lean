/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.EtaleCover
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Data.List.TFAE

/-!
# Local tests for surjective morphisms of formal algebraic spaces

Surjectivity on reductions can be tested after scheme or affine scheme base
change, on an affine étale target covering, or along a surjective morphism
of formal algebraic spaces to the target.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace.Surjective

variable {S : Scheme.{u}} {X Y : (Over S)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)

namespace forallScheme

end forallScheme

namespace forallAffine

end forallAffine

namespace existsCoverOnTarget

end existsCoverOnTarget

section SurjectiveTarget

namespace existsSurjectiveOnTarget

end existsSurjectiveOnTarget

end SurjectiveTarget

end AlgebraicGeometry.FormalAlgebraicSpace.Surjective
