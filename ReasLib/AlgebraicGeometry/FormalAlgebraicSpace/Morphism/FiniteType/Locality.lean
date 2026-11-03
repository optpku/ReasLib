/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.EtaleCover
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.FiniteType

/-!
# Local tests of morphisms locally of finite type

A morphism of formal algebraic spaces is locally of finite type if and only if
this can be tested by a surjective étale square, by every étale vertical square,
or by affine étale coverings of the target or of the source.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry FormalAlgebraicSpace Limits

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

variable {S : Scheme.{u}} {X Y : (Over S)ᵒᵖ ⥤ Type u}
variable (f : X ⟶ Y)

namespace LocallyOfFiniteType

namespace existsSurjectiveEtaleSquare

end existsSurjectiveEtaleSquare

namespace forallEtaleSquare

end forallEtaleSquare

namespace existsCoverOnTarget

end existsCoverOnTarget

namespace existsCoverOnSource

end existsCoverOnSource

end LocallyOfFiniteType

end AlgebraicGeometry.FormalAlgebraicSpace
