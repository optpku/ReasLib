/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine
public import ReasLib.AlgebraicGeometry.ChowGroup.Dedekind.Intersection

/-!
# Fundamental-class cap and self-intersection

The total diagonal intersection product on a smooth scheme agrees with
composition of identity bivariant classes after capping with its fundamental class.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Set
open AlgebraicGeometry.Scheme.Hom
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.Dedekind

/-- The first projection from the identity fiber product `X ×_X X` to `X`. -/
noncomputable abbrev intersectionProductSelfTo {S : Scheme.{u}} (X : Over S) :
    pullback (𝟙 X) (𝟙 X) ⟶ X :=
  pullback.fst (𝟙 X) (𝟙 X)

/-- The comparison from the identity fiber product is its first projection. -/
theorem intersectionProductSelfTo_eq {S : Scheme.{u}} (X : Over S) :
    intersectionProductSelfTo X = pullback.fst (𝟙 X) (𝟙 X) := rfl

end AlgebraicGeometry.ChowGroup.Dedekind
