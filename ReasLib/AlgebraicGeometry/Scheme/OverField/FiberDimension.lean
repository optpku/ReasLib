/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension.GenericPoints
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Dimension.LocallyAlgebraic
public import ReasLib.AlgebraicGeometry.Scheme.OverField.LocallyOfFiniteType

/-!
# Fibre dimensions of schemes over a field

This module relates local fibre dimensions to the dimension of the reduced closure of a
morphism's image and to local dimensions on its source and target.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]
variable {X Y : SchemeOverField k} (f : X ⟶ Y)

/-- The difference between the dimension of the source and the dimension of the reduced closure
of the image of a morphism of schemes over a field. -/
noncomputable def reducedImageClosureDimensionGap : ℕ∞ :=
  (topologicalKrullDim X.left).unbotD 0 -
    (topologicalKrullDim (Scheme.Hom.reducedImageClosureOver f).left).unbotD 0

namespace reducedImageClosureDimensionGap

end reducedImageClosureDimensionGap

end AlgebraicGeometry.SchemeOverField
