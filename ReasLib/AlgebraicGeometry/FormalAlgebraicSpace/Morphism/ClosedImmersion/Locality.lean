/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Basic
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.ClosedImmersion
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation

/-!
# Local criteria for closed immersions of formal algebraic spaces

The closed-immersion property of a morphism of formal algebraic spaces can be
tested after scheme and affine base change, on an etale atlas, or after a
representable fppf base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

namespace ClosedImmersion

variable {S : Scheme.{u}} {X Y : (Over S)ᵒᵖ ⥤ Type u}
      (f : X ⟶ Y)

namespace forallScheme

end forallScheme

namespace forallAffine

end forallAffine

namespace existsCoverOnTarget

end existsCoverOnTarget

namespace existsFppf

end existsFppf

end ClosedImmersion

end AlgebraicGeometry.FormalAlgebraicSpace
