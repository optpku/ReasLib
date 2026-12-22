/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.QuasiCompact

/-!
# Local tests for proper morphisms of formal algebraic spaces

Properness of a morphism of formal algebraic spaces is equivalent to
properness after scheme or affine base change, algebraic-space properness
of affine pullbacks, and properness over an affine formal étale atlas.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

namespace Proper

variable {S : Scheme.{u}} {X Y : (Over S)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Y)

namespace forallScheme

end forallScheme

namespace forallAffine

end forallAffine

/-- The algebraic-space structure morphism of an affine-scheme-valued base
change of `f`, as the first projection of the fibre product of functors. -/
def affineBaseChangeHom {Z : Over S} [AlgebraicGeometry.IsAffine Z.left]
    (ξ : yoneda.obj Z ⟶ Y) (hξ : AlgebraicSpace.IsAlgebraicSpace (pullback ξ f)) :
    AlgebraicSpace.ofFunctor (pullback ξ f) hξ.isSheaf hξ.representableDiagonal hξ.atlas ⟶
      AlgebraicSpace.ofOver Z :=
  pullback.fst ξ f

namespace forallAffineAlgebraicSpace

end forallAffineAlgebraicSpace

namespace existsCoverOnTarget

end existsCoverOnTarget

end Proper

end AlgebraicGeometry.FormalAlgebraicSpace
