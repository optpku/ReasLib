/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.UniversallyInjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiCover.Basic

/-!
# Local tests for universally injective morphisms of algebraic spaces

Universally injective morphisms of algebraic spaces may be tested on
scheme-valued and affine base change, on a surjective scheme morphism to the
target, and on a Zariski covering of the target.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace UniversallyInjective

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

namespace forallScheme

end forallScheme

namespace forallAffine

end forallAffine

namespace existsSchemeSurjectiveOnTarget

end existsSchemeSurjectiveOnTarget

namespace existsZariskiCover

end existsZariskiCover

end UniversallyInjective

end AlgebraicGeometry.AlgebraicSpace
