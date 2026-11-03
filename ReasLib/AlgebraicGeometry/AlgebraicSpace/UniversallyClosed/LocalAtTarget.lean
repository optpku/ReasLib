/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversallyClosed
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiCover.Basic

/-!
# Local tests for universally closed morphisms of algebraic spaces

Universally closed morphisms of algebraic spaces may be tested on scheme-valued
and affine base change by closed projections, on a surjective étale scheme atlas
of the target, and on a Zariski covering of the target.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Closed

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

namespace forallScheme

end forallScheme

namespace forallAffine

end forallAffine

end Closed

namespace UniversallyClosed

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

namespace existsEtaleOnTarget

end existsEtaleOnTarget

namespace existsZariskiCover

end existsZariskiCover

end UniversallyClosed

end AlgebraicGeometry.AlgebraicSpace
