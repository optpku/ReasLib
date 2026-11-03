/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.QuasiCompact
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Data.List.TFAE

/-!
# Local tests for quasi-compact morphisms of formal algebraic spaces

Quasi-compactness of the induced map on reductions can be tested on pullbacks
along quasi-compact schemes, affine schemes, or an affine étale target covering.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace.QuasiCompact

variable {S : Scheme.{u}} {X Y : (Over S)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)

namespace forallQuasiCompactScheme

end forallQuasiCompactScheme

namespace forallAffine

end forallAffine

namespace existsCoverOnTarget

end existsCoverOnTarget

end AlgebraicGeometry.FormalAlgebraicSpace.QuasiCompact
