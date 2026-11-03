/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.AlgebraicGeometry.AffineScheme
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Closed
public import ReasLib.AlgebraicGeometry.GroupoidsOver.MorphismProperty

/-!
# Local tests for universally closed morphisms of algebraic stacks

Universally closed morphisms of algebraic stacks may be tested by closed
projections after scheme-valued and affine base change, and by a surjective
smooth algebraic-space atlas of the target along which the base change is
universally closed.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace Closed

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}
variable   (f : X ⟶ Y)

namespace forallScheme

end forallScheme

namespace forallAffine

end forallAffine

end Closed

namespace UniversallyClosed

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}
variable   (f : X ⟶ Y)

namespace existsSmoothOnTarget

end existsSmoothOnTarget

end UniversallyClosed

end AlgebraicGeometry.AlgebraicStack
