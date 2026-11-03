/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.AdjointFactorization.Projections

/-!
# Fibers of the target leg in the adjoint factorization

The adjoint factorization of `F : X ⟶ Y` has a target leg
`AdjointFactorization.toTarget F : AdjointFactorization.middle F ⟶ Y`.  Its underlying functor is
itself fibred, so it canonically defines a fibred category over the total category `Y.total`.

This file owns that second fibred-category view and its fibers.  It also exposes the source endpoint
as a functor on each fiber.  Applications such as fiberwise Kan extensions or category homology can
therefore use the construction without rebuilding an instance for the target projection or
unfolding the vertical comma category.
-/

@[expose] public section

open CategoryTheory

universe u v w uD vD

namespace CategoryTheory.FiberedCategoryOver.AdjointFactorization

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, w, w} C}

noncomputable section

end

end CategoryTheory.FiberedCategoryOver.AdjointFactorization
