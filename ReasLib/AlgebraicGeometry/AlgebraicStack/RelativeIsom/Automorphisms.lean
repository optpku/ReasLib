/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.SpacesOver.Cartesian
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Inertia.Group

/-!
# Relative automorphism sheaf as a 2-fibre product

For a morphism `f : X ⟶ Y` of algebraic stacks and a morphism `x : Z ⟶ X`
from an algebraic space, the relative sheaf of automorphisms of `x` is the
2-fibre product `Z ×_{x, X} I_{X/Y}`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open FiberedCategoryOver.Groupoids.RelativeInertia
open AlgebraicGeometry.SpacesOver
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.RelativeIsom

end AlgebraicGeometry.AlgebraicStack.RelativeIsom
