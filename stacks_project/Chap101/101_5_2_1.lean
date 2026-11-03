/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicStack.RelativeIsom

/-!
# Equation 101.5.2.1 — left-exact sequence of Isom sheaves

For a morphism of algebraic stacks, the relative automorphism sheaf is the
kernel of the canonical map `Isom_X(x, x) ⟶ Isom_Y(y, y)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open FiberedCategoryOver.Groupoids
open CategoryTheory.FiberedCategoryOver.Groupoids.Hom.diagonal
open scoped Bicategory

noncomputable section

universe u

/- 101.5.2.1: For a morphism of algebraic stacks, the relative automorphism
sheaf is the kernel of the map on automorphism sheaves at the identity. -/

