/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Diagonal.RelativeIsom
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Left exactness of relative automorphism presheaves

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

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
