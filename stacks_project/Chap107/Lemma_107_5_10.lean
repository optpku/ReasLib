/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Dimension.Smooth
import StacksCheckRecall

/-!
# Dimension formula for smooth morphisms of algebraic stacks

A smooth morphism of locally Noetherian algebraic stacks adds the
Definition 107.5.7 relative dimension at a point to the local dimension of
the image.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 107.5.10: if `f : U ⟶ X` is a smooth morphism of locally Noetherian
algebraic stacks, and if `u ∈ |U|` has image `x ∈ |X|`, then
`dimensionAt u = dimensionAt x + relativeDimensionAt f u`, where
`relativeDimensionAt` is the relative dimension of Definition 107.5.7. -/

end AlgebraicGeometry.AlgebraicStack
