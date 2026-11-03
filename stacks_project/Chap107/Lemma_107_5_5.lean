/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Dimension.Smooth
import StacksCheckRecall

/-!
# Dimension of a stack via a smooth algebraic-space chart

A smooth morphism from an algebraic space to a locally Noetherian algebraic
stack computes the local stack dimension from the source and fibre dimensions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 107.5.5: for a smooth morphism f : U.toGroupoids ⟶ X from an
algebraic space to a locally Noetherian algebraic stack, and any point u of
U with image x, the dimension dimensionAt x equals
dimensionDiff (AlgebraicSpace.dimensionAt u) (fiberDimensionAt f u), where
the relative fibre dimension is as in Definition 107.5.2 and the stack
dimension is as in Properties of Stacks, Definition 100.12.2. -/

end AlgebraicGeometry.AlgebraicStack
