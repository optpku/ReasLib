/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.WellNighAffine
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Morphism.Affine

/-!
# Permanence of well-nigh affine algebraic stacks

A well-nigh affine algebraic stack that is an algebraic space is affine. An
algebraic stack affine over a well-nigh affine algebraic stack is itself
well-nigh affine.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.IsWellNighAffine

end AlgebraicGeometry.AlgebraicStack.IsWellNighAffine

namespace AlgebraicGeometry.AlgebraicSpace.IsAffine

end AlgebraicGeometry.AlgebraicSpace.IsAffine
