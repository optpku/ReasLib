/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlong.Reduction
public import stacks_project.Chap66.Definition_66_12_5_Reduced
public import stacks_project.Chap87.Definition_87_25_1_Surjective
public import stacks_project.Chap87.Lemma_87_14_4_Completion

/-!
# Reduction of the completion along a closed subset

The completion `completionAlong X T` of an algebraic space along a closed
subset is a formal algebraic space whose algebraic-space reduction is the
reduced induced closed subspace corresponding to `T`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open Opposite TopologicalSpace TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.completionAlong

end AlgebraicGeometry.AlgebraicSpace.completionAlong

namespace AlgebraicGeometry.FormalAlgebraicSpace

end AlgebraicGeometry.FormalAlgebraicSpace
