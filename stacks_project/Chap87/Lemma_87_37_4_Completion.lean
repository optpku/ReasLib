/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.CompletionAlong
public import stacks_project.Chap87.Lemma_87_34_3_Reduction

/-!
# Completion of a formal algebraic space along a closed subset

Completion and its canonical inclusion are supplied by `Recompletion`.
The class-based reduction interface supplies the explicit reduction data.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.AlgebraicSpace (Points)

universe u

open AlgebraicGeometry.FormalAlgebraicSpace

/- A section maps into a subset if the image of its reduced source lies in that subset. -/

/- Completion along a closed subset of the reduction. -/

/- Completion along a closed subset of the reduction is a formal algebraic space. -/

/- The canonical inclusion of completion into its ambient formal algebraic space. -/

