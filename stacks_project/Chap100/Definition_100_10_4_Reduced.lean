/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap100.Definition_100_10_4_Structure
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Reduction

/-!
# Reduced induced structures and reduction of algebraic stacks

Every closed subset of the points of an algebraic stack has a canonical reduced
induced structure, obtained from the unique reduced closed substack with that
point-set. The reduction of an algebraic stack is that structure on the whole
space of points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Groupoids.Hom
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
