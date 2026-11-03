/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic

public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Construction
public import ReasLib.CategoryTheory.Fibered.Representable.Slice
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoids
public import stacks_project.Chap94.Definition_94_12_1_MorphismProperty

/-!
# Algebraic stacks over a scheme

An algebraic stack over a scheme `S` is a category fibred in groupoids over
`(Sch/S)_fppf` that is a stack in groupoids, whose diagonal is representable by
algebraic spaces, and that admits a smooth surjective atlas from a scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry

namespace AlgebraicStack

end AlgebraicStack

end AlgebraicGeometry
