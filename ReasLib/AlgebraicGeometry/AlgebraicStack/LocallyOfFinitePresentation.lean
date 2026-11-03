/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicStack.SmoothPresentation
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LocallyOfFinitePresentation

/-!
# Locally of finite presentation for morphisms of algebraic stacks

A morphism of algebraic stacks is locally of finite presentation when some
smooth algebraic-space presentation square with surjective source atlas has
locally-of-finite-presentation top arrow, parallel to `AlgebraicStack.Flat`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace LocallyOfFinitePresentation

end LocallyOfFinitePresentation

end AlgebraicGeometry.AlgebraicStack
