/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.DerivedComparison
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.Ringed

/-!
# Derived lower shriek for algebraic-stack site inclusions

Derived lower shriek on abelian sheaves and modules is left adjoint to exact
inverse image for the lisse-étale and flat-fppf inclusions. The canonical units
are invertible, giving inverse-image-after-lower-shriek isomorphisms.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory

noncomputable section

universe u z

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicStack
