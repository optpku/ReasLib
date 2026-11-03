/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Syntomic
public import ReasLib.AlgebraicGeometry.AlgebraicStack.SmoothPresentation

/-!
# Syntomic morphisms of algebraic stacks

A morphism of algebraic stacks is syntomic when some (equivalently, any) smooth
algebraic-space presentation square with surjective source atlas has syntomic
top arrow, in parallel with `AlgebraicStack.Smooth` and `AlgebraicStack.Flat`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace Syntomic

end Syntomic

end AlgebraicGeometry.AlgebraicStack
