/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.SmoothPresentation
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth

/-!
# Smooth morphisms of algebraic stacks

A morphism of algebraic stacks is smooth when some (equivalently, any) smooth
algebraic-space presentation square with surjective source atlas has smooth top
arrow, in parallel with `AlgebraicStack.Flat`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace Smooth

end Smooth

end AlgebraicGeometry.AlgebraicStack
