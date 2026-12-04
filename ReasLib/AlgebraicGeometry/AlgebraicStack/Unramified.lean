/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSmoothLocal.Unramified
public import ReasLib.AlgebraicGeometry.AlgebraicStack.EtaleSmoothLocal

/-!
# Unramified morphisms and locality for algebraic stacks

This module re-exports unramifiedness for morphisms of algebraic spaces, tested
on morphisms of schemes in commutative squares with étale vertical maps. It also
re-exports the framework for lifting étale-smooth-local morphism properties of
algebraic spaces to algebraic stacks using presentation squares.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace Unramified

end Unramified

end AlgebraicGeometry.AlgebraicStack
