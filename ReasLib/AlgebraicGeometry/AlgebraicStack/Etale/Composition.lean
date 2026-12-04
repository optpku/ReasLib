/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Etale

/-!
# Étale morphisms of algebraic stacks

This module re-exports the étale-smooth locality framework for morphisms of
algebraic stacks. It includes the construction that lifts a local property of
algebraic-space morphisms by checking it on presentation squares of stacks.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace Etale

end Etale

end AlgebraicGeometry.AlgebraicStack
