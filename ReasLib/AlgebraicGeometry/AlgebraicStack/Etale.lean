/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSmoothLocal.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicStack.EtaleSmoothLocal

/-!
# Étale-smooth locality for morphisms of algebraic stacks

This module re-exports étale-smooth locality for morphism properties of algebraic
spaces and the corresponding construction for algebraic stacks. The stack
construction tests properties on presentation squares with an étale atlas on
the source and a smooth atlas on the target.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace Etale

end Etale

end AlgebraicGeometry.AlgebraicStack
