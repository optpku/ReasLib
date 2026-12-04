/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Etale
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Immersion

/-!
# Étale locality and immersions of groupoid fibrations

This module re-exports étale-smooth locality for morphisms of algebraic stacks
alongside open immersions, closed immersions, and immersions of categories
fibred in groupoids. For a morphism representable by algebraic spaces, the
immersion conditions are tested on the representing morphisms of algebraic
spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
