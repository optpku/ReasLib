/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Unramified

/-!
# Immersions and unramifiedness

This module re-exports open immersions, closed immersions, and immersions of
categories fibred in groupoids, defined by the corresponding property of each
representing morphism of algebraic spaces over a scheme. It also re-exports
unramifiedness for algebraic spaces and the étale-smooth locality framework for
morphisms of algebraic stacks.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
