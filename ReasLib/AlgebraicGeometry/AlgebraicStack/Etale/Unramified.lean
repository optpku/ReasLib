/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Unramified
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Etale.Unramified

/-!
# Étale and unramified morphisms

This module re-exports the étale and unramified morphism modules for algebraic
stacks, together with the comparison for algebraic spaces. For algebraic
spaces, an étale morphism is unramified, and a flat, unramified morphism locally
of finite presentation is étale.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
