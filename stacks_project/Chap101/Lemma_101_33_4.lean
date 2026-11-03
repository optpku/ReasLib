/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Smooth.Descent
import StacksCheckRecall

/-!
# Descent of smoothness for morphisms of algebraic stacks

If the base change of a morphism of algebraic stacks along a surjective, flat,
locally of finite presentation morphism is smooth, then the original morphism
is smooth.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

universe u

open AlgebraicGeometry.AlgebraicStack

/- Lemma 101.33.4: Smoothness descends along a surjective, flat, locally
finitely presented morphism of algebraic stacks. The projection
`TwoFibreProduct.snd f g` is the base change of `f` to `Z`. -/

