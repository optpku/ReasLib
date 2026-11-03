/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.MorphismProperty.Fppf
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicStack
open scoped Bicategory

universe u

/- Lemma 101.27.9: A base-change-stable property of algebraic-space morphisms
that is fppf local on the target holds for a representable morphism of algebraic
stacks if and only if it holds for its base change along a surjective, flat,
locally of finite presentation morphism of algebraic stacks. -/

