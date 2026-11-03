/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.SchemeTheoreticImage
public import stacks_project.Chap101.Definition_101_38_1_SchemeTheoreticImage
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

/- Definition 101.38.1: Let `f : 𝒳 ⟶ 𝒴` be a morphism of algebraic stacks.
The scheme-theoretic image of `f` is the smallest closed substack `𝒵 ⊂ 𝒴`
through which `f` factors. -/

/- A least closed-substack factorization of `f` is a scheme-theoretic image
factorization, recovering the smallest-closed-substack wording. -/

