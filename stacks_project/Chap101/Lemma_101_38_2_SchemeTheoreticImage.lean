/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap101.Definition_101_38_1_SchemeTheoreticImage
public import ReasLib.AlgebraicGeometry.AlgebraicStack.SchemeTheoreticImage.Existence

/-!
# Existence of scheme-theoretic images of morphisms of algebraic stacks

`IsSchemeTheoreticImage` is owned by Definition 101.38.1. This module records
when a morphism factors through a closed substack and when a scheme-theoretic
image exists; there is no chosen image carrier.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace factorsThrough

end factorsThrough

end AlgebraicGeometry.AlgebraicStack
