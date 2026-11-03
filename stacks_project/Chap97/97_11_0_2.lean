/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap97.«97_11_0_2_RestrictionOfScalars»
import StacksCheckRecall

universe u

open CategoryTheory AlgebraicGeometry Opposite

/- 97.11.0.2: For morphisms `X ⟶ Z ⟶ B` of algebraic spaces over a scheme `S`,
the restriction-of-scalars functor `Res_{Z/B}(X) : (Sch/S)ᵒᵖ ⟶ Sets` sends a
scheme `T` over `S` to the set of pairs `(a, b)` with `a : T ⟶ B` and
`b : T ×_{a,B} Z ⟶ X` a morphism over `Z`. -/

