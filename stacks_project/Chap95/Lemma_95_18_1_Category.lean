/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Basic
public import stacks_project.Chap94.Definition_94_12_1_Representable

/-!
# The category of degree `d` finite Hilbert lifts

The category and its explicit object and morphism constructors are provided by
the mathematical owner of finite Hilbert lifts.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

namespace AlgebraicGeometry.FiniteHilbertStack

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

end AlgebraicGeometry.FiniteHilbertStack
