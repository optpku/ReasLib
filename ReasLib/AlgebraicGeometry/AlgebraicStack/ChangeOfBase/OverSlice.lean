/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import ReasLib.CategoryTheory.Bicategory.StrictSlice
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Bicategory

/-!
# Algebraic stacks over a slice algebraic stack

A morphism `g : S ⟶ S'` of the big fppf site determines the algebraic stack
`(Sch/S)_fppf` over `S'`, namely the canonical slice of `Over.mk g`. Pairs
`(X', f)` consisting of an algebraic stack over `S'` and a morphism
`f : X' ⟶ (Sch/S)_fppf` are objects of the strict slice of that algebraic
stack.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStacks

namespace OverSlice

end OverSlice

end AlgebraicGeometry.AlgebraicStacks
