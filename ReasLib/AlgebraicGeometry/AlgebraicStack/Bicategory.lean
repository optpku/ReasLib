/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Definition
public import ReasLib.CategoryTheory.Fibered.Groupoids.Bicategory
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic

/-!
# The 2-category of algebraic stacks

The 2-category of algebraic stacks over a scheme `S` is the full sub-2-category
of categories fibred in groupoids over `(Sch/S)_fppf` whose objects are
algebraic stacks over `S`. All ambient 1-morphisms and 2-morphisms are
retained.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry

namespace AlgebraicStacks

end AlgebraicStacks

end AlgebraicGeometry

