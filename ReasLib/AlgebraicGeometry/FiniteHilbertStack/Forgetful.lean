/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Hom.Construction
public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Base

/-!
# Forgetful 1-morphisms of finite Hilbert stacks

The four natural forgetful 1-morphisms of stacks in groupoids over `(Sch/S)_fppf`
associated with `H_d(𝒳)`, `H_d(𝒳/𝒴)`, `H_d`, and `𝒴`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open FiberedCategoryOver.Groupoids
open StackOver.Groupoids.Hom
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.FiniteHilbertStack

variable {S : Scheme.{u}}

end AlgebraicGeometry.FiniteHilbertStack
