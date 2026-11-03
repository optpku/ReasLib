/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Forgetful
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Product

/-!
# The forgetful pairing of finite Hilbert stacks

The relative finite Hilbert stack maps canonically to the product of the
absolute finite Hilbert stack and the target stack.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Bicategory
open FiberedCategoryOver.Groupoids
open scoped Bicategory CategoryTheory.TwoFibreProduct

noncomputable section

universe u

namespace AlgebraicGeometry.FiniteHilbertStack

variable {S : Scheme.{u}}

end AlgebraicGeometry.FiniteHilbertStack
