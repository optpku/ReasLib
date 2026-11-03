/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.TwoFibreProduct
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable

/-!
# Representability of morphisms of finite Hilbert stacks

A morphism representable by algebraic spaces induces a morphism of finite
Hilbert stacks representable by algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.FiniteHilbertStack

variable {S : Scheme.{u}}
variable {X' X Y : GroupoidsOver S}

end AlgebraicGeometry.FiniteHilbertStack
