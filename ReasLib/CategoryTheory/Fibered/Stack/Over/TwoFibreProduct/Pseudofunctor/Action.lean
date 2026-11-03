/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Over.TwoFibreProduct.Pseudofunctor.Construction
public import ReasLib.CategoryTheory.Fibered.Stack.Over.TwoCell

/-!
# Action of the two-fibre-product pseudofunctor on stacks

This leaf exposes the object, `1`-cell, `2`-cell, and local Hom actions used by downstream stack
arguments.  Ambient readouts make it possible to reuse the computation API of
`FiberedCategoryOver.TwoFibreProduct.pseudofunctor` without unfolding the stack lift.
-/

@[expose] public section

noncomputable section

universe u v w vB

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.TwoFibreProduct

end StackOver.TwoFibreProduct

end CategoryTheory
